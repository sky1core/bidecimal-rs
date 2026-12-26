"""What a recorded pass of a Kani harness means: its input, the Kani command and the verdict.

The digest of this file is part of the input of every harness, so a change here
verifies all of them again. kani_suite.py selects the harnesses to run and stores the passes.
"""

import hashlib
import os
import re
import sys
import tomllib
from pathlib import Path

KANI_VERSION = "0.68.0"
OPTIONS = ["-Z", "stubbing", "-Z", "unstable-options", "--output-format=terse", "--exact"]
VERIFY_OPTIONS = ["--harness-timeout", "30m"]
LOCATION_FIELDS = ("original_file", "original_start_line", "original_end_line", "goto_file")

ALLOC = re.compile(rb"(bidecimal\.[0-9a-f]+::bidecimal::AllocId\()(\d+)(, ThreadLocalIndex\))")
CLOSURE = re.compile(rb"(\{closure@[^{}:]+):\d+:\d+: \d+:\d+\}")
VTABLE_CHECK = b"Kani-internal sanity check: Correct CBMC vtable size for "


def fail(message):
    print(f"Kani suite failed: {message}", file=sys.stderr)
    sys.exit(1)


class GotoProgram:
    """Reader for the symbol table of a version 6 CBMC goto binary."""

    def __init__(self, data):
        self.data = data
        self.at = 4
        self.strings = {}
        self.nodes = {}
        if data[:4] != b"\x7fGBF" or self.word() != 6:
            raise ValueError("not a version 6 goto binary")
        self.symbols = []
        for _ in range(self.word()):
            trees = [self.node() for _ in range(3)]
            names = [self.string() for _ in range(5)]
            self.symbols.append((names, self.word(), self.word(), trees))
        if self.word() != 0 or self.at != len(data):
            raise ValueError("unexpected content after the symbol table")

    def byte(self):
        value = self.data[self.at]
        self.at += 1
        return value

    def word(self):
        data, at = self.data, self.at
        value = data[at] & 127
        shift = 7
        while data[at] > 127:
            at += 1
            value |= (data[at] & 127) << shift
            shift += 7
        self.at = at + 1
        return value

    def string(self):
        number = self.word()
        if number not in self.strings:
            end = self.data.index(0, self.at)
            text = self.data[self.at : end]
            if b"\\" in text:
                text = bytearray()
                while byte := self.byte():
                    text.append(self.byte() if byte == 92 else byte)
                text = bytes(text)
            else:
                self.at = end + 1
            self.strings[number] = text
        return self.strings[number]

    def node(self):
        number = self.word()
        if number not in self.nodes:
            name, children, fields = self.string(), [], []
            while tag := self.byte():
                if tag == ord("S"):
                    children.append(self.node())
                elif tag in b"NC":
                    fields.append((self.string(), self.node()))
                else:
                    raise ValueError(f"unknown tag {tag}")
            fields.sort(key=lambda field: field[0])
            self.nodes[number] = (name, children, fields)
        return self.nodes[number]


def alloc_order(program):
    """Number the compiler's allocations by first use, starting from the named symbols."""
    owned = {}
    queue = []
    for symbol in sorted(program.symbols, key=lambda symbol: symbol[0][0]):
        if match := ALLOC.search(symbol[0][0]):
            owned.setdefault(match[2], []).append(symbol)
        else:
            queue.append(symbol)
    for symbols in owned.values():
        symbols.sort(key=lambda symbol: ALLOC.sub(rb"\1\3", symbol[0][0]))
    used = {text: [m[2] for m in ALLOC.finditer(text)] for text in program.strings.values() if ALLOC.search(text)}
    order = {}
    seen = set()

    def visit(node):
        if id(node) in seen:
            return
        seen.add(id(node))
        for number in used.get(node[0], ()):
            if number not in order:
                order[number] = b"#%d" % len(order)
                queue.extend(owned.get(number, ()))
        for child in node[1]:
            visit(child)
        for _, child in node[2]:
            visit(child)

    for symbol in queue:
        for tree in symbol[3]:
            visit(tree)
    return order


def program_digest(path):
    """Digest a goto program without source positions and compiler-internal numbers.

    Lines and columns are dropped only from source locations and closure display
    names, allocation numbers are renamed one to one, and every other part of the
    program, including the checks and pragmas in source locations, is kept.
    """
    sys.setrecursionlimit(100000)
    program = GotoProgram(Path(path).read_bytes())
    order = alloc_order(program)

    def rename(text):
        text = ALLOC.sub(lambda m: m[1] + order.get(m[2], m[2]) + m[3], text)
        if text.startswith(VTABLE_CHECK):
            text = re.sub(rb"\bid: \d+", b"id: _", text)
        return text

    texts = {text: rename(text) for text in program.strings.values()}
    digests = {}

    def digest(node, location):
        key = (id(node), location)
        if key not in digests:
            name, children, fields = node
            name = texts[name]
            if location:
                name = CLOSURE.sub(rb"\1}", name)
                fields = [field for field in fields if field[0] not in (b"line", b"column")]
            parts = [b"%d %d %d " % (len(name), len(children), len(fields)), name]
            parts += [digest(child, location) for child in children]
            for field, child in fields:
                parts += [b"%d " % len(field), field, digest(child, location or field == b"#source_location")]
            digests[key] = hashlib.sha256(b"".join(parts)).digest()
        return digests[key]

    lines = []
    for names, extra, flags, (kind, value, location) in program.symbols:
        name, module, base, mode, pretty = (texts[text] for text in names)
        pretty = CLOSURE.sub(rb"\1}", pretty)
        trees = (digest(kind, False), digest(value, False), digest(location, True))
        lines.append(repr((name, module, base, mode, pretty, extra, flags, trees)))
    return hashlib.sha256("\n".join(sorted(lines)).encode()).hexdigest()


def fixed_inputs():
    root = Path(os.environ["KANI_HOME"]) if "KANI_HOME" in os.environ else Path.home() / ".kani"
    bundle = root / f"kani-{KANI_VERSION}"
    tools = sorted((bundle / "bin").iterdir()) + [bundle / "library/kani/kani_lib.c"]
    manifest = tomllib.loads(Path("Cargo.toml").read_text())
    return {
        "tools": {tool.name: hashlib.sha256(tool.read_bytes()).hexdigest() for tool in tools},
        "options": OPTIONS + VERIFY_OPTIONS,
        "manifest": [manifest.get("kani")]
        + [manifest.get(table, {}).get("metadata", {}).get("kani") for table in ("package", "workspace")],
        "rules": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }


def kani_command(target, harnesses, jobs, only_codegen):
    extra = ["--only-codegen"] if only_codegen else VERIFY_OPTIONS
    command = ["cargo", "kani", "--target-dir", str(target), "--verbose", "-j", str(jobs), *OPTIONS, *extra]
    for harness in harnesses:
        command += ["--harness", harness]
    return command


def check_version(line):
    """Return whether this output line names the Kani version, which must be the pinned one."""
    match = re.match(r"Kani Rust Verifier (\S+) ", line)
    if match and match[1] != KANI_VERSION:
        fail(f"expected Kani {KANI_VERSION}, cargo kani runs {match[1]}")
    return match is not None


def harness_inputs(entry, program, fixed):
    attributes = {key: value for key, value in entry.items() if key not in LOCATION_FIELDS}
    return {"program": program, "harness": attributes, **fixed}


class Verdicts:
    """Follow Kani's output and record each harness as soon as Kani reports its success.

    Kani names the thread in front of each report only when it uses more than one.
    """

    def __init__(self, planned, record):
        self.planned = planned
        self.record = record
        self.running = {}
        self.reporting = None
        self.passed = set()
        self.summary = None

    def __call__(self, line, entries):
        if match := re.fullmatch(r"Thread (\d+): Checking harness (\S+)\.\.\.", line):
            self.running[match[1]] = match[2]
            print(line, flush=True)
        elif match := re.fullmatch(r"Checking harness (\S+)\.\.\.", line):
            self.begin(match[1])
        elif match := re.fullmatch(r"Thread (\d+): ?", line):
            self.begin(self.running.pop(match[1]))
        elif line.startswith("VERIFICATION:- "):
            if self.reporting is None:
                fail("the Kani output has a result without a harness")
            print(line, flush=True)
            if line == "VERIFICATION:- SUCCESSFUL":
                self.succeed(self.reporting, entries[self.reporting])
            self.reporting = None
        elif line.startswith("Complete - "):
            self.summary = line
            print(line)
        elif self.reporting is not None and line.strip():
            print(line)

    def begin(self, harness):
        if self.reporting is not None:
            fail("the reports of two harnesses overlap in the Kani output")
        self.reporting = harness
        print(f"{harness}:")

    def succeed(self, harness, entry):
        inputs = harness_inputs(entry, program_digest(entry["goto_file"]), fixed_inputs())
        if inputs != self.planned[harness]:
            fail(f"the input changed while the suite was running: {harness}")
        self.record(inputs)
        self.passed.add(harness)

    def finish(self, status, pending):
        """Fail unless Kani reported exactly the pending harnesses, all successful."""
        expected = f"Complete - {len(pending)} successfully verified harnesses, 0 failures, {len(pending)} total."
        if status != 0 or self.summary != expected or self.passed != set(pending):
            fail(f'expected "{expected}"; not passed: {sorted(set(pending) - self.passed)}')
