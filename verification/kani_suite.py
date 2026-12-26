"""Verify the listed Kani harnesses whose verification input has no recorded pass.

The input of a harness is the goto program that Kani generates for it, its
attributes, the Kani and CBMC binaries, the verification options and kani_rules.py.
"""

import argparse
import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from kani_rules import Verdicts, check_version, fail, fixed_inputs, harness_inputs, kani_command, program_digest

STORE = Path("target/kani-suite")
MEMORY_PER_JOB = 8 << 30


def write_json(path, value):
    temporary = path.with_suffix(f".{os.getpid()}.tmp")
    temporary.write_text(json.dumps(value, indent=1, sort_keys=True))
    temporary.replace(path)


def run_kani(harnesses, jobs, only_codegen, log_name, on_line):
    """Run Kani and return its exit status and, per harness, its metadata entry."""
    linked = re.compile(r"\[Kani\] Running: `goto-cc (.+?\.symtab\.out) ")
    log_path = STORE / log_name
    folders = set()
    entries = {}
    command = kani_command(STORE / "build", harnesses, jobs, only_codegen)
    version_seen = False
    with log_path.open("w") as log:
        with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace") as process:
            for line in process.stdout:
                log.write(line)
                version_seen = check_version(line) or version_seen
                if (match := linked.match(line)) and (folder := Path(match[1]).parent) not in folders:
                    folders.add(folder)
                    (metadata,) = folder.glob("*.kani-metadata.json")
                    for entry in json.loads(metadata.read_text())["proof_harnesses"]:
                        entries[entry["pretty_name"]] = entry
                on_line(line.rstrip("\n"), entries)
        status = process.returncode
    if not version_seen:
        fail(f"cargo kani did not report its version, see {log_path}")
    if len(folders) > 1:
        fail(f"one Kani run used several build directories, see {log_path}")
    return status, entries


def program_digests(paths, jobs, rules):
    """Digest every program, reading again only the files whose bytes changed."""
    known_path = STORE / "programs.json"
    known = json.loads(known_path.read_text()) if known_path.exists() else {}
    names = [f"{rules}:{hashlib.sha256(Path(path).read_bytes()).hexdigest()}" for path in paths]
    changed = [(name, path) for name, path in zip(names, paths) if name not in known]
    with ProcessPoolExecutor(jobs) as pool:
        known.update(zip([name for name, _ in changed], pool.map(program_digest, [path for _, path in changed], chunksize=4)))
    write_json(known_path, {name: known[name] for name in names})
    return [known[name] for name in names]


def result_path(passed, inputs):
    return passed / (hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest() + ".json")


def remove_other_builds(goto_file):
    """Keep only the build of the whole list; cargo makes one directory per set of harnesses."""
    keep = Path(goto_file).parent.parent
    for folder in keep.parent.iterdir():
        if folder != keep:
            shutil.rmtree(folder)


def default_jobs():
    memory = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
    return max(1, min(os.cpu_count() // 2, memory // MEMORY_PER_JOB))


def main():
    parser = argparse.ArgumentParser(prog="verification/kani-suite.sh", description=__doc__)
    parser.add_argument("--jobs", type=int, default=default_jobs(), help="harnesses verified at once (default: %(default)s)")
    parser.add_argument("--passed", type=Path, default=STORE / "passed", metavar="DIR", help="recorded passes, may be shared by several checkouts (default: %(default)s)")
    parser.add_argument("--plan", action="store_true", help="list the harnesses that need verification and stop")
    arguments = parser.parse_args()
    harnesses = sys.stdin.read().split()

    for folder in (STORE, arguments.passed):
        folder.mkdir(parents=True, exist_ok=True)
    lock = (STORE / "lock").open("w")
    fcntl.flock(lock, fcntl.LOCK_EX)

    fixed = fixed_inputs()
    status, entries = run_kani(harnesses, arguments.jobs, True, "codegen.log", lambda line, entries: None)
    if status != 0:
        print((STORE / "codegen.log").read_text(), file=sys.stderr)
        fail(f"code generation exited with status {status}")
    if set(entries) != set(harnesses) or len(entries) != len(harnesses):
        fail(f"the listed harnesses differ from the generated ones: {sorted(set(harnesses) ^ set(entries))}")

    files = [entries[harness]["goto_file"] for harness in harnesses]
    remove_other_builds(files[0])
    programs = program_digests(files, arguments.jobs, fixed["rules"])
    planned = {harness: harness_inputs(entries[harness], program, fixed) for harness, program in zip(harnesses, programs)}
    pending = [harness for harness in harnesses if not result_path(arguments.passed, planned[harness]).exists()]
    print(f"{len(pending)} of {len(harnesses)} harnesses need verification", flush=True)
    if arguments.plan:
        print("\n".join(pending))
        return

    if pending:
        verdicts = Verdicts(planned, lambda inputs: write_json(result_path(arguments.passed, inputs), inputs))
        status, _ = run_kani(pending, arguments.jobs, False, "verify.log", verdicts)
        remove_other_builds(files[0])
        verdicts.finish(status, pending)
    print(f"Kani suite passed: {len(harnesses)} harnesses ({len(pending)} verified now, {len(harnesses) - len(pending)} unchanged)")


if __name__ == "__main__":
    main()
