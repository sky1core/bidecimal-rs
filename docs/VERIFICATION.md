# Correctness evidence

## Scope and domains

This record covers canonical BID storage, finite decoding/encoding, numeric
comparison, OrderedDecimal key hashing, width conversion, addition, and
subtraction for precisions 7, 16, and 34, multiplication and division of any
two widths into any result width, quantize for all three widths, rounding to
a multiple for all three widths, sign operations, integer/scale conversion,
parsing, exact trailing-zero value transformations, allocation-free plain
formatting with optional fractional zero stripping, and optional serde
serialization. The binary floating-point conversion section records its
contract, manual design obligations, fixed-version core parser dependencies,
and completed checks with their limits separately from the existing results.
It does not cover performance.
Test-only reference decoding reconstructs the interchange sign, combination
field, exponent continuation, and coefficient independently of the library's
layout routines. The finite numeric oracle uses arbitrary-precision signed
integers for comparison, exact sums/differences and products, and shared
arbitrary-precision quotient/remainder rounding for conversion,
addition/subtraction, multiplication, rounding to a multiple, and parsing.
The quantize oracle rounds its own arbitrary-precision quotient once at the
target exponent. The division oracle has its own
rounding: it finds the least exponent at which the integer part of the exact
fraction has at most `P` digits and rounds that integer part once. The
independent string parser checks grammar by splitting fields, constructs
arbitrary-precision integers, and uses the shared rounding oracle; expected
formatting uses independently decoded fields and test-only allocated strings.
Neither oracle calls a production kernel or layout routine.

The library admits only canonical finite, infinity and NaN encodings. Finite
storage is constructed from validated bits, finite constants, exact widening,
`fit` output, values accepted by `InRange::checked` on the fast paths of
addition and subtraction, multiplication and parsing, quantize output and the
unit-step multiple result with explicitly checked coefficient and exponent
bounds, the bounded coefficient/exponent transformation described below, the
encoded zero at qmin for finite/infinity division, the in-range finite binary
conversion result described below, or a sign operation on stored bits,
which changes only the sign bit. Special
constants and result constructors produce canonical special encodings.
After special classification, unpacking a finite value has coefficient
`0 <= c < 10^P` and `qmin <= q <= qmax`. Widening preserves these fields and
embeds both source intervals in the destination intervals.

The `narrow` module replaces only general finite addition/subtraction
computation for Decimal32/Decimal64 operand pairs and Decimal32/Decimal64
results. One internal function selects the general kernel; the sealed
operand constants and result precision select exactly these eight width
combinations. Compile-time assertions check the constants for all three
operand types and the result condition for all three formats. All widths
retain the bounded wide exact path and the existing special and overflow
dispatch. Decimal128 operands or results use wide general computation.

The native general function accepts the same `Unpacked` operands and returns
`Result<InRange<W>, Error>` as the wide general function. Verus verifies its
complete finite domain, including exact `u64` conversion, 18-digit signed
alignment, trailing-zero retry, precision-plus-one sticky compression,
64-bit fitting and transfer to wide general on decline. Both kernels satisfy
the same mathematical-integer rounding contract. The proved
`lemma_narrow_rounded_unique` establishes that this contract determines the
same value fields or error kind; the native entry point also guarantees
agreement with every result satisfying that contract. No new trusted
standard-library specification is used. Public dispatch, finite extraction
and encoding, and overflow mapping remain outside this Verus proof.

## Binary floating-point conversion

The four inherent methods on each width are manually written conversions,
with the contract in [SPEC.md](SPEC.md#binary-floating-point-conversion).
`to_f64` and `to_f32` select Clinger, cached-power interval, or exact integer
paths under the bounds below; unresolved intervals use exact decimal text
and the destination's core floating-point parser.
`from_f64` rounds the exact binary rational once to `min(P,15)` significant
decimal digits; `from_f32` uses `min(P,6)`. Both select exact u128 arithmetic,
a certified cached-power interval, or exact limb expansion under the bounds
below. The destination's minimum exponent
is included in the same rounding. Both then use the existing fractional-zero
trimming rule, with exponent zero for every zero result and the source sign
retained. `to_f64` and `to_f32` round the exact decimal directly to the named
binary format. These are value-returning methods, not additional modes of
the arithmetic, parsing, quantize, width-conversion or serde APIs.

**Verification status.** The current implementation has manual
whole-domain arguments and independent exact-rational tests, including every
new path boundary and every cache entry. On 2026-11-06 the implementation
without the certified interval path from binary passed the gates and all four
exhaustive conversion tests listed in the next table, each exhaustive sign
lane as one complete run. The four exhaustive checksums equal those recorded
for the preceding implementation. With the interval path, the gates in the
table and both `binary_float_exhaustive_f32` lanes passed, and the two
binary32 checksums are unchanged. The two Decimal32 lanes exercise
`to_f32` and `to_f64`, which the interval path does not change, and were not
rerun. The 2026-11-04 gates and the
2026-11-05 full Decimal32/binary32 checks recorded further below apply to the
earlier text-based implementation and remain historical evidence. No direct
Verus or Kani proof of these methods is claimed. Existing helper proofs do not
extend to these callers.

| Check on the current implementation | Result |
|---|---|
| `cargo fmt --check`; clippy `--all-targets -D warnings`, default, `serde` and all features | Passed |
| `cargo test --locked`, default / `serde` library | 146 pass, 24 ignored / 164 pass, 25 ignored; the default doctest suite 7 pass |
| MSRV Rust 1.98.0 `cargo test --locked`, default / `serde` library | 146 pass, 24 ignored / 164 pass, 25 ignored; the default doctest suite 7 pass |
| `cargo build --release --lib --target x86_64-unknown-none`, default and `serde` | Passed |
| `cargo bench --locked -- --test` | Passed; no timing result |
| `binary_float_exhaustive_decimal32_positive` / `_negative` (before the interval path) | Each `2^31` raw patterns: 1,922,000,001 accepted and 225,483,647 rejected, both `to_f32` and `to_f64` compared; checksums `6cd87e0075a73583` / `60d04e0075a73583` |
| `binary_float_exhaustive_f32_positive` / `_negative` (with the interval path) | Each `2^31` raw f32 patterns into all three decimal widths, 6,442,450,944 output comparisons; checksums `000018b120733f8c821723cfed600100` / `000058b120733f8c829893dfed600100` |

These ran with Rust 1.99.1 on aarch64 macOS, using the repository commands
shown in the binary32 coverage section below, two sign lanes at a time. They
are not an x86_64 runtime result, and no `thumbv7em-none-eabihf` build was
rerun for it.

### Bounded implementation obligations

The finite binary-to-decimal design decodes the source bits as `m * 2^e`
with the sign handled separately. Before cancellation, binary64 has
`m < 2^53` and `-1074 <= e <= 971`; binary32 has `m < 2^24` and
`-149 <= e <= 104`. Zero and nonfinite values are handled before this path.
When e is negative, removing powers of two from m while e remains negative
preserves the exact value and selects the greatest terminating decimal
quantum. The expansion is then `m * 5^(-e) * 10^e` for e below zero, or
integer `m * 2^e` at decimal exponent zero otherwise. No binary arithmetic
or shortest spelling participates in decimal rounding.

The manual obligations for the exact algorithm selection are:

1. **Clinger to binary.** For binary64, `C <= 2^53` and `|q| <= 22`;
   for binary32, `C <= 2^24` and `|q| <= 10`. C and the power of ten
   are exact in the destination: `5^22 < 2^53`, `5^10 < 2^24`, and powers
   of two only change the exponent. One destination-typed multiply or divide
   therefore rounds the exact decimal once, nearest-even. The f32 path has
   no f64 intermediate. These ranges cannot underflow or overflow for
   nonzero C. Applying the sign afterward preserves negative zero. As in
   core's short path, x86 without SSE2 excludes this algorithm to avoid x87
   extended intermediate precision; exact integer/text paths remain available
   without an additional caller requirement.
   For q>22 (binary64) or q>10 (binary32), form the exact integer
   `I=C*10^(q-22)` or `I=C*10^(q-10)`. If I is at most `2^53` or `2^24`,
   respectively, I and the remaining power are exact destination operands,
   so one multiply still performs the sole rounding. Nonzero admission
   ends at q=37 or q=17. The same x86/SSE2 guard applies.
2. **Integer-rational to binary32.** Outside Clinger, `0 < C <= u64::MAX`
   and `-17 <= q < 0` permit `C / 5^k * 2^-k`, k=-q. D=`5^k < 2^40`.
   Let b be the bit-width difference of C and D, reduced by one when the
   exact aligned comparison establishes `C/D < 2^b`. Alignment in u128
   uses at most 64 bits. Thus `2^b <= C/D < 2^(b+1)`. Scale the numerator
   by `2^(23-b)` when that shift is nonnegative, otherwise scale D by
   `2^(b-23)`. If b<=23, the scaled numerator is below `D*2^24 < 2^64`;
   otherwise the numerator remains C and the scaled denominator has at
   most 41 bits. Both therefore fit u64 before division. The quotient is
   in `[2^23, 2^24)`. Twice the exact remainder fits u64 and determines
   below-half/tie/above-half, with the quotient parity resolving a tie.
   The unbiased exponent b-k is in -57..63, so the result is normal,
   including a possible carry to the next exponent. Assembling the bits
   performs no further rounding. The k<=17 limit follows from the 64-bit
   numerator bound, not from particular fixture values.
   Ambiguous cached binary32 conversions with `-37<=q<0` instead use
   u128 quotient/remainder arithmetic on the complete coefficient.
   Alignment fits u128 because C has at most 113 bits and `5^37` has 86
   bits; scaling to 24 bits needs fewer than 128 bits. The result remains
   normal: even `1e-37` exceeds the minimum normal f32, and C<10^34
   with negative q cannot overflow. The same exact remainder/parity test
   rounds directly to f32, including exact midpoint cases.
3. **Fixed-width exact expansion.** If e>=0 and `bit_width(m)+e <= 128`,
   `m << e` fits u128. If e<0, k=-e<=55 and
   `bit_width(m)+bit_width(5^k) <= 128` imply `m*5^k < 2^128`.
   The test is conservative: uncertified products leave the u128 path
   before multiplication. The certified interval path described below is
   tried next, and an interval it cannot certify selects limb expansion.
   The nonzero exact integer has at most 39 digits.
   For `0 < drop < 39`, division by the existing `10^drop` table gives an
   exact quotient and remainder. `drop>=39` is below half because
   `2^128 < 5*10^38`. No discarded part is rounded before the final unit
   is chosen.
4. **Limb exact expansion.** An 86-limb base-`10^9` array holds 774
   decimal digits. The negative-exponent integer is less than
   `2^53 * 5^1074 < 10^767`; a nonnegative-exponent binary64 integer is
   below `2^1024 < 10^309`. Each chunk multiplies by `5^27` or `2^63`,
   followed by the table-selected remainder power. With B=`10^9`, F<=2^63
   and carry<F, `limb*F+carry <= B*F-1 < 2^93`, so u128 arithmetic is exact.
   Division by B preserves the limb and carry bounds. A final carry may
   span several limbs and is appended by repeated division by B. Every
   intermediate integer is bounded by the full expansion; thus every
   append fits the array. Each chunk decreases the remaining power.
   For k=-e>=999, three exact cached integers `5^999`, `5^1026` and
   `5^1053` replace the initial chunks. Since k<=1074, `floor(k/27)` is
   37..39; multiplying that cache by m and `5^(k mod 27)` reconstructs
   exactly the same integer. Both factors are at most `2^63`, every
   intermediate remains below the full expansion, and rounding is unchanged.
5. **One decimal rounding decision.** Let L be the exact digit count,
   q the terminating quantum, and K the selected 7, 15 or 6 digits. Choose
   `drop = max(L-K, qmin-q, 0)` once. For limbs, L is nine times the count
   of lower limbs plus the top limb's digit count. Write drop=`9h+r`,
   `0<=r<9`. Accumulating the limbs from h upward gives at most K+r<=23
   digits, so it fits u128. Division by `10^r` gives the retained prefix.
   For r>0 its remainder is compared to `10^r/2` and lower limbs supply
   sticky; for r=0 the highest discarded limb is compared to `5*10^8`
   and the remaining lower limbs supply sticky. These are exactly the
   full expansion's below-half/tie/above-half classes. Increment at above
   half or at half with an odd retained coefficient. `drop>L` is below
   half; `drop=L` includes the half-minimum case with an even zero prefix.
   Neither path creates or rereads ASCII expansion digits.
6. **Carry, fitting and trimming.** The retained coefficient before
   rounding is below `10^K` and afterward at most `10^K`. Equality is
   normalized by exact division by ten and an exponent increment. An
   exponent above qmax is reduced only by exact zero padding within P
   digits; otherwise the rounded result is infinity. Stored finite results
   satisfy `c < 10^P` and `qmin <= q <= qmax`. Zero has exponent zero and
   the source sign. The existing fractional-zero trimming is exact and
   does not introduce another rounding or remove positive-exponent zeros.
7. **Exact text outside certified paths.** A decimal has at most 34
   coefficient digits and q in -6176..6111. Scientific syntax needs at most
   41 ASCII bytes in the 48-byte stack buffer. A u64 coefficient is written
   by repeated quotient/remainder by ten; a larger coefficient is split at
   `10^19`, with exactly 19 digits in its lower part. Prepending each digit
   preserves internal zeros; the exponent always has at least one digit.
   Bounds and grammar guarantee valid UTF-8 and valid parser input. The
   f32 path invokes the f32 parser directly. These exact algorithm choices
   do not return approximations or recover from conversion errors.
8. **Tables and specials.** Small tables are built in const functions from
   integer arithmetic: 56 u128 powers `5^0..5^55` (896 bytes), 23 exact f64
   powers `10^0..10^22` (184 bytes), and 11 exact f32 powers `10^0..10^10`
   (44 bytes), totaling 1,124 bytes before compiler elimination. Floating
   entries cast the existing exact integer power tables. An additional
   651-entry u128 cache occupies 10,416 bytes and stores the normalized
   floor of each `5^q`, q=-342..308. Its literal entries are independently
   checked against BigUint division. Three const-built 86-limb integer
   caches with lengths occupy 1,056 bytes on 64-bit targets (1,044 on 32-bit).
   No runtime integer exponentiation is used. Classification precedes
   finite arithmetic. Signed zero/infinity and quiet NaN sign/payload
   transport retain their existing masks and destination-fit rules; NaN
   fields never go through floating arithmetic.
9. **Cached-power intervals to binary.** For nonzero C exceeding u64,
   let d=digits(C)-19 and write `C/10^d=w+theta`, `0<=theta<1`;
   otherwise w=C and theta=0. Use Q=q+d. With w<=u64::MAX,
   Q>308 implies binary64 overflow, and Q<-342 is below half its minimum
   subnormal; binary32 uses the safe bounds Q>38 and Q<-64. These
   conclusions also hold when theta is nonzero.
   For the remaining range set `L=floor(log2(10^Q))` and
   `A=floor(10^Q*2^(127-L))`. The integer formula
   `(Q*217706)>>16` equals L throughout the finite cached range, checked
   independently at every exponent. If z=leading_zeros(w), the exact
   64-by-128-bit product of `w<<z` and A has upper 128 bits T. After
   scaling by `2^(L-63-z)`, the source lies within `[T,T+2]` when theta=0.
   Cache truncation contributes less than one unit, and dropping the low
   product limb contributes less than one. For theta>0, use
   `[T,T+(A>>(64-z))+3]`: the discarded decimal tail contributes less
   than `A/2^(64-z)`, and `(w+theta)*2^z<2^64` keeps the cache-error
   contribution below one. Checked addition rejects an overflowing bound.
   Round both endpoints once to p=53 or p=24, shifting directly to the
   subnormal unit when needed, with exact guard/remainder/parity arithmetic.
   Equal endpoint significands certify the result by monotonicity; an
   ambiguous interval selects the complete-coefficient integer or text path.
   Exponent carry and saturation are applied to the rounded significand.
   This integer-only path also works on x86 without SSE2.

These are manual whole-domain arguments, not direct machine proofs of the
Rust dispatch, arithmetic, indexing, parser, or composition.

### Checked integer-argument premises

`binary_float_integer_argument_premises` independently checks the sealed
format limits, source precision, maximum expansion envelopes at every
exponent, all chunk factors `5^0..5^27` and `2^0..2^63`, and their carry bounds.
It enumerates lengths 1..767, quantum -1074..0, precisions 6/7/15, final unit
and index bounds, guard/sticky/parity classes, padding powers and scientific
text capacity.

`binary_float_clinger_boundaries_and_generated_tables` compares full output
bits against the BigUint oracle on both sides of the Clinger coefficient and
exponent limits and the integer-rational width/exponent limits. It checks
every new table entry independently, including exact rational equality for
floating powers. `binary_float_fixed_width_and_chunk_transition_boundaries`
checks neighbors of the u128 bit-width admission boundaries, the k=55
power limit and the limb-expansion chunk boundaries, for significand widths
1..53 in f64 and 1..24 in f32, both signs and every decimal destination:
k = 80..82 and 107..109 for `5^27` chunks in both source types, and stored
binary exponents e = 125..127 and 188..190 for `2^63` chunks in f64. A finite
f32 always satisfies `24 + e <= 128` for e >= 0, so it never reaches the
positive limb chunks. Existing tests
continue to cover ties, carry, direct f32 rounding, decimal underflow and
binary subnormal/overflow boundaries. The ordinary independent references
do not use these production tables, helpers or the core parser as expected
values.

`binary_float_extended_clinger_boundaries` checks the largest admitted
coefficient and its neighbors at every extended exponent, both signs and
all fitting widths. `binary_float_cached_powers_and_rounding_intervals`
checks every cache entry, the binary exponent formula, all cache exponents,
17..34-digit random coefficients, truncated-tail neighbors, and even/odd
binary32 midpoints through the u128/text boundary. Expectations use the
independent BigUint rational oracle. `binary_float_subnormal_integer_cache`
checks the three complete cached integers, limb lengths, all cancellation
counts and cache-transition neighbors against the independent from oracle.

### Fixed-version core parser contract

The core parser is an external numerical dependency of the exact-text
paths of `to_f64` and `to_f32`, not the test oracle. The following fixed public Rust sources establish
the intended contract and dispatch for MSRV 1.98.0 and Rust 1.99.1:

| Property | Rust 1.98.0 | Rust 1.99.1 |
|---|---|---|
| Public parsing contract; distinct f32 and f64 `FromStr` implementations | [float_parse.rs, lines 54–78](https://github.com/rust-lang/rust/blob/88d9e12ae178fab0fb5cc050a94da85685d449ea/library/core/src/num/float_parse.rs#L54-L78) | [float_parse.rs, lines 54–78](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/num/float_parse.rs#L54-L78) |
| Exact input rounded nearest, ties to even; why direct target precision is required | [dec2flt/mod.rs, lines 9–47](https://github.com/rust-lang/rust/blob/88d9e12ae178fab0fb5cc050a94da85685d449ea/library/core/src/num/imp/dec2flt/mod.rs#L9-L47) | [dec2flt/mod.rs, lines 9–47](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/num/imp/dec2flt/mod.rs#L9-L47) |
| Destination-typed dispatch, full-input fallback for ambiguous prefixes, and sign restoration | [dec2flt/mod.rs, lines 202–256](https://github.com/rust-lang/rust/blob/88d9e12ae178fab0fb5cc050a94da85685d449ea/library/core/src/num/imp/dec2flt/mod.rs#L202-L256) | [dec2flt/mod.rs, lines 202–256](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/num/imp/dec2flt/mod.rs#L202-L256) |
| Target-width arithmetic and exact bounds on the short path | [decimal.rs, lines 54–88](https://github.com/rust-lang/rust/blob/88d9e12ae178fab0fb5cc050a94da85685d449ea/library/core/src/num/imp/dec2flt/decimal.rs#L54-L88) | [decimal.rs, lines 54–88](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/num/imp/dec2flt/decimal.rs#L54-L88) |
| Subnormal rounding, ties, carry and overflow | [lemire.rs, lines 26–113](https://github.com/rust-lang/rust/blob/88d9e12ae178fab0fb5cc050a94da85685d449ea/library/core/src/num/imp/dec2flt/lemire.rs#L26-L113) | [lemire.rs, lines 26–113](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/num/imp/dec2flt/lemire.rs#L26-L113) |
| Full-input fallback's normal/subnormal range handling and rounded carry | [slow.rs, lines 26–109](https://github.com/rust-lang/rust/blob/88d9e12ae178fab0fb5cc050a94da85685d449ea/library/core/src/num/imp/dec2flt/slow.rs#L26-L109) | [slow.rs, lines 26–109](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/num/imp/dec2flt/slow.rs#L26-L109) |
| Fallback's explicit exact-half parity rule | [decimal_seq.rs, lines 93–123](https://github.com/rust-lang/rust/blob/88d9e12ae178fab0fb5cc050a94da85685d449ea/library/core/src/num/imp/dec2flt/decimal_seq.rs#L93-L123) | [decimal_seq.rs, lines 93–123](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/num/imp/dec2flt/decimal_seq.rs#L93-L123) |

Valid generated decimal syntax returns a float even when its rounded value
is a subnormal, signed zero or signed infinity; finite-range overflow is not
a `ParseFloatError`. Range decisions include rounded carry: an exact value
slightly above the largest finite value can still round to that finite value.
The source uses destination type F through each path. Compile-time f64
constants used for bounds are not a binary64 intermediate for an f32 input.
This source evidence does not prove every parser input or the generated
machine code, and independent exact-rational comparisons remain required.

NaN handling bypasses parsing. Rust's bit-transport documentation states that
`from_bits` preserves bits and distinguishes the IEEE-2008 quiet-bit
interpretation used on x86 and ARM from the historical MIPS interpretation:
[f32 in 1.98.0](https://github.com/rust-lang/rust/blob/88d9e12ae178fab0fb5cc050a94da85685d449ea/library/core/src/num/f32.rs#L1248-L1275),
[f32 in 1.99.1](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/num/f32.rs#L1287-L1315),
[f64 in 1.98.0](https://github.com/rust-lang/rust/blob/88d9e12ae178fab0fb5cc050a94da85685d449ea/library/core/src/num/f64.rs#L1228-L1255),
and [f64 in 1.99.1](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/num/f64.rs#L1267-L1295).
The project's mapping sets fraction bit 22 or 51 and treats only the lower
bits as the integer payload. It does not rely on an incidental `NAN`
constant's sign or payload and does not promise identical hardware signaling
behavior on every architecture.

The no_std cross-compilation target is `thumbv7em-none-eabihf`. Its fixed
[Rust 1.98.0 definition](https://github.com/rust-lang/rust/blob/88d9e12ae178fab0fb5cc050a94da85685d449ea/compiler/rustc_target/src/spec/targets/thumbv7em_none_eabihf.rs)
and [Rust 1.99.1 definition](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/compiler/rustc_target/src/spec/targets/thumbv7em_none_eabihf.rs)
identify ARMv7E-M with a hard-float ABI and single-precision FPU support;
double-precision hardware is optional. The
[Arm RTABI32 quiet-bit rule](https://github.com/ARM-software/abi-aa/blob/2025Q1/rtabi32/rtabi32.rst#L825-L833)
also uses the set high fraction bit for quiet NaNs. These sources support the
bit interpretation, not a claim that all external helper routines preserve
NaN payloads or gradual underflow. Cross-compilation is not ARM runtime
execution. Caller-modified floating-point environments and arbitrary foreign
runtime helper replacements have not been validated here.

### Certified interval path from binary

After the exact u128 paths decline an input, `interval_from_binary` attempts
a fixed-width certificate before the exact limb expansion. It receives a
nonzero cancelled significand `m < 2^53`, precision 6, 7 or 15, and the
destination's `qmin`. Let `x = m * 2^e` and `E = e + floor(log2(m))`; then
`-1074 <= E <= 1023`.

The signed fixed-point expressions are exact floor identities on the stated
finite domains, not approximations for arbitrary arguments:

- `(E * 78913) >> 18 = floor(E * log10(2))`, for E in -1074..=1023.
- `(s * 217706) >> 16 = floor(s * log2(10))`, for s in -342..=338.

Both products fit i32, and the arithmetic right shifts give the floor for
negative arguments. `fixed_point_logarithms_and_all_cached_powers_are_exact`
checks both identities for every argument with BigUint power inequalities,
without floating-point logarithms. It also reconstructs each of the 681
normalized cache entries by exact division. The 651-entry
`BINARY_POW5_CACHE` keeps its indexing, and the 30-entry
`BINARY_POW5_CACHE_EXT` covers s=309..=338.

Put `a = floor(E * log10(2))` and `q = max(a - precision + 1, qmin)`.
Because `2^E <= x < 2^(E+1)`, the decimal order of x is a or a+1. Before
the clamp, `x / 10^q < 2 * 10^precision`, so dropping at most one decimal
digit is sufficient, and raising q to qmin only reduces the scaled value.
q lies in -338..=302, so the cache covers every reachable s=-q.

For `b = floor(log2(5^s))`, the cache holds `C = floor(5^s * 2^(127-b))`.
Normalize `w = m * 2^z` to 64 bits. The two 64-by-64 products give
`low = floor(w*C / 2^64)` exactly. Cache truncation and the discarded low
product bits each contribute less than one, so the untruncated product lies
in `[low, low+2]`. An overflow in either checked addition declines the
input. The identity `floor(s*log2(10)) = s+b` makes the code's shift scale
this interval to `x / 10^q`.

`interval_round` declines a nonpositive shift. For a shift above 128 the
upper endpoint scales below one half, which certifies zero. Shift 128 is
handled without a 128-bit shift of a u128; exactly one half rounds to even
zero. Otherwise both endpoints must agree on whether a decimal digit is
dropped and on the nearest-even result. When a digit is dropped, the
rounding uses that digit together with the binary fraction and the parity
of the retained digits, so the value is rounded once. Nearest-even rounding
is monotone, so agreement of the endpoints certifies every value between
them. Disagreement selects exact limb expansion. The existing `finish`
handles the decimal carry, a zero at qmin, exponent padding and overflow,
and the public conversion then removes trailing fraction zeros.

`src/interval_tests.rs` tests the path without test code in the product
functions. `endpoint_rounding_edges` and
`interval_round_rejects_endpoints_that_disagree` call the two rounding
functions with endpoints on each side of a midpoint, of the digit-count
threshold and of the dropped-digit midpoint, with shifts 128 and 129 and
with nonpositive shifts. `qmin_clamp_covers_shift_128_and_zero` and
`finish_handles_decimal_carry_qmin_and_overflow` cover the clamp, carry and
overflow. The 402 rows of `interval_fixtures.tsv` hold results computed with
Python `Fraction` together with the bits the implementation before this path
returned. They cover both source types, the three destination widths, both
signs, subnormals, underflow, qmin, carry and overflow neighbourhoods.
`python3 verification/check_interval_fixtures.py` recomputes the stored
answers by rational division and BID encoding without calling Rust.
`fraction_fixtures_match_the_public_result_and_both_paths` requires, for
each row, that the public method returns the stored bits, that exact limb
expansion returns them, and that the interval path certifies the same
fields. `interval_agrees_with_exact_expansion_on_fixed_seed_inputs` draws
20,000 binary64 and 20,000 binary32 bit patterns and, for those that reach
this path, compares the interval result, exact limb expansion and the
public result for the three widths.
`interval_agrees_with_exact_expansion_at_both_ends_of_every_binary64_class`
takes every binary64 exponent and every significand bit length after
cancellation. For the smallest and the largest significand of each such class
that reaches this path, and for the three widths, it requires that the
interval path certifies, that the result equals exact limb expansion, and that
the arguments passed to `finish` satisfy `coefficient <= 10^precision` and
`exponent >= qmin`. The loop runs these checks 612,786 times; the count
includes repeated patterns and, for exponents without cancellation,
significands between the two ends. The ignored
`interval_agrees_with_exact_expansion_on_every_f32` compares the interval
result with exact limb expansion for every binary32 pattern that reaches
this path and each width. These tests call exact limb expansion directly
because the public methods select it only when the interval path declines.

Within a class the cached power and both shifts are fixed, and `low` does
not decrease as the significand grows. Without a dropped digit the threshold
comparison bounds the coefficient by `10^precision`. With a dropped digit the
coefficient does not decrease as `low` grows, so the largest significand of
the class bounds it. The clamp keeps the exponent at or above `qmin`. This
argument and the class test together cover the arguments this path passes to
`finish` for every binary64 input it certifies. They are not a machine proof.

No binary64 input for which the interval path declines is known, and the
tests do not show that none exists. The limb expansion therefore remains.
The binary64 domain is not enumerated, and no direct machine proof of the
interval path is claimed.

### Independent reference and class coverage obligations

Expected results must come from the existing test-only arbitrary-precision
integer dependency. The reference independently decodes binary and BID fields
and independently encodes each result. It must not call the production
layout, kernel, conversion routines or core float parser for an expectation.
For decimal-to-binary, form an exact numerator/denominator, determine the
binary exponent with integer comparisons, then divide at the normal or
subnormal significand unit. Compare twice the remainder with the denominator,
using the quotient's parity at equality, and assemble the binary bits.
For binary-to-decimal, independently form the binary rational, determine its
decimal order by integer comparisons, and select the one rounding unit from
K and qmin. Exact quotient/remainder rounding, exponent fitting and the
fractional-zero policy determine the independently encoded BID result.
This rational-division reference differs from the production fixed decimal
expansion and guard/sticky implementation.

| Input partition | Required checks and argument |
|---|---|
| Each decimal width; every exponent; coefficient zero/unit/maximum and neighbors of binary and decimal powers | Independent fields determine the exact rational and canonical encoding; compare target bits for both binary types, not text alone |
| Every source binary exponent class; normal/subnormal/zero; significand extremes and neighbors | Bit decoding determines an exact rational in every class; expansion bounds cover every interior significand |
| No discard or discard; precision- or qmin-limited; less/equal/more than half; retained even/odd; carry/no carry | The one quotient/remainder grid determines nearest-even throughout each class; include 15-, 7- and 6-digit ties and source neighbors |
| Destination zero/subnormal/normal boundaries and overflow threshold, both signs | Exact comparisons distinguish the threshold and its neighbors; where a threshold is not representable in the source, use the source values bracketing it rather than asserting it is an input |
| Exact and inexact decimal cohorts; exponent padding; fractional-zero trimming; signed zero | Compare full result fields and bits, including exponent zero for every binary-to-decimal zero; do not infer a cohort from formatted text |
| Signed infinity; quiet/signaling NaN; payload zero/unit/maximum and both sides of each destination fit limit | Independently construct quiet output bits, preserve sign, and reset only an oversized payload; ordinary equality cannot test NaNs or zero signs |
| Decimal-to-binary-to-decimal numerical round trips in the common normal finite range | At most 15 digits for Decimal64/Decimal128 via f64, seven for Decimal32 via f64, and six for every width via f32; no general binary bit round-trip or decimal cohort guarantee |
| Ordered finite inputs, negative and positive, including zeros and range endpoints | `to_f32` and `to_f64` are monotone; exclude NaNs from numeric ordering and check zero signs separately |

For the numerical round-trip domain, normal binary nearest-even rounding
has relative error at most `2^-p`, with p=53 or p=24. The selected decimal
precision K satisfies `10^K * 2^-p < 1/2`: K is 15 or seven through f64, and
six through f32. For a K-digit decimal coefficient away from a power of ten,
this puts the binary error below half a decimal unit. At an exact power of
ten the lower neighboring decimal unit is ten times smaller, but the
coefficient is also ten times smaller than the upper K-digit bound, so the
same strict inequality applies. The source is therefore recovered by the
single K-digit rounding when both formats are in the stated normal finite
range. This argument concerns the numerical value, not a stored cohort.
Nearest-even selection from the ordered binary values is nondecreasing,
including transitions to signed zero and infinity; special NaN mappings are
outside that numeric ordering.

Required fixed cases are the SPEC examples: f64 `0.1`, `0.1+0.2`, `86.296`,
`1e20`, `1.2345678901234568e17`, the smallest positive f64 subnormal, and
f32 `0.1`. Tests must check actual result fields or bits, not only `Display`.
The D64/D128 `1e20` result has coefficient `100000000000000` and exponent 6;
the larger finite example has coefficient `123456789012346` and exponent 3.
The smallest f64 result in those widths has coefficient `494065645841247`
and exponent -338. Include the direct-f32 double-rounding counterexample
from SPEC, both signs, and negative zero.

Fixed-seed checks need at least 10,000 cases in each of the 12 method/width
groups. Raw encodings and independently constructed finite cohorts exercise
different domains and must be reported separately. The exhaustive Decimal32
run must visit all `2^32` raw patterns in disjoint sign lanes, independently
check canonical acceptance/rejection, and compare both binary outputs for
every accepted value. A separate binary32-input run must compare all three
`from_f32` outputs for every raw f32 pattern, including specials. There is no exhaustive binary64-input claim.

### Historical verification before optimization

The following tables and commands record the preceding text-based
implementation, not the optimized paths described above.

| Check | Status |
|---|---|
| Final source review against the bounded implementation obligations | Manual static review and finite numerical-premise enumeration; no direct machine proof |
| Fixed examples, boundary/cohort, signed-special and fixed-seed reference tests | Passed in both toolchain test suites |
| Round-trip and monotonicity properties in their stated domains | Passed in both toolchain test suites |
| All `2^32` Decimal32 raw patterns, both `to_f32` and `to_f64` | Passed with the independent reference; 3,844,000,002 accepted inputs, 450,967,294 rejected encodings and 7,688,000,004 output comparisons |
| All `2^32` binary32 patterns into all three decimal widths | Passed with the independent reference using checkpoint prefixes plus bounded terminal ranges; 12,884,901,888 output comparisons |
| Rust 1.99.1 fmt, two clippy, default/serde tests and doctests | Passed on 2026-11-05 for the preceding implementation: default 127 pass/23 ignored, serde 145 pass/24 ignored, each doctest suite 7 pass |
| Rust 1.99.1 no_std host and `thumbv7em-none-eabihf`, default and serde | Four builds passed; ARM cross-compilation only |
| Five benchmark targets in correctness-only `--test` mode | Passed, including all 12 new method/width rows; no timing result |
| MSRV Rust 1.98.0 | Original default/serde builds and tests passed on 2026-11-04; `binary_float` rerun on the preceding implementation passed on 2026-11-05: 13 pass/4 ignored |
| Existing pinned Verus suite | Passed; 386 items in 231 crate functions, with 7 trusted std specifications; no direct conversion proof |

The preceding implementation was checked on 2026-11-05 using Rust 1.99.1
(`58cf8f9c3`) and MSRV Rust 1.98.0 (`88d9e12ae`) on Linux x86_64. All six
invocations exited successfully. The 13 ordinary conversion tests include the new finite
integer-premise enumeration; the four exhaustive conversion tests remain
ignored in these runs. Their recorded full-domain results above are retained,
not claimed as rerun results.

| Toolchain | Command | Result |
|---|---|---|
| 1.99.1 | `cargo fmt --check` | Passed |
| 1.99.1 | `cargo clippy --offline --all-targets --locked -- -D warnings` | Passed |
| 1.99.1 | `cargo clippy --offline --all-targets --locked --features serde -- -D warnings` | Passed |
| 1.99.1 | `cargo test --offline --locked` | 127 passed, 23 ignored; 7 doctests passed |
| 1.99.1 | `cargo test --offline --locked --features serde` | 145 passed, 24 ignored; 7 doctests passed |
| 1.98.0 | `cargo test --offline --locked binary_float` | 13 passed, 4 ignored |

The 21 gate invocations, including the existing Verus suite, completed on
2026-11-04 using Rust 1.99.1 and MSRV 1.98.0 on Linux x86_64. Full unit-test
bodies took approximately 4–5 minutes each, excluding compilation. Ignored full-domain tests are counted separately.
The following commands reproduce that original gate configuration.

Rust 1.99.1:

```sh
cargo fmt --check
cargo clippy --all-targets --locked -- -D warnings
cargo clippy --all-targets --locked --features serde -- -D warnings
cargo test --locked
cargo test --locked --features serde
cargo test --doc --locked
cargo test --doc --locked --features serde
cargo build --lib --locked --no-default-features
cargo build --lib --locked --no-default-features --features serde
cargo build --locked --lib --no-default-features --target thumbv7em-none-eabihf
cargo build --locked --lib --no-default-features --target thumbv7em-none-eabihf --features serde
cargo bench --locked --features serde --bench ops -- --test
cargo bench --locked --features serde --bench keys -- --test
cargo bench --locked --features serde --bench finite -- --test
cargo bench --locked --features serde --bench special -- --test
cargo bench --locked --features serde --bench serde -- --test
```

With Rust/Cargo/Rustdoc 1.98.0 selected:

```sh
cargo build --lib --locked
cargo build --lib --locked --features serde
cargo test --locked
cargo test --locked --features serde
```

Existing proof suite:

```sh
bash verification/verus-suite.sh
```

Full raw-input coverage was established on 2026-11-05 with Rust 1.99.1,
default features and optimized test builds on Linux x86_64. Both Decimal32
sign-lane tests exited successfully, each covering `2^31` inputs.

Binary32 coverage combines the completed prefix `[0, 1879048192)` with four
terminal ranges of `2^26` magnitudes per sign through `2^31`, for
12,884,901,888 output comparisons. Every terminal range exited successfully
using the same production code and independent oracle. Each sign's overlap
checksum matched the corresponding prefix checkpoint difference modulo
`2^128`; overlap replays are excluded from unique coverage. No successful
exit of either interrupted full binary32 lane is claimed. The range-running
harness is not in this repository. The repository commands below reproduce
the full domain in one run per sign lane:

```sh
cargo test --locked binary_float_tests::binary_float_exhaustive_decimal32_positive -- --exact --ignored --nocapture --test-threads=1
cargo test --locked binary_float_tests::binary_float_exhaustive_decimal32_negative -- --exact --ignored --nocapture --test-threads=1
cargo test --locked binary_float_tests::binary_float_exhaustive_f32_positive -- --exact --ignored --nocapture --test-threads=1
cargo test --locked binary_float_tests::binary_float_exhaustive_f32_negative -- --exact --ignored --nocapture --test-threads=1
```

The two sign lanes in each family may run concurrently. Complete the
Decimal32 family before starting the binary32 family. No command above
claims an ARM runtime test, exhaustive binary64 inputs, every other ignored
suite, direct machine proof of the conversion methods, or timed API
performance.

## Trailing-zero value transformations

`trim_fraction_zeros` and `strip_trailing_zeros` are same-width, exact value
transformations, not formatting adapters. Their complete contract is in
[SPEC.md](SPEC.md#trailing-zero-value-transformations). For nonzero finite
`c*10^q`, they remove `min(v10(c), max(-q, 0))` and
`min(v10(c), qmax-q)` coefficient zeros respectively. Both preserve the sign;
the first maps a negative zero exponent to zero and otherwise retains that
exponent, while the second maps every zero exponent to zero. Infinities are
unchanged and NaNs are quieted with sign and payload retained.

The implementation is manually written safe Rust, using existing exact
power-of-ten division helpers. Generated test inputs are evidence about that
implementation, not generated production code or a mechanical port. The
[bounded integer argument](#bounded-trailing-zero-value-transformations)
establishes the loop invariant, helper preconditions, range bounds,
termination, and complete path partition. Existing direct Verus proofs cover
`div_rem_pow10` and `div_rem_pow10_64` on every coefficient passed here. They
do not prove the new public dispatch, exponent caps, zero handling, special
handling, or composition of the calls. Those remain explicitly listed under
[Obligations without a direct machine proof](#obligations-without-a-direct-machine-proof).
No new direct Verus or Kani result is claimed for these methods.

The implementation checks below passed on 2026-11-04 on Linux x86_64,
including the new Decimal32 exhaustive run and the existing Verus suite.

The tests are in `src/trailing_zero_tests.rs`. In each width's module,
`boundary_cohorts` crosses the coefficient/exponent classes, decimal and
binary boundaries, every possible trailing-zero count, the removal-limit
boundaries, and signed zero at every exponent: 3,524 Decimal32, 12,476
Decimal64 and 61,968 Decimal128 cohorts after deduplication.
`fixed_seed_ten_thousand` uses 10,000 finite values per width, half biased
toward trailing zeros.
`special_encodings` includes signed infinities and quiet/signaling NaNs with
boundary payloads, plus 10,000 fixed-seed raw bit patterns per width.
`documented_cohorts_and_limit_stop` checks the API examples and stopping at
`qmax` with coefficient zeros left.

The finite reference independently decodes BID fields, searches exact
arbitrary-precision powers of ten to select the largest allowed divisor,
and independently encodes the expected fields. It calls no production
layout or arithmetic helper. These generated tests compare result bits with
that reference, check bitwise idempotence and both mixed compositions, exact
numeric value and sign, `OrderedDecimal` key/hash preservation, and default
`Display` against the original value's `stripped()` text. With `serde`
enabled, they check serialization and the numeric-value/zero-sign string
round trip. Special checks distinguish input signaling/quiet NaNs and verify
output quieting, sign and payload bitwise.

```sh
cargo test --locked --lib trailing_zero_tests -- --test-threads=2
cargo test --locked --features serde --lib trailing_zero_tests -- --test-threads=2
cargo test --locked --lib decimal32_exhaustive_trailing_zero -- --ignored --test-threads=2 --nocapture
```

The last command selects the two finite sign lanes and the separate special
encoding test. It does not run timing measurements. Their precise coverage
and the separation from the generated presentation checks are given under
[Decimal32 exhaustive trailing-zero transformations](#decimal32-exhaustive-trailing-zero-transformations).

### Recorded implementation verification (2026-11-04)

The trailing-zero implementation passed all 21 gate invocations below on Linux
x86_64, each with exit 0. The Rust 1.99.1 and MSRV 1.98.0 full test runs each reported
114 passed / 19 ignored without serde and 132 passed / 20 ignored with serde,
with zero failures and seven passing doc tests in each run. The separate
1.99.1 doc-test commands each passed all seven tests too. The focused new
module runs each passed 12 tests, with three ignored, both without and with
serde. The three new ignored tests were then executed separately as recorded
below; the other ignored suites are not claimed to have been rerun here.

Rust 1.99.1 commands:

```sh
cargo fmt --check
cargo clippy --all-targets --locked -- -D warnings
cargo clippy --all-targets --locked --features serde -- -D warnings
cargo test --locked
cargo test --locked --features serde
cargo test --doc --locked
cargo test --doc --locked --features serde
cargo build --lib --locked --no-default-features
cargo build --lib --locked --no-default-features --features serde
cargo build --locked --lib --no-default-features --target thumbv7em-none-eabihf
cargo build --locked --lib --no-default-features --target thumbv7em-none-eabihf --features serde
cargo bench --locked --features serde --bench ops -- --test
cargo bench --locked --features serde --bench keys -- --test
cargo bench --locked --features serde --bench finite -- --test
cargo bench --locked --features serde --bench special -- --test
cargo bench --locked --features serde --bench serde -- --test
```

MSRV invocations used Rust/Cargo/Rustdoc 1.98.0 selected in the environment;
the recorded command arguments were:

```sh
cargo build --lib --locked
cargo build --lib --locked --features serde
cargo test --locked
cargo test --locked --features serde
```

The host and `thumbv7em-none-eabihf` builds cover no_std both without and
with serde. All five `cargo bench ... -- --test` invocations passed their
correctness checks, including the new operations; these test-mode runs make
no runtime-performance claim.

The existing pinned Verus suite was run with:

```sh
bash verification/verus-suite.sh
```

It reported `386 items verified in 231 crate functions; trusted: 7 std
specifications` with Verus 0.2026.10.18.7d82994, Rust 1.99.1. This reruns the
existing proof set and its trust-boundary checks; it adds no direct proof of
the new public methods.

The subsequent exhaustive invocation was:

```sh
cargo test --locked --features serde --lib decimal32_exhaustive_trailing_zero -- --ignored --nocapture --test-threads=2
```

## Serialization

Run the full test suite with Serde enabled:

```sh
cargo test --locked --features serde
```

To run only the tests whose names contain `serde`:

```sh
cargo test --locked --features serde --lib serde
```

This name filter skips Serde checks inside other test modules, such as the
trailing-zero round trips; the full command above covers them.

`src/serde_tests.rs` checks the public serde implementations for all three
widths and their `OrderedDecimal` wrappers. Readable token tests compare
serialization with `Display` and deserialization with the bits returned by
`parse`, including cohorts, signed zeros, positive exponents, infinities,
and signed quiet/signaling NaNs with boundary payloads. A bitwise equality
adapter keeps numeric equality from hiding cohort, zero-sign, or NaN-field
changes. The 128-bit integer cases use serde's integer value deserializers.

Serialization writes the `Display` text without flags as one string. Special
values write `NaN`, `inf` or `-inf`. Finite values whose coefficient fits
`u64` are first classified by `serde_support::lane`. For exponent `e >= 0`,
the scaled magnitude `c * 10^e` must fit `u64`; a negative result must also
fit `i64`, including `i64::MIN`. These integers use std `format_into`; a
negative zero with `e >= 0`, which no integer type holds, is written `-0`.
For `e < 0`, the fractional lane admits `-e <= 46` without a minus sign or
`-e <= 45` with one, keeping the text within 48 bytes. It writes right-aligned
8-digit blocks into a 48-byte buffer filled with ASCII `0` bytes. When the decimal
point is inside the digits, a fixed 24-byte move makes room for it. The actual
text is checked as UTF-8 once. The selected text is passed to `serialize_str`
once. Failure to assemble an admitted value returns a serializer error,
without retrying another path.

Other finite values retain the `Parts` path. Their digits are written once
into `Parts` (sign, digit string, exponent), the same pieces padded `Display`
uses. A nonnegative value with exponent zero is its digits alone and is passed
to `serialize_str` directly. Otherwise `text_len` gives the length, sign
included, before anything is written. Text of at most `TEXT_LEN` (112) bytes is
written by `Parts::write_text` (the sign, then `write_magnitude`) into a
112-byte stack buffer, checked as UTF-8 once and passed to `serialize_str`;
because the length was checked first the buffer cannot fill, and a write or
UTF-8 failure is returned as a serializer error, not routed to another path.
Longer text is streamed through `collect_str` from the same `Parts` and writer.
The two lane tests, `serde_small_lane_direct_lengths_and_exponents` and
`serde_small_lane_direct_integer_and_point_boundaries`, check eligibility and
text boundaries; `serde_only_lane_public_boundaries` checks public serialization.
The SWAR test `small_eight_all_100_million_match_format` is ignored by default;
run it explicitly with:

```sh
cargo test --release --features serde -- --ignored small_eight_all_100_million_match_format
```

`readable_serializes_display_around_stack_text_limit` checks, for every width,
that values whose text is 111, 112 and 113 bytes long, wherever the width
reaches those lengths, serialize to their `Display` text, which `parse` reads
back as the same number, and deserialize to the bits `parse` gives for that
text; `format_short_text_boundary_matches_reference` checks the plain, stripped
and padded `Display` text of the same values against an independent reference;
`scripts/test_bench_ab.py` keeps the limit in `benches/serde.rs` equal to
`TEXT_LEN`.

Integer inputs are fitted directly from their sign and unsigned magnitude,
with preferred exponent zero and no rounding direction. A coefficient already
in range at exponent zero uses InRange::checked directly; larger coefficients
use fit. There is no integer
formatting or reparsing. Magnitudes at or above 2^127 are divided by ten once,
with a sticky remainder and exponent one. This places the coefficient below
2^127 while any sticky coefficient is at least 10^33, satisfying the shared
fit kernel's preconditions for every width. The result is an `InRange` value,
whose invariant is `c<10^P` and `qmin<=q<=qmax` for the width, and
`from_in_range` stores it with the width's encoder, the one finite operation
results use, without the `from_bits` re-validation; the encoder gives the
canonical encoding of any fields in that range. This caller connection
is reviewed and tested, not a new complete formal proof of the serde wrapper.
Tests compare values, representation bits, and error kinds with exact parsing
at precision boundaries, signed/unsigned 64- and 128-bit endpoints, and 10,000
fixed-seed signed plus unsigned 128-bit patterns per width.

Error tests check malformed, inexact, and overflowing strings, inexact
integers, and both floating-point input widths.
These are serde boundary tests, not an enumeration of every decimal value
or a substitute for the parsing and BID correctness evidence below.

## Infinity and NaN

`src/operand.rs` seals `is_special`, `class` and finite `unpack` to the three
decimal types. Their implementations in `src/types.rs` classify validated
storage as finite, infinity or NaN. Public arithmetic checks `is_special`
before finite arithmetic; `add_sub_special`, `mul_special` and `div_special` match
the operand classes. Finite pairs reach the finite kernels with
the coefficient and exponent bounds above, except that public division
handles a zero divisor first: zero/zero gives `NAN`, and nonzero/zero gives
XOR-signed infinity. An infinity divided by a finite value gives XOR-signed
infinity; finite/infinity gives XOR-signed zero at the result's `MIN_EXP`.
Opposite effective infinities in addition/subtraction, zero times infinity
and infinity/infinity give positive quiet NaN with payload zero.

`quantize_special` quiets NaNs and maps infinity to `NAN` before target
validation; finite quantize passes in-range fields to its finite
kernel. `multiple_special` propagates the first NaN before any step
error, rejects a negative infinite step, then zero or negative finite steps,
keeps an infinite value with a positive finite step, and maps a positive
infinite step to `NAN`. Its finite complement reaches the finite multiple
kernel. Width conversions use `special_of` before finite unpacking; finite
widening preserves fields and finite narrowing uses `fit` through the
Verus-proved `types::narrow` helper.
`nan` keeps the first NaN's sign and payload if the payload is below
`10^(P-1)` for the result, otherwise replacing the payload with zero; its
encoding is always quiet. Bit decoding and sign operations preserve signaling
NaNs; sign operations change only the sign bit.
The trailing-zero value methods classify before finite extraction and clear
only the signaling bit of a special value. Canonical infinity and quiet NaN
encodings already have that bit clear, so infinity is unchanged and every NaN
is quiet with the same sign and payload. Their same-width NaN output needs
no payload narrowing.

Finite kernel overflow is mapped by `overflow`, through `finish` for
multiplication, division, narrowing, integer/scale construction and parsing,
and directly for addition/subtraction. Without a direction it is `Err(Overflow)`;
toward positive it gives +infinity or `MIN`, and toward negative `MAX` or
-infinity, according to the result sign. Rounding to a multiple reports
overflow as an error. `parse_special` accepts optionally signed,
case-insensitive `inf`, `infinity` and `nan` after finite parsing rejects the
syntax. Public formatting classifies before `display::fmt`: infinities are
`inf`/`-inf`, and NaNs are `NaN` without sign or payload.

Numeric equality and `partial_cmp` handle NaNs as unequal and unordered;
infinities bracket finite values. Decimal32/Decimal64 identical-bit shortcuts
retain these class rules. `total_cmp` also
uses class, sign, finite cohort exponent, NaN signaling bit and payload.
`src/ordered.rs` instead orders keys as -infinity < finite < +infinity < NaN,
merging all NaNs and numerically equal finite values, including signed zeros.
Only `OrderedDecimal` provides `Eq`, `Ord` and `Hash`. Each key is hashed as
one `u128` written once. A finite key packs the normalized `(bool,u128,i32)`
form below: the sign in bit 127, the exponent plus 6176 in bits 113 to 126,
and the coefficient in bits 0 to 112. Every NaN hashes `0x3fff << 113`, with
the sign and coefficient bits zero, and an infinity `(neg << 127) |
(0x3ffe << 113)`; no finite key has these exponent fields.

The following are all tests in `src/special_tests.rs`. Unless a row names
particular widths, it checks each width separately. The shared sample set
has both signs of quiet NaN (payload 0), signaling NaN (payload 7), infinity,
zeros at 0 and qmin, 1, 2.5, the least positive magnitude, the largest finite
magnitude, and 300. These are class representatives, not all special payloads
or all finite values. Result decoding uses the independent BID classifier
and checks canonical special bits.

| Test | Input domain and checks |
|---|---|
| `special_value_arithmetic_matches_ieee_and_f64` | Sample pairs excluding nonzero finite values that become zero or infinity in f64: exact add/sub/mul/div with a special operand, plus finite division by zero, check result class, zero/nonzero and non-NaN sign against f64, and finite/infinity quotient exponent qmin. Directed add/mul/div with special operands must match their exact forms. |
| `special_arithmetic_every_width_combination` | All 27 operand/operand/result width combinations, sample pairs augmented with negative quiet and positive signaling NaNs at payloads 999999, 1000000 and the source maximum when they fit. For special operands or finite division by zero, exact and both directed add/sub/mul/div match an independent class rule, including NaN sign, first-operand priority, quieting, payload fitting and finite/infinity zero fields. |
| `nan_payloads_propagate_and_signaling_nans_are_quieted` | Negative quiet NaN with maximum payload, positive signaling NaN with payload 5, one, infinities and zero: selected arithmetic, quantize and multiple calls check first-NaN sign/payload and quieting, infinity quantize/multiple results, invalid infinite step, zero step and NaN priority over zero-step error. |
| `directed_overflow_gives_the_ieee_infinity_or_largest_finite_value` | MAX plus one ulp at qmax and its negative counterpart, positive 6*10^(P-1)*10^qmax multiplied by +/-2 or divided by +/-0.5, and parsing the plain decimal expansion of +/-10^(qmax+P): exact calls return Overflow and both directions give the specified infinity or largest finite value. |
| `narrowing_overflow_and_specials` | A Decimal128 value constructed with coefficient 1 and exponent 400 checks exact overflow when narrowed to Decimal64. Both signs check all directed endpoints. Selected conversions check both infinity signs, a negative signaling Decimal128 NaN with payload 123456789 fitting Decimal64 but not Decimal32, and signaling Decimal32 payload 999999 widened to both widths; selected mixed arithmetic checks infinity cancellation and finite/negative-infinity zero fields. |
| `from_bits_accepts_exactly_canonical_specials` | Both signs, both NaN kinds and payloads 0, 1, maximum and first invalid; infinities with zero or selected stray bits and NaNs with selected forbidden bits: acceptance, rejection, decoded NaN fields and NaN bit identity. This is a boundary test, not enumeration of every encoding. |
| `special_value_comparisons_and_classification_match_f64` | Faithful f64 images of sample pairs: equality, inequality, partial comparison and relational predicates; total comparison only for non-NaN, non-cohort pairs. Samples check sign/value tests and categories, with explicit decimal subnormal/normal boundary cases. |
| `cross_width_comparisons_with_specials` | Decimal32 NaN versus Decimal64 one in both orders, infinities versus finite Decimal128 extrema, same/opposite infinity signs across widths, and Decimal128 NaN versus itself: equality and partial-order results. |
| `total_cmp_is_the_ieee_total_order` | Sample values, 200 seeded finite values per width, signed cohorts, extreme zeros and NaNs of both kinds with payloads 0/7/9: all pairs checked against an independent integer/cohort/NaN order, reversal, and adjacent order after sorting. |
| `ordered_decimal_keys_merge_nans_zeros_and_cohorts` | Five NaN variants, five signed zero cohorts, every representable cohort of one and a ten-value order ladder: key equality/order/hash agreement, max, BTreeSet and HashMap insertion/lookup/removal, wrapper size/alignment, formatting and accessors. |
| `ordered_decimal_hash_inputs_separate_keys_across_widths` | Every finite coefficient/exponent/sign class of each width, odd coefficients and even coefficients ending in 2/4/6/8 on both sides of `10^16`, Decimal128 coefficients `10^16-1`, `10^16`, `10^16+1`, `2^64-1`, `2^64`, `2^64+1`, `2^112-1`, `2^112`, `2^112+1`, `2^112+2^64` and the largest coefficient of each width at qmin, 0 and qmax, both infinities, and NaNs of both signs, quiet with payloads 0 and 1 and signaling with payloads 0 and the maximum: the bytes written to the hasher, compared across all three widths, are equal exactly when the independently computed keys are equal. |
| `special_spellings_parse_like_f64` | 30 fixed signed/case-varied special spellings and malformed strings: acceptance agrees with f64; accepted results check class/sign, quiet zero-payload NaNs, and bit agreement with toward-negative parsing and FromStr. |
| `special_values_format_like_f64` | Parsed +/-NaN and +/-infinity under 17 Display/Debug flag combinations, plus plain/padded stripped output, agree with f64; a negative signaling NaN with payload 3 displays/debugs as `NaN`. |
| `special_constants_and_negation` | Decimal32 NAN/NEG_INFINITY, Decimal64 NAN/INFINITY/NEG_INFINITY/MIN and Decimal128 INFINITY: constant fields, negation, abs and copysign results, three explicit special encodings, and negative-infinity text. |

The Decimal32 exhaustive tests have separate special branches:

| Test | Special branch |
|---|---|
| `decimal32_exhaustive_reference` | Public acceptance and bit identity use an independent canonical-special predicate; the finite decoder rejects specials. Accepted specials check negation, abs, negative sign and NaN/infinity/finite tests, without copysign or the positive sign test. The same checks serve the structured Decimal64/128 and all-exponent bit tests. |
| `decimal32_exhaustive_widening_reference` | Canonical infinities and NaNs widen to independently constructed Decimal64 and Decimal128 encodings, retaining sign/payload and quieting NaNs; rejected patterns are independently non-canonical. |
| `decimal32_exhaustive_format_parse_round_trip` | Canonical specials use plain output only; reparsing checks NaN/infinity classification and infinity sign, with a positive NaN. No NaN payload or signaling-bit assertion is made here. |
| `quantize_decimal32_exhaustive_reference` | At all fifteen targets and both directions, canonical NaNs retain sign/payload with the signaling bit cleared; infinities give positive quiet NaN with payload zero, all checked bitwise. |

The checks below, in other test files, use finite inputs. In `addsub_tests.rs`,
`mul_tests.rs`, `div_tests.rs`, `convert_tests.rs` and `parse_tests.rs`, expected
directed overflow is mapped to infinity or the signed finite extremum;
`test_support.rs` classifies actual finite/special results independently and
checks canonical storage. This result form does not inspect NaN sign, payload
or signaling bit. `div_tests.rs` additionally expects NaN for zero/zero and
XOR-signed infinity for nonzero/zero. `compare_tests.rs` checks finite ordering
and hashing through `OrderedDecimal` and decimal partial comparisons.
`format_tests.rs` states its finite parse expectations in the classified
result form; the rejection set of `parse_tests.rs` contains malformed special
spellings and no valid ones. `decimal128_construction_paths_store_small_form` in
`bits_tests.rs` filters out special results before checking finite small form.

The Kani harnesses in `src/layout_proofs.rs` that check infinities and NaNs are
`public_storage_32_matches_decode`, `public_storage_64_matches_decode`,
`public_storage_128_matches_decode`, `constants_encode_their_fields`,
`widen_32_to_64_and_narrow_back`, `widen_32_to_128_and_narrow_back`,
`widen_64_to_128_and_narrow_back` and the three
`sign_operations_*_change_only_the_sign_bit` harnesses. Their exact domains
and assertions are in the Kani table below. The public-storage proofs independently characterize
canonical special acceptance and bit preservation, but do not check special
`class` sign/payload fields. Widening compares destination special bits with
an independently calculated encoding (destination sign and combination field,
original payload, no signaling bit), then checks class/sign and both forms
of narrowing back to the quieted source bits. The constant proof checks the
three special constants' exact bits at every width.

The Verus proofs cover only their stated domains; they do not prove special
dispatch, special result construction or the public overflow mapping. The
Kani harnesses below prove special dispatch and results for addition,
subtraction, multiplication, division, quantize, rounding to a multiple and
narrowing width conversion, and the public overflow mapping of addition,
subtraction, multiplication, division and narrowing. For the other operations
these rest on the source arguments and test coverage recorded in the
obligations table.

## Machine verification and remaining obligations

The integer arguments and differential tests below are evidence of the kinds
required by SPEC. They are not direct machine proofs of every Rust operation.
The direct Kani and Verus proofs below cover only the listed harnesses,
functions and domains. An absence of counterexamples in an unfinished run does
not establish correctness.

### Reciprocal integer model

`verification/reciprocals.py` compiles `verification/export_tables.rs`, which
imports the current production `src/tables.rs`, and checks all 116 exported
power and reciprocal entries using arbitrary-precision Python integers.
No reciprocal constants are copied into the verifier. Z3 4.15.3.0 then proves
114 obligations: `reciprocal_64_k01` through `reciprocal_64_k19`,
`reciprocal_128_k01` through `reciprocal_128_k38`, and a corresponding
`high_half_then_shift_*` obligation for each constant.

For width `w`, the domain is every integer `0 <= x < 2^(w-1)`. For each
nonzero table exponent, independently define the Euclidean reference by
`x=q*d+r`, `q>=0`, and `0<=r<d`, with `d=10^k`. Using the actual exported
multiplier `m` and post-shift, the solver proves

```text
q * 2^(w+post) <= x*m < (q+1) * 2^(w+post)
0 <= x*m < 2^(2*w)
0 <= q*d <= x
x-q*d = r
floor(floor(product/2^w)/2^post) = floor(product/2^(w+post))
```

The quotient reference is not assumed to equal the reciprocal result; that
equality follows from the first two inequalities and the shift identity.
The multiplication is by a fixed exported constant, so these obligations use
linear integer arithmetic instead of a symbolic wide-multiplier circuit.
The exponent partitions are complete: `k=0` is the identity branch;
`1..=19` or `1..=38` use the proved entries; and `k>=20` or `k>=39`
have quotient zero because `x` is smaller than `10^k`. These partitions cover
every `u32` exponent. Only the table and reciprocal integer model are
machine-checked by this optional gate.

Trust boundary: Rust const evaluation exports the actual tables, but the
translation from `carrying_mul(..., 0).1`, unsigned shifts, and bounded
subtraction to the displayed integer equations is reviewed by a person.
The verifier does not check the Rust control flow, generated machine code,
compiler, standard-library primitive implementation, or callers' premises.
It trusts Python integer arithmetic and the pinned Z3 solver. Changes to
the reciprocal branches in `src/kernel.rs` require reviewing this
correspondence again even when every model obligation still passes.
In particular,
this model does not authorize replacing an unproved Rust function with a
stub in a direct Kani proof. It does not prove the general arithmetic or
parsing paths listed below.

Run separately from the normal test gates, with the Rust toolchain selected
by `rust-toolchain.toml`:

```sh
python3 -m venv target/reciprocal-verification/venv
target/reciprocal-verification/venv/bin/python -m pip install -r verification/requirements.txt
target/reciprocal-verification/venv/bin/python verification/reciprocals.py
```

The run fails on a missing or duplicate table entry, a mismatched constant,
a solver counterexample, a timeout, an unknown result, or a solver version
mismatch. Generated executables stay under `target/`; no execution logs or
proof-result files are committed.

### Direct Kani harnesses

The harnesses in `src/layout_proofs.rs`, `src/kernel_proofs.rs`,
`src/parse_proofs.rs`, `src/addsub_proofs.rs`, `src/muldiv_proofs.rs`,
`src/route_proofs.rs`, `src/special_proofs.rs` and `src/types_proofs.rs` are
compiled only under `cfg(kani)`. The current suite contains 200 harnesses,
including three sign-operation harnesses, three multiplication fast-path harnesses, 54 public
addition/subtraction harnesses, 54 public multiplication/division
harnesses, 12 harnesses for quantize, rounding to a multiple and narrowing
with an infinite or NaN operand or, for rounding to a multiple, a zero or
negative finite step, 9 harnesses for the same three operations with the
other finite operands and one harness for `types::sum_is_negative`.
`verification/kani-suite.sh` passed all 200 harnesses of the current list on
aarch64 macOS using
Kani 0.68.0 (CBMC 6.11.0). A historical run on 2026-10-31 passed the 64 harnesses listed at that time using Kani 0.68.0
(CBMC 6.11.0, `nightly-2026-08-21-x86_64-unknown-linux-gnu`) on Linux x86_64.
Kani uses its own toolchain, not the stable toolchain in `rust-toolchain.toml`.
Each row is a direct proof of the Rust code over the stated domain and nothing
more. The files contain only the harnesses listed in the five tables below.

Running them is an optional gate, separate from the normal test gates. Install
the pinned tools with `verification/kani-setup.sh`, then run

```sh
verification/kani-suite.sh
```

The script covers every harness in the five tables with a 30 minute limit per
harness. It exits with a nonzero status if any listed harness fails, times out
or is missing, and it checks that the number of verified harnesses equals the
number it had to verify. It checks only the verification result of each harness:
an unsatisfiable cover does not make a harness fail. The log reports how many
covers of each harness were satisfied.

The script needs Python 3.11 or later. It first generates the goto program of
every listed harness, reusing the cargo build cache, and then verifies only the
harnesses without a recorded pass for the same input. The input of a harness is
its goto program, its attributes (unwind bound, solver, stubs), the verification
options, the content of the Kani and CBMC binaries and `verification/kani_rules.py`,
which computes this input and judges the results. Before the program is compared, line and column numbers
are removed from source locations and from the display names of closures, and the
compiler's internal numbers are removed from allocation names and from the text of
Kani's vtable size check. Allocations are renumbered one to one, so distinct ones
stay distinct. Expressions, types, constants, checks and pragmas are all kept, so
adding a comment line verifies nothing again and changing a function verifies
again the harnesses whose program contains it. Each pass is recorded as soon as
Kani reports it; failures and timeouts are never recorded.

Programs, passes and logs are kept under `target/kani-suite/`; without a recorded
pass every harness is verified. `--passed DIR` keeps the passes in another directory,
which several checkouts can share. `--plan` lists the harnesses that need
verification without running them. `--jobs N` sets how many harnesses are verified
at once; the default is half the processors, limited to one per 8 GiB of memory: the
largest harness used 8 GiB.

The harnesses in this first table use no stub.

| Harness | Domain | Property | Tool |
|---|---|---|---|
| `layout_proofs::decode_32_matches_interchange_format`, `layout_proofs::decode_64_matches_interchange_format`, `layout_proofs::decode_128_matches_interchange_format` | every `u32`, `u64` or `u128` bit pattern | Decoding agrees with an independent reading of the IEEE 754 decimal interchange layout, rejects exactly the non-canonical and special patterns with `InvalidInput`, and re-encodes accepted patterns to the same bits. | Kani 0.68.0 / CBMC 6.11.0 |
| `layout_proofs::encode_32_round_trips_every_in_range_field`, `layout_proofs::encode_64_round_trips_every_in_range_field`, `layout_proofs::encode_128_round_trips_every_in_range_field` | every sign, coefficient `c<10^P` and exponent in `qmin..=qmax` | The checked constructor accepts the fields, and encoding then decoding returns the same fields. | Kani 0.68.0 / CBMC 6.11.0 |
| `layout_proofs::in_range_32_accepts_exactly_the_layout_bounds`, `layout_proofs::in_range_64_accepts_exactly_the_layout_bounds`, `layout_proofs::in_range_128_accepts_exactly_the_layout_bounds` | every sign, `u128` coefficient and `i128` exponent | The checked constructor accepts exactly the interchange-format bounds and keeps the fields unchanged. | Kani 0.68.0 / CBMC 6.11.0 |
| `layout_proofs::public_storage_32_matches_decode`, `layout_proofs::public_storage_64_matches_decode`, `layout_proofs::public_storage_128_matches_decode` | every bit pattern | `from_bits` accepts exactly finite-decodable or independently canonical special patterns and preserves their bits. Finite `class` fields and zero/positive/negative tests agree with decoding. Accepted specials have a non-finite `class`, are neither zero nor finite, and `is_nan` agrees with the combination field. | Kani 0.68.0 / CBMC 6.11.0 |
| `layout_proofs::sign_operations_32_change_only_the_sign_bit`, `layout_proofs::sign_operations_64_change_only_the_sign_bit`, `layout_proofs::sign_operations_128_change_only_the_sign_bit` | every pair of bit patterns accepted by `from_bits` of the named width | Negation, `abs` and `copysign` return the operand's bits with only the highest bit flipped, cleared or copied from the second operand. Each result is a canonical finite encoding or a canonical infinity or NaN under the independent reading of the interchange format, and a finite result keeps the operand's coefficient and exponent with the new sign. `is_sign_negative` is the highest bit and `is_sign_positive` its negation, for zeros, infinities and NaNs too. All three cover goals per width are satisfied, for negative finite, NaN and infinite operands. | Kani 0.68.0 / CBMC 6.11.0 |
| `layout_proofs::is_zero_32_matches_class`, `layout_proofs::is_zero_64_matches_class`, `layout_proofs::is_zero_128_matches_class` | every bit pattern accepted by `from_bits` of the named width | The direct stored-bit `is_zero` test equals `matches!(class(), Class::Finite(v) if v.coeff == 0)`, including both zero signs, every cohort, infinities and NaNs. No stub is used. | Kani 0.68.0 / CBMC 6.11.0 |
| `layout_proofs::unpack_canonical_128_matches_decode` | every finite canonical `u128` pattern | Both canonical Decimal128 extraction and the sealed operand unpacking used by arithmetic agree with decoding; public construction accepts these bits. | Kani 0.68.0 / CBMC 6.11.0 |
| `layout_proofs::constants_encode_their_fields` | `ZERO`, `MAX`, `MIN`, `NAN`, `INFINITY` and `NEG_INFINITY` of each width | Finite constants have the expected fields; special constants have the independently specified canonical bits. | Kani 0.68.0 / CBMC 6.11.0 |
| `layout_proofs::widen_32_to_64_and_narrow_back`, `layout_proofs::widen_32_to_128_and_narrow_back`, `layout_proofs::widen_64_to_128_and_narrow_back` | every accepted bit pattern of the narrower width, both directions | Finite widening preserves decoded fields and narrowing returns the original bits. Special widening matches independently computed destination bits, preserves NaN/infinity classification and sign, and checked and directed narrowing return the original bits with the signaling bit cleared. | Kani 0.68.0 / CBMC 6.11.0 |
| `addsub_proofs::special_R_A_B` for every result width `R` and operand widths `A`, `B` in 32, 64 and 128 (27 harnesses) | every pair of encodings accepted by `from_bits` of widths `A` and `B` of which at least one is an infinity or NaN; `add`, `sub`, `add_rounded` and `sub_rounded` with both directions | The result is `Ok` with the bits that the rules of docs/SPEC.md "Infinity and NaN" and "Addition and Subtraction", applied by an independent reading of the operand bits with the format parameters written out in the harness, give: a quiet NaN with the sign and payload of the first NaN operand and a payload of at least `10^(P-1)` replaced by zero; for two infinities, the infinity when their effective signs agree and `NAN` otherwise; otherwise the infinite operand's infinity, with the sign of `b` inverted for subtraction. | Kani 0.68.0 / CBMC 6.11.0 |
| `kernel::proofs::power_tables_are_powers_of_ten` | every table index | `pow10(k)=10^k` for `k<=38` and `pow10_64(k)=10^k` for `k<=19`. | Kani 0.68.0 / CBMC 6.11.0 |
| `kernel::proofs::digits_is_the_decimal_length`, `kernel::proofs::digits_64_is_the_decimal_length` | every `u128` or `u64` | The result is the decimal length, with zero for zero. | Kani 0.68.0 / CBMC 6.11.0 |
| `kernel::proofs::div_rem_pow10_outside_table`, `kernel::proofs::div_rem_pow10_64_outside_table` | every `x` and every `k` with `k=0` or `k>=39` (`k>=20` for 64 bits) | The identity branch and the quotient-zero branch. | Kani 0.68.0 / CBMC 6.11.0 |
| `kernel::proofs::div_rem_pow10_k36`, `kernel::proofs::div_rem_pow10_k37`, `kernel::proofs::div_rem_pow10_k38` | `x<2^127`, the named `k` only | `x=q*10^k+r` and `r<10^k`. | Kani 0.68.0 / CBMC 6.11.0 |
| `kernel::proofs::div_rem_pow10_64_k15` through `kernel::proofs::div_rem_pow10_64_k19` | `x<2^63`, the named `k` only | `x=q*10^k+r` and `r<10^k`. | Kani 0.68.0 / CBMC 6.11.0 |
| `kernel::proofs::strip_trailing_zeros_64_zero`, `kernel::proofs::strip_trailing_zeros_64_z15` | zero; and `unit*10^15` with `unit` not a multiple of ten and `unit<10` | The result is `(0, 0)`, respectively `(unit, 15)`. | Kani 0.68.0 / CBMC 6.11.0 |
| `kernel::proofs::zero_sign_follows_exact_zero_rule` | both operand signs, no direction and both directions | The sign of an exact zero result follows the stated rule. | Kani 0.68.0 / CBMC 6.11.0 |
| `kernel::proofs::eq_32_matches_general`, `kernel::proofs::cmp_32_matches_general` | finite canonical Decimal32 operands (`P=7`), every exponent pair in `-101..=90`, with no gap restriction | The equal-exponent and clamped `eq`/`cmp` paths agree with `cmp_general` over the whole finite canonical Decimal32 domain. These harnesses cross-check the paths independently of the Verus proof in the `kernel::eq`, `kernel::cmp` row. | Kani 0.68.0 / CBMC 6.11.0 |
| `kernel::proofs::comparison_64_negative_dominance`, `kernel::proofs::comparison_64_positive_dominance` | finite canonical W64 operands, every exponent pair with gap `<=-16` or `>=16`, respectively | A nonzero larger-exponent coefficient dominates; its sign decides order and equality is false. A zero there compares as zero with the other signed operand, with both zero signs equal. These retain an independent numeric check through the generic W64 entry points after extraction of the Verus-proved functions; they are not needed to complete the whole-domain Verus proof. | Kani 0.68.0 / CBMC 6.11.0 |
| `kernel::proofs::bounded_128_gap_p00_matches_general` | finite canonical Decimal128 operands, gap 0 only | P=34 equality and ordering agree with the Kani-only `cmp_general` at gap 0. The Verus rows for `kernel::eq`, `kernel::eq_general` and `kernel::cmp_128` prove P=34 equality and ordering for every gap. | Kani 0.68.0 / CBMC 6.11.0 |
| `parse::proofs::zero_lanes_marks_exactly_the_zero_bytes` | every `u64` | The mark is `0x80` exactly in the zero byte lanes. | Kani 0.68.0 / CBMC 6.11.0 |
| `parse::proofs::parse_eight_reads_eight_ascii_digits` | every 8-byte array | The result is the decimal value when all bytes are ASCII digits and `None` otherwise. | Kani 0.68.0 / CBMC 6.11.0 |
| `parse::proofs::load_short_len0` through `parse::proofs::load_short_len8` | every byte slice of length 0 to 8; together these lengths are every length its callers pass | The bytes are loaded little-endian into the low lanes. | Kani 0.68.0 / CBMC 6.11.0 |
| `parse::proofs::point_lane_constant` | the constant | `LANE_POINT` has `.` in every lane. | Kani 0.68.0 / CBMC 6.11.0 |

The harnesses in this second table replace the fallback parsers with a stub
whose body is `kani::assume(false)`, so every execution that reaches a
fallback is cut off. They prove that each result the fast path returns
without calling a fallback is correct. The fallback receives the original
`s` and `dir` unchanged; results for inputs handled by a fallback are outside
the proof.

| Harness | Domain | Property | Stub | Outside the proof | Tool |
|---|---|---|---|---|---|
| `parse::proofs::parse_32_fast_path_len0` through `parse::proofs::parse_32_fast_path_len9` | every ASCII string of length 0 to 9, every direction and no direction; together these are every length the Decimal32 fast path handles before it passes longer input to `parse_chunks` | A fast-path `Ok` has the sign, coefficient and exponent of the plain decimal reading of the string, with a coefficient below `10^7`; a fast-path `InvalidInput` occurs only for a string outside the grammar; no other error is produced. | `parse_general` and `parse_chunks` are replaced by `kani::assume(false)` | non-ASCII bytes; every input that reaches `parse_general` or `parse_chunks`, and those parsers themselves | Kani 0.68.0 / CBMC 6.11.0 |
| `parse::proofs::parse_64_fast_path_len8` | every ASCII string of length 8, every direction and no direction | The same property for `parse_64`, with a coefficient below `10^16`. | `parse_general` and `parse_chunks` are replaced by `kani::assume(false)` | non-ASCII bytes; every other length; every input that reaches `parse_general` or `parse_chunks`, and those parsers themselves | Kani 0.68.0 / CBMC 6.11.0 |

The harnesses in this third table replace the addition, subtraction,
multiplication and division kernels, `kernel::quantize`,
`kernel::round_to_multiple`, `types::narrow`, `types::sum_is_negative` and
`kernel::cmp` with stubs. Each stub asserts a precondition of the function it
replaces (for the addition and subtraction kernels their Verus `requires`; for
`kernel::mul`, `kernel::div`, `types::narrow` and `sum_is_negative` the
Decimal128 range of the operands; for `kernel::quantize` and
`kernel::round_to_multiple` the range of the operand width, which
`InRange::unchecked` requires; for `kernel::cmp` the W128 format and the
Decimal128 range of both operands, the `requires` of `kernel::cmp` at W128), records its
arguments and returns an arbitrary result: any `InRange` value of the result
width or any error for the kernels, `kernel::quantize`,
`kernel::round_to_multiple` and `types::narrow`, either sign for
`sum_is_negative` and any ordering for `kernel::cmp`. The code between the
stubs runs unchanged.

| Harness | Domain | Property | Stub | Outside the proof | Tool |
|---|---|---|---|---|---|
| `addsub_proofs::route_R_A_B` for every result width `R` and operand widths `A`, `B` in 32, 64 and 128 (27 harnesses) | every pair of finite canonical encodings of widths `A` and `B`; `add`, `sub`, `add_rounded` and `sub_rounded` with both directions | `kernel::add_sub` is called once at width `R` with the decoded operands, the subtract flag and the direction, which meet its precondition. If it returns a value, the public result is the BID encoding of that value, computed by an independent encoder in the harness, and no general kernel is called. Otherwise exactly one of `kernel::add_sub_general` and `narrow::add_sub_general` is called with the same arguments, and its precondition holds; its `Ok` value is encoded, `Err(Overflow)` gives `Err(Overflow)` without a direction and otherwise the docs/SPEC.md overflow result of the direction for the sign that `sum_is_negative`, called once with the decoded operands and the subtract flag, returns, and any other error is returned unchanged. No panic occurs. | `kernel::add_sub`, `kernel::add_sub_general`, `narrow::add_sub_general` and `types::sum_is_negative`, as described above | the results of the four stubbed functions; their Verus contracts state the kernel results, and the next row states the result of `sum_is_negative` | Kani 0.68.0 / CBMC 6.11.0 |
| `types::proofs::sum_is_negative_gives_the_sign_of_a_nonzero_sum` | every pair of operands with any sign, a `u128` coefficient below `10^34` and an exponent in `-6176..=6111`, and both values of the subtract flag | Let `y_neg` be the sign of `y`, inverted for subtraction. When `x.neg == y_neg` and at least one coefficient is nonzero, the result is `x.neg` and `kernel::cmp` is not called. Otherwise `kernel::cmp` is called once, at W128, with the magnitudes of `x` and `y` (sign cleared, coefficient and exponent unchanged), and its precondition holds. If it returns `Less` the result is `y_neg`, and if it returns `Greater` the result is `x.neg`: the effective sign of the operand with the larger magnitude. `Equal` with opposite effective signs is a zero sum, outside the function's contract. Every cover is satisfied: both orders and a subtraction of two operands with the same sign. | `kernel::cmp`, as described above | the ordering that `kernel::cmp` returns. Verus proves that `kernel::cmp` at W128 returns the order of the exact values over the Decimal128 range. The connection between the Kani and Verus results is a source argument | Kani 0.68.0 / CBMC 6.11.0 |
| `muldiv_proofs::route_R_A_B` for every result width `R` and operand widths `A`, `B` in 32, 64 and 128 (27 harnesses) | every pair of finite canonical encodings of widths `A` and `B`; `mul`, `mul_rounded`, `div` and `div_rounded` with both directions | For division by a zero, neither kernel is called, and the result is `NAN` for a zero dividend and otherwise the infinity with the XOR of the operand signs. Otherwise the kernel of the operation, `kernel::mul` or `kernel::div`, is called once at width `R` with the decoded operands and the direction, within the asserted range, and the other kernel is not called. Its `Ok` value is encoded, computed by the independent encoder in the harness; `Err(Overflow)` gives `Err(Overflow)` without a direction and otherwise the docs/SPEC.md overflow result of the direction for the XOR of the operand signs; any other error is returned unchanged. No panic occurs. Every cover is satisfied: a value from the multiplication kernel, a negative quotient overflow with a direction, and a nonzero value over zero. | `kernel::mul` and `kernel::div`, as described above | the results of the two kernels, covered by the `mul_fast_path_*` harnesses and the Verus rows for `kernel::mul_general` and `kernel::div` within their stated domains | Kani 0.68.0 / CBMC 6.11.0 |
| `route_proofs::quantize_32`, `route_proofs::quantize_64`, `route_proofs::quantize_128` | every finite canonical encoding of the named width, every `i32` target exponent and both directions | `kernel::quantize` is called once at the named width with the decoded value, the target exponent and the direction, within the asserted range. Its `Ok` value is encoded, computed by the independent encoder in the harness, and any error is returned unchanged. No panic occurs. Every cover is satisfied: a negative zero. | `kernel::quantize`, as described above | the result of `kernel::quantize`, covered by its Verus row | Kani 0.68.0 / CBMC 6.11.0 |
| `route_proofs::multiple_32`, `route_proofs::multiple_64`, `route_proofs::multiple_128` | every pair of finite canonical encodings of the named width, zero and negative steps included, and both directions | `kernel::round_to_multiple` is called once at the named width with the decoded value, the decoded step and the direction, within the asserted range. Its `Ok` value is encoded, computed by the independent encoder in the harness, and any error is returned unchanged. No panic occurs. Every cover is satisfied: a zero step and a nonzero negative step. | `kernel::round_to_multiple`, as described above | the result of `kernel::round_to_multiple`. Its zero and negative step errors are proved by the `special_proofs::multiple_step_error_*` row below; for a positive step see the `round_to_multiple_general` row of the obligations table | Kani 0.68.0 / CBMC 6.11.0 |
| `route_proofs::narrow_64_to_32`, `route_proofs::narrow_128_to_32`, `route_proofs::narrow_128_to_64` | every finite canonical encoding of the wider width; `try_from` and the directed narrowing method with both directions | `types::narrow` is called once at the narrower width with the decoded value and the direction, none for `try_from`, within the asserted range. Its `Ok` value is encoded, computed by the independent encoder in the harness; `Err(Overflow)` gives `Err(Overflow)` without a direction and otherwise the docs/SPEC.md overflow result of the direction for the sign of the value; any other error is returned unchanged. No panic occurs. Every cover is satisfied: a negative overflow with a direction and a negative zero. | `types::narrow`, as described above | the result of `types::narrow`, covered by its Verus row including the precondition check at its call to `fit` | Kani 0.68.0 / CBMC 6.11.0 |

The harnesses in this fourth table replace the finite arithmetic that their
inputs must not reach with stubs whose body is `kani::assert(false)`, so a run
that reaches a stub fails. The public code before the stubs runs unchanged.

| Harness | Domain | Property | Stub | Outside the proof | Tool |
|---|---|---|---|---|---|
| `muldiv_proofs::special_R_A_B` for every result width `R` and operand widths `A`, `B` in 32, 64 and 128 (27 harnesses) | every pair of encodings accepted by `from_bits` of widths `A` and `B` for which at least one is an infinity or NaN, and for division also every pair whose divisor is a finite zero; `mul`, `mul_rounded`, `div` and `div_rounded` with both directions | The result is `Ok` with the bits that the rules of docs/SPEC.md "Infinity and NaN", "Multiplication" and "Division" give. The harness computes these bits from its own reading of the operand bits, using the format parameters written out in `addsub_proofs`. A NaN operand gives a quiet NaN with the sign and payload of the first NaN operand, and a payload of at least `10^(P-1)` becomes zero. For multiplication, an infinity times a zero is `NAN`, and otherwise an infinite operand gives the infinity whose sign is the XOR of the operand signs. For division: two infinities give `NAN`; an infinity over a finite value gives the infinity with the XOR sign; a finite value over an infinity gives zero with the XOR sign at the least exponent; zero over zero gives `NAN`; a nonzero finite value over zero gives the infinity with the XOR sign. The kernel stubs are unreachable. Every cover is satisfied: two NaNs; a finite first operand with a NaN second; zero times infinity and infinity times a nonzero finite value; and infinity over infinity, a finite value over infinity, zero over zero and a nonzero finite value over zero. Infinity over a finite value and infinity times infinity have no cover. | `kernel::mul` and `kernel::div` are replaced by `kani::assert(false)` | inputs that reach a kernel: for multiplication two finite operands, and for division two finite operands with a nonzero divisor | Kani 0.68.0 / CBMC 6.11.0 |
| `special_proofs::quantize_special_32`, `special_proofs::quantize_special_64`, `special_proofs::quantize_special_128` | every encoding accepted by `from_bits` of the named width that is an infinity or NaN, every `i32` target exponent and both directions | `quantize` returns `Ok` with the bits that docs/SPEC.md "Infinity and NaN" and "Quantize" give, computed by the harness from the operand bits: a NaN gives a quiet NaN with its sign and payload, and an infinity gives `NAN`. The stub is unreachable. Every cover is satisfied: a negative signaling NaN and negative infinity. | `kernel::quantize` is replaced by `kani::assert(false)` | finite operands | Kani 0.68.0 / CBMC 6.11.0 |
| `special_proofs::multiple_special_32`, `special_proofs::multiple_special_64`, `special_proofs::multiple_special_128` | every pair of encodings accepted by `from_bits` of the named width of which at least one is an infinity or NaN, and both directions | `round_to_multiple` returns the result that docs/SPEC.md "Infinity and NaN" and "Rounding to a Multiple" give, computed by the harness from the operand bits, in this order: a NaN `x`, then a NaN step, gives a quiet NaN with that operand's sign and payload; a finite zero step of either sign gives `Err(DivisionByZero)`; a step with the sign bit set, −∞ included, gives `Err(InvalidInput)`; an infinite `x` with a finite step gives that infinity; and a +∞ step gives `NAN`. The stub is unreachable. Every cover is satisfied: two NaNs, a NaN step with an infinite `x`, an infinity with a zero step and with a nonzero negative finite step, a −∞ step, a kept negative infinity and a +∞ step with a finite `x`. | `kernel::round_to_multiple` is replaced by `kani::assert(false)` | two finite operands | Kani 0.68.0 / CBMC 6.11.0 |
| `special_proofs::multiple_step_error_32`, `special_proofs::multiple_step_error_64`, `special_proofs::multiple_step_error_128` | every pair of finite canonical encodings of the named width whose step is zero or has the sign bit set, and both directions | `round_to_multiple` returns `Err(DivisionByZero)` for a zero step of either sign and `Err(InvalidInput)` for a nonzero negative step, as docs/SPEC.md "Rounding to a Multiple" gives. The zero and negative step checks in `kernel::round_to_multiple` run unchanged; the stubs after them are unreachable. Every cover is satisfied: a positive and a negative zero step and a nonzero negative step. | `kernel::strip_trailing_zeros_64`, `kernel::round_to_unit_multiple_64` and `kernel::round_to_multiple_general` are replaced by `kani::assert(false)` | finite `x` with a positive finite step | Kani 0.68.0 / CBMC 6.11.0 |
| `special_proofs::narrow_special_64_to_32`, `special_proofs::narrow_special_128_to_32`, `special_proofs::narrow_special_128_to_64` | every encoding accepted by `from_bits` of the wider width that is an infinity or NaN; `try_from` and the directed narrowing method with both directions | The result is `Ok` with the bits that docs/SPEC.md "Infinity and NaN" and "Width Conversion" give, computed by the harness from the operand bits: an infinity of the same sign, and for a NaN a quiet NaN with its sign and its payload when the payload is below `10^(P-1)` of the narrower type, otherwise payload zero. The stub is unreachable. Every cover is satisfied: a dropped payload, a kept nonzero payload and negative infinity. | `types::narrow` is replaced by `kani::assert(false)` | finite values | Kani 0.68.0 / CBMC 6.11.0 |

The harnesses in this fifth table run `kernel::mul` with a stub for
`kernel::mul_general`. The stub asserts that both operands are in the
Decimal128 range. Each harness uses one of the three result formats, completing
the format precondition. The stub records its arguments and returns any
in-range value of the result width or any error.

| Harness | Domain | Property | Stub | Outside the proof | Tool |
|---|---|---|---|---|---|
| `kernel::proofs::mul_fast_path_32`, `kernel::proofs::mul_fast_path_64`, `kernel::proofs::mul_fast_path_128` | result width W32, W64 or W128, every pair of operands in the Decimal128 range, and all three modes | When `kernel::mul` returns directly, it returns `Ok` with the XOR of the operand signs, the sum of the exponents and the coefficient returned by the harness function `exact_product`, computed from the 64-bit limbs of the factors. The coefficient and exponent are within the bounds written out for the result width. Otherwise `mul` calls `mul_general` once within its precondition, with the operands in either order and the same direction, and returns its result unchanged. All four cover goals per width are satisfied: a fast-path result with swapped operands and one with `P` digits, and calls of `mul_general` with both coefficients below `2^64` and with both at least `2^64`. | `kernel::mul_general`, as described above | the result of `mul_general` and the mathematical correctness of the harness model `exact_product` | Kani 0.68.0 / CBMC 6.11.0 |

### Direct Verus proofs

Verus specifications are attached to the Rust code with `#[cfg_attr(verus_keep_ghost, ...)]`
attributes. The lemmas they use live in `src/verus_model.rs`, the addition and subtraction
goal clauses and their proof live in `src/verus_goal.rs`, and the trusted specifications
of standard-library methods live in `src/verus_std.rs`; these modules are compiled only under
Verus. A normal build does not set `verus_keep_ghost`, so it compiles none of these
annotations, and the crate keeps `forbid(unsafe_code)` there. Under Verus that lint is
relaxed because the trusted specifications are written as `assume_specification`, which the
lint rejects. The format layout items (the marker types `W32`, `W64` and `W128`, `Layout`,
the sealed `Width` trait and its implementations) are plain Rust inside a small wrapper
macro in `src/layout.rs`, which passes them through `verus!` under the verification cfg and
emits them unchanged otherwise, because Verus reads trait associated constants only inside
`verus!`.

`verification/verus-suite.sh` verified 499 items in 291 crate functions, with
seven trusted standard-library specifications, on aarch64 macOS using Verus
0.2026.10.18.7d82994 (bundled Rust 1.99.1 and Z3 4.16.0).
The existing utility rows starting at `div_rem_pow10` were also verified on
x86_64 Linux in an earlier run. Each row is a direct proof of the Rust code
over the stated domain, relative to the trusted assumptions listed after the table. Each
specification is stated over mathematical integers; apart from the
specifications of the table constants and of the builders that fill them, no
specification calls an implementation function or reads a table. Every function is also proved free of arithmetic
overflow, underflow, division by zero, out-of-bounds indexing and panics, and every
recursion and loop is proved to terminate.

The representation rows state the IEEE 754-2019 BID interchange encoding (3.5.2) over
integers. A format has `k=e+t+4` bits, with `e` exponent bits and `t` trailing significand
bits (`e=8, 10, 14` and `t=20, 50, 110`); field `(low, len)` of an encoding `b` is
`floor(b/2^low) mod 2^len`. The sign is field `(k-1, 1)`. The encoding is infinity or NaN
when field `(k-6, 5)` is 30 or 31, and finite otherwise. When field `(k-3, 2)` is 3, the
coefficient is `2^(t+3)` plus field `(0, t+1)` and the biased exponent is field `(t+1, e)`;
otherwise the coefficient is field `(0, t+3)` and the biased exponent is field `(t+3, e)`.
The exponent is the biased exponent minus the bias. In these finite
representation specifications, canonical means finite with a coefficient
below `10^P`. Because a finite canonical encoding has exactly one such field
reading, a result that is finite canonical and has the fields of a value is
the encoding of that value.

`InRange<W>` carries a Verus type invariant: `W` is one of the three formats, and the stored
value has `c<10^P` and `qmin<=q<=qmax`. Verus checks the invariant at every construction;
`checked` and `unchecked` are the only constructors.

`fit` is specified over the magnitude `X`: `c*10^q` when the sticky flag is clear, and
`(10c+5)*10^(q-1)` when it is set. A set sticky flag stands for a discarded nonzero tail,
so the true magnitude lies strictly between `c*10^q` and `(c+1)*10^q`. With `c>=10^(P-1)`,
no value with a coefficient below `10^P` and an exponent at least `qmin` lies strictly
inside that interval (`verus_model::lemma_gap`). Every comparison with such a value, and
so each property in the `fit` row, is therefore the same for the true magnitude as for `X`.

The domain column is each function's precondition (`requires`). Each proof assumes it;
Verus checks it at every call inside the verified functions, and at the other production
callers it is unproven. The obligations table below lists this as an open obligation.

| Function or constant | Domain | Proved property |
|---|---|---|
| `layout::decode_32`, `decode_64`, `decode_128` | every encoding | `Ok` exactly for canonical encodings, with the encoding's sign, coefficient and exponent, which are in range; otherwise `Err(InvalidInput)`, so infinity, NaN and non-canonical encodings are rejected. |
| `layout::unpack_32`, `unpack_64`, `unpack_128` | every encoding | The encoding's sign, coefficient and exponent fields, read by the definition above, including for non-canonical encodings. |
| `layout::encode_32`, `encode_64`, `encode_128` | every `InRange` value | The result is finite canonical and has the value's sign, coefficient and exponent, so it is the encoding of the value. |
| `layout::unpack_canonical_128` | every finite canonical Decimal128 encoding | The encoding's sign, coefficient and exponent. |
| `layout::InRange::checked` | `W` is one of the three formats; every sign, `u128` coefficient and `i128` exponent | `Some` exactly when `c<10^P` and `qmin<=q<=qmax`, holding the given sign, coefficient and exponent. |
| `layout::InRange::unchecked` | `W` is one of the three formats; `c<10^P` and `qmin<=q<=qmax` | Holds the given value. |
| `layout::InRange::unpacked` | every `InRange` value | The held value, with `c<10^P` and `qmin<=q<=qmax`. |
| `kernel::canonical` | every `c<2^127` and exponent `q<=2^31-39` | Zero gives `(+, 0, 0)`. Otherwise the result `(s, c', q')` has the input sign, `q'>=q`, `c=c'*10^(q'-q)` and `c'` not a multiple of ten: the value with its trailing decimal zeros removed, whose exponent `q'` may exceed the format's `qmax`. |
| `kernel::is_largest_finite` | `W` is one of the three formats | True exactly when `q=qmax` and `c=10^P-1`. |
| `kernel::exceeds_max` | `W` is one of the three formats; `c<=10^P-1` | True exactly when `q=qmax` and either `c=10^P-1`, or `d<=38` and `t>(10^P-1-c)*10^d`. |
| `kernel::fit` | `W` is one of the three formats; `c<2^127`; every `i64` exponent `q` and preference, with `pref<=q` when `c>0`; `c>=10^(P-1)` when sticky; no direction and both directions | `Ok(r)` has the input sign. With no direction, `r=X`. With a direction, `r` is the least value `>=X` when the direction rounds the magnitude up (toward positive for a positive input, toward negative for a negative one), and otherwise the greatest value `<=X`, among all values with a coefficient below `10^P` and an exponent at least `qmin`. When `r=X`, its exponent is the one in its cohort closest to `clamp(pref, qmin, qmax)`; otherwise it is the least possible exponent. `Err(Overflow)` only when `X>=10^P*10^qmax` for a direction that rounds the magnitude down, and otherwise only when `X>(10^P-1)*10^qmax`. `Err(Inexact)` only with no direction, `X<=(10^P-1)*10^qmax`, and no in-range value equal to `X`. No other error is returned. |
| `kernel::clamped_magnitudes_32` | both coefficients below `10^7`, both exponents in `-101..=90`, every sign | Clamping the exponent difference to `[-7,7]` returns u64 magnitudes below `10^14`, preserves their zero classifications and preserves the order and equality of the exact magnitudes at the smaller original exponent. |
| `kernel::clamped_magnitudes_64` | both coefficients below `10^16`, both exponents in `-398..=369`, every sign | Clamping the exponent difference to `[-16,16]` and widening the u64 factors before multiplication returns magnitudes below `10^32`, preserves their zero classifications and preserves the order and equality of the exact magnitudes at the smaller original exponent. |
| `kernel::eq_64`, `kernel::cmp_64` | the same full finite W64 domain, including narrower operands | With `m=min(a.exp,b.exp)`, equality is true exactly when the mathematical integers `sign(a)*a.coeff*10^(a.exp-m)` and `sign(b)*b.coeff*10^(b.exp-m)` are equal, and ordering is their integer order. Both zero signs are equal. |
| `kernel::cmp_128` | both coefficients below `10^34`, both exponents in `-6176..=6111`, every sign, including narrower operands compared at W128 | Its result is the order of the exact signed integers at `m=min(a.exp,b.exp)`, over the whole finite canonical W128 domain, including signed zeros. Gaps of magnitude at most four align signed i128 coefficients with one exact product below `10^38`, including all signs and zeros. Larger gaps delegate to `cmp_wide_gap_128`. |
| `kernel::cmp_wide_gap_128` | both coefficients below `10^34`, both exponents in `-6176..=6111`, every sign and exponent gap, including signed zeros | Its result is the exact signed integer order at `m=min(a.exp,b.exp)`. Effective signs and zeros decide first. Nonzero same-sign operands use adjusted exponents; when these agree, the single exact magnitude alignment product is below `10^34`. |
| `kernel::eq`, `kernel::cmp` | `W` is one of the three formats; both operands in the range of `W` (`c<10^P`, `qmin<=q<=qmax`), every sign | These generic entry points serve every width. Equality is true exactly when the exact signed integers at `m=min(a.exp,b.exp)` are equal, and ordering is their integer order. Both zero signs are equal. The P=7 proof covers equal exponents, clamped equality through `clamped_magnitudes_32` and inline clamped i64 ordering with products below `10^14`. The P=16 proof covers the calls to `eq_64` and `cmp_64`. The P=34 proof covers equality alignment for gaps of magnitude at most four with one product below `10^38`, the call to `eq_general` for larger gaps and the call to `cmp_128` for ordering. |
| `kernel::quantize` | `W` is one of the three formats, from the `InRange` invariant; every value in the range of `W`, every `i32` target exponent `q`, both directions | A target outside `qmin..=qmax` gives `InvalidInput`. Otherwise let `x` be the magnitude of the value and `n` the integer that `x/10^q` rounds to, up when the direction is toward positive and the value is positive or toward negative and the value is negative, and down otherwise. The result is `Ok` with the value's sign, coefficient `n` and exponent `q` when `n<10^P`, and `InvalidInput` when `n>=10^P`. The specification `verus_model::quantized` states this with integer inequalities and does not use the `rounded` contract. A result rounded to zero keeps the operand's sign. |
| `kernel::eq_general` | both coefficients below `10^34`, both exponents in `-6176..=6111` and different, every sign | The result is the equality of the exact signed integers at `m`. Zero coefficients compare by coefficient, nonzero values of different signs are unequal, gaps up to 33 use one checked product, and larger gaps are unequal because the scaled nonzero coefficient is at least `10^34`. The contract requires different exponents because with equal exponents the function returns false for every nonzero pair. Verus checks that its only caller, `eq`, calls it for gaps of magnitude greater than four. |
| `types::narrow` | `W` is one of the three formats; `c<2^127`, which contains every decoded coefficient; every `i32` exponent and either sign; all three modes | It calls `fit` without sticky and with the value's own exponent as preference, and Verus checks the `fit` precondition at that call. The result satisfies the contract of the `fit` row for `X=c*10^q` and preference `q` (`verus_model::narrowed`). |
| `kernel::add_sub` | `W` is one of the three formats; both operands in the Decimal128 range (`c<10^34`, `-6176<=q<=6111`), which contains every finite canonical operand of every width; addition and subtraction; no direction and both directions | `None` leaves the input to the complete general kernel. Let `S` be the exact sum or difference as an integer at the smaller operand exponent `F`. A `Some` result has the properties of the `fit` row for `X=\|S\|*10^F` and preference `F`, with the sign of `S`; an exact zero `S` is negative for two negative effective signs, positive for two positive ones, and otherwise negative exactly toward negative (IEEE 754-2019 6.3). |
| `kernel::add_sub_general` | `W` is one of the three formats; both operands in the Decimal128 range (`c<10^34`, `-6176<=q<=6111`), which contains every finite canonical operand of every width; addition and subtraction; no direction and both directions | Let `S` be the exact sum or difference as an integer at the smaller operand exponent `F`. The result has the properties of the `fit` row for `X=\|S\|*10^F` and preference `F`, with the sign of `S`; an exact zero `S` is negative for two negative effective signs, positive for two positive ones, and otherwise negative exactly toward negative (IEEE 754-2019 6.3). |
| `kernel::mul_general` | `W` is one of the three formats; both operands in the Decimal128 range (`c<10^34`, `-6176<=q<=6111`), which contains every finite canonical operand of every width; no direction and both directions | The result has the properties of the `fit` row for `X=a*b*10^(qa+qb)` and preference `qa+qb`, with the sign `sa XOR sb` for every input, including zero products. Verus checks the `div_rem_pow10`, `digits`, `pow10` and `fit` preconditions at their calls. |
| `kernel::div` | `W` is one of the three formats; both operands in the Decimal128 range; no direction and both directions | A zero divisor gives `InvalidInput` for a zero dividend and `DivisionByZero` otherwise. For a nonzero divisor the result has the properties of the `fit` row for the exact quotient `X=(a/b)*10^(qa-qb)` and preference `qa-qb`, with the sign `sa XOR sb`. The specification `verus_model::quotient_rounded` requires some `m*10^f` that satisfies the `rounded` contract of the `fit` row. Every value with a nonnegative coefficient below `10^P` and an exponent at least `qmin` has the same comparison with `m*10^f` as with `X` (`verus_model::quotient_side`). That contract depends on its value only through those comparisons (`lemma_rounded_transfer`), and `lemma_quotient_rounded_integer` proves that the new specification equals `rounded` when the divisor is one. Verus checks the bounds for the full scale `k` and the quotient at the actual scale `used`, as well as the preconditions of `div_rem_scaled`, `strip_trailing_zeros` and `fit`. The working exponent starts at `pref-used`. Exact quotients are stripped only for `used>0`. With `e` the resulting working exponent, `lemma_div_finish` transfers the result at the `fit` preference `min(pref,e)` to the quotient contract at `pref`. |
| `narrow::aligned` | effective operand signs, `c<10^16`, exponents in `-398..=369`, either exact-zero sign | `Some` exactly when the exponent distance is at most 18 and the high-exponent coefficient is below `10^(18-distance)`. Its coefficient is the absolute exact signed sum at the smaller exponent, below `10^18+10^16`; its sign follows the sum and supplied exact-zero sign, and sticky is false. |
| `narrow::compressed` | W32/W64 results; nonzero coefficients below `10^16`; `-398<=qb<=qa<=369`; preference `qb`; exact-zero sign selected from both effective signs and direction | Trailing-zero removal capped at the gap preserves the exact sum and original preference. A successful retry or compression has the complete general-addition contract. Compression has gap at least two after scaling, positive remainder, exact borrow, coefficient below `2^63` and at least `10^(P-1)`, and a same-side relation that preserves the one-rounding fit result. Decline requires the high coefficient to be at least `10^P`, or the low coefficient still to be at least `10^P` after its trailing zeros are removed up to the gap. |
| `narrow::fit` | W32/W64 results; `c<2^63`; exponent and preference in `-398..=369`; `pref<=q` for nonzero `c`; sticky implies `c>=10^(P-1)`; all three modes | The full `kernel::fit` contract above, including sign, single directed rounding, preferred/least exponent, carry, underflow, overflow and exact error classification. The uncapped 64-bit quotient/remainder is connected to the existing fit lemmas by `lemma_narrow_fit_split`. |
| `narrow::add_sub_general` | W32/W64 results; both operands in the Decimal64 range (`c<10^16`, `-398<=q<=369`), containing all canonical Decimal32/Decimal64 pairs; either subtract flag; all three modes | The full `kernel::add_sub_general` contract above, plus agreement in every value field or error kind with every result satisfying that contract. This includes exact coefficient conversion, exact-zero sign, original preference and passing the original operands, subtract flag and direction to wide general when compression declines. |
| `verus_model::lemma_narrow_rounded_unique`, `lemma_narrow_rounded_deterministic` | any two results satisfying `rounded` for the same format, sign, integer magnitude, exponent, preference and direction | Their successful results have identical sign, coefficient and exponent; their errors have the same kind. The proof includes cohort uniqueness and exclusion of success/error and different-error pairs. |
| `verus_goal::lemma_rounded_meets_goal` | `W` is one of the three formats; every pair of operand fields, subtract flag and direction; every result satisfying the `rounded` expression that the postconditions of `kernel::add_sub` (for a `Some` result), `kernel::add_sub_general` and `narrow::add_sub_general` state for these arguments | The result satisfies `verus_goal::add_sub_goal`, the goal clauses for finite operands with an overflow reported as `Err(Overflow)`. Let `S` be the exact sum or difference as an integer at the smaller operand exponent `Q`, `X=\|S\|*10^Q`, and `MAX=(10^P-1)*10^qmax`. The result sign is that of a nonzero `S`, and for `S=0` it follows the exact-zero rule of the `kernel::zero_sign` row. With no direction: `Err(Overflow)` exactly when `X>MAX`; otherwise, when a value with a coefficient below `10^P` and an exponent in `qmin..=qmax` equals `X`, `Ok` with that value, the result sign and, among the value's representations, the exponent nearest to `Q`; otherwise `Err(Inexact)`. With a direction: let `r` be `X` rounded among the values with a coefficient below `10^P` and an exponent at least `qmin`, up in magnitude when the direction is toward positive and the result sign is positive or the direction is toward negative and the result sign is negative, and down otherwise. `Err(Overflow)` exactly when `r>MAX`, stated as no such value lying in `X..=MAX` when rounding up and some such value above `MAX` being at most `X` when rounding down; otherwise `Ok` with value `r`, the result sign, and the exponent nearest to `Q` when `r=X` and the least exponent of `r` otherwise. The goal definitions do not use `verus_model`; the lemma proves their value comparison equal to `verus_model::scaled_le`. That the lemma's precondition is the same expression as each kernel postcondition is read from the source, not machine-checked. |
| `kernel::div_rem_scaled` | `a<10^34`, `0<b<10^34`, every `u32 k` with `a*10^k<b*10^35` | It returns `(q, r, used)` with `used<=k`, `q=floor(a*10^used/b)` and `r=(a*10^used) mod b`; `used<k` implies `r=0`. Long division stops when exact, in chunks of at most `38-digits(b)` digits. |
| `kernel::div_rem_pow10` | every `x<2^127` and every `u32 k` | It returns `(q, r)` with `x=q*10^k+r` and `r<10^k`. This covers the identity branch `k=0`, the quotient-zero branch `k>=39` and every reciprocal branch `1<=k<=38`. |
| `kernel::div_rem_pow10_64` | every `x<2^63` and every `u32 k` | The same property, with the quotient-zero branch `k>=20` and the reciprocal branches `1<=k<=19`. |
| `kernel::digits`, `kernel::digits_64` | every `u128` or `u64` | The result `n` is the decimal length: `x<10^n`, and `10^(n-1)<=x` when `n>0`; zero has length 0. The result is at most 39, respectively 20. |
| `kernel::strip_trailing_zeros` | every `c<2^127`, including zero | Zero gives `(0, 0)`. Otherwise the result `(s, z)` has `c=s*10^z` and `s` not a multiple of ten, so `z` is the largest such count; `z<=38`. |
| `kernel::strip_trailing_zeros_64` | every `c<10^16`, including zero | The same property, with `z<=15`. |
| `kernel::zero_sign` | both operand signs, no direction and both directions | The sign of an exact zero sum: the common sign when the operand signs agree, and otherwise negative exactly when the direction is toward negative (IEEE 754-2019 6.3). |
| `kernel::scaled_rem` | `d<113`, `0<c_s<10^34`, `c_x<10^34` | The result is `(c_x*10^d) mod c_s`, on both the direct and the stepwise path. |
| `kernel::scaled_is_multiple` | `0<c_s<10^34`, every `u128 c_x` | For every `d>=113`, the result is true exactly when `c_x*10^d` is a multiple of `c_s`. The proof writes `c_s=2^a*5^b*o` with `o` coprime to ten, shows `a<113` and `b<113`, and shows that `o` divides `c_x*10^d` exactly when it divides `c_x`. |
| `tables::pow10`, `tables::pow10_64` | every `k<=38`, respectively `k<=19` | The result is `10^k`. |
| `tables::recip` | every `1<=k<=38` | With `d=10^k`, the entry has `post<128`, `2^post<=d<2^(post+1)`, and `m*d=2^(128+post)+e` with `0<=e<d`. |
| `tables::recip_64` | every `1<=k<=19` | With `d=10^k`, the entry has `post<64`, `2^post<=d<2^(post+1)`, and `m*d=2^(64+post)+e` with `0<=e<d`. |
| `POW10`, `POW10_64`, `RECIP`, `RECIP_64` and their builders | every entry | The constants are produced by the builders shown, and each entry has the property stated for its accessor. `m<2^128`, respectively `m<2^64`, follows because `10^k` is a multiple of 5 and therefore not a power of two. The 128-bit reciprocals are computed by binary long division of `2^(127+w)` by `10^k`, where `w` is the bit width of `10^k`. |
| `tables::const_mul_128_to_256` | every `a`, `b` | It returns the low and high 128-bit words of `a*b`. |
| `tables::verify_reciprocals`, `tables::verify_reciprocals_64` | every table entry | The compile-time checks never fail: each check passes for every entry. |

Running them is an optional gate, separate from the normal test gates. The scripts change to
the repository root themselves; from the repository root, run

```sh
verification/verus-setup.sh
verification/verus-suite.sh
```

The setup script supports x86_64 Linux and aarch64 macOS. It downloads the pinned Verus
release, checks its SHA-256 digest, installs it under `target/verus/<version>/` in the
repository, installs the Rust toolchain that this Verus release requires, and checks the
reported version. The suite script needs Python 3 and uses only that installed binary. When
its inputs have changed since the last pass, it runs the binary twice from the repository root:

```sh
verus src/lib.rs --crate-type=lib --crate-name bidecimal --edition 2024 --num-threads 2 --output-json --log-dir <temporary directory> --log vir-simple
verus src/lib.rs --crate-type=lib --crate-name bidecimal --edition 2024 --num-threads 2 --no-cheating
```

`verification/verus_check.py` then checks what Verus itself reports, so the checks do not
depend on how the source is written:

- The first run must succeed for the whole crate with the number of verified items recorded
  in the script, no error and no warning, and Verus must report the pinned version.
- The crate functions that Verus verified must be exactly the list recorded in the script.
  A function marked `external` is skipped, not trusted: verified code cannot call it, and it
  drops out of this list.
- In the logged VIR (the intermediate representation that Verus verifies), every trusted
  specification of the crate must come from `src/verus_std.rs` and target a `core` or `std`
  function as resolved by the compiler, and the targets must be exactly the list recorded in
  the script. The crate may declare no other trusted item: no type or trait specification and
  no type marked `external_body`. No function and no loop may set `assume_termination`,
  `exec_assume_termination` or `exec_allows_no_decreases_clause`.
- In the second run Verus rejects every `assume`, `admit`, function marked `external_body` and
  `assume_specification` in the crate. The run must exit with status 1, the rejected items
  must be exactly the trusted specifications found in the VIR, the last line must be the
  compiler's abort line, and the run may report nothing else.

The script exits with a nonzero status if the Verus version differs or any of these checks
fails. After a pass it records one SHA-256 digest of its inputs under `target/verus-suite/`: the
source files that Verus compiles, taken from the compiler's dependency list, the installed Verus
release, the `VERUS_*` environment variables, `verification/verus-suite.sh` and
`verification/verus_check.py`. While that digest is unchanged, it prints the recorded result
without verifying again. A failure is never recorded.

Trusted assumptions. These are not proved and are not counted as verified.

Specifications of standard-library methods that `vstd` does not specify, all stated with
`assume_specification` in `src/verus_std.rs`. Each restates the documented behavior of the
method in Rust 1.99.1:

| Method | Specification | Documented behavior |
|---|---|---|
| `u64::carrying_mul(a, b, c)` | returns `(lo, hi)` with `hi=floor((a*b+c)/2^64)` and `lo=(a*b+c) mod 2^64` | "Calculates the 'full multiplication' `self * rhs + carry` without the possibility to overflow. This returns the low-order (wrapping) bits and the high-order (overflow) bits of the result as two separate values, in that order." |
| `u128::carrying_mul(a, b, c)` | the same with `2^128` | The same text for `u128`. |
| `u64::bit_width(x)` | `r<=64`; `r=0` for `x=0`; otherwise `2^(r-1)<=x<2^r` | "Returns the minimum number of bits required to represent `self`. This method returns zero if `self` is zero." |
| `u128::bit_width(x)` | the same with `r<=128` | The same text for `u128`. |
| `<u32 as From<bool>>::from(b)` | `1` for `true`, `0` for `false` | "Converts from `bool` to `u32`, by turning `false` into `0` and `true` into `1`." |
| `i128::unsigned_abs(x)` | `r=abs(x)`, including `r=2^127` for `i128::MIN` | "Computes the absolute value of `self` without any wrapping or panicking." |
| `u128::trailing_zeros(x)` | `r=128` for `x=0`; otherwise `r<128`, `x` is a multiple of `2^r` and `x/2^r` is odd | "Returns the number of trailing zeros in the binary representation of `self`." The documented examples include `0u128.trailing_zeros() == 128`. |

Other trusted assumptions:

- The specifications that Verus and its standard library (`vstd`) give to Rust integer
  operations and to standard-library methods used here, including `is_multiple_of`,
  `min`, `max`, `clamp`, `saturating_sub`, `checked_mul`, integer `From` conversions,
  shifts, bitwise operations, integer casts and `Option` equality.
- Under the verification cfg only, `Rounding` derives Verus's `Structural` marker, so that
  Verus reads `==` on `Rounding` and `Option<Rounding>` as structural equality. This relies
  on Verus's premise that the derived `PartialEq` of a field-less enum compares variants.
  The normal build is unchanged.
- Under the verification cfg only, the format layout items are passed through `verus!`.
  This relies on `verus!` leaving plain Rust items unchanged; the normal build compiles the
  same items without it.
- The Verus verifier, including its interpreter for `by (compute_only)` steps, the Z3
  solver and the Rust compiler. A normal build compiles the same source without the
  annotations; the proof does not cover the generated machine code.

The remaining Verus obligations include `kernel::mul` and the rounding
kernels for multiples, the Kani-only `cmp_mag`/`cmp_general` reference, the
parsers and formatter, and the public types' methods and conversions. The
latter include the binary floating-point conversions, both trailing-zero
value methods and the widening `From` implementations. The Kani harnesses
and source arguments describe the evidence for these paths.

### Obligations without a direct machine proof

The following families have no direct machine proof of the
Rust code over their whole domain. Where a part of the domain is proved by a
harness above, the row says so; the rest of the row stays unproven. The
retained evidence is not a substitute for a proof.

| Family and exact required domain | What is unproven and why it is hard | Retained evidence |
|---|---|---|
| `to_f64`, `to_f32`, `from_f64`, `from_f32`: every canonical decimal value and every source binary bit pattern for all three widths | No direct machine proof covers exact expansion, buffer and limb bounds, one-rounding selection, carry, fitting, trim composition, core parser behavior, or signed-special mapping. Existing helper proofs do not prove these callers, and core source inspection is not a proof of every parser input. | [Binary floating-point conversion](#binary-floating-point-conversion): manual full-domain arguments, enumerated numerical premises and fixed-version source arguments; completed independent-reference, property, gate and stated exhaustive runs. No direct conversion machine proof is claimed. |
| Composition of native general addition/subtraction with public dispatch: every canonical operand pair and result width, specials and all three modes | The parts are proved separately: `addsub_proofs::special_*` prove the results with an infinity or NaN operand; `addsub_proofs::route_*` prove extraction, the kernel preconditions at every call, encoding and the public overflow mapping for the sign `sum_is_negative` returns, with the kernels stubbed; and `verus_goal::lemma_rounded_meets_goal` proves that every result the kernel contracts allow meets the goal clauses. `types::proofs::sum_is_negative_gives_the_sign_of_a_nonzero_sum` proves that `sum_is_negative` returns the sign of the exact nonzero sum or difference for every ordering its `kernel::cmp` stub returns, and Verus proves that `cmp_128` returns the exact order. Unproven, as arguments: that the generic W128 comparison entry point calls `cmp_128` directly; that `sum_is_negative` is called only after a kernel `Err(Overflow)`, which by the kernel contracts implies a nonzero exact sum or difference, so the zero sum outside its contract does not arise; and the joining of the Kani and Verus results: the stubs assert exactly the Verus preconditions of the functions they replace and may return every result that those contracts allow. | The sealed operand implementations and selection assertions, canonical-storage proofs, `addsub_all_27_coefficient_gap_sign_classes`, general exact/compression boundary tests and independent BigInt differentials. These do not constitute dedicated coverage of every narrow-only boundary; see the explicit coverage limitation below. |
| Special-value dispatch and results: all canonical operands, width combinations, modes, quantize targets, multiple steps and parsing/formatting inputs | Addition and subtraction are proved by `addsub_proofs::special_*` above for every canonical operand pair with an infinity or NaN, and `addsub_proofs::route_*` cover the finite pairs. Multiplication and division are proved by `muldiv_proofs::special_*` above for every canonical operand pair with an infinity or NaN and, for division, every pair with a finite zero divisor, every width combination and mode, and `muldiv_proofs::route_*` prove that the other finite pairs reach the kernels. Quantize, rounding to a multiple, including its zero and negative step errors, and narrowing width conversion are proved by `special_proofs::*` above for every canonical special operand, target exponent, step and mode, and `route_proofs::*` prove that the finite operands reach `kernel::quantize`, `kernel::round_to_multiple` and `types::narrow`. For the other operations, public class dispatch, NaN selection/quieting/payload fitting, invalid-operation results, directed overflow mapping, total comparison and OrderedDecimal key semantics have no full-domain direct proof. Kani also covers special storage, constants and widening/narrowing back; the finite Verus proofs assume their finite preconditions. | The Infinity and NaN source argument, every test in `src/special_tests.rs`, special branches of the four Decimal32 exhaustive tests, and the independent finite differentials. |
| Caller preconditions of the representation rows: every call from production code that Verus does not verify of `InRange::checked`, `InRange::unchecked`, `unpack_canonical_128`, `canonical`, `is_largest_finite` and `exceeds_max` | Unproven: `checked`, `unchecked`, `is_largest_finite` and `exceeds_max` need `W` to be one of the three formats; `unchecked` also needs the value in range; `unpack_canonical_128` needs a finite canonical encoding; `canonical` needs `c<2^127` and `q<=2^31-39`; `exceeds_max` needs `c<=10^P-1`. The callers (the public types' constants and methods, including both trailing-zero value methods, `mul`, the multiple rounding paths and the parsers `parse_32`, `parse_64`, `parse_chunks` and `parse_general`) are not verified. At the `unchecked` calls in the public `quantize` and `round_to_multiple` methods, `route_proofs::quantize_*` and `route_proofs::multiple_*` prove that finite operands are in range, and `special_proofs::quantize_special_*` and `special_proofs::multiple_special_*` prove that an infinite or NaN operand, for `round_to_multiple` a pair with one, never reaches the kernel call that takes these values. | `Width` is sealed and implemented only by the three formats; finite storage comes from validated finite bits or `encode`; special storage is classified before finite extraction; the value-range argument recorded at each caller; the Kani harnesses and tests that exercise those callers. |
| Caller preconditions of the Verus-proved helpers: calls from production code outside Verus | The proofs assume their `requires` clauses. For `fit`, these are the format, `c<2^127`, `pref<=q` for nonzero `c` and `c>=10^(P-1)` when sticky. The public comparison paths establish the format and operand ranges required by `kernel::eq` and `kernel::cmp` by decoding and dispatch. Kani checks these conditions for the W128 call from `sum_is_negative`. It also checks the Decimal128 operand bounds for public calls to `kernel::div` and `types::narrow`, and at the call to `mul_general` from `mul`. These bounds imply `c<2^127` for `types::narrow`. The harnesses instantiate the known result formats. `addsub_proofs::route_*` check the kernel preconditions at the public addition and subtraction calls, including the Decimal64 operand bounds and W32/W64 result width for `narrow::add_sub_general`. Other calls remain outside the machine proofs, including those from the public trailing-zero methods, rounding paths for multiples, parsers, binary floating-point conversions, the serde small-text lane, the PostgreSQL NUMERIC codec, and constant definitions and assertions. For example, `pow10` and `pow10_64` require `k<39` and `k<20`. | The value-range argument recorded at each caller (the `clippy::arithmetic_side_effects` reason; in the PostgreSQL NUMERIC codec and the serde small-text lane, the `rem_euclid`, `clamp` or `k<20` bound right before each power-table call; in the constant definitions and assertions, the fixed argument itself), the Kani harnesses and tests that exercise those callers, and the caller arguments below. |
| Public equality and ordering: canonical operands of each width pair | Verus proves finite numeric equality and ordering in `kernel::eq` and `kernel::cmp`. Public decoding and comparison dispatch, including the identical-bit and special-value branches and the use by `OrderedDecimal`, remain outside that proof. | The comparison argument below, `comparison_alignment_boundaries_all_width_pairs`, and `comparison_extreme_exponents_all_width_pairs`. |
| `cmp_general`: finite canonical operands of every width; Kani reference only | Its numeric correctness remains unproved on every domain. It is not compiled into the production library or called by production ordering. P=7 and gap-zero P=34 agreement with this reference do not by themselves establish numeric correctness. | The ordered-exponent digit guard argument below and the comparison tests. |
| `parse_64`: all accepted and rejected input bytes reaching its 8..17-byte significand paths, both signs and every direction | The complete two-word parser for significands of 9 or more bytes, results produced by the fallback parsers, and non-ASCII input. Only the fast-path results for ASCII strings of length 8 are proved, in the stubbed table above. The hard point is the combined lane conversion and wide coefficient accumulation; a proof of `parse_eight` alone is insufficient. | The SWAR and bounded-scan arguments below, `parse_short_significands_match_independent_reference`, `parse_short_significands_match_general_parser`, and `parse_invalid_bytes_at_each_chunk_position`. |
| `parse_32`, `parse_chunks` and `parse_general`: all accepted and rejected input strings that reach each parser, both signs and every direction | Every result of `parse_chunks` and `parse_general`, which also receive every input that the fast paths of `parse_32` and `parse_64` pass on, and non-ASCII input. Only the `parse_32` fast-path results for ASCII strings of length 0 to 9 are proved, in the stubbed table above. | The parsing arguments below, `parse_grammar_shapes_and_rejected_classes`, `parse_coefficient_exponent_sign_and_range_classes`, `parse_unbounded_digits_and_exponent_rejection`, `parse_long_nonzero_significands_in_range`, the grammar fuzzers and `decimal32_exhaustive_format_parse_round_trip`. |
| Composition of multiplication, division, quantize and narrowing with public dispatch | The public Kani route harnesses check calls and result handling with stubs. For multiplication, `kernel::proofs::mul_fast_path_*` check that `mul` returns the modeled exact product in range at the preferred exponent or forwards the result of `mul_general` called within its precondition. `verus_model::lemma_exact_rounded` proves that an exact in-range value at the preference satisfies the same `rounded` contract as `mul_general`. That contract is symmetric in the operands. The limb arithmetic argument for `exact_product` and the connection between the Kani results and the Verus contracts for `mul_general`, `div`, `quantize` and `types::narrow` remain outside a combined machine proof. | The integer arguments below, the multiplication, division, quantize and narrowing boundary tests, and the independent BigInt differentials. |
| `round_to_multiple_general`: finite canonical value and positive finite canonical step of the same width, both directions | General division and remainder, representability, and overflow classification, including agreement of the unit-step path with the general path and the use of the Verus-proved overflow helpers `is_largest_finite` and `exceeds_max`. The scaled remainder and divisibility helpers themselves are proved by Verus above. The hard point is symbolic wide division by an arbitrary step; a unit-step or selected-exponent proof does not cover arbitrary positive steps. | The multiple-rounding argument below, `multiple_coefficient_exponent_sign_and_step_cohort_classes`, boundary/error tests, and independent rational floor/ceiling followed by exact fitting. |
| `display::fmt` (the finite branch of public formatting): every finite canonical value of each width, every width, fill, alignment and flag, and every writer | The digits, decimal point and zeros of the plain and stripped strings, the padding, and the propagation of every writer error. | The plain notation formatting argument below, `format_all_coefficient_exponent_sign_classes_and_extreme_lengths`, `format_flags_precision_ignored_and_debug_equals_display`, `format_writer_errors_propagate_on_direct_and_padded_paths`, the format/parse differentials and `decimal32_exhaustive_format_parse_round_trip`. |
| `trim_fraction_zeros` and `strip_trailing_zeros`: every canonical value of each width | Public class dispatch, zero exponent selection, the fractional/exponent cap, the bounded removal loop, result encoding, and their composition have no direct machine proof. The division helpers are proved over the full coefficient domains, but that does not prove their unverified callers. | The bounded trailing-zero argument below, independent-reference boundary/cohort and seeded tests, signed-special tests, bitwise idempotence/composition, formatting/key/hash/serde checks, and the new Decimal32 exhaustive check. Recorded execution and its scope are distinguished above. |
| `Hash` of `OrderedDecimal`: every canonical value of each width | That `Hash` gives equal values, including cohort members, both zero signs and values of different widths, the same hasher input. The public storage harnesses prove the finite `class` fields and Verus proves finite `canonical`. Their composition remains outside a combined machine proof. | The canonical hashing argument below, `decimal128_construction_paths_store_small_form`, `cohort_hashes_cross_width_and_zero_signs`, and `ordered_decimal_hash_inputs_separate_keys_across_widths`. |

A direct-code result in this document names the actual harness, its exact
input domain and checked property, the pinned tool version, and the
reproduction command. A domain split into parts needs an argument that the
union of the parts is the original domain, and a stubbed helper needs a
separate direct proof of the replaced helper on every input the caller can
pass. Successful samples and model-level lemmas are kept separate from
direct-code results.

## Integer obligations

### Decimal digit count

Domain: every `u128`, including zero (whose digit count is zero). For bit width
`b`, put `t = floor(1233*b/4096)`. For each of the 129 possible widths,
`digits_matches_native_at_every_bit_width_endpoint` checks both endpoints
against integer logarithms, establishing `t <= digits(x) <= t+1` on that whole
interval by monotonicity. Also `t <= 38`. The only possible decimal transition
is therefore `10^t`, so `t + [x >= 10^t]` is exact. The power-table index is
bounded by 38; the product `128*1233` fits `u32`.
`digits_matches_native_at_every_decimal_boundary` checks every power boundary.

### Division by a power of ten

Domain: `0 <= x < 2^127`, every `u32` power `k`. Power zero is identity;
`k >= 39` gives quotient zero and remainder `x`, since `x < 10^39`.
For `1 <= k <= 38`, let `d=10^k`, `L=bit_width(d)`, `s=127+L`,
`m=ceil(2^s/d)`, and `e=m*d-2^s`. Compile-time table construction and verification
establish `m < 2^128`, `0 <= e < d`, and `post=L-1 <= 126`, by reconstructing
`m*d` with exact 64-bit limb products. Since `d` is not a power of two,
`2^(L-1) < d < 2^L`. Then

```text
0 <= x*e/(d*2^s) < 1/d
x*m/2^s = x/d + x*e/(d*2^s)
```

The fractional part of `x/d` is at most `(d-1)/d`, hence the integer quotient
is unchanged. Taking the high half of the exact 256-bit product and shifting
by `L-1` computes this quotient. Thus `q*d <= x`, and the product and remainder
subtraction cannot overflow or underflow.
`div_rem_matches_native_at_boundaries_and_multiples` checks every `k` at
endpoints and the neighbors of the first 100,000 multiples of `10^k` that lie
below `2^127`;
`div_rem_matches_native_for_fixed_seed_random_inputs` adds one million inputs
per power. `div_rem_handles_zero_and_large_exponents` checks the other branches.
The optional `reciprocal_128_k01` through `reciprocal_128_k38` and
`high_half_then_shift_128_*` obligations machine-check the integer model
with production constants; their trust boundary is stated above.

### Removing trailing zeros

Domain: `0 <= c < 2^127`. Zero returns `(0,0)`. Odd inputs return `(c,0)`
because no odd integer is divisible by ten. Other nonzero inputs have at most
38 trailing zeros. Greedy exact division at powers `32,16,8,4,2,1` recovers the
binary expansion of that count: after each decision, the remaining count is
smaller than the power just considered. Each division decreases the input,
preserving the division premise. The total removed count is at most 38.
`strip_trailing_zeros_matches_naive_for_every_power` checks all possible counts
and odd/even coefficients on decimal and integer boundaries, including both
sides of `10^16`, plus 1,000 fixed-seed random multiples per power.

### 64-bit digit count, division and stripping

Digit count: domain every `u64`. For bit width `b<=64`, `t=floor(1233*b/4096)<=19`.
`digits_64_matches_native_at_every_bit_width_endpoint_and_decimal_boundary`
checks both endpoints of all 65 widths against integer logarithms, so
`t<=digits(x)<=t+1` on each width interval; the only possible transition is
`10^t`, and `t+[x>=10^t]` is exact. The 20-entry power table holds
`10^0..10^19<2^64`; its index is at most 19. The same test checks every power
boundary.

Division: domain `0<=x<2^63`, every `u32` power `k`. Power zero is identity;
`k>=20` gives quotient zero and remainder `x`, since `x<2^63<10^20`. For
`1<=k<=19`, let `d=10^k`, `L=bit_width(d)<=64`, `s=63+L`, `m=ceil(2^s/d)`,
and `e=m*d-2^s`. Compile-time table construction and verification establish
`m<2^64`, `0<=e<d`, and `post=L-1<=63` from the exact 128-bit product `m*d`.
Since `d` is not a power of two, `2^(L-1)<d<2^L`, so `x*e<2^63*2^L=2^s` and

```text
0 <= x*e/(d*2^s) < 1/d
x*m/2^s = x/d + x*e/(d*2^s)
```

The fractional part of `x/d` is at most `(d-1)/d`, hence the integer quotient
is unchanged. The high word of the 128-bit product `x*m` is
`floor(x*m/2^64)`; shifting it by `post` gives `floor(x*m/2^s)`. Thus
`q*d<=x`, and the remainder subtraction cannot underflow.
`div_rem_64_matches_native_at_boundaries_and_multiples` checks every `k` at
endpoints, `2*10^16-1`, and the neighbors of the first 100,000 multiples of
`10^k` that lie below `2^63`;
`div_rem_64_matches_native_for_fixed_seed_random_inputs` adds one million
inputs per power; `div_rem_64_handles_zero_and_large_exponents` checks the
other branches. The optional `reciprocal_64_k01` through
`reciprocal_64_k19` and `high_half_then_shift_64_*` obligations check the
integer model with current production constants under the trust boundary
stated above.

Stripping: domain `0<=c<10^16`. Zero returns `(0,0)`. Odd inputs return `(c,0)`
because no odd integer is divisible by ten. Other nonzero inputs have at
most 15 trailing zeros. Greedy exact division by the constants `10^8,10^4,10^2,10`
recovers the binary expansion of that count; each accepted division
decreases the input, and native division by a nonzero constant is exact.
`strip_trailing_zeros_64_matches_naive_for_every_count` checks every count
0..15 with boundary, fixed and 1,000 random units against repeated division by
ten.

### Bounded trailing-zero value transformations

Domain: every canonical finite value of each format, with magnitude
`0<=c<10^P`, `qmin<=q<=qmax`, and either sign. Infinity and NaN dispatch is
separate, as described above. The limits in this paragraph are mathematical
integers: `L=max(-q,0)` for `trim_fraction_zeros` and `L=qmax-q` for
`strip_trailing_zeros`. Both are nonnegative, and every intermediate exponent
calculation is bounded by the supported range: `-q` is at most 6176 and
`qmax-q` at most 12287, far inside `i32`.

For `c=0`, the result exponent is respectively `max(q,0)` or zero. Both are
in range and keep the sign. This branch is required: zero has no largest
finite count of decimal trailing zeros. For nonzero `c`, let the input be
`(c0,q0)` and let `r` count accepted divisions. The loop invariant is

```text
c0 = c * 10^r, c > 0, q = q0+r, 0 <= r <= L.
```

Each step divides by ten exactly when the remainder is zero and the exponent
cap allows a step. The division result `d` is positive and smaller than `c`,
and `c=10*d`, so replacing `(c,q,r)` with `(d,q+1,r+1)` preserves the
invariant. A nonzero coefficient below `10^P` has at most `P-1` trailing
zeros. The loop therefore terminates after at most 6, 15, or 33 accepted
steps, and returns `r=min(v10(c0),L)`; it may test one final nonzero remainder.
The coefficient only decreases. The new exponent is no lower than `qmin`
and no greater than `qmax`; for the fractional method it cannot cross zero
from below, and an already nonnegative exponent is unchanged. Encoding the
result is therefore canonical without fitting or rounding.

Decimal32 and Decimal64 coefficients fit exactly in `u64`, since
`c<10^16<2^63`; every call to `div_rem_pow10_64(c,1)` meets its proved domain.
Their extra limit from the binary trailing-zero count is safe because
`10^r | c` implies `2^r | c`, so `v10(c)<=v2(c)`. At a binary-count limit
below the exponent cap, no decimal factor of ten can remain. Decimal128 uses
the simple one-digit loop and `div_rem_pow10(c,1)`; `c<10^34<2^127` holds at
entry and after every step. The existing uncapped
`strip_trailing_zeros_64` removes zeros in 8/4/2/1-digit chunks, so substituting
it alone would not implement the bounded removal loop. No new kernel helper
or trusted arithmetic specification is needed.

The invariant proves exact value and sign preservation for every loop
iteration, not just the tested representatives. When a nonzero fractional
result stops, its exponent is nonnegative or its coefficient is not divisible
by ten. When a nonzero coefficient-stripped result stops, its exponent is
`qmax` or its coefficient is not divisible by ten. These are fixed points for
the same operation. The second result is also a fixed point for the first;
performing the first operation before the second consumes part of the same
removable decimal factor. The explicit zero rules and one-time NaN quieting
are fixed points too. Thus both operations are bitwise idempotent, and both
mixed compositions have the bits of `strip_trailing_zeros` alone.

Removing coefficient zeros only moves the decimal point within the same
exact decimal value. The fractional method removes precisely the suffix the
existing `stripped()` adapter omits. Additional integer zeros removed by the
coefficient method are restored by positive-exponent plain formatting, so
both results have that same text. Signed-zero and special formatting agree
with the explicit rules above. Numeric keys and hashes are preserved because
`OrderedDecimal` already identifies finite cohorts, zero signs, and all NaNs;
NaN numeric comparison remains unordered. Raw bits, component accessors,
`total_cmp` cohort distinctions, and later arithmetic preferences need not
remain unchanged.

### Fitting a coefficient

Domain: `c < 2^127`, an `i64` exponent and preferred exponent, a supported
layout, and either no rounding direction or one of the two directed modes.
The represented magnitude is `(c+f)*10^e`, where `f=0` without sticky and
`0 < f < 1` with sticky. Sticky requires `c >= 10^(P-1)` for the result
precision. Width conversion always supplies `f=0`.

Let `n=digits(c)` and `k=max(n-P,0,qmin-e)`. Exponent arithmetic uses `i128`,
so subtraction of any two `i64` values and addition of at most 32 digit shifts
cannot overflow. The new exponent `e+k` is at least `qmin`. Division uses
`min(k,39)`, which preserves quotient and remainder for every larger `k`.
Its input is the original bounded coefficient. The quotient has at most `P`
digits. The discarded part is nonzero exactly when remainder or sticky is
nonzero: the sticky premise prevents a hidden fraction from being an exact
result at a finer representable exponent.

For exact zero, clamp the preferred exponent to the target interval and keep
the sign. For exact nonzero, multiply by at most
`10^min(e'-clamp(pref), P-digits(q))` when this shift is positive. This preserves
the value, keeps the coefficient below `10^P`, and selects the closest
representable exponent to the preference, for the producer premise
`pref <= e` (arbitrary preferences are also admitted for zero). Clamp both
ends before shifting, so an exact subnormal cannot move below `qmin`.
Insufficient digit headroom to reach `qmax` means overflow.

For an inexact input, digit reduction gives a full-precision quotient unless
underflow fixes the exponent at `qmin`. With no direction, `e'>qmax`, or
`e'=qmax` and quotient at least `10^P-1`, means the original magnitude exceeds
the maximum: report `Overflow` before `Inexact`. Otherwise report `Inexact`.
With a direction, increase magnitude exactly for positive ceiling or negative
floor. The increment is at most `10^P`; equality becomes
`10^(P-1)` at exponent `e'+1`. Testing the final exponent against `qmax` is
therefore equivalent to testing the directed, unbounded-exponent rounded
value against the finite maximum. The final coefficient is below `10^P` and
the exponent is in range before encoding. Rounding to zero preserves the sign.

`fit_full_integer_domain_boundaries_and_sticky_rational_oracle` checks all
coefficient digit lengths, the upper integer bound, reduction/underflow
boundaries, and three exact rational tails for each sticky case against the
arbitrary-precision oracle. All tails in `(0,1)` have the same remainder-zero
classification and directed result by the inequalities above.
`fit_preferred_exponent_clamps_and_extreme_i64_exponents` checks exponent
extremes, zero preferences, precision headroom, and exact underflow recovery.

The existing cross-width BigInt tests exercise public narrow dispatch, but
there is no dedicated test for every narrow-only boundary (`distance<=18`,
`high<10^(18-distance)`, trailing-zero retry, and fallback handoff). Do not
interpret the general boundary tests in the obligations table as such a
dedicated suite; the narrow finite-domain argument relies on its Verus proof.

### Bounded exact sum

Domain: canonical finite operands with `abs(gap)<=4`, for every result width.
Decoded exponents are in `[-6176,6111]`, so their signed difference fits
`i32`. The same admission check runs before coefficient conversion and
sign application for all widths. Larger gaps return `None` and use the
general kernel. There is no coefficient bit-width admission guard.

Each coefficient is below `10^34` and converts exactly to `i128`; the second
sign is flipped for subtraction. For result precision below 34 and a nonzero
gap, both signed coefficients are multiplied by 64-bit table powers
`10^max(gap,0)` and `10^max(-gap,0)`. One power is one and both indices are at
most four. Precision 34 scales only the coefficient at the larger exponent.
Equal exponents add the signed coefficients directly.

The four-exponent window bounds the signed sum magnitude by
`(10^34-1)*10001 < 2^127`, checked at compile time. `lemma_add_fast_scale`
and `lemma_add_sum_bound` establish the scaled-product and sum bounds.
The direct Verus proof of `kernel::add_sub` covers this admitted domain for
every result width, effective sign and rounding mode. Conversion, negation,
multiplication, addition and unsigned absolute value are exact on that domain.

A fast result is returned only when `InRange::checked` accepts its magnitude
and minimum operand exponent. This preferred-exponent result needs no
precision reduction or underflow. A negative sum is negative; a zero keeps
the common effective sign when the signs agree, and otherwise is negative
exactly toward negative. Admission is sufficient, not necessary: an exact
representable result can fall outside the window or require a cohort shift.
Those cases use the general kernel. For example, `1e0+100000e-38` is outside
the window but has the exact result `(10^33+1)e-33`.

For two nonzero operands, an accepted sum has magnitude below `10^34`.
The unscaled coefficient is also below `10^34`, so the scaled coefficient
is below `2*10^34<10^35`. The general algorithm's exact alignment guard
therefore succeeds, and its magnitude/sign operations give the same sum.
Its zero branches represent the same integer, sign and preference. Since
the result fits at its preference, `fit` gives the same fields.

The fast kernel returns `Option`; only `Some` carries its rounded-result
contract. Public dispatch uses the same flow for all result widths and
rounding modes: classify special operands, unpack finite operands, try
`kernel::add_sub`, immediately encode and return a fast result, otherwise
call the selected general kernel. `add_sub_general` chooses the narrow
implementation only for a W32/W64 result with both inputs narrow, and the
wide implementation otherwise. Special handling and overflow mapping are
cold; the ordinary finite fallback is not a single cold slow wrapper.
The public dispatch itself remains outside the formal proof boundary.

`addsub_equal_exponent_exact_path_boundaries` and
`addsub_near_exponent_exact_path_boundaries` cross all 27 width combinations,
both operations, sign pairs and three modes. The historically named
`addsub_decimal128_bit_width_alignment_boundaries` remains a valid BigInt
oracle test over coefficient and gap boundaries, but does not establish a
bit-width guard in the current implementation. It and the precision/exponent
tests cover gaps `0..=38`, both operand orders, signs, cancellation, sums
around `10^34`, and extreme exponents across fast and general paths. The
large-gap cohort-reduction test retains the counterexample above.

### Exact addition and subtraction

Domain: two canonical finite operands, independently chosen widths, any result
width, and all three modes. Decoding establishes coefficients below `10^34`
and exponents in `[-6176,6111]`. Subtraction first flips the second sign.
The preferred exponent is always the minimum of the original exponents.
Both-zero inputs retain a shared effective sign; differing signs produce
negative zero only toward negative. One-zero inputs preserve the nonzero
operand's effective sign and exact coefficient. All zero exponents and
one-zero preferences pass through `fit`.

For nonzero inputs, order exponents `qa >= qb`, set `d=qa-qb` (`0..=12287`),
and `n=digits(A)` (`1..=34`). The guard `n+d <= 37` implies `d <= 36` and
`A*10^d < 10^37`. Thus addition is below `10^37+10^34 < 2^123 < 2^127`.
Magnitude comparison before subtraction prevents unsigned underflow and
selects the correct sign. Equal magnitudes give negative zero only toward
negative. `Wide` is exact at `qb`, with `pref <= qb`, so every result is
rounded only by `fit`. The guarded power index is at most 36.

When the guard fails, trailing-zero stripping receives `B < 10^34 < 2^127`.
Its count is at most 33. Remove only `z=min(zeros,d)`; use the fully stripped
coefficient when possible, otherwise exact reciprocal division by `10^z`
with the same bounded input. This branch has `z=d<zeros<=33`, so no fraction
is discarded. Replacing `B,qb,d` by `B',qb+z,d-z` preserves both the value
and `pref <= qb'`. Retry the same exact guard. Stripping is outside the
common exact path; no 128-bit native division is required.

### Compressed addition and subtraction

Premises: the retry still has `n+d' >= 38`. Since `n<=34`, `d'>=4`.
Had stripping stopped at `d`, the retry would have `d'=0`, a contradiction;
therefore all trailing zeros were removed and `10` does not divide `B'`.
Set `e=35-n` (`1..=34`) and `g=d'-e >= 3`. Reciprocal division receives
`B'<10^34<2^127` and returns `B'=s_hi*10^g+s_lo`, including `g>=39`.
Then `s_hi<10^31` and `0<s_lo<10^g`. Also
`10^34 <= A*10^e < 10^35`; the power index is at most 34.

```text
same sign:     H = A*10^e + s_hi,     f = s_lo/10^g
opposite sign: H = A*10^e - s_hi - 1, f = 1-s_lo/10^g
magnitude = (H+f)*10^(qb'+g),         0 < f < 1
10^34-10^31 <= H < 10^36 < 2^127
```

The aligned dominant magnitude is at least `10^37`, while `B'<10^34`, so
its sign is the result sign. The exact aligned integer has at least 37
significant digits and a nonzero units digit; it cannot be represented by
any supported precision. The bound `H>=10^33>=10^(P-1)` for `P=7,16,34`
establishes the sticky premise. The `fit` exponent `qb'+g` is at least the
unchanged preference. Thus any positive fractional tail gives the same
directed result, error classification, and cohort, without losing an exact
case. Branch guards and the finite digit/count ranges above establish all
multiplication, subtraction, reciprocal-division, and `fit` premises.

`addsub_exact_compression_boundary_and_trailing_zeros` enumerates `n` in
every source precision and every possible trailing-zero count of `B`, with
`n+d=37/38` both before and after stripping, in both operand orders. The
coefficient/gap tests also cover nonunit leading digits and both signs.

### Exact product

Domain: canonical finite operands of any two widths and a result of any width,
exact mode or either direction. Decoding each operand at its own width
establishes `0<=a,b<10^34<2^113` and source exponents in `[-6176,6111]`. The
preferred exponent `pref=qa+qb` lies in `[-12352,12222]`, so its `i64` sum is
exact. The sign is `sa XOR sb` for every input, including zero products.

Fast path. The kernel first swaps the operands so that `a<2^64` whenever
either coefficient is below `2^64`; multiplication commutes, so the swap does
not change the product. If after the swap `a<2^64`, the cast of `a` to `u64`
is exact, and `b<2^113` splits as `b=b1*2^64+b0` with `b0<2^64` and
`b1<2^49`. Two `u64` carrying multiplications compute
`a*b0=low+carry*2^64` and `a*b1+carry=middle+high*2^64` exactly, so
`a*b=high*2^128+middle*2^64+low`. The path continues only for `high=0`; then
`middle*2^64+low` joins disjoint limbs into the exact `u128` product. The
checked constructor accepts it only when the product is below `10^P` and
`pref` lies in `[qmin,qmax]` of the result width; that value is the exact
product at its preferred exponent, which is the result `fit` returns for an
exact coefficient already at its preferred exponent. Every other input,
including `a>=2^64` after the swap, `high!=0`, a product of more than `P` digits,
and an out-of-range `pref`, reaches the general path, which computes the same
product from the original coefficients.

General path. A zero coefficient returns signed zero at `pref` through `fit`.
Otherwise split each coefficient at `10^17`: `a=a1*10^17+a0`,
`b=b1*10^17+b0`, every limb below `10^17<2^57`. Then
`p00=a0*b0<10^34`, `p11=a1*b1<10^34` and `p01=a0*b1+a1*b0<2*10^34`. Euclidean
division gives `p00=c0*10^17+l0` and `p01+c0=c1*10^17+l1` with
`p01+c0<2*10^34+10^17<2^127`. Put `H=p11+c1` and `R=l1*10^17+l0<10^34`.
Then `a*b=H*10^34+R` exactly, and `H<10^34` because `a*b<10^68`.

- `H=0`: the product is `R<10^34<2^127`, exact at `pref` with no tail.
- `H>0`: let `sh=digits(H)-1`, in `0..=33`. Euclidean division gives
  `R=T*10^sh+S` with `T<10^(34-sh)` and `S<10^sh`. The coefficient
  `H*10^(34-sh)+T` lies in `[10^34,10^35)` because
  `10^sh<=H<10^(sh+1)`, and its exponent is `pref+sh>=pref`. The discarded
  value `S*10^(pref)` is below one unit of that exponent; the sticky flag
  records `S!=0`.

The coefficient is at least `10^34>=10^(P-1)` for every result precision, so
the sticky premise of `fit` holds: any discarded tail lies strictly inside one
grid step of every exponent `fit` can select, and one directed rounding at the
selected exponent is the correctly rounded result. With `S=0` the value is the
exact product, so exact mode returns it or the `Inexact`/`Overflow` error that
`fit` assigns from the exact magnitude. Every power index is at most `34`.
Verus proves `kernel::mul_general` over the domain stated above. The
`mul_fast_path_*` Kani harnesses check the fast path with `mul_general` stubbed.

Tests. `mul_exact_product_capacity_widening_and_exponent_boundaries` checks
coefficients at and around `2^64`, at and around the `2^64` carry boundary of
each small factor, at and around `10^34/a` for small factors, high limb zero
and nonzero, and products at and around `2^128`, in both operand orders, for
all nine width pairs, all three result widths and exponent sums at each result
range end. `mul_limb_boundaries_operand_order_and_every_reachable_shift`
crosses limb values `0,1,9,5*10^16,10^17-1` in both limbs of both operands,
each maximum coefficient, `2^64-1/2^64/2^64+1`, and every product digit count
`34..=68`, so every `sh` in `0..=33` and both `H=0` and `H>0` are reached; the
general path is also reached for small products by choosing `pref` outside
the result range. The digit-count and Euclidean proofs above extend these
classes to every coefficient in each interval.

### Division

Domain: canonical finite operands of any two widths and a result of any width,
exact mode or either direction. Decoding each operand at its own width
establishes `0<=a,b<10^34` and source exponents in `[-6176,6111]`. The
preferred exponent `pref=qa-qb` lies in `[-12287,12287]`, so its `i64`
difference is exact. The sign is `sa XOR sb` for every input, including zero
quotients.

Zeros. The public methods test the finite divisor before calling the kernel:
zero divided by zero returns `NAN`, and a nonzero dividend divided by zero
returns the infinity with XOR sign, for either signed zero and every mode.
The finite kernel has its own `InvalidInput`/`DivisionByZero` guards, but
public division does not reach them. A zero dividend with a nonzero divisor
gives zero at `pref` through `fit`, which clamps the exponent to the result
range.

Scale. Otherwise `a,b>0`. Put `da=digits(a)` and `db=digits(b)`, both in
`1..=34`, and `k=max(P+db-da,0)<=P+33<=67`. The exact quotient is
`(a*10^k/b)*10^(pref-k)`; put `Q=floor(a*10^k/b)` and `R=(a*10^k) mod b`.

- `k>0`: `k=P+db-da`. From `10^(da-1)<=a<10^da` and `10^(db-1)<=b<10^db`,
  `10^(P+db-1)<=a*10^k<10^(P+db)`, so `10^(P-1)<a*10^k/b<10^(P+1)`.
- `k=0`: `da>=P+db`, so `a/b>10^(da-1)/10^db>=10^(P-1)` and `a/b<10^34`.

In both cases `10^(P-1)<=Q<10^35<2^127` and `a*10^k<b*10^35`, which with
`a<10^34` and `0<b<10^34` is the precondition of `div_rem_scaled`.

Scaled long division. `div_rem_scaled` starts from `q=floor(a/b)` and
`r=a-q*b`. If both operands are at most `u64::MAX`, their casts are exact,
the divisor stays nonzero, and native-width division gives the same quotient.
For either width, Euclidean division gives `0<=q*b<=a` and
`a-q*b=a mod b`, so the product and subtraction cannot overflow or underflow.
The same argument replaces a separate remainder division at every step.

If `r=0` or `k=0`, it returns `(q,r,0)` immediately. Otherwise it appends
`c<=38-db` digits per step, with `4<=38-db<=37`. Each step keeps
`q*b+r=a*10^j` and `r<b`, where `j` counts the digits done:
`r*10^c<10^(db+38-db)=10^38<2^128`, and the new quotient is at most
`floor(a*10^k/b)<10^35`. The loop also stops on `r=0`. At termination,
`used=j<=k`, Euclidean uniqueness gives `q=floor(a*10^used/b)` and
`r=(a*10^used) mod b`; if `r!=0`, then `used=k`. Verus proves these
properties for every input in the domain of its row above.

Exact quotient. When `r=0`, `q*10^(pref-used)` is the exact quotient and
`0<q<=Q<10^35<2^127`. There is no sticky lower bound on an exact coefficient.
If `used=0`, this representation already has exponent `pref`. Passing it
directly to `fit` with preference `pref` preserves the value and chooses the
closest representable cohort exponent: any increase in exponent is forced
by precision or the lower exponent bound; a higher-than-range preference
can only be approached by decreasing the exponent subject to precision.
Trailing zeros in `q` do not change this argument. When the exact quotient
has no representation in the result format, because it needs more than `P`
digits or an exponent below `qmin`, `fit` rounds that exact magnitude: it
returns the directed result with a direction and `Inexact` without one.
`Overflow` follows the rule of the `fit` row.

Otherwise stripping receives `q<2^127` and returns `q=s*10^z` with `s` not a
multiple of ten and `z<=38`, so `s*10^(pref-used+z)` is the exact quotient,
and every exponent stays within `[-12354,12325]`. Since `s` has no trailing
zero, `e=pref-used+z` is the greatest exponent of its cohort. If `pref>=e`,
every cohort exponent is at most `min(e,qmax)`, which is at most
`clamp(e,qmin,qmax)<=clamp(pref,qmin,qmax)`, so the closest exponent to either
clamped preference is the greatest representable one. The kernel therefore
passes `min(pref,e)` as the preference, which satisfies the `fit`
precondition `pref<=e`. When the exact quotient is representable, `fit`
returns it at the exponent closest to `clamp(pref,qmin,qmax)`. When it is not,
`fit` rounds the exact magnitude as in the `used=0` case.

Inexact quotient. When `r!=0`, `used=k`, `q=Q` and `r=R`, so the true magnitude lies strictly between
`Q*10^(pref-k)` and `(Q+1)*10^(pref-k)`, which is the sticky premise of
`fit`; `Q>=10^(P-1)` holds for every result precision. The preference
`min(pref,pref-k)=pref-k` meets the `fit` precondition; an inexact result
takes the least exponent regardless. One directed rounding at the selected
exponent is therefore the correctly rounded quotient, and with no direction
the result is `Inexact`, or `Overflow` when the exact magnitude exceeds the
largest finite value. Verus proves `kernel::div` over the domain stated
above, including the scale, the early-termination quotient bounds and the
transfer from the working preference to the original preference.

Tests. `div_early_exact_and_native_width_boundaries` checks immediate exact
quotients with and without trailing zeros, exact fractions requiring exponents
below the preference, early termination after scaling, both sides of the
`u64::MAX` cast boundary, and exact quotients and remainder neighbors at
`10^(P-1)` and `10^P` for P = 7 and 16 and at `10^33`; the candidates at
`10^34` exceed the coefficient range and are skipped. It crosses every admissible operand width pair, all
result widths, modes, signs, and exponent transitions against BigInt fractions.
`div_generated_cancelled_denominators_at_chunk_boundaries` adds reduced
denominators whose factors of two or five terminate immediately before, at,
or after chunk boundaries, together with neighboring nonterminating
numerators. `div_generated_immediate_exact_precision_and_cohort_edges`
adds exact integer quotients and remainder neighbors across precision,
trailing-zero, and native-width boundaries. Both compare the complete result
class, sign, coefficient and exponent, or exact error, with the independent
BigInt fraction reference over every admissible width combination, all signs,
all three modes, and exponent transitions.
`div_scale_paths_terminating_quotients_and_precision_carry` checks
divisors of every digit length 1..34, so every chunk limit 4..37, with
one-digit dividends for the largest scale `P+33`, 34-digit dividends for
`k=0` at precisions 7 and 16, powers of two through `2^112` and of five
through `5^48` for terminating quotients through and past each precision,
and each precision's maximum coefficient and neighbors for the precision
carry. `div_all_width_pairs_coefficient_exponent_sign_classes` crosses the
coefficient classes of all nine width pairs with exponent differences at the
operand, result, overflow and underflow transitions. The digit-count,
long-division and `fit` proofs extend these classes to every coefficient in
each interval.

### Quantize

Domain: canonical finite input of precision `P=7,16,34`, target `q: i32`,
and an explicit direction. Reject `q` outside `[qmin,qmax]` before arithmetic;
all remaining exponent differences have magnitude at most 12287. Zero keeps
its sign and receives exactly `q`, without computing a power.

For `e>=q` and nonzero `c`, let `s=e-q`. The digit guard
`digits(c)+s<=P` is equivalent to `c*10^s<10^P`. It establishes
`s<=P-1<=33` before the power lookup and multiplication. Failing the guard
returns `InvalidInput`, the IEEE 754-2019 invalid operation, even if another
cohort would represent the value: the quantize result must have exactly
exponent `q`. No branch returns `Overflow`.
For `e<q`, reciprocal division receives `c<10^P<2^127` and `k=q-e>=1`.
It includes gaps above 38, returning `(0,c)` there. A nonzero remainder
increments magnitude only for positive ceiling or negative floor. Since
`floor(c/10^k)<=floor((10^P-1)/10)`, the incremented quotient is strictly
below `10^P`; a precision carry is impossible. The original sign, including
zero, and checked exponent `q` establish the encoder premises directly.
Verus verifies `kernel::quantize` against `verus_model::quantized` over the
domain stated above. The class tests enumerate precision headroom,
exact/nonzero remainder, both increment choices, exponent ends, and all
out-of-range target categories.

### Sign operations

Negation, `abs`, `copysign` and the sign tests use only the sign bit, the
highest bit of the encoding in every format (IEEE 754-2019 3.5.2). Negation
flips it, `abs` clears it, `copysign` replaces it with the sign bit of the
other operand, and the sign tests read it. The combination field and trailing
significand are copied unchanged. Finite results retain their canonical
coefficient and exponent, including zeros, and Decimal128 retains the small
coefficient form. Infinities and NaNs also preserve their bits other than the
sign. The `sign_operations_*` Kani harnesses check the returned bits and sign
predicates for every encoding accepted by `from_bits` of each width.

### Rounding to a multiple

Domain: canonical finite value `x=c_x*10^q_x` and step `s=c_s*10^q_s` of the
same width `P=7,16,34`, and an explicit direction. Test zero before sign, so
either signed zero step returns `DivisionByZero`; any negative nonzero step is
`InvalidInput`. Then `s>0`, and the result is `I*s`, where `I` is the integer
nearest to `x/s` in the requested direction. Because `s>0`, `x/s` has the sign
of `x`; the magnitude of `I` rounds up exactly for positive ceiling and
negative floor and down otherwise. The preferred exponent is `q_s`. A zero
result keeps the sign of `x`. The exact multiple is returned, or `Overflow`
when its magnitude exceeds the largest finite value, or `Inexact` when it is
below that and needs more than `P` significant digits at every exponent.

#### Unit steps for precisions 7 and 16

The kernel takes this path for `P<=16` when the stripped step coefficient is
`u=1` or `u=5`. Decode establishes `c_x,c_s<10^P<=10^16<2^64` and source
exponents within `[-398,369]`; both coefficients convert to `u64` exactly.
64-bit stripping receives `c_s<10^16`; the removed count `z<=P-1<=15` gives
`e_s=q_s+z` in `[-398,384]`.

Put `N=c_x*(2 if u=5 else 1)` and `E=q_x-e_s-[u=5]`. Then
`x/s = N*10^E` exactly. All exponent arithmetic fits `i32`
(`-783<=E<=767`), and `N<2*10^16<2^63`.

- `E>=0`: the quotient is an integer, so the result is `x`;
  keep `(c,e)=(c_x,q_x)`. Here `q_x>=e_s+[u=5]>=q_s`.
- `E<0`: divide `N` by `10^(-E)` with the 64-bit division (`-E>=20` gives
  quotient zero, as `N<10^17`), incrementing the integer quotient `I` only for
  a nonzero remainder and positive ceiling or negative floor. This is the only
  rounding. The result is `u*I*10^e_s`; keep `(c,e)=(u*I,e_s)`. Here
  `e_s>=q_s`.

In the divided branch, `I<=c_x/10+1` for `u=1`; for `u=5`, `5*I<=c_x+4`,
because `I` is a directed endpoint of `2*c_x/10^(-E)` and the largest
remainder at divisor ten is eight. Larger divisors only decrease the upper
bound, and a zero numerator never increments. Thus `c<=c_x+4<10^P+4<2^64`.
The `u=1` branch stays below `10^P`; the only multiple of five in
`[10^P,10^P+4]` is `10^P`. That single carry becomes `(10^(P-1),e+1)`
exactly. Afterwards `c<10^P` and `e>=q_s` in every branch, the result is
exact, and no `Inexact` outcome exists on this path.

- `c=0`: return zero with the sign of `x` at exponent `q_s`, which is in range.
- `c>0` and `e>q_s`: shift by `s=min(e-q_s,P-digits(c))`; `digits(c)<=P`, so
  the saturating difference is exact. Then `c*10^s<10^P` and the exponent
  `max(q_s,e-(P-digits(c)))` is the representable exponent closest to the
  preferred exponent `q_s`.
- If the resulting exponent exceeds `qmax`, the shift was limited by
  precision, so `c>=10^(P-1)` and the magnitude is at least `10^(P+qmax)`,
  above the largest finite value: return `Overflow`.

These are the fields that `fit` produces for an exact coefficient at most
`10^P` with exponent at least the preferred exponent; the kernel computes them
directly in 64-bit arithmetic. The output satisfies the encoding premises
`c<10^P` and `qmin<=e<=qmax`. These bounds use only decoded ranges, the
checked unit, and the sign/exponent guards; the 64-bit digit, division, and
stripping obligations are established above.

#### General steps

Every other step, and every step for precision 34, takes this path. Decode
establishes `c_x,c_s<10^P<=10^34<2^113`, `c_s>0`, and exponents in
`[-6176,6111]`. The path builds an exact coefficient at an exponent no lower
than `q_s`, with no tail, and passes it to `fit` in exact mode with preferred
exponent `q_s`. `fit` then returns the representable value closest to that
exponent, or `Overflow` from the exact magnitude, or `Inexact`.

- `c_x=0`: zero with the sign of `x` at `q_s`.
- `q_x>=q_s`: let `d=q_x-q_s<=12287`. In units of `10^q_s`, `x=M=c_x*10^d`, an
  integer, and `s=c_s`.
  - `d>=113`: `scaled_is_multiple` decides only whether `M` is a multiple of
    `c_s`. Write `c_s=2^i*5^j*o` with `o` coprime to ten. `c_s<2^113` gives
    `i<=112` and `j<=48`, so `2^i*5^j` divides `10^d`, and `M` is a multiple
    of `c_s` exactly when `o` divides `c_x`. A multiple is passed to `fit`
    unchanged, as `c_x` at `q_x`. Otherwise the multiple in either direction is `M+-t` with `t` in
    `(0,c_s)`, whose trailing-zero count `z` is at most 33, so
    `digits(c_x)+d-z>38` and the failed-guard argument below applies without
    computing `t`: the result is `Inexact`, or `Overflow` when rounding up
    and `t>h*10^d`. Since `d>38`, this holds exactly when `h=0` and
    `q_x=qmax`, which `is_largest_finite` tests.
  - `d<113`: `scaled_rem` returns `r=M mod c_s`. If `digits(c_x)+d<=38`,
    `M<10^38<2^128` is computed directly. Otherwise the remainder is reduced
    in steps of at most `10^4`, each product `r*10^k<10^34*10^4` fits
    `u128`; modular reduction commutes with multiplication, so the result is
    exact.

  For `r=0`, `x` is already a multiple and is passed to `fit` unchanged. For
  `r>0`, the magnitude moves by `t=c_s-r` up or `t=r` down, both in
  `(0,c_s)`, so `M+t` or `M-t` is the nearest multiple in the requested
  direction and is nonnegative because `r<=M`. Let `z` be the trailing-zero
  count of `t`, capped at `d`; then the result is
  `(c_x*10^(d-z) +- t/10^z)*10^(q_s+z)` exactly.
  - Guard `digits(c_x)+d-z<=38`: `c_x*10^(d-z)<10^38` and the coefficient is
    below `10^38+10^34<2^127`, an exact `fit` input.
  - Guard fails: then `d-z>38-digits(c_x)>=4`, so `z<d` and `t/10^z` is not a
    multiple of ten while `c_x*10^(d-z)` is. The coefficient has no trailing
    zero and is at least `10^37-10^34>10^34`, so the multiple has more than
    `P` digits at every exponent and is not representable. Rounding down, its
    magnitude is at most `|x|`, so the result is `Inexact`. Rounding up, it
    exceeds the largest finite value `(10^P-1)*10^qmax` only if `q_x=qmax`
    (otherwise `d>=4` keeps `s<10^(P+qmax-4)` and `|x|+s` below it); with
    `h=10^P-1-c_x`, the condition is `t>h*10^d`. `exceeds_max` tests exactly
    this: `h=0` (`is_largest_finite`) exceeds for any `t>0`, and for `h>0`
    the bound `h*10^d>=10^d>t` holds when `d>38` or the product overflows
    `u128`, so only the checked product decides. The result is `Overflow`
    when the test holds and `Inexact` otherwise.
- `q_x<q_s`: let `g=q_s-q_x`. In units of `10^q_x`, `s=S=c_s*10^g`. If
  `digits(c_s)+g<=38`, `S<10^38` and `I=floor(c_x/S)`, incremented for a
  nonzero remainder when rounding up. Otherwise `S>=10^38>c_x`, so the
  quotient is `0` with nonzero remainder and `I=[up]`. In both cases
  `I<=c_x/S+1`, so `I*c_s<=c_x*c_s/S+c_s=c_x/10^g+c_s<2*10^34`, exact at
  exponent `q_s`; `S` may be smaller than `c_x`.

Every result has exponent at least `q_s`, so the `fit` precondition holds; a
zero coefficient keeps the sign of `x` at `q_s`. On a unit step `10^k` or
`5*10^k` the multiple is `x` cut at one digit position, or a carry to a power
of ten, so it never needs more digits than `x`; `Inexact` cannot occur there.

### Numeric comparison, equality and canonical hashing

Arithmetic, classification, comparison, equality and key hashing read finite
Decimal128 fields only after storage validation and special classification.
The large-coefficient BID form has its implicit bit at position 113, hence
coefficient at least `2^113>10^34-1`. A compile-time assertion checks this
inequality, so no finite canonical Decimal128 can have that form. Its
coefficient is exactly the low 113 bits, exponent the next 14 bits minus bias 6176,
and sign the highest bit. The mask and shift fields are disjoint; the
14-bit exponent narrows exactly to `i32` and bias subtraction fits `i32`.
Finite construction establishes canonical storage before this extraction;
external finite validation uses the general decoder. Special values
are handled before finite extraction. The extraction requires a finite
small-coefficient encoding with `c<10^34`: finite constructors take bits
accepted by the finite decoder or encode fields with `c<10^34` and
`qmin<=q<=qmax`; sign operations change only the sign bit of stored bits.
Decimal32 and Decimal64 comparison handle both finite coefficient forms.
`OrderedDecimal` hashing extracts finite Decimal128 fields with the same
canonical-BID extraction as comparison; smaller widths use general unpacking.
Both extract identical fields on this domain. Arithmetic uses this same
canonical extraction through the sealed operand implementation. Decimal128
encoding always uses the small form: its `InRange` coefficient is below
`10^34 < 2^113`, so the large-form branch is unreachable. The general decoder
continues to read both forms before rejecting non-canonical input.

Domain: two unpacked finite values of any supported widths. Let `P` be
the greater operand precision, one of 7, 16, 34, fixed at each call site.
Both coefficients are below `10^P`.

For `P=7`, equal exponents use the coefficients directly: equality requires
matching coefficients and equal signs or a zero coefficient, and ordering
compares the exactly signed i64 coefficients. For different exponents, clamp
`d=qa-qb` to `g` in `[-7,7]`, and align unsigned
coefficients as `A=a.c*10^max(g,0)` and `B=b.c*10^max(-g,0)`.
The original difference is in `[-191,191]`. Both products are below
`10^14<2^63`, so u64 multiplication, conversion to i64 and sign application
are exact. For `d>=7`, a zero `a.c` stays zero at either gap; a nonzero
`a.c` scales to at least `10^7>b.c` both before and after clamping.
For `d<=-7` the argument is symmetric; for smaller gaps alignment is
unchanged. Applying the signs and comparing i64 values therefore preserves
every numeric order, including signed zeros. Equality compares `A==B` and
requires equal signs or `A==0`. This is equivalent to the signed comparison
returning Equal. No same-width Decimal32 pair reaches a general comparison routine.
Canonical storage validation establishes `a.c,b.c<10^7`; comparison accepts
both finite coefficient forms.
Verus verifies `clamped_magnitudes_32` and the P=7 branches of `kernel::eq`
and `kernel::cmp` against the exact signed-integer specification.
`lemma_comparison_scale_32`, `lemma_comparison_dominance_32` and
`lemma_comparison_clamp_32` establish the scale and clamp bounds. The
ordering branch matches the three `Ordering` variants to reverse the result
after swapping operands. The W32 Kani harnesses independently check agreement with
`cmp_general`.

For `P=16`, equal exponents use direct coefficient equality with the same
sign/zero predicate, or exactly signed i64 coefficients for ordering. For
different exponents, clamp `d=qa-qb` to `g` in `[-16,16]` and use the same
alignment formulas `A` and `B`. The original difference is in `[-767,767]`.
Each coefficient and each power fit u64; widening both factors to u128 before
multiplication gives exact products below `10^32<2^107`. Conversion to i128
and sign application are exact. For `d>=16`, zero stays zero and a nonzero
`a.c` scales to at least `10^16>b.c`, before and after clamping; the negative
gap is symmetric. Equality and ordering therefore preserve every cohort,
sign and zero case. Decimal64 pairs and Decimal32/Decimal64 pairs compared
at W64 never reach the bounded window or general routines.
Verus directly verifies the actual `clamped_magnitudes_64`, `eq_64` and
`cmp_64` production functions over this entire domain. The mathematical
specification uses `m=min(qa,qb)` and the exact signed integers
`sign(a)*a.c*10^(qa-m)` and `sign(b)*b.c*10^(qb-m)`, without a bounded-integer
reference or a general-comparison assumption. `lemma_comparison_scale_64`
proves the power, widening-product and zero bounds;
`lemma_comparison_dominance_64` and `lemma_comparison_clamp_64` prove both
clamped dominance directions and the unchanged interior gaps;
`lemma_comparison_signs` transfers magnitude order and equality to signed
values, including both zero signs. The equal-exponent branches use exact
i128 coefficients directly. The generic W64 entry points dispatch directly
to these verified functions.
The two retained dominance harnesses independently check those entry points
on both clamped tails, including signs and zeros. The three aligned-numeric
Kani partitions are subsumed by the whole-domain Verus proof and are no
longer registered.

For `P=34`, `cmp_128` aligns signed i128 coefficients inline when
`|qa-qb|<=4`. It applies both signs before multiplying only the coefficient
at the larger exponent by `10^|qa-qb|`, then compares the signed integers.
All signs and zeros use this same path. Each product has magnitude below
`10^38<2^127`; conversion, negation and multiplication are exact.

Larger gaps call the non-inlined `cmp_wide_gap_128`; `cmp_general` remains
a Kani-only reference. The helper's contract covers the whole finite W128
domain, including signed zeros and every exponent gap. Effective negative
signs exclude zero. Different effective signs decide order immediately.
With equal effective signs, a zero coefficient compares by magnitude;
otherwise let `da=digits(a.c)` and `db=digits(b.c)`, each in `1..=34`.
At the common exponent `m=min(qa,qb)`,
`10^(qa-m+da-1) <= a.c*10^(qa-m) < 10^(qa-m+da)`, and likewise for `b`.
Different adjusted exponents `qa+da` and `qb+db` therefore decide magnitude
order. If they agree, `qa-qb=db-da` is in `[-33,33]`, and the single aligned
product is below `10^max(da,db)<=10^34`. Reverse magnitude order for a shared
effective negative sign. All exponent arithmetic fits i32.

Verus proves that both functions return the order of the exact signed
integers at `m`. `lemma_add_fast_scale` bounds the signed small-gap product,
and `lemma_add_signed_product` identifies the aligned signed integers.
`lemma_comparison_adjusted` proves the different-adjusted-exponent rule;
`lemma_comparison_align_128` proves the equal-adjusted-exponent gap and product
bounds. Verus checks the helper's full precondition at its call from
`cmp_128`. This includes every mixed-width pair compared at W128 and both
zero signs. The generic W128 entry point calls `cmp_128` directly.

Decimal32/Decimal64 identical bits give Equal unless they encode NaN,
which remains unordered, before finite unpacking. Identical finite Decimal128 encodings
use the equal-exponent signed-coefficient path.

`cmp_general` and `cmp_mag` remain compiled only for Kani reference checks.
Their source argument is unchanged: zeros and effective signs decide first;
order exponents so `qa>=qb`, and put `d=qa-qb`. If `digits(a.c)+d>35`, the
scaled nonzero magnitude exceeds `b.c<10^34`; otherwise `d<=34` and the exact
product is below `10^35<2^127`. Swap reversal and negative-sign reversal
preserve numeric order. This reference has no direct whole-domain numeric
machine proof and is not used by production ordering.

For Decimal32 and Decimal64, identical stored bits compare equal except for
NaNs, which compare unequal and unordered. Special operands are classified
before the finite equality routine, which covers all nine width pairs.
Pairs with `P=7/16` use the direct or clamped equality above; for `P=34` it
first uses the bound `|d|<=4`, multiplying unsigned coefficients to a common
exponent. The coefficient bound `c<10^34` and power bound `10^4` keep these unsigned
products below `10^38`. Equality then requires equal aligned coefficients and either
equal signs or a zero aligned coefficient. Both sign tests are boolean
operations without sign-dependent control flow. Positive powers preserve
the zero/nonzero classification. This predicate is necessary and sufficient
for numeric equality throughout the bounded domain.
Only `P=34` uses general equality. There `|d|>4`, so
the exponents differ, and a zero equals only another zero, independently of
sign and exponent. Nonzero opposite signs cannot be equal.
For same-sign nonzero operands let `d=qa-qb`, in `[-12287,12287]`, so
subtraction and negation fit `i32`. If `1<=d<=33`, equality is exactly
`A*10^d=B`; if `-33<=d<=-1`, it is exactly `B*10^(-d)=A`.
Every power-table index is within `1..=33`. Checked multiplication either
returns the exact product or detects that it exceeds `u128::MAX`, in which
case it cannot equal a coefficient below `10^34`. For `|d|>=34`, the aligned
nonzero coefficient is at least `10^34`, so equality is impossible.
Thus this predicate is equivalent to ordering returning Equal on its entire
domain, for every width combination, cohort and signed zero. Verus verifies
the P=34 branch of `kernel::eq` and the different-exponent helper
`eq_general`. `lemma_comparison_exact_signs` connects magnitude equality to
signed values, and `lemma_comparison_far_128` establishes inequality for gaps
of magnitude at least 34 after the zero case.

For nonzero finite keys, remove every trailing decimal zero and add its count
to the exponent. Coefficients below `10^16` use the 64-bit stripping routine;
larger coefficients use the 128-bit routine in a separate hash-key function.
Both stripping routines return odd coefficients unchanged. The coefficient is
below `10^34 < 2^127`; at most 33 additions to an exponent in `-6176..=6111` fit `i32`. Uniqueness follows because two
integers indivisible by ten cannot differ by a nontrivial power of ten.
A finite zero key is always `(false,0,0)`. All widths of `OrderedDecimal`
hash a finite key as the same packed `u128`: the sign in bit 127, the
exponent plus 6176 in bits 113 to 126, and the coefficient in bits 0 to 112.
Normalized exponents are in `-6176..=6144`, so the offset exponent is in
`0..=12320`, below `2^14`, and the coefficient is below `10^34 < 2^113`. The
fields do not overlap, so distinct normalized keys pack differently and
numeric equality implies identical hash input, including across widths. The
NaN and infinity exponent fields `0x3fff` and `0x3ffe` are above `12320`.

### Integer and scale conversion

Domain: every pair of a signed integer (`i32`, `i64`, or `i128` for the
corresponding width) and an `i32` exponent or scale, and every stored decimal value for
decomposition. Construction takes `unsigned_abs`, which includes each signed
minimum, and negates the scale after widening to `i64`. Thus the preferred
exponent lies in `[-2147483648, 2147483648]` across both constructor pairs
without signed overflow; the exponent form widens directly without negation.

Already in-range magnitudes and preferred exponents are encoded directly,
exactly as given, by both the exact and directed constructors.
For the remaining inputs, every magnitude except `abs(i128::MIN)` is below
`2^127` and reaches `fit` unchanged with no sticky remainder. For that one exception, Euclidean division
by ten gives a 38-digit coefficient below `2^127` and a nonzero discarded
digit, with working exponent one above the preference. The coefficient is
at least `10^37`, above `10^(P-1)` for every width. It therefore satisfies
the existing sticky and preferred-exponent premises of `fit`; the discarded
fraction is never rounded before `fit`. The fitting argument establishes the
cohort, single directed rounding, and error classification for the exact
integer magnitude at the preferred exponent. `finish` applies the existing
directed overflow mapping. No new integer kernel is used.

Decomposition rejects infinity and NaN before unpacking. Compile-time bounds
check that `10^P-1` fits the corresponding signed integer and that negating
either exponent endpoint fits `i32`. Validated storage therefore supplies
exactly the signed coefficient and negated exponent without loss. Construction
of those fields needs no precision or exponent adjustment, so re-encoding
preserves the original bits. Both zero signs decompose to integer zero;
reconstruction preserves the exponent and produces positive zero.

`int_scale_construction_boundary_classes` and
`int_scale_construction_fixed_seed_differential` compare all three modes
with the independent arbitrary-precision numeric reference. The tests pass
the coefficient digits and negate the scale in i128, including `i32::MIN`.
The reference uses decimal-order bounds to classify extreme scales before
constructing powers of ten.
Decomposition tests use the independent BID decoder, including the accepted
large-coefficient forms in Decimal32/Decimal64; Decimal128's large form is
noncanonical. `int_scale_decimal32_exhaustive_reference` is an ignored
all-`2^32`-pattern check of decomposition, round-trip bits, special rejection,
and noncanonical input rejection. It is excluded from normal test runs;
its presence alone does not establish exhaustive execution evidence.

The coefficient/exponent and mantissa/scale pairs share one construction and
decomposition core, and the four accessors read the same stored fields.
`coefficient_exponent_construction_matches_numeric_reference_and_scale`
checks coefficient and exponent boundaries in all three modes against the
independent numeric reference and, when the scale fits i32, the scale
counterpart. The decomposition class and fixed-seed tests, and the ignored
exhaustive test, check all four accessors and both pair APIs, including
special-value rejection.

### String parsing

The finite parser accepts an optional sign and one or more ASCII digits with
at most one decimal point. It requires the entire string to match and returns
`InvalidInput` for exponent notation (`e` or `E`) and other invalid syntax.
The sign is retained independently of the magnitude, including zero.
`parse`, `parse_rounded`, `FromStr`, and serde string deserialization use this
grammar and also accept the special spellings described in Infinity and NaN.
Serde reports `InvalidInput` through its deserialization error. Database
decimal text decoding uses the same finite parser in exact mode.

Skip leading zero digits for accumulation, retaining at most 35 significant
digits. After n retained digits, `0<=c<10^n`; the next multiplication and
addition yield `<10^(n+1)<=10^35<2^127`. Every later digit is discarded;
sticky is true exactly when some discarded digit is nonzero. A discarded
nonzero implies 35 retained significant digits, hence `c>=10^34`, satisfying
`c>=10^(P-1)` for all three precisions. If d digits are discarded, the exact
magnitude is `(c+f)*10^(preferred+d)` with `0<=f<1`; `f>0` iff sticky.
The shared fit proof therefore applies without double rounding.

For P=7 and 1..8 significand bytes after the optional sign, a SWAR word
replaces the byte loop; empty/sign-only input is rejected first. With
L bytes, two overlapping 4-byte little-endian loads (or 1..3 byte loads for
L<4) are ORed; overlapping lanes carry the same byte, so OR is idempotent
and lanes `L..7` are zero. Shifting left by `8*(8-L)` right-aligns the bytes
in the high lanes and the low `8-L` lanes are filled with ASCII `0`; this
prepends leading zeros and changes neither the value nor the fraction count.
Point lanes are found exactly by `zero_lanes(w XOR 0x2e..)`: each masked
lane is at most `0x7f`, adding `0x7f` reaches at most `0xfe`, so no carry
crosses lanes and bit 7 of the result is set exactly for a zero lane.
Compile-time enumeration checks every byte value at every lane against
all-zero and all-one neighbours. Padding lanes are `0`, so only input
points are detected. Two or more points or a lone point (`L=1`) return
`InvalidInput`. For one point in lane l (0..7, counted from the least
significant lane), the lanes below it
are shifted up one lane, the lanes above are kept and lane 0 becomes `0`.
This deletes the point, prepends one more leading zero, and leaves exactly
`7-l` digits to its right, so the preferred exponent is `l-7` in `[-7,0]`.
Without a point the word is used unchanged with exponent 0. In that case
`trailing_zeros(0)/8` is 8, and the `& 7` mask maps it to lane 0, so every
lane shift stays below 64 bits; the point-deleted word is still computed
but is not selected. All shifts are at most 56 bits and masks are formed
without underflow. The resulting
eight-byte word is validated and converted by the chunk routine below. The
parser returns `InvalidInput` if the word still contains a nondigit byte,
including `e` or `E`. The path returns directly only for `c<10^7` and an in-range
preferred exponent. Eight digits at or above `10^7` leave this path even
if exactly representable after changing exponent; the complete general path
preserves their required cohort and rounding/error behavior.
`parse_short_significands_match_general_parser` compares this path with the
general parser in every mode for every string over
`0 7 9 . e - / : \u{ae}` with at most eight bytes after each sign; strings
of the unsigned root never start with `-`, so the enumeration contains
61,266,219 distinct inputs. It also covers every string over `9 .` with at
most 22 bytes. The general parser shares `fit` with this path, so it is not
an independent reference. `parse_short_significands_match_independent_reference`
therefore checks a subset against the independent reference in every mode
for every width, and also against the general parser: each sign (none, `+`,
`-`), every length 1..8 (1..17 for P=16), no point or a point at every
position, digit fills `0`, `9` and `1234567890`, and each of `/ : . e E
\u{0} \u{7f} \u{80} \u{ae}` substituted at every position (198,180
inputs). `0xFF` cannot occur in a `&str` and is excluded.
Longer significands use the bounded chunk scan or the general parser.

For P=16 and 8..17 significand bytes after the optional sign, a two-word
SWAR form replaces the byte loop; other lengths use the bounded chunk scan.
With L=17 the first byte becomes the lead byte and the remaining 16 bytes
the body; otherwise the lead is ASCII `0` and the body is all L bytes, so
the body has B=8..16 bytes. Two overlapping 8-byte little-endian loads
take the first and last eight body bytes. The first is shifted left by
`8*(16-B)` (0..64, computed in 128 bits so 64 is defined) and its low
`16-B` lanes are filled with ASCII `0`; this prepends leading zeros and
places the body in the high B lanes of the 16-lane word formed with the last
load as its high half. Point lanes are found exactly by `zero_lanes` on both
halves as for P=7; padding lanes are `0`, so only body points are detected.
Two or more body points return `InvalidInput`. For one point in lane l
(0..15), the lanes below it are shifted up one lane, the lanes above are
kept and lane 0 becomes the lead byte. This deletes the point and leaves
exactly `15-l` digits to its right, so the preferred exponent is `l-15`.
Without a body point, a lead `0` (always so for L<17) keeps the word with
exponent 0 and a lead point selects the word with exponent -16. Any other
lead byte dispatches to the bounded chunk scan, which returns the same
fields, passes a valid input beyond its capacity to the general parser, or
returns `InvalidInput` for a byte outside the grammar. With no body point,
`trailing_zeros(0)/8` is 16, the `& 15` mask maps it to lane 0 and the
point-deleted word is computed but
not selected. All lane shifts are at most 120 bits and masks are formed
without underflow. Every byte of the selected word is validated as an ASCII
digit by the chunk test applied to both halves at once: high nibbles must be
`3` and adding 6 to each low nibble (at most 15) must not reach 16, so no
lane carries into the next. The parser returns `InvalidInput` for any other
byte, including a lead point moved into lane 0 or an exponent marker `e` or `E`. Each
half is converted by the chunk recurrence below to a value `<10^8`, and the
coefficient `high*10^8+low<10^16=10^P` is exact. Its preferred exponent is
in `[-16,0]`, inside the P=16 range, and `InRange::checked` establishes the
range before the direct return. Every direct result has at most P
significant digits, so no rounding occurs; the direct fields equal the
general parser's in every mode.

For a significand with at most 35 bytes after its optional sign, a
bounded slice scan accumulates every digit without retaining/discarding
state. After n digit bytes, `0<=c<10^n`, with n<=35. Appending k validated
digits is exactly `c*10^k+v<10^(n+k)<=10^35<2^127`. The compile-time bound
checks this premise and pointer widths <=64. At a point, the remaining
slice length F is at most 34; `-F` fits i32 and equals the preferred exponent
after all following bytes have been validated as digits. Empty input and a
lone point are rejected by `L<=point_count`. A second point, exponent marker,
or other byte outside the grammar returns `InvalidInput`.
A direct result requires `c<10^P` and an exponent within the destination
range. Leading zeros do not change the recurrence or the preferred
exponent. The direct-result proof below applies to every field and mode.
Longer inputs and capacity/range failures also take the general parser;
the slice length condition limits an optimization, not accepted syntax.

An eight-byte chunk is read in little-endian order. For each byte b, the
high nibble must be 3. Its low nibble d is initially in `[0,15]`;
adding 6 yields at most 21, so the packed addition cannot carry between
byte lanes or overflow u64. Bit 4 of each sum is zero exactly for d<=9.
Together these tests accept exactly ASCII digits, independently in every
lane, including for non-ASCII bytes. Compile-time enumeration substitutes
all 256 byte values at each of the eight positions and checks acceptance
and the positional value. Lane independence extends this enumeration to
all `256^8` chunks, including multiple invalid bytes.

For accepted digits d0..d7 in textual order, pair lanes are
`10*d(2i)+d(2i+1)<=99` in four 16-bit lanes. Four-digit lanes are
`100*pair(2i)+pair(2i+1)<=9999` in two 32-bit lanes. The final value is
`10000*group0+group1<=99999999`. Lane masks select exactly these components;
all intermediate products and sums stay within their lanes and u64, so
no carry crosses a lane and no value is discarded by a mask. The constant
maximum chunk checks the combined bound and digit order. The returned
value is appended by the bounded recurrence with k=8.

When no full digit chunk remains, fewer than eight bytes remain or the
next eight contain a nondigit. The scalar digit run therefore has length
k<=7 before end or its first nondigit. Its u32 recurrence gives
`tail<10^k` and `factor=10^k<=10^7<u32::MAX`, with that bound checked at
compile time. Combining `c*factor+tail` is the same bounded concatenation.
After the first point the scan repeats on the remaining slice. Any other
nondigit returns `InvalidInput`. Chunk consumption decreases
the slice by eight; scalar and point consumption use checked slice splits
and decrease it by one. No public-input slice indexing is used.

When no digits were dropped, the retained length is at most P, and
`qmin <= -F <= qmax`, the parser returns `(sign,c,-F)` directly, where F is
the number of fractional digits.
The recurrence gives `c<10^P`, including c=0. In `fit`, the precision
and underflow shifts are both zero, the remainder and sticky are zero,
and the preferred exponent already equals the working exponent. Thus
neither rounding direction changes any field, and the direct result is
bit-identical to the general result, including the sign and exponent of zero.
When the direct result is unavailable for valid input, the general parser
passes the retained digits and sticky bit to `fit`.

Let D be the number of discarded digits. The preferred exponent is `-F` and
the working exponent passed to `fit` is `D-F`, so `preferred<=wide.exp`.
Supported targets have pointer width at most 64, and each count is at most
the input length, which is bounded by `isize::MAX<=2^63-1`. The counts are
computed in i128 and both exponents fit i64 exactly. `fit` establishes the
range, exactness, and directed rounding. An exact result uses the closest
representable exponent to the preference. For zero, `fit` clamps the
preference to the type's range and preserves the written sign.

`parse_unbounded_digits_and_exponent_rejection` covers long plain inputs
and rejected exponent strings, including million-digit inputs.
`parse_coefficient_exponent_sign_and_range_classes` checks all widths,
signs and modes, 34/35/36/40 significant digits, discarded zero/nonzero tails,
maximum finite neighbors, sub-qmin values, and signed-zero preference.

The independent text reference validates the finite grammar and passes the
coefficient digits and preference `-F` to the numeric reference. The latter
classifies nonzero values by decimal order outside `[qmin-1,qmax+P]` before
constructing powers of ten. The lower class is strictly below
one unit at qmin and the upper strictly exceeds every finite result even
under directed rounding. Inside that interval it removes exact trailing
zeros before constructing a BigUint, rounds with `round_integer`, then restores
the original preference only when independent integer equality proves the
result exact. This preserves long zero-tail tests without constructing huge
powers. Reference expected fields never use production parsing or layout.

### Plain notation formatting

Domain: canonical finite fields, `c<10^P`, `qmin<=q<=qmax`. `NumBuffer`
formats c into 1..=34 ASCII digits. Nonnegative exponents append exactly q
zeros for nonzero c; zero writes one digit. Negative exponents either split
the digits at the checked interior offset or write `0.`, `-q-n` zeros and n
digits. Stripping removes at most `min(trailing coefficient zeros,-q)` digits
and adjusts the exponent equally; zero strips directly to `0`. Integer zeros
are never removed. A negative sign is always retained, including negative zero.

Before padding, the longest output is Decimal128 with c=1, q=-6176 and a
negative sign: `1+2+6175+1=6179` bytes. Nonnegative-exponent output has at most
`1+34+6111=6146` bytes. A point inside the digits needs at most `1+34+1=36`.
Every smaller width is contained in these bounds. Stripping cannot increase
length. All slices/splits are checked. Zero blocks use lengths at most 64
and subtract at most the remaining count. No index, arithmetic, or UTF-8
conversion can panic.

Without formatting flags, `magnitude` writes the pieces directly through
`fmt::Write`. With flags, the digits are written once into `Parts`; stripping
there removes one trailing zero at a time while the exponent is negative, and
a nonzero coefficient has a nonzero digit, so the digits never run out.
`Parts::magnitude_len` gives the unsigned length and `Parts::write_magnitude`
writes the same pieces in the same order as `magnitude`. `pad` then writes the
sign, the fill and that body as `pad_integral` does: right-aligned by default,
with the sign before zero padding. Everything is streamed to the writer, so no
stack text is built and padding has no length limit. Precision is ignored on
both paths. Display and Debug share the same formatting implementation,
including on the private-field Stripped adapter. Every writer failure is
propagated. No library formatting path allocates.

## Exhaustive and differential evidence

All tests use the optimized test profile with integer overflow checks enabled.
Each test runs on one thread, so the test harness's `--test-threads` setting
bounds the cores a run occupies. The recorded trailing-zero implementation,
before binary conversion additions, has nineteen tests ignored by default
without serde, selected with `cargo test -- --ignored`: the five
existing Decimal32 exhaustive tests (`decimal32_exhaustive_reference`,
`decimal32_exhaustive_widening_reference`, `quantize_decimal32_exhaustive_reference`,
`decimal32_exhaustive_format_parse_round_trip` and
`int_scale_decimal32_exhaustive_reference`), the three trailing-zero exhaustive
tests listed below, the nine tests whose names end in
`_million` or contain `_million_per_`, `mul_decimal128_pair_every_coefficient_class_pair`
and `div_every_coefficient_class_pair`. The serde feature adds the ignored
100-million-input SWAR test described in Serialization. The other tests run
with `cargo test` (the serde tests with `cargo test --features serde`), including
the ten-million-input structured and widening tests and the million-input kernel division
tests. Binary conversion's additional ignored tests and their execution
status are recorded separately in its section above; the earlier counts do
not establish coverage of the new methods.

| Operation | Test and coverage |
|---|---|
| Binary floating-point conversion | Independent exact-rational checks passed for all 12 method/width groups, fixed cases, full exponent/boundary cohorts, at least 10,000 fixed-seed inputs per group, signed-special/payload boundaries, round-trip and monotonicity properties. Full raw Decimal32-to-binary enumeration and composite full binary32-input coverage are recorded in the conversion section above; no exhaustive binary64 claim |
| Decimal32 decoding/encoding | `decimal32_exhaustive_reference`: all 4,294,967,296 patterns; 3,840,000,000 finite, 186,531,840 noncanonical, 134,217,728 infinity, 134,217,728 NaN; accepted fields, bit identity, and rejection errors checked |
| Decimal64/Decimal128 decoding/encoding | `decimal64_structured_splitmix64_reference`, `decimal128_structured_splitmix64_reference`: 10,000,000 structured patterns each; `all_exponents_signs_and_coefficient_boundaries`: every exponent, both signs, both steering forms, binary/decimal boundaries; `structured_in_range_encode_decode`: 100,000 generated field tuples per width |
| Decimal32 widening | `decimal32_exhaustive_widening_reference`: every 32-bit pattern; every accepted finite value widened to both widths retains sign, coefficient, exponent under reference decoding; canonical specials are checked against independently constructed widened bits, quieting NaNs; rejected patterns remain invalid input |
| Decimal64 widening | `decimal64_widening_ten_million_reference`: 10,000,000 independently constructed and decoded values; `widening_keeps_parts_for_all_classes`: all coefficient/exponent classes in both source widths |
| Comparison | `decimal32_all_class_pairs_bigint_comparison`: every ordered pair of Decimal32 coefficient/exponent classes, both signs; `all_nine_width_pairs_bigint_random`: 2,000 pairs for each of nine width combinations; `all_nine_width_pairs_bigint_million`: 1,000,000 per combination |
| Equality/hash/sign | `cohort_hashes_cross_width_and_zero_signs`: every class member, every representable cohort expansion, cross-width equal values, zero at extreme exponents and both signs; all finite pair comparisons also check equality and OrderedDecimal hash agreement when equal |
| Trailing-zero value transformations | In each of `trailing_zero_tests::decimal32`, `decimal64`, and `decimal128`: `boundary_cohorts`, `fixed_seed_ten_thousand`, and `documented_cohorts_and_limit_stop`; independent arbitrary-precision expected bits, every removal-count/limit boundary, 10,000 seeded finite values per width, idempotence/composition, value/sign/key/hash preservation, stripped-text equality and serde round trips when enabled |
| Trailing-zero specials | Each width's `special_encodings`: both infinity signs, quiet/signaling NaNs with signed boundary payloads, and 10,000 fixed-seed raw encodings per width; quieting, sign and payload preservation, class handling and canonical-input rejection |
| Decimal32 trailing-zero transformations | `decimal32_exhaustive_trailing_zero_methods_positive` and `decimal32_exhaustive_trailing_zero_methods_negative`: all 3,840,000,000 canonical finite cohorts combined; `decimal32_exhaustive_trailing_zero_special_encodings`: all 268,435,456 raw infinity/NaN-range patterns; see the exact domain and properties below. Recorded execution: three tests passed, with the scope below |
| Narrowing | `narrowing_all_coefficient_exponent_classes_bigint`: each of three width pairs, all classes and all three modes; `narrowing_three_pairs_bigint_random`: 2,000 values per pair; `narrowing_three_pairs_bigint_million`: 1,000,000 per pair, each in exact mode and both directions |
| Integer/scale construction | `int_scale_construction_boundary_classes`: every integer digit length through the signed maximum, powers of ten and neighbors, all-nines, trailing-zero coefficients, both signs, MIN/MAX, precision and exponent transitions, scales at both i32 extrema, exact and both directions; `int_scale_construction_fixed_seed_differential`: 2,000 fixed-seed pairs per width, full-range integers and mixed near-range/full-i32 scales, all three modes, against the independent arbitrary-precision numeric reference |
| Integer/scale decomposition | `int_scale_decomposition_classes_and_roundtrip`: coefficient/exponent classes, every exponent with zero/unit/maximum and steering-boundary neighbors, both signs, both infinities and signed quiet/signaling NaNs at zero/unit/maximum payload; `int_scale_decomposition_fixed_seed_bits`: 10,000 raw patterns per width against independent decoding; `int_scale_documented_contract`: preferred exponent, trailing zeros and negative-zero sign loss; `int_scale_decimal32_exhaustive_reference`: ignored full-domain decomposition/round-trip check |
| Addition/subtraction | `addsub_all_27_coefficient_gap_sign_classes`: all 27 source/source/result combinations, both operations and all modes, every coefficient digit class paired across widths, both exponent orders, all sign pairs, gaps 0..39, 70, 200, 12000 clipped to the source ranges; `addsub_all_27_bigint_random`: 2,000 pairs per combination, each checked in six operation/mode cases; `addsub_all_27_bigint_million`: 1,000,000 pairs per combination with wall-time output |
| Addition/subtraction range and zero | `addsub_largest_finite_underflow_and_cancellation`: both signs around destination maximum and minimum exponents, exact/directed overflow, inexact and rounded zero; `addsub_zero_cohorts_and_self_operations`: both-zero signs and extreme exponents, cancellation, equal-value cohorts, x+x, x-x, x-(-x) |
| Multiplication | `mul_all_width_pairs_coefficient_exponent_sign_classes`: every pair of source coefficient representatives in each of the eight operand width pairs with at most one Decimal128 operand, and every third pair (offset by the first coefficient, so every representative of each side occurs) for two Decimal128 operands, exponent sums targeted at each result range, all four sign pairs, all three result widths and all three modes; `mul_decimal128_pair_every_coefficient_class_pair`: every pair of representatives for two Decimal128 operands with the same exponent sums, signs, result widths and modes; `mul_all_width_pairs_bigint_random`: 2,000 pairs per width pair, each into all result widths and modes; `mul_all_width_pairs_bigint_million`: 300,000 pairs per width pair, each into all three result widths and all three modes, with wall-time output |
| Multiplication fast path | `mul_exact_product_capacity_widening_and_exponent_boundaries`: all nine width pairs in both operand orders, all result widths, signs and modes, zero and maximum coefficients, `10^34/a` neighbors for small factors, coefficients `2^64-1`, `2^64`, `2^64+1` and the low-limb carry boundary for each small factor, the `2^128` widening boundary, every result range end with the neighbor outside it (for Decimal128 also the neighbor inside it), and extreme exponent sums |
| Multiplication general path and range | `mul_limb_boundaries_operand_order_and_every_reachable_shift`: limb values 0, 1, 9, `5*10^16`, `10^17-1` in both limbs of both operands, maximum coefficients, `2^64` neighbors, product digit counts 34..68 so every shift 0..33 and both `H=0` and `H>0`; `mul_max_coefficient_carry_overflow_underflow_and_cohorts`: product `10^35-1`, directed carry through `10^34`, maximum finite neighbors, exact and directed overflow, exact cohort shifts from sums above qmax, underflow and XOR signed zero, zero operands at extreme sums; `mul_source_exponent_classes_and_equal_sum_decompositions`: Cartesian source exponent classes, all sign pairs/modes and equal-sum decompositions |
| Division | `div_all_width_pairs_coefficient_exponent_sign_classes`: for each of the nine operand width pairs, about 400 pairs of source coefficient representatives (offset by the first coefficient, so every representative of each side occurs), exponent differences at each operand range end, result range end, overflow, least full-precision and underflow transition and their neighbors, all four sign pairs, all three result widths and all three modes; `div_every_coefficient_class_pair`: every pair of representatives with the same exponent differences, signs, result widths and modes; `div_all_width_pairs_bigint_random`: 1,000 pairs from each of two exponent distributions (the full source range, and -40..40) per width pair, each into all result widths and modes; `div_all_width_pairs_bigint_million`: 150,000 pairs from each distribution per width pair (2.7 million pairs and 24.3 million result/reference comparisons), with progress counts, an input checksum and wall-time output |
| Division paths, zeros and range | `div_scale_paths_terminating_quotients_and_precision_carry`: divisors of every digit length 1..34 with their neighbors, powers of two and five, the largest scale, the `k=0` path and precision carry, into all result widths; `div_zero_operands_signs_and_exponent_clamps`: zero and nonzero dividends and divisors at each operand range end and around zero, all sign pairs, result widths and modes, NaN for zero/zero, XOR-signed infinity for nonzero/zero, and the zero quotient sign; `div_range_boundaries_overflow_underflow_and_cohorts`: dividends 1, 5, `10^(P-1)`, the maximum and its predecessor at each operand and result range end and its inner neighbor, over divisors 1, 2, 3, 9, 10, 11 at exponents -2..2, for exact and directed overflow, underflow and cohort clamps; `div_documented_examples`: the documented preferred exponents and directed results |
| Quantize | `quantize_all_width_coefficient_exponent_target_sign_classes`: full coefficient/exponent/sign classes crossed with every target for Decimal32/64; Decimal128 full classes crossed with exponent classes and all local gaps through P+1, plus zero/unit/full-digit power/maximum coefficients at seven source exponents crossed with every target; `quantize_all_widths_bigint_random`: 2,000 per width; `quantize_all_widths_bigint_million`: 1,000,000 per width, both directions and wall time |
| Quantize boundaries | `quantize_zero_all_targets_invalid_targets_and_precision_edges`: both signed zeros at every target, exact scale-up through and past precision, all-nines rounding increment, gaps 38/39, qmin-1/qmax+1/i32 extremes; `quantize_decimal32_exhaustive_reference`: all patterns and fifteen targets, both directions |
| Rounding to a multiple | `multiple_coefficient_exponent_sign_and_step_cohort_classes`: all value classes and signs for Decimal32/Decimal64 and every 13th class for Decimal128 (with every 5th step) crossed with steps of coefficient 1, 5, 50, 100 at every Decimal32/Decimal64 step exponent and at Decimal128 exponents near zero, the range ends and every 997th exponent, unit steps with every trailing-zero count at the maximum exponent, and general coefficients 2, 3, 7, 25, 125, 999, 1024, 4375, `max/3`, `max-1`, `max`; `multiple_general_steps_every_scale_gap_and_unrepresentable_multiples`: step coefficients 2, 3, 7, 25, 125, 999, 1024, 4375, `max/7`, `max-1` and `max` at exponent gaps -40..75, 110..114, 200, 767, 12286 and 12287 where both exponents fit the width (Decimal32 omits 200 and above, Decimal64 omits 12286 and 12287), including the 38-digit guard and `Inexact`/`Overflow` results; `multiple_all_widths_bigint_random`: 2,000 per width; `multiple_all_widths_bigint_million`: 1,000,000 per width, both directions and wall time |
| Rounding to a multiple boundaries/errors | `multiple_exact_multiples_carry_overflow_and_signed_zero`: exact multiples, precision carry, largest finite overflow, zero signs/preference; `multiple_zero_and_negative_steps_are_rejected_in_order`: both signed zero steps and negative steps for all three widths; `multiple_carry_below_and_at_range_end_and_precision_limited_exponents`, `multiple_division_exponent_boundaries_every_zero_count_and_both_units`, `multiple_zero_values_of_both_signs_keep_sign_at_step_exponent` |
| Parsing grammar | `parse_grammar_shapes_and_rejected_classes` covers finite significand shapes, optional signs, rejection of exponent suffixes with either marker, optional signs and leading zeros, other invalid numeric syntax, and malformed special spellings. FromStr agrees with `parse` on `-1.50` for every width. `exponent_notation_rejected_at_every_fast_path_position` checks both markers at every position in bodies of 1..37 bytes with or without a leading sign, along with long invalid strings. It covers all widths, `parse`, both rounding directions, FromStr, and, when enabled, serde strings and database text with and without PostgreSQL special spellings enabled. |
| Parsing numeric/range | `parse_coefficient_exponent_sign_and_range_classes`, `parse_unbounded_digits_and_exponent_rejection` cover coefficient, exponent, sign and rounding-mode classes, retained-digit boundaries, million-digit inputs and rejection of exponent notation with large magnitudes. `parse_long_nonzero_significands_in_range` covers nonzero significands of 3,002 to 100,000 significant digits, one with 3,000 interior zeros, within the Decimal128 range and including one near its minimum exponent. |
| Parsing fuzz | `parse_valid_and_invalid_grammar_fuzzer_ten_thousand_per_width_mode`: 10,000 valid plus 10,000 invalid per width, all modes; `parse_valid_and_invalid_grammar_fuzzer_million_per_width_mode`: 1,000,000 of each per width/mode, wall time |
| Plain/stripped formatting | `format_all_coefficient_exponent_sign_classes_and_extreme_lengths`: full coefficient/exponent/sign classes and the longest 6179-byte text; `format_short_text_boundary_matches_reference`: plain, stripped and padded text of values 111 to 113 bytes long and of coefficients 0, 1, 7, 10, 12345, 10^(p-1), the maximum and, for Decimal128, `u64::MAX` and `u64::MAX + 1`, at every exponent from -116 to 116 the width allows and at the exponent limits and their neighbors, against an independent reference; `format_flags_precision_ignored_and_debug_equals_display`: width below/above length, space/star/Unicode fills, all alignments, sign/zero flags crossed with widths and precision; `format_writer_errors_propagate_on_direct_and_padded_paths`: writer failures |
| Format/parse differential | `format_parse_random_two_thousand_per_width`: 2,000 independently generated values per width; `format_parse_million_per_width_independent_references`: 1,000,000 per width, plain/stripped strings against independent formatting and parsing in all modes, wall time |
| Decimal32 format/parse | `decimal32_exhaustive_format_parse_round_trip`: every 32-bit pattern; finite plain and stripped via stack-backed fmt::Write; canonical special plain output reparsed for NaN/infinity class and infinity sign; finite fields and rejected patterns checked independently; wall time |
| Range boundaries | `narrowing_largest_finite_and_underflow_boundaries`: both signs, maximum finite neighbors at four finer exponents, and underflow/carry/zero around `qmin`, in all three modes |
| Sign operations | `decimal32_exhaustive_reference`, `decimal64_structured_splitmix64_reference`, `decimal128_structured_splitmix64_reference`, `all_exponents_signs_and_coefficient_boundaries`: at every accepted finite pattern, negation, `abs`, `copysign` with a positive and a negative sign source, and both sign tests, against the reference encoding of the decoded fields with the expected sign; accepted special patterns check negation, `abs`, the negative sign test and classification, without `copysign` or the positive sign test; `decimal128_construction_paths_store_small_form`: the three sign operations keep finite Decimal128 results in small form |
| Constants | `constants_match_reference`: `DIGITS`, `MIN_EXP`, `MAX_EXP` and the stored bits of `ZERO`, `MAX`, `MIN` for every width; each constant classifies to its expected fields and re-encodes to the same bits under the reference model |
| Operand trait | `operand_bound_converts_to_decimal128`: each `Operand` type converts to the same Decimal128 as `From` |
| Errors | `errors_display_and_implement_core_error`: every `Error` variant's Display message, and `core::error::Error` with no source |

### Decimal32 exhaustive format/parse round trip

`decimal32_exhaustive_format_parse_round_trip` visits all `2^32` patterns.
The independent decoder classifies every pattern. Rejected patterns must
return `InvalidInput`. Accepted finite values are formatted both plain and
stripped into a 6179-byte test stack writer and parsed exactly.
Plain output with q<=0 must retain identical bits; with q>0
it must have the same value and the representable exponent closest to zero.
The expected cohort is calculated from original reference fields using bounded
native integer scaling and the independent encoder, without production code.
Stripped output instead uses the exponent after fractional-zero removal
(including exponent zero for zero), then the same positive-exponent rule.
Requiring original bits after stripping would contradict removing fractional
zeros; both finite variants preserve numeric value and written sign.
Canonical specials use only plain formatting in this exhaustive test: parsing
must retain NaN/infinity classification and the infinity sign. A formatted
NaN loses its sign and payload; this branch does not inspect the parsed
NaN signaling bit or payload.

### Decimal32 exhaustive trailing-zero transformations

The two ignored finite tests,
`decimal32_exhaustive_trailing_zero_methods_positive` and
`decimal32_exhaustive_trailing_zero_methods_negative`, divide the domain by
sign. Each visits coefficients `0..=9_999_999` and every exponent
`-101..=90`: 1,920,000,000 canonical finite cohorts per sign, hence
3,840,000,000 combined. Each input and expected result is constructed from
its fields by the independent BID encoder. Both methods are compared bitwise
with a bounded native
integer reference, and checked for idempotence, both mixed compositions,
finite numeric equivalence and sign preservation. The native reference is
cross-checked against the independent BigUint reference by the ordinary
generated coefficient/exponent and seeded tests. Those tests also independently
decode the actual result fields; the exhaustive loops compare reference
encodings directly.

The native reference is exact throughout this domain: `c<10^7` limits the
nonzero trailing-zero count to six, every selected power is at most `10^6`,
all exact quotient/remainder arithmetic fits its integer type, and the
exponent cap keeps the output in `-101..=90`. Zero is handled separately.
This domain argument justifies avoiding arbitrary-precision allocation for
every exhaustive case; the ordinary generated tests retain the independent
arbitrary-precision oracle.

The ignored `decimal32_exhaustive_trailing_zero_special_encodings` visits all
268,435,456 raw patterns in the infinity and NaN combination-field ranges,
including noncanonical encodings. The independent classifier requires the
latter to be rejected by `from_bits`. The accepted domain is two infinities
and 4,000,000 NaNs: both signs and both quiet/signaling forms for each payload
`0..=999_999`. Infinity bits are unchanged; each NaN retains its sign and
payload with the signaling bit cleared. Both transformations, idempotence
and both compositions are checked bitwise.

Together these tests exhaust every canonical Decimal32 input to the methods
and every raw special-range pattern. They do not re-enumerate rejected raw
finite encodings, which remain covered by `decimal32_exhaustive_reference`.
The exhaustive loops do not format, hash or serialize each input. Those
properties are exercised on all generated boundary/cohort and seeded samples
and supported over the full domain by the integer/class argument; they are
not claimed to have been exhaustively executed. The finite tests report
progress counts and wall time; each test asserts its complete domain count,
and the special test reports wall time.

Recorded production execution on 2026-11-04 on Linux x86_64 took about
67 seconds, with all three tests passing. Each finite sign lane checked
1,920,000,000 cohorts. The special-range assertions confirmed 2 accepted
infinities, 4,000,000 accepted NaNs and 264,435,454 rejected patterns.

### Decimal32 exhaustive quantize reference

`quantize_decimal32_exhaustive_reference` visits every one of the `2^32` bit
patterns, at all fifteen targets `{-101,-12,-11,...,0,90}`, in both directions.
Accepted finite operands use the independent BID decoder; expected finite
results are encoded by the reference encoder and compared bitwise, including
sign and exponent. Rejected inputs must remain `InvalidInput` through `from_bits`.
Canonical NaNs must return the same sign and payload with the signaling bit
cleared; infinities must return positive quiet NaN with payload zero, checked
bitwise at every listed target and direction. The test reports wall time.

The native finite reference shares no arithmetic or layout code with production.
A decoded coefficient is below `10^7`; exponent differences are at most 191.
For scale-up, zero is handled directly, a gap at least seven is rejected, and
smaller gaps use checked `u64` powers and multiplication with product below
`10^13<2^64`. Products at least `10^7` are rejected. For scale-down, gaps at least
seven give quotient zero and remainder `c`; smaller gaps use native `u64`
Euclidean division by checked powers at most `10^6`. Checked increment gives
at most `10^6`; sign and target are preserved. All other arithmetic is bounded
by these decoded ranges; conversion into `u64` is exact. Thus this reference
is exact over the finite Decimal32 domain without arbitrary-precision cost
inside the exhaustive loop. Before enumeration the same reference is compared
with the BigUint oracle on the full Decimal32 coefficient/exponent/sign class
set, all fifteen targets and both directions. The same comparison is also the
fast test `quantize_decimal32_native_reference_matches_bigint_all_classes`.

## Class coverage argument

The table below partitions finite inputs. Special classification and result
rules are covered separately in Infinity and NaN; the finite integer
arguments do not prove that public dispatch.

Coefficient representatives include zero, powers of ten and their neighbors,
all-nines, `5*10^j`, and two fixed-seed values for each digit length. Exponents
include both range ends and their neighbors, every integer from `-P-1` through
`P+1`, the 34..39 alignment boundaries, and precision-adjusted overflow and
underflow transitions. Narrowing adds destination range transitions to the
source classes. Both signs and all three modes are enumerated.
Representatives alone do not prove an interval: the integer obligations above
establish the result for all members of each following disjoint path class.

| Partition of finite inputs | Why members share the path and result rule | Tests exercising the partition |
|---|---|---|
| Integer/scale construction: zero/nonzero; either sign; magnitude below 2^127/at 2^127; precision fits/exceeds P; preferred exponent below/within/above range; exact remainder/sticky; no direction/either direction | Unsigned magnitude and widened scale negation preserve all inputs; the sole 2^127 magnitude is reduced with a sticky fraction within fit's domain. Existing fitting and overflow rules cover every resulting coefficient, exponent and mode | `int_scale_construction_boundary_classes`, `int_scale_construction_fixed_seed_differential` |
| Integer/scale decomposition: every width; both signs; zero/nonzero; both accepted coefficient forms; every exponent | Stored coefficient and exponent bounds fit the output types. Preserving these fields makes reconstruction bit-identical except that integer zero carries no sign | `int_scale_decomposition_classes_and_roundtrip`, `int_scale_decomposition_fixed_seed_bits`, `int_scale_documented_contract`, ignored `int_scale_decimal32_exhaustive_reference`; the class test also checks infinity and quiet/signaling NaN rejection |
| Trailing-zero value transformations: each width and sign; zero/nonzero; q negative/zero/positive; trailing-zero count below/at/above the fractional or exponent cap; binary-count cap or nonzero remainder on the narrow loop | Each exact division preserves `c0=c*10^r` and `q=q0+r`; the decimal count is bounded by both coefficient precision and, on the narrow path, the binary count. Zero has a separate in-range exponent rule. Every finite input belongs to one of these classes, and the invariant gives the exact output throughout each class | The three width modules' `boundary_cohorts`, `fixed_seed_ten_thousand`, and `documented_cohorts_and_limit_stop`, plus the two finite Decimal32 exhaustive sign lanes in `src/trailing_zero_tests.rs`; special handling uses `special_encodings` and the separate exhaustive special-range test |
| Finite extraction: Decimal128 finite canonical small form; Decimal32/Decimal64 both finite coefficient forms | Decimal128's excluded form has coefficient >=2^113, above its maximum; after special classification, fixed field extraction equals general decoding on every finite canonical value | `comparison_decimal128_canonical_storage_boundary` checks 64/112-bit limb boundaries, the maximum and first invalid coefficient, and both excluded finite combination extremes against independent decoding; `comparison_alignment_boundaries_all_width_pairs`, `comparison_extreme_exponents_all_width_pairs` and `cohort_hashes_cross_width_and_zero_signs` check public comparison against independent decoding and hashing; `decimal128_construction_paths_store_small_form` checks constants, parsing including `FromStr`, decoding, quantize, widening including Decimal32/Decimal64 values rounded to a multiple, addition and subtraction with and without a rounding direction for all nine operand width pairs, and multiplication with and without a rounding direction for all nine operand width pairs into Decimal128, and rounding to a multiple; it filters out special results and requires at least one successful finite result for each path and width pair, and asserts the stored coefficient and exponent of a rounded parse and a rounded addition that carry out of 34 digits; `decimal128_from_bits_rejects_large_form` checks the finite large-form extremes (combination field 24 to 29, both signs, low 122 bits all zero or all one) and 100,000 patterns with a combination field drawn from 24 to 29 and random sign and low 122 bits |
| Comparison: special/finite; P=7/16 direct or clamped alignment; P=34 signed alignment at gaps 0..4, or larger gaps with different/equal adjusted exponents | Class handling and identical-bit shortcuts preserve NaN and infinity rules; clamping preserves P=7/16 order; P=34 small-gap alignment stays below `10^38`, and larger-gap digit intervals decide different adjusted exponents while equality bounds the single exact alignment product below `10^34` | `comparison_alignment_boundaries_all_width_pairs`, `comparison_extreme_exponents_all_width_pairs`, and `comparison_exponent_gap_digit_guard_and_sign_classes` cross all widths, signs, zeros, exponent gaps and cohort neighbors; P=16 and P=34 ordering also have the whole-domain Verus proofs above |
| Equality: Decimal32/Decimal64 identical bits; P=7/16 direct coefficient equality at equal exponents or clamped alignment otherwise; for P=34, gap magnitude <=4 or >4; both/one/no zero; equal/different signs; gap magnitude 1..33 or >=34; aligned product fits/overflows u128 | Exact alignment is necessary and sufficient; overflow and gaps >=34 cannot match a supported coefficient. These disjoint decisions exhaust all finite pairs and agree with OrderedDecimal Ord and decimal PartialOrd | `comparison_alignment_boundaries_all_width_pairs` covers all nine pairs and both orders, all gaps 0..39, coefficient maxima, exact cohort neighbors and checked-product overflow neighbors; `comparison_extreme_exponents_all_width_pairs` covers maximal cross-width gaps and zero signs; the other comparison and cohort tests in `src/compare_tests.rs` also apply |
| No digit reduction/digit reduction; precision shift smaller/equal/larger than underflow shift | The maximum defining `k` chooses exactly one division grid; quotient/remainder theorem applies for any coefficient within that class | `narrowing_all_coefficient_exponent_classes_bigint`, `fit_full_integer_domain_boundaries_and_sticky_rational_oracle` |
| Exact/inexact discard; zero/nonzero quotient; preferred shift limited by precision/preference | Euclidean remainder zero is exact; nonzero remainder or sticky is inexact; multiplication headroom decides the unique closest exponent | `narrowing_all_coefficient_exponent_classes_bigint`, `fit_preferred_exponent_clamps_and_extreme_i64_exponents` |
| Inexact, sign x direction; increment/no increment; carry/no carry | Every strictly positive discarded fraction gives the same directed integer endpoint; only quotient `10^P-1` can carry | `narrowing_largest_finite_and_underflow_boundaries`, `fit_full_integer_domain_boundaries_and_sticky_rational_oracle` |
| Final exponent below/at/above `qmax`; exact magnitude below/at/above maximum | Range comparison and the quotient/remainder inequalities decide success, `Overflow`, or `Inexact`; direction is applied before the rounded range test | `narrowing_largest_finite_and_underflow_boundaries`, `narrowing_all_coefficient_exponent_classes_bigint` |
| Addition/subtraction dispatch: gap magnitude `0..=4`, preferred exponent in result range and magnitude below `10^P`, or complementary general path | The signed scaled-integer bound covers every coefficient and sign; the accepted aligned result is exactly representable at its preference. Gap/range/capacity failure uses the full general algorithm | `addsub_equal_exponent_exact_path_boundaries`, `addsub_near_exponent_exact_path_boundaries`, `addsub_decimal128_bit_width_alignment_boundaries`, `addsub_decimal128_precision_and_exponent_boundaries`, `addsub_decimal128_exact_sum_after_large_gap_cohort_reduction`, `addsub_all_27_coefficient_gap_sign_classes` |
| Addition/subtraction: both zero/one zero/nonzero; shared/differing effective signs; cancellation | Effective signs and exact integer arithmetic decide the sign independently of width; zero uses the original preferred exponent clamped by `fit` | `addsub_zero_cohorts_and_self_operations`, `addsub_all_27_coefficient_gap_sign_classes` |
| Addition/subtraction: `digits(A)+d <=37` or `>37`; retry succeeds/fails; stripped count smaller/equal/larger than gap | Exact bound covers every aligned integer; bounded stripping preserves value and preference; failed retry implies a nonzero remainder and dominance | `addsub_exact_compression_boundary_and_trailing_zeros`, `addsub_all_27_coefficient_gap_sign_classes` |
| Addition/subtraction compression: same/opposite effective signs; `g<39`/`g>=39`; all destination precisions | The positive fractional tail and lower coefficient bound establish the same directed grid endpoint for every tail in `(0,1)` | `addsub_all_27_coefficient_gap_sign_classes`, `addsub_exact_compression_boundary_and_trailing_zeros` |
| Addition/subtraction output: exact/inexact, carry/no carry, maximum neighbors, underflow/rounded signed zero | Shared integer oracle classifies exact magnitude overflow before inexact; directed overflow uses unbounded-exponent rounding, with sign retained on rounded zero | `addsub_largest_finite_underflow_and_cancellation`, `addsub_all_27_bigint_random` |
| Multiplication: zero/nonzero; XOR sign; original exponent sum | Zero keeps XOR sign independently of mode; nonzero magnitude depends only on coefficients and exponent sum, including cohort preference | `mul_source_exponent_classes_and_equal_sum_decompositions`, `mul_max_coefficient_carry_overflow_underflow_and_cohorts` |
| Multiplication fast path: either coefficient below/at/above `2^64`, swapped or not; low carry zero/nonzero; high product limb zero/nonzero; product below/at/above `10^P`; preference inside/outside the result range | The two-limb recurrence is exact throughout each integer interval; the checked constructor accepts exactly the products already representable at their preference. Its complement uses the complete general kernel | `mul_exact_product_capacity_widening_and_exponent_boundaries` |
| Multiplication general path: zero/nonzero; H=0/H>0; each sh=0..33; discarded zero/nonzero | Out-of-range preferences keep the small-product classes reachable. Euclidean decomposition preserves the exact product; the shift digit bounds and the sticky premise decide all tails with a single rounding | `mul_limb_boundaries_operand_order_and_every_reachable_shift`, `mul_all_width_pairs_coefficient_exponent_sign_classes` |
| Multiplication: product precision reduction versus underflow; exact/inexact; carry/no carry; maximum finite neighbors | The shared fit proof applies to the bounded split product; overflow uses exact magnitude without a direction and unbounded-exponent rounding with a direction | `mul_max_coefficient_carry_overflow_underflow_and_cohorts`, `mul_all_width_pairs_coefficient_exponent_sign_classes` |
| Division: zero/nonzero divisor and dividend; XOR sign; preferred exponent `qa-qb` | Public division returns NaN for zero over zero and XOR-signed infinity for every other finite zero divisor; a zero dividend with a nonzero divisor depends only on the sign pair and the clamped preference | `div_zero_operands_signs_and_exponent_clamps`, `div_all_width_pairs_coefficient_exponent_sign_classes` |
| Division: `k>0`/`k=0`; each divisor digit length 1..34, hence each chunk limit 4..37; exact before scaling (`used=0`), exact after part of the scaling (`0<used<k`), exact at the full scale (`0<used=k`), or remainder nonzero (`used=k`) | The digit-length bounds put each full-scale quotient in `[10^(P-1),10^35)`; early exact quotients are positive and no larger; the long division is proved for every chunk. A quotient exact before scaling is passed unstripped at the preference. One that becomes exact at `used>0` has fewer than `used` trailing zeros, since `used` or more would make `a/b` an integer; stripping them preserves the value, and the cohort argument gives the same exponent for the passed and the original preference | `div_early_exact_and_native_width_boundaries`, `div_generated_cancelled_denominators_at_chunk_boundaries`, `div_generated_immediate_exact_precision_and_cohort_edges`, `div_scale_paths_terminating_quotients_and_precision_carry`, `div_all_width_pairs_coefficient_exponent_sign_classes` |
| Division output: exact/inexact; carry/no carry; maximum finite neighbors; underflow and cohort clamps | The fit proof applies to the scaled quotient and its sticky flag; overflow uses the exact magnitude without a direction | `div_range_boundaries_overflow_underflow_and_cohorts`, `div_all_width_pairs_bigint_random` |
| Quantize: target outside/inside range; zero/nonzero; e>=q/e<q; scale-up digit guard pass/fail | Target validation bounds every exponent difference; the guarded power product is exact or cannot fit at q; zero bypasses powers | `quantize_all_width_coefficient_exponent_target_sign_classes`, `quantize_zero_all_targets_invalid_targets_and_precision_edges` |
| Quantize: exact/nonzero remainder; k<=38/k>=39; signed increment/no increment | Euclidean division selects one directed endpoint, always below 10^P; sign and q are preserved including rounded zero | `quantize_all_width_coefficient_exponent_target_sign_classes`, `quantize_decimal32_exhaustive_reference`, `quantize_all_widths_bigint_million` |
| Sign operations: each width; operand sign; `copysign` source sign; both steering forms; every exponent; zero/nonzero | Only the sign bit is read or written; the copied fields alone determine canonicity, coefficient and exponent | `decimal32_exhaustive_reference` (every Decimal32 encoding), `all_exponents_signs_and_coefficient_boundaries`, `decimal64_structured_splitmix64_reference`, `decimal128_structured_splitmix64_reference` |
| Rounding to a multiple: zero/negative/positive step; unit or general step; each trailing-zero count | Zero has priority over sign; decimal stripping selects the unit path exactly for 1 and 5 at precisions 7 and 16, and every other step takes the general path | `multiple_zero_and_negative_steps_are_rejected_in_order`, `multiple_coefficient_exponent_sign_and_step_cohort_classes`, `multiple_all_widths_bigint_million` |
| Rounding to a multiple, unit path: E>=0/E<0; -E<=19/-E>=20; quotient remainder zero/nonzero; sign x direction; zero result | Exact rational quotient `N*10^E` is already an integer or rounds once at the integer endpoint; 64-bit division is exact on `N<2^63`; the returned zero keeps the sign of `x` at the step exponent | `multiple_division_exponent_boundaries_every_zero_count_and_both_units` crosses -E of 1, 2, P-1, P, P+1, 16..21, 34..39 and 767 where they do not exceed the width maximum (767 exceeds it for Decimal32), and the width maximum and its predecessor, with units 1 and 5 where the exponent range admits them, asserting that each of these values is reached with at least one unit, every step zero count, coefficient remainders and both signs; `multiple_zero_values_of_both_signs_keep_sign_at_step_exponent`, `multiple_coefficient_exponent_sign_and_step_cohort_classes`, `multiple_exact_multiples_carry_overflow_and_signed_zero` |
| Rounding to a multiple, general path: zero value; q_x>=q_s/q_x<q_s; remainder computed directly or by reduction, or multiple decided by the coprime factor; remainder zero/nonzero; guard pass/fail; up/down; `exceeds_max` true/false; S below/above 10^38 | The exact multiple `M+-t` is built at an exponent no lower than `q_s`; a failed guard leaves a coefficient with no trailing zero and more than `P` digits, so the result is `Inexact` or the exact-magnitude `Overflow` | `multiple_general_steps_every_scale_gap_and_unrepresentable_multiples`, `multiple_coefficient_exponent_sign_and_step_cohort_classes`, `multiple_all_widths_bigint_million` |
| Rounding to a multiple, unit path: no precision carry/carry to 10^P below or at qmax; e=q_s or e>q_s with shift limited by preference or precision; range overflow | u*I<=c_x+4 and the multiple-of-five bound leave only the exact carry; the shift selects `max(q_s,e-(P-digits(c)))`; an exponent above qmax then implies a magnitude above the maximum | `multiple_carry_below_and_at_range_end_and_precision_limited_exponents`, `multiple_exact_multiples_carry_overflow_and_signed_zero`, `multiple_coefficient_exponent_sign_and_step_cohort_classes` |
| Parsing SWAR P=7 dispatch: byte length after the optional sign 0/1..8/>8, coefficient below/at/above 10^7, zero/one/several points, every nondigit position | Zero-lane detection, point-lane deletion and digit validation give the same fields as fit for direct results. Invalid short input returns `InvalidInput`. Longer bodies go to `parse_chunks` and valid short input outside capacity goes to `parse_general`. | `parse_short_significands_match_general_parser` compares the paths in all modes over the short-string alphabet above, including `e`. `parse_short_significands_match_independent_reference` checks all signs, lengths 1..8 and point positions with the listed digit and nondigit substitutions. `parse_accumulator_chunk_and_exact_dispatch_boundaries` and `parse_invalid_bytes_at_each_chunk_position` cover digit counts and coefficient boundaries, signs, zeros, points, rejected exponent notation and invalid bytes. |
| Parsing SWAR P=16 dispatch: byte length after the optional sign <8/8..16/17/>17, lead `0`/nonzero digit/point/invalid byte, zero/one/several body points, every nondigit position | Zero-lane detection over both halves, point-lane deletion and digit validation give the same fields as fit for direct results. Syntax failures in this path return `InvalidInput`. Lengths outside 8..17 and 17-byte inputs without a body point whose lead is neither `0` nor a point go to the bounded scan. | `parse_short_significands_match_general_parser` uses `0 9 . e :` for strings up to 10 bytes and `9 .` up to 22 bytes after the optional sign, in all modes. `parse_short_significands_match_independent_reference` checks all signs, lengths 1..17 and point positions with the listed substitutions. `parse_invalid_bytes_at_each_chunk_position` exercises ASCII and UTF-8 substitutions at the last position of short inputs. |
| Parsing bounded scan: byte length after the optional sign 0..35/>35, digits with zero/one point or other bytes, coefficient below/at/above capacity, chunk/scalar runs and invalid bytes at every lane | The bounded recurrence and point offset give the exact fields. Invalid syntax in the scan returns `InvalidInput`. Longer bodies and capacity or range failures go to `parse_general`. | `parse_short_significands_match_general_parser`, `parse_accumulator_chunk_and_exact_dispatch_boundaries` and `parse_invalid_bytes_at_each_chunk_position` cover digit and byte-length boundaries, point positions, rejected exponent markers, other ASCII nondigits and UTF-8 classes. |
| Parsing exact dispatch: no dropped digits, retained length <=P and preference in range, or the complementary valid inputs | The direct-result argument establishes equality of every field in all modes. The general parser uses `fit` for the complementary valid inputs. | `parse_accumulator_chunk_and_exact_dispatch_boundaries` crosses coefficient capacity, all point positions at digit boundaries, both signs, rejected exponent suffixes and qmin/qmax neighbors. |
| Parsing: accepted/rejected grammar, zero/nonzero, retained length 0..35, discarded zero/nonzero tails, long digit counts | The digit recurrence and sticky bound cover every length and tail. The input-length bound keeps the preferred and working exponents exact in i64, and `fit` applies the range, sign and preference rules. | `parse_grammar_shapes_and_rejected_classes`, `parse_coefficient_exponent_sign_and_range_classes`, `parse_unbounded_digits_and_exponent_rejection`, `parse_long_nonzero_significands_in_range` and the parsing fuzz tests. |
| Formatting: q>=0/q<0; zero/nonzero; point inside/before digits; strip removes none/some/all fractional zeros | Each finite coefficient has a unique digit string and point position; bounded concatenation preserves exact value and exponent, with signed zero handled explicitly | `format_all_coefficient_exponent_sign_classes_and_extreme_lengths`, `format_parse_random_two_thousand_per_width`, `decimal32_exhaustive_format_parse_round_trip` |
| Formatting flags absent/present; precision; writer success/failure | `magnitude` and `Parts::write_magnitude` write the same magnitude; padding applies sign/width/alignment as integer padding does, without rounding or allocation; errors propagate | `format_flags_precision_ignored_and_debug_equals_display`, `format_writer_errors_propagate_on_direct_and_padded_paths` |
| Trailing-zero count 0..33; all zero representations | Exact power division gives a unique nonzero canonical tuple; zeros use a single tuple across widths | `cohort_hashes_cross_width_and_zero_signs`, `strip_trailing_zeros_matches_naive_for_every_power` |

These finite partitions are exhaustive because every finite input has a sign,
a zero classification, a digit length, an integer exponent, and a unique
quotient and remainder at its selected grid. Boundary tests exercise the decisions;
the bounded integer proofs extend their rules to the interior members.
There is no exhaustive enumeration of Decimal64/Decimal128 encodings or of
all comparison pairs, narrowing inputs, addition/subtraction, multiplication,
division, or value/step pairs for rounding to a multiple, or all quantize targets over Decimal64/Decimal128 inputs.
Their evidence is the path-class argument plus independent differential tests, rather than random sampling alone.
The addition/subtraction oracle decodes both operands with the reference BID
implementation, scales signed `BigInt` coefficients to their original minimum
exponent, and forms the exact sum or difference. It then uses the same
arbitrary-precision rounding routine as narrowing. Zero sign selection is
independent of production arithmetic; a nonzero integer rounded to zero keeps
its integer sign. No production layout or kernel is used for expectations.
Multiplication uses the reference-decoded signs and coefficients to construct
an exact `BigInt` product at the sum of the original exponents, then calls the
independent integer rounding oracle. Expectations use neither the production
split nor production decoding. Every coefficient-class pair is crossed with
exponent-sum classes (for two Decimal128 operands the default test takes every
third pair and the ignored test every pair): all integers from `-N-1` through
`N+1` for product digit length `N`, and neighbors within three of sum range
ends, qmin, qmin-N, qmax, and qmax+P-N for result precision P, restricted to
achievable sums. Each sum has a valid source
exponent decomposition. This quotient of the source exponent space is exact:
for fixed coefficients and signs the product, preference, and all rounding
decisions depend only on the sum. The source-exponent test additionally crosses
each source's range endpoints and three neighbors and every integer from
`-P-1` through `P+1`, with zero/unit/maximum coefficients and alternate
equal-sum decompositions.
Quantize independently scales BigUint coefficients and divides by arbitrary-
precision powers to obtain the directed integer at exactly the target exponent.
Rounding-to-a-multiple expectations form a signed BigInt numerator and
positive denominator at the minimum operand exponent, floor/ceil their
rational quotient, multiply by the original step coefficient, and fit that
exact integer with no direction and preferred exponent equal to the original
step exponent. Neither expectation
uses the production transformations. There is no exhaustive enumeration of
all strings or Decimal64/Decimal128 format/parse values; parsing and formatting
use the bounded recurrence and path-class proofs plus independent differential
evidence. Performance remains uncovered.

## Database integration verification

The implementation uses optional versioned adapter features and a separate
`db-integration` workspace member. Default workspace tests do not require a
running database or a native client. The shared codec has no runtime dependencies;
Diesel's library features enable only backend traits, not connection linkage.

### Reproducible checks

Run formatting, all-feature/all-target Clippy, default and serde tests, and
individual adapter feature checks with the toolchain in `rust-toolchain.toml`:

```sh
cargo fmt --check
cargo clippy --offline --locked --all-targets --all-features -- -D warnings
cargo test --offline --locked
cargo test --offline --locked --features serde
for feature in sqlx-0_9-mysql diesel-2-mysql mysql_common-0_37 sqlx-0_9-postgres diesel-2-postgres postgres-types-0_2; do
    cargo check --offline --locked --all-targets --no-default-features --features "$feature"
done
cargo build --offline --locked --lib --target x86_64-unknown-none
```

Protocol boundaries and malformed inputs use independent unit-test oracles.
The PostgreSQL codec tests include the checked-in PostgreSQL 18.6 `numeric_send`
vectors and run with any PostgreSQL adapter feature, for example:

```sh
cargo test --offline --locked --features postgres-types-0_2 --lib database::pg_tests -- --test-threads=2
```

### Client conversion benchmarks

The repository's Criterion benchmarks measure client conversion and driver
buffer operations, excluding network, SQL execution and server casts. Run
untimed fixture and baseline checks before collecting timings:

```sh
cargo bench --offline --locked --bench database --features "sqlx-0_9-mysql mysql_common-0_37 diesel-2-mysql" -- --test
cargo bench --offline --locked --bench database_postgres --features "sqlx-0_9-postgres postgres-types-0_2 diesel-2-postgres" -- --test
```

Omit `-- --test` to measure with the checked-in bench profile and development
toolchain. Each benchmark uses 30 samples, 100 ms warm-up and a 250 ms
measurement target. Both backends use the same six short/long fixtures across
Decimal32, Decimal64 and Decimal128. These measurements do not establish
server performance or universal performance parity.

### Real-server verification

On 2026-11-05, `bash scripts/db-integration.sh all` ran from 21:19:38 to
21:30:48 UTC on an aarch64 macOS Docker host, exit 0. Each database stage used
a freshly generated password. All eight driver suites passed (8/8): MySQL SQLx, Diesel, mysql sync and mysql_async, and PostgreSQL
SQLx, Diesel, postgres sync and tokio-postgres. The containers used pinned
MySQL 9.7.4 and PostgreSQL 18.6 images. The type-name comparison of the SQLx
PostgreSQL adapter and the tests for rejected column types and text-format
reads were added later; all eight suites also passed with them on the same
server versions. The command, pinned images, native client setup and version
assertions are documented in
[the live-test instructions](../db-integration/README.md).

That run predates the change that made the database text decoders call the
shared text parser instead of a database-only grammar; all eight suites also
passed with that change on the same server versions.

### MySQL context-free server evaluation

On 2026-11-05, using an earlier revision of this integration on MySQL 9.7.4 with
`STRICT_ALL_TABLES,NO_ENGINE_SUBSTITUTION`, measured parameter expressions
`? * 2`, `? + 0`, and `?` for inputs `12345678901234567890.1` and
`0.1000000000000000001` numerically matched the corresponding decimal-literal
expressions in all 24 cases across SQLx, Diesel, mysql, and mysql_async.
Results were observed through `CAST(... AS CHAR)`; 8 result strings matched
byte-for-byte and 16 differed only in fractional trailing zeros. The live
MySQL suites log these measurements as `CONTEXT_FREE` observations.
These observations do not determine the server's internal evaluation type or
establish the behavior of other inputs or expressions.

Real-server tests use actual driver APIs, typed errors and explicit missing-URL
failure. A successful suite is not a proof for every server version or input.
