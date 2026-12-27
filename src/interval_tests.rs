#![allow(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "Test fixture arithmetic is independently bounded and assertions report failures"
)]
use super::*;
use crate::layout::{W32, W64, W128};
use num_bigint::BigUint;
use std::vec::Vec;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Fields {
    Finite(bool, u128, i32),
    Infinite(bool),
}

fn fields<W: Width>(converted: Converted<W>) -> Fields {
    match converted {
        Converted::Finite(value) => {
            let value = value.unpacked();
            Fields::Finite(value.neg, value.coeff, value.exp)
        }
        Converted::Infinite(neg) => Fields::Infinite(neg),
        Converted::Nan { .. } => panic!("a finite source value gave NaN"),
    }
}

/// The public result for conversion fields: zeros are removed from the end of
/// the fraction.
fn trimmed(fields: Fields) -> Fields {
    match fields {
        Fields::Finite(neg, mut coefficient, mut exponent) => {
            while coefficient != 0 && exponent < 0 && coefficient % 10 == 0 {
                coefficient /= 10;
                exponent += 1;
            }
            Fields::Finite(neg, coefficient, exponent)
        }
        infinite => infinite,
    }
}

fn public_bits(single: bool, width: u32, bits: u64) -> u128 {
    macro_rules! convert {
        ($ty:ty) => {
            if single {
                <$ty>::from_f32(f32::from_bits(bits as u32)).to_bits() as u128
            } else {
                <$ty>::from_f64(f64::from_bits(bits)).to_bits() as u128
            }
        };
    }
    match width {
        32 => convert!(crate::Decimal32),
        64 => convert!(crate::Decimal64),
        128 => convert!(crate::Decimal128),
        _ => unreachable!(),
    }
}

fn fields_of_bits(width: u32, bits: u128) -> Fields {
    macro_rules! decode {
        ($ty:ty, $int:ty) => {{
            let value = <$ty>::from_bits(bits as $int).unwrap();
            if value.is_infinite() {
                Fields::Infinite(value.is_sign_negative())
            } else {
                let (coefficient, exponent) = value.to_coefficient_and_exponent().unwrap();
                Fields::Finite(
                    value.is_sign_negative(),
                    coefficient.unsigned_abs() as u128,
                    exponent,
                )
            }
        }};
    }
    match width {
        32 => decode!(crate::Decimal32, u32),
        64 => decode!(crate::Decimal64, u64),
        128 => decode!(crate::Decimal128, u128),
        _ => unreachable!(),
    }
}

/// The sign, significand and exponent `from_bits` computes for a finite
/// nonzero source value, or `None` if one of its exact u128 paths returns
/// first.
fn scaled_input(single: bool, bits: u64) -> Option<(bool, u64, i32)> {
    let (fraction_bits, bias, exponent_mask, sign_bit) = if single {
        (23, 127, 255, 31)
    } else {
        (52, 1023, 2047, 63)
    };
    let fraction = bits & ((1_u64 << fraction_bits) - 1);
    let raw_exponent = (bits >> fraction_bits) & exponent_mask;
    if raw_exponent == exponent_mask || (raw_exponent == 0 && fraction == 0) {
        return None;
    }
    let (significand, exponent) = reduced_significand(fraction, raw_exponent, fraction_bits, bias);
    if exact_integer(significand, exponent).is_some() {
        return None;
    }
    Some((bits >> sign_bit != 0, significand, exponent))
}

/// The exact integer `m * 5^k` or `m * 2^k` in base `10^9`. Below `2^53 * 5^1074`
/// it has at most 767 digits; 86 limbs hold 774.
struct DecimalInteger {
    limbs: [u32; 86],
    used: usize,
}

impl DecimalInteger {
    fn new(significand: u64) -> Self {
        let mut limbs = [0; 86];
        limbs[0] = 1;
        let mut result = Self { limbs, used: 1 };
        result.multiply(significand);
        result
    }

    fn multiply(&mut self, factor: u64) {
        let mut carry = 0_u128;
        for limb in &mut self.limbs[..self.used] {
            let product = u128::from(*limb) * u128::from(factor) + carry;
            *limb = (product % 1_000_000_000) as u32;
            carry = product / 1_000_000_000;
        }
        while carry != 0 {
            self.limbs[self.used] = (carry % 1_000_000_000) as u32;
            self.used += 1;
            carry /= 1_000_000_000;
        }
    }

    fn round<W: Width>(&self, quantum: i32, neg: bool, precision: u32) -> Converted<W> {
        let len = (self.used as u32 - 1) * 9
            + crate::kernel::digits_64(u64::from(self.limbs[self.used - 1]));
        let drop = len
            .saturating_sub(precision)
            .max((W::LAYOUT.qmin - quantum).max(0) as u32);
        let whole = (drop / 9) as usize;
        let divisor = 10_u128.pow(drop % 9);
        let mut kept = 0_u128;
        for &limb in self.limbs[..self.used].iter().skip(whole).rev() {
            kept = kept * 1_000_000_000 + u128::from(limb);
        }
        let mut coefficient = kept / divisor;
        if drop != 0 && drop <= len {
            let (guard, half, tail) = if divisor == 1 {
                (u128::from(self.limbs[whole - 1]), 500_000_000, whole - 1)
            } else {
                (kept % divisor, divisor / 2, whole)
            };
            let sticky = self.limbs[..tail].iter().any(|&limb| limb != 0);
            if guard > half || (guard == half && (sticky || coefficient & 1 != 0)) {
                coefficient += 1;
            }
        }
        finish::<W>(coefficient, quantum + drop as i32, neg, precision)
    }
}

/// The reference conversion: expands every decimal digit of the source value
/// and rounds once. It uses no cached power.
fn from_exact_expansion<W: Width>(
    significand: u64,
    exponent: i32,
    neg: bool,
    precision: u32,
) -> Converted<W> {
    let mut integer = DecimalInteger::new(significand);
    let (base, chunk) = if exponent < 0 { (5_u64, 27) } else { (2, 63) };
    let mut remaining = exponent.unsigned_abs();
    while remaining != 0 {
        let power = remaining.min(chunk);
        integer.multiply(base.pow(power));
        remaining -= power;
    }
    integer.round::<W>(exponent.min(0), neg, precision)
}

/// The product result and the exact expansion result for one input.
fn both_paths<W: Width>(
    single: bool,
    neg: bool,
    significand: u64,
    exponent: i32,
) -> (Fields, Fields) {
    let source_digits = if single { f32::DIGITS } else { f64::DIGITS };
    let precision = W::LAYOUT.digits.min(source_digits);
    let (coefficient, quantum) =
        rounded_by_cached_power(significand, exponent, precision, W::LAYOUT.qmin);
    assert!(
        coefficient <= pow10(precision) && quantum >= W::LAYOUT.qmin,
        "significand={significand:#x} exponent={exponent}: {coefficient}e{quantum}"
    );
    (
        fields(finish::<W>(coefficient, quantum, neg, precision)),
        fields(from_exact_expansion::<W>(
            significand,
            exponent,
            neg,
            precision,
        )),
    )
}

fn both_paths_at(
    single: bool,
    width: u32,
    neg: bool,
    significand: u64,
    exponent: i32,
) -> (Fields, Fields) {
    match width {
        32 => both_paths::<W32>(single, neg, significand, exponent),
        64 => both_paths::<W64>(single, neg, significand, exponent),
        128 => both_paths::<W128>(single, neg, significand, exponent),
        _ => unreachable!(),
    }
}

/// The smallest `x` with `low <= a * x % modulus <= high`, for
/// `low <= high < modulus`.
fn first_multiple_in(
    a: &BigUint,
    modulus: &BigUint,
    low: &BigUint,
    high: &BigUint,
) -> Option<BigUint> {
    let zero = BigUint::from(0_u8);
    if *low == zero {
        return Some(zero);
    }
    let a = a % modulus;
    if &a + &a > *modulus {
        return first_multiple_in(&(modulus - a), modulus, &(modulus - high), &(modulus - low));
    }
    if a == zero {
        return None;
    }
    let div_ceil = |n: &BigUint| (n + &a - BigUint::from(1_u8)) / &a;
    let x = div_ceil(low);
    if &x * &a <= *high {
        return Some(x);
    }
    // No multiple of `a` lies in the range, so `modulus * y` must bring one
    // into it: `modulus * y % a` lies in `-high..=-low` modulo `a`.
    let negated = |v: &BigUint| (&a - v % &a) % &a;
    let y = first_multiple_in(&(modulus % &a), &a, &negated(high), &negated(low))?;
    Some(div_ceil(&(low + modulus * y)))
}

#[test]
fn first_multiple_in_matches_enumeration() {
    for modulus in 1_u32..=24 {
        for a in 0..=modulus + 2 {
            for low in 0..modulus {
                for high in low..modulus {
                    let expected = (0..modulus).find(|x| (low..=high).contains(&(a * x % modulus)));
                    let [a, modulus, low, high] = [a, modulus, low, high].map(BigUint::from);
                    assert_eq!(
                        first_multiple_in(&a, &modulus, &low, &high),
                        expected.map(BigUint::from),
                        "{a} {modulus} {low} {high}"
                    );
                }
            }
        }
    }
}

// The exact scaled value of an input lies in `[low, low + 2]`, and the product
// rounds `low`. The two round alike unless the interval contains a midpoint
// or the digit-count threshold. For a fixed binary order the product is linear
// in the significand, so every input is covered by solving a linear congruence
// per order instead of enumerating significands.
#[test]
fn no_input_scales_to_a_rounding_boundary() {
    let one = BigUint::from(1_u8);
    let unit = &one << 64_usize;
    let window = &unit * 3_u8;
    let mut solved = 0_u32;
    for (single, bits, lowest, highest, source_digits) in [
        (false, 53, -1074_i32, 1023, f64::DIGITS),
        (true, 24, -149, 127, f32::DIGITS),
    ] {
        for order in lowest..=highest {
            // The significands of this order are `width`-bit integers.
            let width = bits.min((order - lowest + 1) as u32);
            let top = 1_u64 << (width - 1);
            let source = |significand: u64| {
                if width == bits {
                    let raw_exponent = (order - lowest + 2) as u64 - u64::from(bits);
                    raw_exponent << (bits - 1) | (significand ^ top)
                } else {
                    significand
                }
            };
            // The exact u128 paths select by bit width and exponent after
            // cancellation, so by the number of trailing zeros.
            let is_scaled = |zeros: u32| scaled_input(single, source(top | 1 << zeros)).is_some();
            let scaled: Vec<u32> = (0..width).filter(|&zeros| is_scaled(zeros)).collect();
            // First significand, step and count of each progression.
            let progressions: Vec<(u64, u64, u64)> = if scaled.len() == width as usize {
                std::vec![(top, 1, top)]
            } else {
                scaled
                    .iter()
                    .map(|&zeros| {
                        let count = if zeros == width - 1 {
                            1
                        } else {
                            top >> (zeros + 1)
                        };
                        (top | 1 << zeros, 2 << zeros, count)
                    })
                    .collect()
            };
            let mut scales = Vec::new();
            for layout in [W32::LAYOUT, W64::LAYOUT, W128::LAYOUT] {
                let precision = layout.digits.min(source_digits);
                let (power, _, shift) = cached_scale(order, precision, layout.qmin);
                assert!(shift >= 77, "order={order} shift={shift}");
                if !scales.contains(&(precision, power, shift)) {
                    scales.push((precision, power, shift));
                }
            }
            for (precision, power, shift) in scales {
                if shift > 128 {
                    // `low + 2 < 2^128` is below one half.
                    continue;
                }
                // Period and offset of the midpoints before and after a digit
                // is dropped, and of the threshold, which occurs once.
                let grids = [
                    (&one << shift as usize, &one << (shift - 1) as usize),
                    (
                        (&one * 10_u8) << shift as usize,
                        (&one * 5_u8) << shift as usize,
                    ),
                    (
                        &one << 192_usize,
                        BigUint::from(10_u8).pow(precision) << shift as usize,
                    ),
                ];
                let scale = BigUint::from(power) << (64 - width) as usize;
                for &(first, step, count) in &progressions {
                    for (period, offset) in &grids {
                        let modulus = period * &unit;
                        // `low <= boundary <= low + 2` exactly when the
                        // product minus the boundary, both in units of
                        // `2^-64`, lies in `-2 * 2^64 .. 2^64`.
                        let start =
                            (&scale * first + &unit * 2_u8 + &modulus - offset * &unit) % &modulus;
                        let from = (&modulus - start) % &modulus;
                        let to = &from + &window - &one;
                        let hit = if to >= modulus {
                            Some(BigUint::from(0_u8))
                        } else {
                            first_multiple_in(&(&scale * step), &modulus, &from, &to)
                        };
                        assert!(
                            hit.is_none_or(|n| n >= BigUint::from(count)),
                            "single={single} order={order} precision={precision}"
                        );
                        solved += 1;
                    }
                }
            }
        }
    }
    assert_eq!(solved, 22_509);
}

#[test]
fn scaled_rounding_edges() {
    for precision in [6_u32, 7, 15] {
        // shift=128 ties to even zero; a point above the midpoint rounds to one.
        assert_eq!(round_scaled((1 << 127) - 1, 128, precision), (0, false));
        assert_eq!(round_scaled(1 << 127, 128, precision), (0, false));
        assert_eq!(round_scaled((1 << 127) + 1, 128, precision), (1, false));
        assert_eq!(round_scaled(u128::MAX, 129, precision), (0, false));
        let threshold = 10_u128.pow(precision);
        for shift in [2_i32, 16, 64, 74] {
            let unit = 1_u128 << shift;
            let half = unit >> 1;
            let kept = |h| round_scaled(h, shift, precision);
            assert_eq!(kept(2 * unit + half - 1), (2, false));
            assert_eq!(kept(2 * unit + half), (2, false));
            assert_eq!(kept(2 * unit + half + 1), (3, false));
            assert_eq!(kept(3 * unit + half), (4, false));
            assert_eq!(kept(threshold * unit - 1), (threshold, false));
            let tenth = threshold / 10;
            assert_eq!(kept(threshold * unit), (tenth, true));
            assert_eq!(kept((threshold + 5) * unit), (tenth, true));
            assert_eq!(kept((threshold + 5) * unit + 1), (tenth + 1, true));
            assert_eq!(kept((threshold + 15) * unit), (tenth + 2, true));
            assert_eq!(kept((threshold + 19) * unit + half), (tenth + 2, true));
        }
    }
}

#[test]
fn fraction_fixtures_match_the_public_result_and_both_paths() {
    let mut rows = 0;
    for line in include_str!("interval_fixtures.tsv")
        .lines()
        .filter(|x| !x.starts_with('#'))
    {
        let f: Vec<_> = line.split('\t').collect();
        assert_eq!(f.len(), 6, "fixture must have six fields: {line}");
        assert!(matches!(f[0], "0" | "1"), "invalid source kind: {line}");
        let single = f[0] == "1";
        let width: u32 = f[1].parse().unwrap();
        let bits = u64::from_str_radix(f[2], 16).unwrap();
        assert!(
            !single || u32::try_from(bits).is_ok(),
            "f32 bits out of range: {line}"
        );
        let expected = u128::from_str_radix(f[3], 16).unwrap();
        let baseline = u128::from_str_radix(f[4], 16).unwrap();
        assert_eq!(
            expected, baseline,
            "independent Fraction encoding disagrees with baseline: {line}"
        );
        assert_eq!(public_bits(single, width, bits), expected, "{line}");
        let (neg, significand, exponent) =
            scaled_input(single, bits).expect("fixture reaches the cached-power path");
        let (product, exact) = both_paths_at(single, width, neg, significand, exponent);
        let expected = fields_of_bits(width, expected);
        assert_eq!(trimmed(exact), expected, "exact expansion: {line}");
        assert_eq!(product, exact, "cached power: {line}");
        rows += 1;
    }
    assert_eq!(rows, 402);
}

struct SplitMix64(u64);
impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

#[test]
fn cached_power_agrees_with_exact_expansion_on_fixed_seed_inputs() {
    let mut rng = SplitMix64(0x0125_2026);
    let mut checked = 0_u32;
    for _ in 0..20_000 {
        for (single, bits) in [(false, rng.next()), (true, rng.next() >> 32)] {
            let Some((neg, significand, exponent)) = scaled_input(single, bits) else {
                continue;
            };
            for width in [32, 64, 128] {
                let (product, exact) = both_paths_at(single, width, neg, significand, exponent);
                assert_eq!(
                    product, exact,
                    "single={single} bits={bits:#x} width={width}"
                );
                assert_eq!(
                    fields_of_bits(width, public_bits(single, width, bits)),
                    trimmed(exact),
                    "single={single} bits={bits:#x} width={width}"
                );
                checked += 1;
            }
        }
    }
    assert!(checked > 60_000, "{checked}");
}

// A class is the binary64 inputs that share an exponent and a significand
// bit length after cancellation. Its smallest and largest significands are
// taken from the bit patterns that produce them.
#[test]
fn cached_power_agrees_with_exact_expansion_at_both_ends_of_every_binary64_class() {
    // Bits `low..=high` set.
    let run = |high: u32, low: u32| (u64::MAX >> (63 - high)) & (u64::MAX << low);
    let implicit = 1_u64 << 52;
    let mut patterns = Vec::new();
    // Normal: `low` is the lowest set bit of the 53-bit significand.
    for raw_exponent in 1_u64..=2046 {
        for low in 0..=52 {
            for significand in [implicit | 1 << low, run(52, low)] {
                patterns.push(raw_exponent << 52 | (significand ^ implicit));
            }
        }
    }
    // Subnormal: the set fraction bits lie in `low..=high`.
    for high in 0..=51 {
        for low in 0..=high {
            patterns.extend([1 << high | 1 << low, run(high, low)]);
        }
    }
    let mut checked = 0_u32;
    for bits in patterns {
        let Some((neg, significand, exponent)) = scaled_input(false, bits) else {
            continue;
        };
        for width in [32, 64, 128] {
            let (product, exact) = both_paths_at(false, width, neg, significand, exponent);
            assert_eq!(product, exact, "bits={bits:#x} width={width}");
            checked += 1;
        }
    }
    assert_eq!(checked, 612_786);
}

#[test]
#[ignore = "all 4,294,967,296 f32 bit patterns for each decimal width"]
fn cached_power_agrees_with_exact_expansion_on_every_f32() {
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()) as u64;
    let step = (1_u64 << 32).div_ceil(threads);
    let mut checked = 0_u64;
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|t| {
                scope.spawn(move || {
                    let mut checked = 0_u64;
                    for bits in t * step..((t + 1) * step).min(1 << 32) {
                        let Some((neg, significand, exponent)) = scaled_input(true, bits) else {
                            continue;
                        };
                        for width in [32, 64, 128] {
                            let (product, exact) =
                                both_paths_at(true, width, neg, significand, exponent);
                            assert_eq!(product, exact, "bits={bits:#x} width={width}");
                            checked += 1;
                        }
                    }
                    checked
                })
            })
            .collect();
        for worker in workers {
            checked += worker.join().unwrap();
        }
    });
    assert!(checked > 0);
}

// Check fixed-point constants with exact integer inequalities, independently
// of floating-point logarithms and the production cached-power arithmetic.
fn assert_power_interval(n: &BigUint, d: &BigUint, base: u32, k: i32) {
    let one = BigUint::from(1_u32);
    let power = BigUint::from(base).pow(k.unsigned_abs());
    let (p, q) = if k >= 0 { (power, one) } else { (one, power) };
    let value = n * q;
    let lower = d * p;
    assert!(value >= lower);
    assert!(value < lower * base);
}

#[test]
fn fixed_point_logarithms_and_all_cached_powers_are_exact() {
    let one = BigUint::from(1_u32);
    for e in -1074_i32..=1023 {
        let power = &one << e.unsigned_abs() as usize;
        let (n, d) = if e >= 0 {
            (power, one.clone())
        } else {
            (one.clone(), power)
        };
        assert_power_interval(&n, &d, 10, (e * 78913) >> 18);
    }
    for s in -342_i32..=338 {
        let power = BigUint::from(10_u32).pow(s.unsigned_abs());
        let (n, d) = if s >= 0 {
            (power, one.clone())
        } else {
            (one.clone(), power)
        };
        let log2_10 = (s * 217706) >> 16;
        assert_power_interval(&n, &d, 2, log2_10);

        // floor(log2(5^s)) = floor(log2(10^s)) - s. Reconstruct
        // floor(5^s * 2^(127-floor(log2(5^s)))) as an exact ratio.
        let power = BigUint::from(5_u32).pow(s.unsigned_abs());
        let (mut n, mut d) = if s >= 0 {
            (power, one.clone())
        } else {
            (one.clone(), power)
        };
        let shift = 127 - (log2_10 - s);
        if shift >= 0 {
            n <<= shift as usize;
        } else {
            d <<= shift.unsigned_abs() as usize;
        }
        let cached = if s <= 308 {
            BINARY_POW5_CACHE[(s + 342) as usize]
        } else {
            BINARY_POW5_CACHE_EXT[(s - 309) as usize]
        };
        assert!(cached >= 1_u128 << 127);
        assert_eq!(BigUint::from(cached), n / d, "cache exponent {s}");
    }
}

#[test]
fn finish_handles_decimal_carry_qmin_and_overflow() {
    let finish = |coefficient, exponent, neg| fields(finish::<W32>(coefficient, exponent, neg, 7));
    assert_eq!(
        finish(10_000_000, -101, false),
        Fields::Finite(false, 1_000_000, -100)
    );
    assert_eq!(finish(1, -101, true), Fields::Finite(true, 1, -101));
    assert_eq!(finish(0, -101, true), Fields::Finite(true, 0, 0));
    assert_eq!(
        finish(999_999, 91, false),
        Fields::Finite(false, 9_999_990, 90)
    );
    assert_eq!(
        finish(9_999_999, 90, false),
        Fields::Finite(false, 9_999_999, 90)
    );
    assert_eq!(finish(10_000_000, 90, false), Fields::Infinite(false));
    assert_eq!(finish(10_000_000, 90, true), Fields::Infinite(true));
}

#[test]
fn qmin_clamp_covers_shift_128_and_zero() {
    assert_eq!(rounded_by_cached_power(1, -337, 7, -101), (0, -101));
    assert_eq!(rounded_by_cached_power(1, -338, 7, -101), (0, -101));
    assert_eq!(rounded_by_cached_power(1, -336, 7, -101), (1, -101));
}
