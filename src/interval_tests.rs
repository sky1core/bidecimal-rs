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
fn slow_input(single: bool, bits: u64) -> Option<(bool, u64, i32)> {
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
    let (mut significand, mut exponent) = if raw_exponent == 0 {
        (fraction, 1 - bias - fraction_bits)
    } else {
        (
            fraction | 1_u64 << fraction_bits,
            raw_exponent as i32 - bias - fraction_bits,
        )
    };
    if exponent < 0 {
        let cancelled = significand.trailing_zeros().min(exponent.unsigned_abs());
        significand >>= cancelled;
        exponent += cancelled as i32;
    }
    if exponent >= 0 && significand.bit_width() + exponent as u32 <= 128 {
        return None;
    }
    if exponent < 0
        && exponent.unsigned_abs() < BINARY_POW5.len() as u32
        && significand.bit_width() + BINARY_POW5[exponent.unsigned_abs() as usize].bit_width()
            <= 128
    {
        return None;
    }
    Some((bits >> sign_bit != 0, significand, exponent))
}

/// The interval result and the exact expansion result for one slow input.
fn both_paths<W: Width>(
    single: bool,
    neg: bool,
    significand: u64,
    exponent: i32,
) -> (Option<Fields>, Fields) {
    let source_digits = if single { f32::DIGITS } else { f64::DIGITS };
    let precision = W::LAYOUT.digits.min(source_digits);
    let interval = interval_from_binary(significand, exponent, precision, W::LAYOUT.qmin)
        .map(|(coefficient, quantum)| fields(finish::<W>(coefficient, quantum, neg, precision)));
    let exact = fields(from_binary_slow::<W>(
        significand,
        exponent,
        exponent.min(0),
        neg,
        precision,
    ));
    (interval, exact)
}

fn both_paths_at(
    single: bool,
    width: u32,
    neg: bool,
    significand: u64,
    exponent: i32,
) -> (Option<Fields>, Fields) {
    match width {
        32 => both_paths::<W32>(single, neg, significand, exponent),
        64 => both_paths::<W64>(single, neg, significand, exponent),
        128 => both_paths::<W128>(single, neg, significand, exponent),
        _ => unreachable!(),
    }
}

#[test]
fn endpoint_rounding_edges() {
    // shift=128 ties to even zero; a point above the midpoint rounds to one.
    assert_eq!(interval_endpoint((1 << 127) - 1, 128, false), 0);
    assert_eq!(interval_endpoint(1 << 127, 128, false), 0);
    assert_eq!(interval_endpoint((1 << 127) + 1, 128, false), 1);
    for shift in [1_u32, 2, 16, 64, 100, 120] {
        let unit = 1_u128 << shift;
        let half = unit >> 1;
        assert_eq!(interval_endpoint(2 * unit + half - 1, shift, false), 2);
        assert_eq!(interval_endpoint(2 * unit + half, shift, false), 2);
        assert_eq!(interval_endpoint(2 * unit + half + 1, shift, false), 3);
        assert_eq!(interval_endpoint(3 * unit + half, shift, false), 4);
        assert_eq!(interval_endpoint(25 * unit, shift, true), 2);
        assert_eq!(interval_endpoint(25 * unit + 1, shift, true), 3);
        assert_eq!(interval_endpoint(35 * unit, shift, true), 4);
        assert_eq!(interval_endpoint(99 * unit + half, shift, true), 10);
    }
}

#[test]
fn interval_round_rejects_endpoints_that_disagree() {
    for precision in [6_u32, 7, 15] {
        let threshold = 10_u128.pow(precision);
        // The endpoints straddle the digit-count threshold.
        let boundary = threshold << 16;
        assert_eq!(
            interval_round(boundary - 1, boundary + 1, 16, precision),
            None
        );
        // The endpoints straddle a rounding midpoint.
        let boundary = (2 << 16) + (1 << 15);
        assert_eq!(interval_round(boundary, boundary + 2, 16, precision), None);
        assert_eq!(
            interval_round(boundary - 2, boundary, 16, precision),
            Some((2, false))
        );
        // The endpoints straddle a midpoint after one digit is dropped.
        let boundary = (threshold + 5) << 16;
        assert_eq!(interval_round(boundary, boundary + 2, 16, precision), None);
        assert_eq!(
            interval_round(boundary + 1, boundary + 3, 16, precision),
            Some((threshold / 10 + 1, true))
        );
        assert_eq!(
            interval_round(1 << 127, (1 << 127) + 2, 128, precision),
            None
        );
        assert_eq!(
            interval_round((1 << 127) - 2, 1 << 127, 128, precision),
            Some((0, false))
        );
        assert_eq!(
            interval_round((1 << 127) + 1, (1 << 127) + 3, 128, precision),
            Some((1, false))
        );
        assert_eq!(interval_round(1, 3, 129, precision), Some((0, false)));
        for shift in [0, -1, -64] {
            assert_eq!(
                interval_round(1 << 100, (1 << 100) + 2, shift, precision),
                None
            );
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
            slow_input(single, bits).expect("fixture reaches the slow conversion");
        let (interval, exact) = both_paths_at(single, width, neg, significand, exponent);
        let expected = fields_of_bits(width, expected);
        assert_eq!(trimmed(exact), expected, "exact expansion: {line}");
        assert_eq!(interval, Some(exact), "interval path: {line}");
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
fn interval_agrees_with_exact_expansion_on_fixed_seed_inputs() {
    let mut rng = SplitMix64(0x0125_2026);
    let mut certified = 0_u32;
    let mut checked = 0_u32;
    for _ in 0..20_000 {
        for (single, bits) in [(false, rng.next()), (true, rng.next() >> 32)] {
            let Some((neg, significand, exponent)) = slow_input(single, bits) else {
                continue;
            };
            for width in [32, 64, 128] {
                let (interval, exact) = both_paths_at(single, width, neg, significand, exponent);
                if let Some(interval) = interval {
                    assert_eq!(
                        interval, exact,
                        "single={single} bits={bits:#x} width={width}"
                    );
                    certified += 1;
                }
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
    assert!(certified > checked / 2, "{certified} of {checked}");
}

/// Requires the interval path to certify one slow binary64 input with
/// arguments `finish` accepts and with the result of exact limb expansion.
fn certified_matches_exact<W: Width>(neg: bool, significand: u64, exponent: i32) {
    let precision = W::LAYOUT.digits.min(f64::DIGITS);
    let (coefficient, quantum) =
        interval_from_binary(significand, exponent, precision, W::LAYOUT.qmin)
            .expect("the ends of a class certify");
    assert!(
        coefficient <= pow10(precision) && quantum >= W::LAYOUT.qmin,
        "significand={significand:#x} exponent={exponent}: {coefficient}e{quantum}"
    );
    assert_eq!(
        fields(finish::<W>(coefficient, quantum, neg, precision)),
        fields(from_binary_slow::<W>(
            significand,
            exponent,
            exponent.min(0),
            neg,
            precision
        )),
        "significand={significand:#x} exponent={exponent}"
    );
}

// A class is the binary64 inputs that share an exponent and a significand
// bit length after cancellation. Its smallest and largest significands are
// taken from the bit patterns that produce them.
#[test]
fn interval_agrees_with_exact_expansion_at_both_ends_of_every_binary64_class() {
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
        let Some((neg, significand, exponent)) = slow_input(false, bits) else {
            continue;
        };
        certified_matches_exact::<W32>(neg, significand, exponent);
        certified_matches_exact::<W64>(neg, significand, exponent);
        certified_matches_exact::<W128>(neg, significand, exponent);
        checked += 3;
    }
    assert_eq!(checked, 612_786);
}

#[test]
#[ignore = "all 4,294,967,296 f32 bit patterns for each decimal width"]
fn interval_agrees_with_exact_expansion_on_every_f32() {
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()) as u64;
    let step = (1_u64 << 32).div_ceil(threads);
    let mut certified = 0_u64;
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|t| {
                scope.spawn(move || {
                    let mut certified = 0_u64;
                    for bits in t * step..((t + 1) * step).min(1 << 32) {
                        let Some((neg, significand, exponent)) = slow_input(true, bits) else {
                            continue;
                        };
                        for width in [32, 64, 128] {
                            let (interval, exact) =
                                both_paths_at(true, width, neg, significand, exponent);
                            if let Some(interval) = interval {
                                assert_eq!(interval, exact, "bits={bits:#x} width={width}");
                                certified += 1;
                            }
                        }
                    }
                    certified
                })
            })
            .collect();
        for worker in workers {
            certified += worker.join().unwrap();
        }
    });
    assert!(certified > 0);
}

// Check fixed-point constants with exact integer inequalities, independently
// of floating-point logarithms and the production cached-power arithmetic.
fn assert_power_interval(n: &num_bigint::BigUint, d: &num_bigint::BigUint, base: u32, k: i32) {
    let one = num_bigint::BigUint::from(1_u32);
    let power = num_bigint::BigUint::from(base).pow(k.unsigned_abs());
    let (p, q) = if k >= 0 { (power, one) } else { (one, power) };
    let value = n * q;
    let lower = d * p;
    assert!(value >= lower);
    assert!(value < lower * base);
}

#[test]
fn fixed_point_logarithms_and_all_cached_powers_are_exact() {
    use num_bigint::BigUint;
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
    assert_eq!(interval_from_binary(1, -337, 7, -101), Some((0, -101)));
    assert_eq!(interval_from_binary(1, -338, 7, -101), Some((0, -101)));
    assert_eq!(interval_from_binary(1, -336, 7, -101), Some((1, -101)));
}
