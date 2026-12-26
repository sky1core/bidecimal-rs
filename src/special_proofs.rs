//! Quantize, rounding to a multiple, and narrowing width conversion with an
//! infinite or NaN operand, and rounding a finite value to a multiple of a
//! zero or negative finite step.
//!
//! The required results are computed from the operand bits by the rules of
//! docs/SPEC.md "Infinity and NaN", "Rounding to a Multiple", "Quantize" and
//! "Width Conversion", using the interchange-format parameters written out in
//! `addsub_proofs`. The finite arithmetic is replaced by stubs that fail when
//! reached, so each harness also shows that these inputs never reach it. For
//! a finite value and a zero or negative finite step, the step checks in
//! `kernel::round_to_multiple` run unchanged; only the arithmetic after them
//! is stubbed.

use crate::addsub_proofs::{
    F32, F64, F128, Format, Kind, any_direction, infinity_bits, kind, mask, quiet_nan_bits,
};
use crate::layout::{InRange, Unpacked, Width};
use crate::{Decimal32, Decimal64, Decimal128, Error, Rounding};

fn is_zero(f: &Format, bits: u128) -> bool {
    (bits >> (f.bits - 3)) & 0b11 != 0b11 && bits & mask(f.trail_bits + 3) == 0
}

fn is_negative_sign(f: &Format, bits: u128) -> bool {
    (bits >> (f.bits - 1)) & 1 == 1
}

fn any_rounding() -> Rounding {
    if kani::any() {
        Rounding::TowardNegative
    } else {
        Rounding::TowardPositive
    }
}

fn quantize_reached<W: Width>(
    _v: InRange<W>,
    _exp: i32,
    _dir: Rounding,
) -> Result<InRange<W>, Error> {
    kani::assert(false, "KERNEL_REACHED");
    Err(Error::InvalidInput)
}

fn multiple_reached<W: Width>(
    _x: InRange<W>,
    _step: InRange<W>,
    _dir: Rounding,
) -> Result<InRange<W>, Error> {
    kani::assert(false, "KERNEL_REACHED");
    Err(Error::InvalidInput)
}

fn unit_multiple_reached<W: Width>(
    _x: Unpacked,
    _step_exp: i32,
    _unit: u64,
    _zeros: u32,
    _dir: Rounding,
) -> Result<InRange<W>, Error> {
    kani::assert(false, "KERNEL_REACHED");
    Err(Error::InvalidInput)
}

fn general_multiple_reached<W: Width>(
    _x: Unpacked,
    _step: Unpacked,
    _dir: Rounding,
) -> Result<InRange<W>, Error> {
    kani::assert(false, "KERNEL_REACHED");
    Err(Error::InvalidInput)
}

fn strip_reached(_coeff: u64) -> (u64, u32) {
    kani::assert(false, "KERNEL_REACHED");
    (0, 0)
}

fn narrow_reached<W: Width>(_v: Unpacked, _dir: Option<Rounding>) -> Result<InRange<W>, Error> {
    kani::assert(false, "KERNEL_REACHED");
    Err(Error::InvalidInput)
}

/// The required result of rounding `x` to a multiple of `step` when either
/// is special or the step is not a positive value; `None` otherwise.
fn expected_multiple(f: &Format, x: u128, step: u128) -> Option<Result<u128, Error>> {
    let (kx, ks) = (kind(f, x), kind(f, step));
    if let Kind::Nan(neg, payload) = kx {
        return Some(Ok(quiet_nan_bits(f, neg, payload)));
    }
    if let Kind::Nan(neg, payload) = ks {
        return Some(Ok(quiet_nan_bits(f, neg, payload)));
    }
    let step_zero = matches!(ks, Kind::Finite) && is_zero(f, step);
    if step_zero {
        return Some(Err(Error::DivisionByZero));
    }
    if is_negative_sign(f, step) {
        return Some(Err(Error::InvalidInput));
    }
    match (kx, ks) {
        (Kind::Infinite(neg), Kind::Finite) => Some(Ok(infinity_bits(f, neg))),
        (_, Kind::Infinite(_)) => Some(Ok(quiet_nan_bits(f, false, 0))),
        _ => None,
    }
}

macro_rules! unary_special_proofs {
    ($($quantize:ident, $multiple:ident, $step_error:ident: $t:ty, $bits:ty, $f:expr;)*) => {$(
        #[kani::proof]
        #[kani::stub(crate::kernel::quantize, quantize_reached)]
        fn $quantize() {
            let x_bits: $bits = kani::any();
            let Ok(x) = <$t>::from_bits(x_bits) else {
                kani::assume(false);
                return;
            };
            let exp: i32 = kani::any();
            let dir = any_rounding();
            let want = match kind(&$f, u128::from(x_bits)) {
                Kind::Nan(neg, payload) => quiet_nan_bits(&$f, neg, payload),
                Kind::Infinite(_) => quiet_nan_bits(&$f, false, 0),
                Kind::Finite => {
                    kani::assume(false);
                    return;
                }
            };
            kani::cover!(
                matches!(kind(&$f, u128::from(x_bits)), Kind::Nan(true, _))
                    && (x_bits >> ($f.bits - 7)) & 1 == 1,
                "COVER_NEGATIVE_SIGNALING_NAN"
            );
            kani::cover!(
                matches!(kind(&$f, u128::from(x_bits)), Kind::Infinite(true)),
                "COVER_NEGATIVE_INFINITY"
            );
            let got = x.quantize(exp, dir);
            kani::assert(
                matches!(got, Ok(v) if u128::from(v.to_bits()) == want),
                "SPECIAL_RESULT",
            );
        }

        #[kani::proof]
        #[kani::stub(crate::kernel::round_to_multiple, multiple_reached)]
        fn $multiple() {
            let x_bits: $bits = kani::any();
            let s_bits: $bits = kani::any();
            let (Ok(x), Ok(step)) = (<$t>::from_bits(x_bits), <$t>::from_bits(s_bits)) else {
                kani::assume(false);
                return;
            };
            let dir = any_rounding();
            let (kx, ks) = (kind(&$f, u128::from(x_bits)), kind(&$f, u128::from(s_bits)));
            kani::assume(!matches!((kx, ks), (Kind::Finite, Kind::Finite)));
            let Some(want) = expected_multiple(&$f, u128::from(x_bits), u128::from(s_bits)) else {
                kani::assert(false, "SPECIAL_PAIR_HAS_RESULT");
                return;
            };
            kani::cover!(matches!((kx, ks), (Kind::Nan(..), Kind::Nan(..))), "COVER_TWO_NANS");
            kani::cover!(matches!((kx, ks), (Kind::Infinite(_), Kind::Nan(..))), "COVER_NAN_STEP");
            kani::cover!(
                matches!((kx, ks), (Kind::Infinite(_), Kind::Finite)) && is_zero(&$f, u128::from(s_bits)),
                "COVER_INFINITY_ZERO_STEP"
            );
            kani::cover!(
                matches!((kx, ks), (Kind::Infinite(_), Kind::Finite))
                    && is_negative_sign(&$f, u128::from(s_bits))
                    && !is_zero(&$f, u128::from(s_bits)),
                "COVER_INFINITY_NEGATIVE_STEP"
            );
            kani::cover!(matches!(ks, Kind::Infinite(true)), "COVER_NEGATIVE_INFINITE_STEP");
            kani::cover!(
                matches!((kx, ks), (Kind::Infinite(true), Kind::Finite)) && matches!(want, Ok(_)),
                "COVER_INFINITY_KEPT"
            );
            kani::cover!(matches!((kx, ks), (Kind::Finite, Kind::Infinite(false))), "COVER_POSITIVE_INFINITE_STEP");
            let got = x.round_to_multiple(step, dir);
            kani::assert(
                match (got, want) {
                    (Ok(v), Ok(w)) => u128::from(v.to_bits()) == w,
                    (Err(e), Err(w)) => e == w,
                    _ => false,
                },
                "SPECIAL_RESULT",
            );
        }

        #[kani::proof]
        #[kani::stub(crate::kernel::strip_trailing_zeros_64, strip_reached)]
        #[kani::stub(crate::kernel::round_to_unit_multiple_64, unit_multiple_reached)]
        #[kani::stub(crate::kernel::round_to_multiple_general, general_multiple_reached)]
        fn $step_error() {
            let x_bits: $bits = kani::any();
            let s_bits: $bits = kani::any();
            let (Ok(x), Ok(step)) = (<$t>::from_bits(x_bits), <$t>::from_bits(s_bits)) else {
                kani::assume(false);
                return;
            };
            let dir = any_rounding();
            let (kx, ks) = (kind(&$f, u128::from(x_bits)), kind(&$f, u128::from(s_bits)));
            kani::assume(matches!((kx, ks), (Kind::Finite, Kind::Finite)));
            let Some(want) = expected_multiple(&$f, u128::from(x_bits), u128::from(s_bits)) else {
                kani::assume(false);
                return;
            };
            kani::cover!(
                is_zero(&$f, u128::from(s_bits)) && !is_negative_sign(&$f, u128::from(s_bits)),
                "COVER_POSITIVE_ZERO_STEP"
            );
            kani::cover!(
                is_zero(&$f, u128::from(s_bits)) && is_negative_sign(&$f, u128::from(s_bits)),
                "COVER_NEGATIVE_ZERO_STEP"
            );
            kani::cover!(
                is_negative_sign(&$f, u128::from(s_bits)) && !is_zero(&$f, u128::from(s_bits)),
                "COVER_NEGATIVE_FINITE_STEP"
            );
            let got = x.round_to_multiple(step, dir);
            kani::assert(
                match (got, want) {
                    (Ok(v), Ok(w)) => u128::from(v.to_bits()) == w,
                    (Err(e), Err(w)) => e == w,
                    _ => false,
                },
                "SPECIAL_RESULT",
            );
        }
    )*};
}

unary_special_proofs! {
    quantize_special_32, multiple_special_32, multiple_step_error_32: Decimal32, u32, F32;
    quantize_special_64, multiple_special_64, multiple_step_error_64: Decimal64, u64, F64;
    quantize_special_128, multiple_special_128, multiple_step_error_128: Decimal128, u128, F128;
}

macro_rules! narrow_special_proofs {
    ($($name:ident: $small:ty, $sf:expr, $large:ty, $lbits:ty, $lf:expr, $rounded:ident;)*) => {$(
        #[kani::proof]
        #[kani::stub(crate::types::narrow, narrow_reached)]
        fn $name() {
            let bits: $lbits = kani::any();
            let Ok(value) = <$large>::from_bits(bits) else {
                kani::assume(false);
                return;
            };
            let want = match kind(&$lf, u128::from(bits)) {
                Kind::Nan(neg, payload) => quiet_nan_bits(&$sf, neg, payload),
                Kind::Infinite(neg) => infinity_bits(&$sf, neg),
                Kind::Finite => {
                    kani::assume(false);
                    return;
                }
            };
            kani::cover!(
                matches!(kind(&$lf, u128::from(bits)), Kind::Nan(_, p) if p >= 10_u128.pow($sf.digits - 1)),
                "COVER_PAYLOAD_DROPPED"
            );
            kani::cover!(
                matches!(kind(&$lf, u128::from(bits)), Kind::Nan(_, p) if p > 0 && p < 10_u128.pow($sf.digits - 1)),
                "COVER_PAYLOAD_KEPT"
            );
            kani::cover!(
                matches!(kind(&$lf, u128::from(bits)), Kind::Infinite(true)),
                "COVER_NEGATIVE_INFINITY"
            );
            let got = match any_direction() {
                None => <$small>::try_from(value),
                Some(d) => <$small>::$rounded(value, d),
            };
            kani::assert(
                matches!(got, Ok(v) if u128::from(v.to_bits()) == want),
                "SPECIAL_RESULT",
            );
        }
    )*};
}

narrow_special_proofs! {
    narrow_special_64_to_32: Decimal32, F32, Decimal64, u64, F64, from_d64_rounded;
    narrow_special_128_to_32: Decimal32, F32, Decimal128, u128, F128, from_d128_rounded;
    narrow_special_128_to_64: Decimal64, F64, Decimal128, u128, F128, from_d128_rounded;
}
