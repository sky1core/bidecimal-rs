//! Public quantize, rounding to a multiple and narrowing width conversion with
//! finite operands.
//!
//! The finite operation (`kernel::quantize`, `kernel::round_to_multiple` or
//! `types::narrow`) is replaced by a stub that asserts the range of its
//! operands, records its arguments and returns any in-range value of the
//! result width or any error. The public result must be the encoding of the
//! returned value, the returned error, or for a narrowing overflow the
//! docs/SPEC.md overflow value for the sign of the operand.

use core::sync::atomic::{AtomicI32, Ordering};

use crate::addsub_proofs::{
    Calls, F32, F64, F128, Format, any_direction, any_general_result, finite_bits, in_range,
    overflow_result,
};
use crate::layout::{InRange, Unpacked, Width, decode_32, decode_64, decode_128};
use crate::{Decimal32, Decimal64, Decimal128, Error, Rounding};

/// The second operand recorded for the one-operand functions.
const NO_OPERAND: Unpacked = Unpacked {
    neg: false,
    coeff: 0,
    exp: 0,
};

static QUANTIZE: Calls = Calls::new();
static QUANTIZE_EXP: AtomicI32 = AtomicI32::new(0);
static MULTIPLE: Calls = Calls::new();
static NARROW: Calls = Calls::new();

fn any_rounding() -> Rounding {
    if kani::any() {
        Rounding::TowardNegative
    } else {
        Rounding::TowardPositive
    }
}

/// The interchange format with the precision of `W`.
fn format_of<W: Width>() -> &'static Format {
    match W::LAYOUT.digits {
        7 => &F32,
        16 => &F64,
        _ => &F128,
    }
}

/// The required public result for the result recorded in `calls`: the
/// encoding of a value, `overflow` for `Err(Overflow)`, and any other error.
fn required(calls: &Calls, f: &Format, overflow: Result<u128, Error>) -> Result<u128, Error> {
    match calls.outcome.load(Ordering::SeqCst) {
        0 => Ok(finite_bits(f, calls.result.load())),
        1 => overflow,
        2 => Err(Error::Inexact),
        3 => Err(Error::DivisionByZero),
        _ => Err(Error::InvalidInput),
    }
}

/// Stub of `kernel::quantize`; asserts that the operand is in the range of
/// `W`. The operation flag of `Calls` is recorded as `false`.
fn quantize_stub<W: Width>(
    value: InRange<W>,
    exp: i32,
    dir: Rounding,
) -> Result<InRange<W>, Error> {
    let v = value.unpacked();
    kani::assert(in_range(format_of::<W>(), v), "QUANTIZE_REQUIRES");
    QUANTIZE.record(v, NO_OPERAND, false, Some(dir), W::LAYOUT.digits);
    QUANTIZE_EXP.store(exp, Ordering::SeqCst);
    any_general_result::<W>(&QUANTIZE)
}

/// Stub of `kernel::round_to_multiple`; asserts that both operands are in the
/// range of `W`. The operation flag of `Calls` is recorded as `false`.
fn multiple_stub<W: Width>(
    x: InRange<W>,
    step: InRange<W>,
    dir: Rounding,
) -> Result<InRange<W>, Error> {
    let (x, step) = (x.unpacked(), step.unpacked());
    kani::assert(
        in_range(format_of::<W>(), x) && in_range(format_of::<W>(), step),
        "MULTIPLE_REQUIRES",
    );
    MULTIPLE.record(x, step, false, Some(dir), W::LAYOUT.digits);
    any_general_result::<W>(&MULTIPLE)
}

/// Stub of `types::narrow`; asserts that the value is in the Decimal128
/// range. The operation flag of `Calls` is recorded as `false`.
fn narrow_stub<W: Width>(value: Unpacked, dir: Option<Rounding>) -> Result<InRange<W>, Error> {
    kani::assert(in_range(&F128, value), "NARROW_REQUIRES");
    NARROW.record(value, NO_OPERAND, false, dir, W::LAYOUT.digits);
    any_general_result::<W>(&NARROW)
}

macro_rules! same_width_proofs {
    ($($quantize:ident, $multiple:ident: $t:ty, $bits:ty, $decode:ident, $f:expr;)*) => {$(
        #[kani::proof]
        #[kani::stub(crate::kernel::quantize, quantize_stub)]
        fn $quantize() {
            let bits: $bits = kani::any();
            let Ok(x) = $decode(bits) else {
                kani::assume(false);
                return;
            };
            let Ok(value) = <$t>::from_bits(bits) else {
                kani::assert(false, "FINITE_STORAGE");
                return;
            };
            let exp: i32 = kani::any();
            let dir = any_rounding();
            let got = value.quantize(exp, dir);
            kani::assert(
                QUANTIZE.called_with(x, NO_OPERAND, false, Some(dir), $f.digits)
                    && QUANTIZE_EXP.load(Ordering::SeqCst) == exp,
                "KERNEL_CALL",
            );
            let want = required(&QUANTIZE, &$f, Err(Error::Overflow));
            kani::cover!(x.coeff == 0 && x.neg, "COVER_NEGATIVE_ZERO");
            kani::assert(got.map(|r| u128::from(r.to_bits())) == want, "ROUTE_RESULT");
        }

        #[kani::proof]
        #[kani::stub(crate::kernel::round_to_multiple, multiple_stub)]
        fn $multiple() {
            let x_bits: $bits = kani::any();
            let s_bits: $bits = kani::any();
            let (Ok(x), Ok(step)) = ($decode(x_bits), $decode(s_bits)) else {
                kani::assume(false);
                return;
            };
            let (Ok(a), Ok(b)) = (<$t>::from_bits(x_bits), <$t>::from_bits(s_bits)) else {
                kani::assert(false, "FINITE_STORAGE");
                return;
            };
            let dir = any_rounding();
            let got = a.round_to_multiple(b, dir);
            kani::assert(
                MULTIPLE.called_with(x, step, false, Some(dir), $f.digits),
                "KERNEL_CALL",
            );
            let want = required(&MULTIPLE, &$f, Err(Error::Overflow));
            kani::cover!(step.coeff == 0, "COVER_ZERO_STEP");
            kani::cover!(step.neg && step.coeff != 0, "COVER_NEGATIVE_STEP");
            kani::assert(got.map(|r| u128::from(r.to_bits())) == want, "ROUTE_RESULT");
        }
    )*};
}

same_width_proofs! {
    quantize_32, multiple_32: Decimal32, u32, decode_32, F32;
    quantize_64, multiple_64: Decimal64, u64, decode_64, F64;
    quantize_128, multiple_128: Decimal128, u128, decode_128, F128;
}

macro_rules! narrow_proofs {
    ($($name:ident: $small:ty, $sf:expr, $large:ty, $lbits:ty, $decode:ident, $rounded:ident;)*) => {$(
        #[kani::proof]
        #[kani::stub(crate::types::narrow, narrow_stub)]
        fn $name() {
            let bits: $lbits = kani::any();
            let Ok(v) = $decode(bits) else {
                kani::assume(false);
                return;
            };
            let Ok(value) = <$large>::from_bits(bits) else {
                kani::assert(false, "FINITE_STORAGE");
                return;
            };
            let dir = any_direction();
            let got = match dir {
                None => <$small>::try_from(value),
                Some(d) => <$small>::$rounded(value, d),
            };
            kani::assert(NARROW.called_with(v, NO_OPERAND, false, dir, $sf.digits), "KERNEL_CALL");
            let want = required(&NARROW, &$sf, overflow_result(&$sf, v.neg, dir));
            kani::cover!(
                NARROW.outcome.load(Ordering::SeqCst) == 1 && v.neg && dir.is_some(),
                "COVER_NEGATIVE_DIRECTED_OVERFLOW"
            );
            kani::cover!(v.coeff == 0 && v.neg, "COVER_NEGATIVE_ZERO");
            kani::assert(got.map(|r| u128::from(r.to_bits())) == want, "ROUTE_RESULT");
        }
    )*};
}

narrow_proofs! {
    narrow_64_to_32: Decimal32, F32, Decimal64, u64, decode_64, from_d64_rounded;
    narrow_128_to_32: Decimal32, F32, Decimal128, u128, decode_128, from_d128_rounded;
    narrow_128_to_64: Decimal64, F64, Decimal128, u128, decode_128, from_d128_rounded;
}
