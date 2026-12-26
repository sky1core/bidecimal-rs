//! Public multiplication and division.
//!
//! `special_*`: an infinite or NaN operand, or division by a finite zero. The
//! required result bits are computed from the operand bits by the rules of
//! docs/SPEC.md "Infinity and NaN", "Multiplication" and "Division", using the
//! interchange-format parameters written out in `addsub_proofs`. The finite
//! kernels are replaced by stubs that fail when reached, so each harness also
//! shows that these inputs never reach finite arithmetic.
//!
//! `route_*`: two finite operands. The kernels are replaced by stubs that
//! assert the Decimal128 range of both operands, record the call and return
//! any in-range value of the result width or any error. The public result must
//! be the encoding of the kernel value, or for an overflow the docs/SPEC.md
//! overflow value for the sign of the exact product or quotient.

use crate::addsub_proofs::{
    Calls, F32, F64, F128, Format, Kind, any_direction, any_general_result, finite_bits, in_range,
    infinity_bits, kind, mask, overflow_result, quiet_nan_bits,
};
use crate::layout::{InRange, Unpacked, Width, decode_32, decode_64, decode_128};
use crate::{Decimal32, Decimal64, Decimal128, Error, Rounding};

#[derive(Clone, Copy)]
enum Operand {
    Finite { neg: bool, zero: bool },
    Infinite(bool),
    Nan(bool, u128),
}

/// The class of an accepted encoding. A zero coefficient exists only in the
/// form whose two bits after the sign are not `11`, with the coefficient field
/// clear (IEEE 754-2019 3.5.2).
fn operand(f: &Format, bits: u128) -> Operand {
    match kind(f, bits) {
        Kind::Infinite(neg) => Operand::Infinite(neg),
        Kind::Nan(neg, payload) => Operand::Nan(neg, payload),
        Kind::Finite => Operand::Finite {
            neg: (bits >> (f.bits - 1)) & 1 == 1,
            zero: (bits >> (f.bits - 3)) & 0b11 != 0b11 && bits & mask(f.trail_bits + 3) == 0,
        },
    }
}

/// Zero with sign `neg` at the least exponent: the biased exponent and the
/// coefficient are zero.
fn least_zero_bits(f: &Format, neg: bool) -> u128 {
    u128::from(neg) << (f.bits - 1)
}

/// The required product bits when an operand is special; `None` for two finite operands.
fn expected_mul(r: &Format, a: Operand, b: Operand) -> Option<u128> {
    match (a, b) {
        (Operand::Nan(neg, payload), _) | (_, Operand::Nan(neg, payload)) => {
            Some(quiet_nan_bits(r, neg, payload))
        }
        (Operand::Infinite(x), Operand::Infinite(y)) => Some(infinity_bits(r, x != y)),
        (Operand::Infinite(x), Operand::Finite { neg: y, zero })
        | (Operand::Finite { neg: y, zero }, Operand::Infinite(x)) => Some(if zero {
            quiet_nan_bits(r, false, 0)
        } else {
            infinity_bits(r, x != y)
        }),
        (Operand::Finite { .. }, Operand::Finite { .. }) => None,
    }
}

/// The required quotient bits when an operand is special or the divisor is a
/// finite zero; `None` otherwise.
fn expected_div(r: &Format, a: Operand, b: Operand) -> Option<u128> {
    match (a, b) {
        (Operand::Nan(neg, payload), _) | (_, Operand::Nan(neg, payload)) => {
            Some(quiet_nan_bits(r, neg, payload))
        }
        (Operand::Infinite(_), Operand::Infinite(_)) => Some(quiet_nan_bits(r, false, 0)),
        (Operand::Infinite(x), Operand::Finite { neg: y, .. }) => Some(infinity_bits(r, x != y)),
        (Operand::Finite { neg: x, .. }, Operand::Infinite(y)) => Some(least_zero_bits(r, x != y)),
        (
            Operand::Finite {
                neg: x,
                zero: dividend_zero,
            },
            Operand::Finite { neg: y, zero: true },
        ) => Some(if dividend_zero {
            quiet_nan_bits(r, false, 0)
        } else {
            infinity_bits(r, x != y)
        }),
        (Operand::Finite { .. }, Operand::Finite { zero: false, .. }) => None,
    }
}

fn kernel_reached<W: Width>(
    _a: Unpacked,
    _b: Unpacked,
    _dir: Option<Rounding>,
) -> Result<InRange<W>, Error> {
    kani::assert(false, "KERNEL_REACHED");
    Err(Error::InvalidInput)
}

macro_rules! special_proofs {
    ($($name:ident: $r:ty, $rf:expr, $a:ty, $abits:ty, $af:expr, $b:ty, $bbits:ty, $bf:expr;)*) => {$(
        #[kani::proof]
        #[kani::stub(crate::kernel::mul, kernel_reached)]
        #[kani::stub(crate::kernel::div, kernel_reached)]
        fn $name() {
            let a_bits: $abits = kani::any();
            let b_bits: $bbits = kani::any();
            let (Ok(a), Ok(b)) = (<$a>::from_bits(a_bits), <$b>::from_bits(b_bits)) else {
                kani::assume(false);
                return;
            };
            let ka = operand(&$af, u128::from(a_bits));
            let kb = operand(&$bf, u128::from(b_bits));
            let divide: bool = kani::any();
            let dir = any_direction();
            let want = if divide {
                expected_div(&$rf, ka, kb)
            } else {
                expected_mul(&$rf, ka, kb)
            };
            kani::assume(want.is_some());
            kani::cover!(
                matches!((ka, kb), (Operand::Nan(..), Operand::Nan(..))),
                "COVER_TWO_NANS"
            );
            kani::cover!(
                matches!((ka, kb), (Operand::Finite { .. }, Operand::Nan(..))),
                "COVER_SECOND_NAN"
            );
            kani::cover!(
                !divide
                    && matches!(
                        (ka, kb),
                        (Operand::Finite { zero: true, .. }, Operand::Infinite(_))
                    ),
                "COVER_ZERO_TIMES_INFINITY"
            );
            kani::cover!(
                !divide
                    && matches!(
                        (ka, kb),
                        (Operand::Infinite(_), Operand::Finite { zero: false, .. })
                    ),
                "COVER_INFINITY_TIMES_NONZERO"
            );
            kani::cover!(
                divide && matches!((ka, kb), (Operand::Infinite(_), Operand::Infinite(_))),
                "COVER_INFINITY_OVER_INFINITY"
            );
            kani::cover!(
                divide && matches!((ka, kb), (Operand::Finite { .. }, Operand::Infinite(_))),
                "COVER_FINITE_OVER_INFINITY"
            );
            kani::cover!(
                divide
                    && matches!(
                        (ka, kb),
                        (Operand::Finite { zero: true, .. }, Operand::Finite { zero: true, .. })
                    ),
                "COVER_ZERO_OVER_ZERO"
            );
            kani::cover!(
                divide
                    && matches!(
                        (ka, kb),
                        (Operand::Finite { zero: false, .. }, Operand::Finite { zero: true, .. })
                    ),
                "COVER_NONZERO_OVER_ZERO"
            );
            let got = match (divide, dir) {
                (false, None) => <$r>::mul(a, b),
                (false, Some(d)) => <$r>::mul_rounded(a, b, d),
                (true, None) => <$r>::div(a, b),
                (true, Some(d)) => <$r>::div_rounded(a, b, d),
            };
            kani::assert(
                matches!((got, want), (Ok(v), Some(w)) if u128::from(v.to_bits()) == w),
                "SPECIAL_RESULT",
            );
        }
    )*};
}

special_proofs! {
    special_32_32_32: Decimal32, F32, Decimal32, u32, F32, Decimal32, u32, F32;
    special_32_32_64: Decimal32, F32, Decimal32, u32, F32, Decimal64, u64, F64;
    special_32_32_128: Decimal32, F32, Decimal32, u32, F32, Decimal128, u128, F128;
    special_32_64_32: Decimal32, F32, Decimal64, u64, F64, Decimal32, u32, F32;
    special_32_64_64: Decimal32, F32, Decimal64, u64, F64, Decimal64, u64, F64;
    special_32_64_128: Decimal32, F32, Decimal64, u64, F64, Decimal128, u128, F128;
    special_32_128_32: Decimal32, F32, Decimal128, u128, F128, Decimal32, u32, F32;
    special_32_128_64: Decimal32, F32, Decimal128, u128, F128, Decimal64, u64, F64;
    special_32_128_128: Decimal32, F32, Decimal128, u128, F128, Decimal128, u128, F128;
    special_64_32_32: Decimal64, F64, Decimal32, u32, F32, Decimal32, u32, F32;
    special_64_32_64: Decimal64, F64, Decimal32, u32, F32, Decimal64, u64, F64;
    special_64_32_128: Decimal64, F64, Decimal32, u32, F32, Decimal128, u128, F128;
    special_64_64_32: Decimal64, F64, Decimal64, u64, F64, Decimal32, u32, F32;
    special_64_64_64: Decimal64, F64, Decimal64, u64, F64, Decimal64, u64, F64;
    special_64_64_128: Decimal64, F64, Decimal64, u64, F64, Decimal128, u128, F128;
    special_64_128_32: Decimal64, F64, Decimal128, u128, F128, Decimal32, u32, F32;
    special_64_128_64: Decimal64, F64, Decimal128, u128, F128, Decimal64, u64, F64;
    special_64_128_128: Decimal64, F64, Decimal128, u128, F128, Decimal128, u128, F128;
    special_128_32_32: Decimal128, F128, Decimal32, u32, F32, Decimal32, u32, F32;
    special_128_32_64: Decimal128, F128, Decimal32, u32, F32, Decimal64, u64, F64;
    special_128_32_128: Decimal128, F128, Decimal32, u32, F32, Decimal128, u128, F128;
    special_128_64_32: Decimal128, F128, Decimal64, u64, F64, Decimal32, u32, F32;
    special_128_64_64: Decimal128, F128, Decimal64, u64, F64, Decimal64, u64, F64;
    special_128_64_128: Decimal128, F128, Decimal64, u64, F64, Decimal128, u128, F128;
    special_128_128_32: Decimal128, F128, Decimal128, u128, F128, Decimal32, u32, F32;
    special_128_128_64: Decimal128, F128, Decimal128, u128, F128, Decimal64, u64, F64;
    special_128_128_128: Decimal128, F128, Decimal128, u128, F128, Decimal128, u128, F128;
}

static MUL: Calls = Calls::new();
static DIV: Calls = Calls::new();

/// Stub of `kernel::mul`; asserts the Decimal128 range of both operands. The
/// operation flag of `Calls` is recorded as `false`.
fn mul_stub<W: Width>(
    a: Unpacked,
    b: Unpacked,
    dir: Option<Rounding>,
) -> Result<InRange<W>, Error> {
    kani::assert(in_range(&F128, a) && in_range(&F128, b), "MUL_REQUIRES");
    MUL.record(a, b, false, dir, W::LAYOUT.digits);
    any_general_result::<W>(&MUL)
}

/// Stub of `kernel::div`; asserts the Decimal128 range of both operands. The
/// operation flag of `Calls` is recorded as `false`.
fn div_stub<W: Width>(
    a: Unpacked,
    b: Unpacked,
    dir: Option<Rounding>,
) -> Result<InRange<W>, Error> {
    kani::assert(in_range(&F128, a) && in_range(&F128, b), "DIV_REQUIRES");
    DIV.record(a, b, false, dir, W::LAYOUT.digits);
    any_general_result::<W>(&DIV)
}

macro_rules! route_proofs {
    ($($name:ident: $r:ty, $rf:expr, $a:ty, $abits:ty, $decode_a:ident, $b:ty, $bbits:ty, $decode_b:ident;)*) => {$(
        #[kani::proof]
        #[kani::stub(crate::kernel::mul, mul_stub)]
        #[kani::stub(crate::kernel::div, div_stub)]
        fn $name() {
            let a_bits: $abits = kani::any();
            let b_bits: $bbits = kani::any();
            let (Ok(x), Ok(y)) = ($decode_a(a_bits), $decode_b(b_bits)) else {
                kani::assume(false);
                return;
            };
            let (Ok(a), Ok(b)) = (<$a>::from_bits(a_bits), <$b>::from_bits(b_bits)) else {
                kani::assert(false, "FINITE_STORAGE");
                return;
            };
            let divide: bool = kani::any();
            let dir = any_direction();
            let got = match (divide, dir) {
                (false, None) => <$r>::mul(a, b),
                (false, Some(d)) => <$r>::mul_rounded(a, b, d),
                (true, None) => <$r>::div(a, b),
                (true, Some(d)) => <$r>::div_rounded(a, b, d),
            };
            let neg = x.neg != y.neg;
            let want = if divide && y.coeff == 0 {
                kani::assert(MUL.count() == 0 && DIV.count() == 0, "NO_KERNEL_FOR_ZERO_DIVISOR");
                Ok(if x.coeff == 0 {
                    quiet_nan_bits(&$rf, false, 0)
                } else {
                    infinity_bits(&$rf, neg)
                })
            } else {
                let (calls, other) = if divide { (&DIV, &MUL) } else { (&MUL, &DIV) };
                kani::assert(calls.called_with(x, y, false, dir, $rf.digits), "KERNEL_CALL");
                kani::assert(other.count() == 0, "OTHER_KERNEL_NOT_CALLED");
                match calls.outcome.load(core::sync::atomic::Ordering::SeqCst) {
                    0 => Ok(finite_bits(&$rf, calls.result.load())),
                    1 => overflow_result(&$rf, neg, dir),
                    2 => Err(Error::Inexact),
                    3 => Err(Error::DivisionByZero),
                    _ => Err(Error::InvalidInput),
                }
            };
            kani::cover!(
                MUL.count() == 1 && MUL.outcome.load(core::sync::atomic::Ordering::SeqCst) == 0,
                "COVER_PRODUCT"
            );
            kani::cover!(
                DIV.count() == 1
                    && neg
                    && dir.is_some()
                    && DIV.outcome.load(core::sync::atomic::Ordering::SeqCst) == 1,
                "COVER_NEGATIVE_QUOTIENT_OVERFLOW"
            );
            kani::cover!(divide && y.coeff == 0 && x.coeff != 0, "COVER_NONZERO_OVER_ZERO");
            kani::assert(got.map(|v| u128::from(v.to_bits())) == want, "ROUTE_RESULT");
        }
    )*};
}

route_proofs! {
    route_32_32_32: Decimal32, F32, Decimal32, u32, decode_32, Decimal32, u32, decode_32;
    route_32_32_64: Decimal32, F32, Decimal32, u32, decode_32, Decimal64, u64, decode_64;
    route_32_32_128: Decimal32, F32, Decimal32, u32, decode_32, Decimal128, u128, decode_128;
    route_32_64_32: Decimal32, F32, Decimal64, u64, decode_64, Decimal32, u32, decode_32;
    route_32_64_64: Decimal32, F32, Decimal64, u64, decode_64, Decimal64, u64, decode_64;
    route_32_64_128: Decimal32, F32, Decimal64, u64, decode_64, Decimal128, u128, decode_128;
    route_32_128_32: Decimal32, F32, Decimal128, u128, decode_128, Decimal32, u32, decode_32;
    route_32_128_64: Decimal32, F32, Decimal128, u128, decode_128, Decimal64, u64, decode_64;
    route_32_128_128: Decimal32, F32, Decimal128, u128, decode_128, Decimal128, u128, decode_128;
    route_64_32_32: Decimal64, F64, Decimal32, u32, decode_32, Decimal32, u32, decode_32;
    route_64_32_64: Decimal64, F64, Decimal32, u32, decode_32, Decimal64, u64, decode_64;
    route_64_32_128: Decimal64, F64, Decimal32, u32, decode_32, Decimal128, u128, decode_128;
    route_64_64_32: Decimal64, F64, Decimal64, u64, decode_64, Decimal32, u32, decode_32;
    route_64_64_64: Decimal64, F64, Decimal64, u64, decode_64, Decimal64, u64, decode_64;
    route_64_64_128: Decimal64, F64, Decimal64, u64, decode_64, Decimal128, u128, decode_128;
    route_64_128_32: Decimal64, F64, Decimal128, u128, decode_128, Decimal32, u32, decode_32;
    route_64_128_64: Decimal64, F64, Decimal128, u128, decode_128, Decimal64, u64, decode_64;
    route_64_128_128: Decimal64, F64, Decimal128, u128, decode_128, Decimal128, u128, decode_128;
    route_128_32_32: Decimal128, F128, Decimal32, u32, decode_32, Decimal32, u32, decode_32;
    route_128_32_64: Decimal128, F128, Decimal32, u32, decode_32, Decimal64, u64, decode_64;
    route_128_32_128: Decimal128, F128, Decimal32, u32, decode_32, Decimal128, u128, decode_128;
    route_128_64_32: Decimal128, F128, Decimal64, u64, decode_64, Decimal32, u32, decode_32;
    route_128_64_64: Decimal128, F128, Decimal64, u64, decode_64, Decimal64, u64, decode_64;
    route_128_64_128: Decimal128, F128, Decimal64, u64, decode_64, Decimal128, u128, decode_128;
    route_128_128_32: Decimal128, F128, Decimal128, u128, decode_128, Decimal32, u32, decode_32;
    route_128_128_64: Decimal128, F128, Decimal128, u128, decode_128, Decimal64, u64, decode_64;
    route_128_128_128: Decimal128, F128, Decimal128, u128, decode_128, Decimal128, u128, decode_128;
}
