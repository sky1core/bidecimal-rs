//! Public addition and subtraction.
//!
//! `special_*`: results with an infinite or NaN operand, computed from the
//! operand bits by the rules of docs/SPEC.md "Infinity and NaN" and "Addition
//! and Subtraction".
//!
//! `route_*`: two finite operands, with the arithmetic kernels and the
//! overflow sign replaced by stubs that return arbitrary results. Each stub
//! asserts the precondition of the function it replaces and records its
//! arguments and result. The public result must be the encoding of the kernel
//! result, or for an overflow the docs/SPEC.md overflow value for the recorded
//! sign.
//!
//! Interchange-format parameters are written out here, not taken from the
//! library.

use core::sync::atomic::{AtomicBool, AtomicI32, AtomicU8, AtomicU32, AtomicU64, Ordering};

use crate::layout::{InRange, Unpacked, Width, decode_32, decode_64, decode_128};
use crate::{Decimal32, Decimal64, Decimal128, Error, Rounding};

pub(super) struct Format {
    pub(super) bits: u32,
    pub(super) trail_bits: u32,
    pub(super) digits: u32,
    pub(super) bias: i32,
    pub(super) qmax: i32,
}

pub(super) const F32: Format = Format {
    bits: 32,
    trail_bits: 20,
    digits: 7,
    bias: 101,
    qmax: 90,
};

pub(super) const F64: Format = Format {
    bits: 64,
    trail_bits: 50,
    digits: 16,
    bias: 398,
    qmax: 369,
};

pub(super) const F128: Format = Format {
    bits: 128,
    trail_bits: 110,
    digits: 34,
    bias: 6176,
    qmax: 6111,
};

#[derive(Clone, Copy)]
pub(super) enum Kind {
    Finite,
    Infinite(bool),
    Nan(bool, u128),
}

pub(super) fn mask(width: u32) -> u128 {
    (1_u128 << width) - 1
}

pub(super) fn kind(f: &Format, bits: u128) -> Kind {
    let neg = (bits >> (f.bits - 1)) & 1 == 1;
    match (bits >> (f.bits - 6)) & 0b11111 {
        0b11110 => Kind::Infinite(neg),
        0b11111 => Kind::Nan(neg, bits & mask(f.trail_bits)),
        _ => Kind::Finite,
    }
}

pub(super) fn infinity_bits(f: &Format, neg: bool) -> u128 {
    (u128::from(neg) << (f.bits - 1)) | (0b11110 << (f.bits - 6))
}

pub(super) fn quiet_nan_bits(f: &Format, neg: bool, payload: u128) -> u128 {
    let payload = if payload < 10_u128.pow(f.digits - 1) {
        payload
    } else {
        0
    };
    (u128::from(neg) << (f.bits - 1)) | (0b11111 << (f.bits - 6)) | payload
}

/// The required result bits when an operand is special; `None` for two finite operands.
fn expected(result: &Format, a: Kind, b: Kind, subtract: bool) -> Option<u128> {
    match (a, b) {
        (Kind::Nan(neg, payload), _) | (_, Kind::Nan(neg, payload)) => {
            Some(quiet_nan_bits(result, neg, payload))
        }
        (Kind::Infinite(x), Kind::Infinite(y)) => Some(if x == (y != subtract) {
            infinity_bits(result, x)
        } else {
            quiet_nan_bits(result, false, 0)
        }),
        (Kind::Infinite(x), Kind::Finite) => Some(infinity_bits(result, x)),
        (Kind::Finite, Kind::Infinite(y)) => Some(infinity_bits(result, y != subtract)),
        (Kind::Finite, Kind::Finite) => None,
    }
}

pub(super) fn any_direction() -> Option<Rounding> {
    match kani::any::<u8>() % 3 {
        0 => None,
        1 => Some(Rounding::TowardNegative),
        _ => Some(Rounding::TowardPositive),
    }
}

macro_rules! special_proofs {
    ($($name:ident: $r:ty, $rf:expr, $a:ty, $abits:ty, $af:expr, $b:ty, $bbits:ty, $bf:expr;)*) => {$(
        #[kani::proof]
        fn $name() {
            let a_bits: $abits = kani::any();
            let b_bits: $bbits = kani::any();
            let (Ok(a), Ok(b)) = (<$a>::from_bits(a_bits), <$b>::from_bits(b_bits)) else {
                kani::assume(false);
                return;
            };
            let ka = kind(&$af, u128::from(a_bits));
            let kb = kind(&$bf, u128::from(b_bits));
            let subtract: bool = kani::any();
            let dir = any_direction();
            let want = expected(&$rf, ka, kb, subtract);
            kani::assume(want.is_some());
            kani::cover!(matches!((ka, kb), (Kind::Nan(..), Kind::Nan(..))), "COVER_TWO_NANS");
            kani::cover!(matches!((ka, kb), (Kind::Finite, Kind::Nan(..))), "COVER_SECOND_NAN");
            kani::cover!(
                matches!((ka, kb), (Kind::Infinite(x), Kind::Infinite(y)) if x != (y != subtract)),
                "COVER_INVALID_INFINITIES"
            );
            kani::cover!(matches!((ka, kb), (Kind::Finite, Kind::Infinite(_))), "COVER_SECOND_INFINITY");
            let got = match (subtract, dir) {
                (false, None) => <$r>::add(a, b),
                (true, None) => <$r>::sub(a, b),
                (false, Some(d)) => <$r>::add_rounded(a, b, d),
                (true, Some(d)) => <$r>::sub_rounded(a, b, d),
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

pub(super) fn in_range(f: &Format, v: Unpacked) -> bool {
    v.coeff < 10_u128.pow(f.digits) && v.exp >= -f.bias && v.exp <= f.qmax
}

/// The BID encoding of in-range finite fields (IEEE 754-2019 3.5.2).
pub(super) fn finite_bits(f: &Format, v: Unpacked) -> u128 {
    let sign = u128::from(v.neg) << (f.bits - 1);
    let biased = (v.exp + f.bias) as u128;
    if v.coeff < 1 << (f.trail_bits + 3) {
        sign | (biased << (f.trail_bits + 3)) | v.coeff
    } else {
        sign | (0b11 << (f.bits - 3))
            | (biased << (f.trail_bits + 1))
            | (v.coeff & mask(f.trail_bits + 1))
    }
}

/// The docs/SPEC.md result of an overflow with sign `neg`.
pub(super) fn overflow_result(f: &Format, neg: bool, dir: Option<Rounding>) -> Result<u128, Error> {
    let max = Unpacked {
        neg,
        coeff: 10_u128.pow(f.digits) - 1,
        exp: f.qmax,
    };
    match (dir, neg) {
        (None, _) => Err(Error::Overflow),
        (Some(Rounding::TowardPositive), false) | (Some(Rounding::TowardNegative), true) => {
            Ok(infinity_bits(f, neg))
        }
        _ => Ok(finite_bits(f, max)),
    }
}

fn direction_code(dir: Option<Rounding>) -> u8 {
    match dir {
        None => 0,
        Some(Rounding::TowardNegative) => 1,
        Some(Rounding::TowardPositive) => 2,
    }
}

pub(super) struct Fields {
    neg: AtomicBool,
    high: AtomicU64,
    low: AtomicU64,
    exp: AtomicI32,
}

impl Fields {
    const fn new() -> Self {
        Self {
            neg: AtomicBool::new(false),
            high: AtomicU64::new(0),
            low: AtomicU64::new(0),
            exp: AtomicI32::new(0),
        }
    }

    fn store(&self, v: Unpacked) {
        self.neg.store(v.neg, Ordering::SeqCst);
        self.high.store((v.coeff >> 64) as u64, Ordering::SeqCst);
        self.low.store(v.coeff as u64, Ordering::SeqCst);
        self.exp.store(v.exp, Ordering::SeqCst);
    }

    pub(super) fn load(&self) -> Unpacked {
        Unpacked {
            neg: self.neg.load(Ordering::SeqCst),
            coeff: (u128::from(self.high.load(Ordering::SeqCst)) << 64)
                | u128::from(self.low.load(Ordering::SeqCst)),
            exp: self.exp.load(Ordering::SeqCst),
        }
    }
}

/// The calls of one stubbed function: how many, the last arguments, the
/// result width, and the result.
pub(super) struct Calls {
    count: AtomicU8,
    x: Fields,
    y: Fields,
    subtract: AtomicBool,
    dir: AtomicU8,
    digits: AtomicU32,
    /// 0 `None`/`Ok`; 1 `Some`/`Err(Overflow)`; 2 `Err(Inexact)`; 3 `Err(DivisionByZero)`; 4 `Err(InvalidInput)`.
    pub(super) outcome: AtomicU8,
    pub(super) result: Fields,
}

impl Calls {
    pub(super) const fn new() -> Self {
        Self {
            count: AtomicU8::new(0),
            x: Fields::new(),
            y: Fields::new(),
            subtract: AtomicBool::new(false),
            dir: AtomicU8::new(0),
            digits: AtomicU32::new(0),
            outcome: AtomicU8::new(0),
            result: Fields::new(),
        }
    }

    pub(super) fn record(
        &self,
        x: Unpacked,
        y: Unpacked,
        subtract: bool,
        dir: Option<Rounding>,
        digits: u32,
    ) {
        self.count.fetch_add(1, Ordering::SeqCst);
        self.x.store(x);
        self.y.store(y);
        self.subtract.store(subtract, Ordering::SeqCst);
        self.dir.store(direction_code(dir), Ordering::SeqCst);
        self.digits.store(digits, Ordering::SeqCst);
    }

    pub(super) fn count(&self) -> u8 {
        self.count.load(Ordering::SeqCst)
    }

    pub(super) fn called_with(
        &self,
        x: Unpacked,
        y: Unpacked,
        subtract: bool,
        dir: Option<Rounding>,
        digits: u32,
    ) -> bool {
        let same =
            |a: Unpacked, b: Unpacked| a.neg == b.neg && a.coeff == b.coeff && a.exp == b.exp;
        self.count() == 1
            && same(self.x.load(), x)
            && same(self.y.load(), y)
            && self.subtract.load(Ordering::SeqCst) == subtract
            && self.dir.load(Ordering::SeqCst) == direction_code(dir)
            && self.digits.load(Ordering::SeqCst) == digits
    }
}

static FAST: Calls = Calls::new();
static GENERAL: Calls = Calls::new();
static NARROW: Calls = Calls::new();
static SIGN: Calls = Calls::new();

/// Arbitrary in-range fields of width `W`.
fn any_fields<W: Width>() -> Unpacked {
    let v = Unpacked {
        neg: kani::any(),
        coeff: kani::any(),
        exp: kani::any(),
    };
    kani::assume(v.coeff < 10_u128.pow(W::LAYOUT.digits));
    kani::assume(v.exp >= W::LAYOUT.qmin && v.exp <= W::LAYOUT.qmax);
    v
}

pub(super) fn any_general_result<W: Width>(calls: &Calls) -> Result<InRange<W>, Error> {
    let outcome = kani::any::<u8>() % 5;
    calls.outcome.store(outcome, Ordering::SeqCst);
    match outcome {
        0 => {
            let v = any_fields::<W>();
            calls.result.store(v);
            Ok(InRange::unchecked(v))
        }
        1 => Err(Error::Overflow),
        2 => Err(Error::Inexact),
        3 => Err(Error::DivisionByZero),
        _ => Err(Error::InvalidInput),
    }
}

/// Stub of `kernel::add_sub`; asserts its Verus `requires`.
fn fast_stub<W: Width>(
    a: Unpacked,
    b: Unpacked,
    subtract: bool,
    dir: Option<Rounding>,
) -> Option<InRange<W>> {
    kani::assert(in_range(&F128, a) && in_range(&F128, b), "FAST_REQUIRES");
    FAST.record(a, b, subtract, dir, W::LAYOUT.digits);
    if kani::any() {
        let v = any_fields::<W>();
        FAST.outcome.store(1, Ordering::SeqCst);
        FAST.result.store(v);
        Some(InRange::unchecked(v))
    } else {
        None
    }
}

/// Stub of `kernel::add_sub_general`; asserts its Verus `requires`.
fn general_stub<W: Width>(
    a: Unpacked,
    b: Unpacked,
    subtract: bool,
    dir: Option<Rounding>,
) -> Result<InRange<W>, Error> {
    kani::assert(in_range(&F128, a) && in_range(&F128, b), "GENERAL_REQUIRES");
    GENERAL.record(a, b, subtract, dir, W::LAYOUT.digits);
    any_general_result::<W>(&GENERAL)
}

/// Stub of `narrow::add_sub_general`; asserts its Verus `requires`.
fn narrow_stub<W: Width>(
    x: Unpacked,
    y: Unpacked,
    subtract: bool,
    dir: Option<Rounding>,
) -> Result<InRange<W>, Error> {
    kani::assert(
        W::LAYOUT.digits <= 16 && in_range(&F64, x) && in_range(&F64, y),
        "NARROW_REQUIRES",
    );
    NARROW.record(x, y, subtract, dir, W::LAYOUT.digits);
    any_general_result::<W>(&NARROW)
}

/// Stub of `types::sum_is_negative`; asserts the range its proof assumes.
fn sign_stub(x: Unpacked, y: Unpacked, subtract: bool) -> bool {
    kani::assert(in_range(&F128, x) && in_range(&F128, y), "SIGN_REQUIRES");
    SIGN.record(x, y, subtract, None, 0);
    let neg = kani::any();
    SIGN.result.store(Unpacked {
        neg,
        coeff: 0,
        exp: 0,
    });
    neg
}

macro_rules! route_proofs {
    ($($name:ident: $r:ty, $rf:expr, $a:ty, $abits:ty, $decode_a:ident, $b:ty, $bbits:ty, $decode_b:ident;)*) => {$(
        #[kani::proof]
        #[kani::stub(crate::kernel::add_sub, fast_stub)]
        #[kani::stub(crate::kernel::add_sub_general, general_stub)]
        #[kani::stub(crate::narrow::add_sub_general, narrow_stub)]
        #[kani::stub(crate::types::sum_is_negative, sign_stub)]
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
            let subtract: bool = kani::any();
            let dir = any_direction();
            let got = match (subtract, dir) {
                (false, None) => <$r>::add(a, b),
                (true, None) => <$r>::sub(a, b),
                (false, Some(d)) => <$r>::add_rounded(a, b, d),
                (true, Some(d)) => <$r>::sub_rounded(a, b, d),
            };
            kani::assert(FAST.called_with(x, y, subtract, dir, $rf.digits), "FAST_CALL");
            let want = if FAST.outcome.load(Ordering::SeqCst) == 1 {
                kani::assert(GENERAL.count() == 0 && NARROW.count() == 0, "FAST_ONLY");
                Ok(finite_bits(&$rf, FAST.result.load()))
            } else {
                let calls = if NARROW.count() == 0 { &GENERAL } else { &NARROW };
                kani::assert(GENERAL.count() + NARROW.count() == 1, "ONE_GENERAL_CALL");
                kani::assert(calls.called_with(x, y, subtract, dir, $rf.digits), "GENERAL_CALL");
                match calls.outcome.load(Ordering::SeqCst) {
                    0 => Ok(finite_bits(&$rf, calls.result.load())),
                    1 => {
                        kani::assert(SIGN.called_with(x, y, subtract, None, 0), "SIGN_CALL");
                        overflow_result(&$rf, SIGN.result.load().neg, dir)
                    }
                    2 => Err(Error::Inexact),
                    3 => Err(Error::DivisionByZero),
                    _ => Err(Error::InvalidInput),
                }
            };
            kani::cover!(FAST.outcome.load(Ordering::SeqCst) == 1, "COVER_FAST_RESULT");
            kani::cover!(GENERAL.count() + NARROW.count() == 1, "COVER_GENERAL_PATH");
            kani::cover!(SIGN.count() == 1 && SIGN.result.load().neg, "COVER_NEGATIVE_OVERFLOW");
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
