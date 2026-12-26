use core::cmp::Ordering;
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicU8, AtomicU64, Ordering as Memory};

use super::{
    cmp, cmp_general, digits, digits_64, div_rem_pow10, div_rem_pow10_64, eq,
    strip_trailing_zeros_64, zero_sign,
};
use crate::layout::{InRange, Unpacked, W32, W64, W128, Width};
use crate::tables::{pow10, pow10_64};
use crate::{Error, Rounding};

fn any_rounding() -> Rounding {
    if kani::any() {
        Rounding::TowardNegative
    } else {
        Rounding::TowardPositive
    }
}

fn any_unpacked<W: Width>() -> Unpacked {
    let neg: bool = kani::any();
    let coeff: u128 = kani::any();
    let exp: i32 = kani::any();
    kani::assume(coeff < pow10(W::LAYOUT.digits));
    kani::assume(exp >= W::LAYOUT.qmin && exp <= W::LAYOUT.qmax);
    Unpacked { neg, coeff, exp }
}

#[kani::proof]
#[kani::unwind(40)]
fn power_tables_are_powers_of_ten() {
    let mut expected = 1_u128;
    let mut k = 0;
    while k <= 38 {
        assert_eq!(pow10(k), expected);
        if k <= 19 {
            assert_eq!(u128::from(pow10_64(k)), expected);
        }
        if k < 38 {
            expected *= 10;
        }
        k += 1;
    }
}

#[kani::proof]
fn digits_is_the_decimal_length() {
    let x: u128 = kani::any();
    let n = digits(x);
    assert!(n <= 39);
    if x == 0 {
        assert_eq!(n, 0);
    } else {
        assert!(n >= 1);
        assert!(x >= pow10(n - 1));
        if n <= 38 {
            assert!(x < pow10(n));
        }
    }
}

#[kani::proof]
fn digits_64_is_the_decimal_length() {
    let x: u64 = kani::any();
    let n = digits_64(x);
    assert!(n <= 20);
    if x == 0 {
        assert_eq!(n, 0);
    } else {
        assert!(n >= 1);
        assert!(x >= pow10_64(n - 1));
        if n <= 19 {
            assert!(x < pow10_64(n));
        }
    }
}

#[kani::proof]
fn div_rem_pow10_outside_table() {
    let x: u128 = kani::any();
    let k: u32 = kani::any();
    kani::assume(k == 0 || k >= 39);
    let expected = if k == 0 { (x, 0) } else { (0, x) };
    assert_eq!(div_rem_pow10(x, k), expected);
}

#[kani::proof]
fn div_rem_pow10_64_outside_table() {
    let x: u64 = kani::any();
    let k: u32 = kani::any();
    kani::assume(k == 0 || k >= 20);
    let expected = if k == 0 { (x, 0) } else { (0, x) };
    assert_eq!(div_rem_pow10_64(x, k), expected);
}

macro_rules! division_proofs {
    ($($name:ident = $k:literal),* $(,)?) => {
        $(
            #[kani::proof]
            fn $name() {
                let x: u128 = kani::any();
                kani::assume(x < 1_u128 << 127);
                let (q, r) = div_rem_pow10(x, $k);
                let d = pow10($k);
                assert!(r < d);
                assert_eq!(q.checked_mul(d).and_then(|p| p.checked_add(r)), Some(x));
            }
        )*
    };
}

macro_rules! division_64_proofs {
    ($($name:ident = $k:literal),* $(,)?) => {
        $(
            #[kani::proof]
            fn $name() {
                let x: u64 = kani::any();
                kani::assume(x < 1_u64 << 63);
                let (q, r) = div_rem_pow10_64(x, $k);
                let d = pow10_64($k);
                assert!(r < d);
                assert_eq!(q.checked_mul(d).and_then(|p| p.checked_add(r)), Some(x));
            }
        )*
    };
}

division_proofs!(
    div_rem_pow10_k36 = 36,
    div_rem_pow10_k37 = 37,
    div_rem_pow10_k38 = 38,
);

division_64_proofs!(
    div_rem_pow10_64_k15 = 15,
    div_rem_pow10_64_k16 = 16,
    div_rem_pow10_64_k17 = 17,
    div_rem_pow10_64_k18 = 18,
    div_rem_pow10_64_k19 = 19,
);

macro_rules! strip_64_proofs {
    ($($name:ident = $zeros:literal),* $(,)?) => {
        $(
            #[kani::proof]
            #[kani::unwind(5)]
            fn $name() {
                let unit: u64 = kani::any();
                kani::assume(unit % 10 != 0 && unit < pow10_64(16 - $zeros));
                let x = unit * pow10_64($zeros);
                assert_eq!(strip_trailing_zeros_64(x), (unit, $zeros));
            }
        )*
    };
}

#[kani::proof]
fn strip_trailing_zeros_64_zero() {
    assert_eq!(strip_trailing_zeros_64(0), (0, 0));
}

strip_64_proofs!(strip_trailing_zeros_64_z15 = 15);

#[kani::proof]
fn zero_sign_follows_exact_zero_rule() {
    let a_neg: bool = kani::any();
    let b_neg: bool = kani::any();
    let dir = if kani::any() {
        None
    } else {
        Some(any_rounding())
    };
    let expected = if a_neg == b_neg {
        a_neg
    } else {
        matches!(dir, Some(Rounding::TowardNegative))
    };
    assert_eq!(zero_sign(a_neg, b_neg, dir), expected);
}

macro_rules! comparison_proofs {
    ($width:ty, $eq_name:ident, $cmp_name:ident) => {
        #[kani::proof]
        #[kani::unwind(3)]
        fn $eq_name() {
            let a = any_unpacked::<$width>();
            let b = any_unpacked::<$width>();
            assert_eq!(eq::<$width>(a, b), cmp_general(a, b) == Ordering::Equal);
        }

        #[kani::proof]
        #[kani::unwind(3)]
        fn $cmp_name() {
            let a = any_unpacked::<$width>();
            let b = any_unpacked::<$width>();
            assert_eq!(cmp::<$width>(a, b), cmp_general(a, b));
        }
    };
}

comparison_proofs!(W32, eq_32_matches_general, cmp_32_matches_general);

macro_rules! comparison_gap_proofs {
    ($width:ty, $($name:ident = $gap:literal),* $(,)?) => {
        $(
            #[kani::proof]
            #[kani::unwind(3)]
            fn $name() {
                let a = any_unpacked::<$width>();
                let b = any_unpacked::<$width>();
                kani::assume(a.exp - b.exp == $gap);
                let general = cmp_general(a, b);
                assert_eq!(cmp::<$width>(a, b), general);
                assert_eq!(eq::<$width>(a, b), general == Ordering::Equal);
            }
        )*
    };
}

#[kani::proof]
fn comparison_64_positive_dominance() {
    let a = any_unpacked::<W64>();
    let b = any_unpacked::<W64>();
    kani::assume(a.exp - b.exp >= 16);
    let order = if a.coeff != 0 {
        if a.neg {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    } else if b.coeff == 0 {
        Ordering::Equal
    } else if b.neg {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    assert_eq!(cmp::<W64>(a, b), order);
    assert_eq!(eq::<W64>(a, b), a.coeff == 0 && b.coeff == 0);
}

#[kani::proof]
fn comparison_64_negative_dominance() {
    let a = any_unpacked::<W64>();
    let b = any_unpacked::<W64>();
    kani::assume(a.exp - b.exp <= -16);
    let order = if b.coeff != 0 {
        if b.neg {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    } else if a.coeff == 0 {
        Ordering::Equal
    } else if a.neg {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    assert_eq!(cmp::<W64>(a, b), order.reverse());
    assert_eq!(eq::<W64>(a, b), a.coeff == 0 && b.coeff == 0);
}

comparison_gap_proofs!(W128, bounded_128_gap_p00_matches_general = 0);

/// Arguments and result of the last call of the `mul_general` stub.
struct MulGeneralCall {
    calls: AtomicU8,
    a_neg: AtomicBool,
    a_high: AtomicU64,
    a_low: AtomicU64,
    a_exp: AtomicI32,
    b_neg: AtomicBool,
    b_high: AtomicU64,
    b_low: AtomicU64,
    b_exp: AtomicI32,
    dir: AtomicU8,
    outcome: AtomicU8,
    r_neg: AtomicBool,
    r_high: AtomicU64,
    r_low: AtomicU64,
    r_exp: AtomicI32,
}

static MUL_GENERAL: MulGeneralCall = MulGeneralCall {
    calls: AtomicU8::new(0),
    a_neg: AtomicBool::new(false),
    a_high: AtomicU64::new(0),
    a_low: AtomicU64::new(0),
    a_exp: AtomicI32::new(0),
    b_neg: AtomicBool::new(false),
    b_high: AtomicU64::new(0),
    b_low: AtomicU64::new(0),
    b_exp: AtomicI32::new(0),
    dir: AtomicU8::new(0),
    outcome: AtomicU8::new(0),
    r_neg: AtomicBool::new(false),
    r_high: AtomicU64::new(0),
    r_low: AtomicU64::new(0),
    r_exp: AtomicI32::new(0),
};

const P34: u128 = 10_000_000_000_000_000_000_000_000_000_000_000;

/// Decimal128 range, written out: coefficient below `10^34`, exponent in
/// `-6176..=6111`.
fn in_decimal128_range(v: Unpacked) -> bool {
    v.coeff < P34 && v.exp >= -6176 && v.exp <= 6111
}

fn direction_code(dir: Option<Rounding>) -> u8 {
    match dir {
        None => 0,
        Some(Rounding::TowardNegative) => 1,
        Some(Rounding::TowardPositive) => 2,
    }
}

fn store(neg: &AtomicBool, high: &AtomicU64, low: &AtomicU64, exp: &AtomicI32, v: Unpacked) {
    neg.store(v.neg, Memory::SeqCst);
    high.store((v.coeff >> 64) as u64, Memory::SeqCst);
    low.store(v.coeff as u64, Memory::SeqCst);
    exp.store(v.exp, Memory::SeqCst);
}

fn load(neg: &AtomicBool, high: &AtomicU64, low: &AtomicU64, exp: &AtomicI32) -> Unpacked {
    Unpacked {
        neg: neg.load(Memory::SeqCst),
        coeff: (u128::from(high.load(Memory::SeqCst)) << 64) | u128::from(low.load(Memory::SeqCst)),
        exp: exp.load(Memory::SeqCst),
    }
}

/// Asserts the Verus precondition of `mul_general` (the format holds for every
/// `Width`), records the call and returns any in-range value of `W` or any
/// error.
fn mul_general_stub<W: Width>(
    a: Unpacked,
    b: Unpacked,
    dir: Option<Rounding>,
) -> Result<InRange<W>, Error> {
    kani::assert(
        in_decimal128_range(a) && in_decimal128_range(b),
        "MUL_GENERAL_REQUIRES",
    );
    let c = &MUL_GENERAL;
    c.calls.fetch_add(1, Memory::SeqCst);
    store(&c.a_neg, &c.a_high, &c.a_low, &c.a_exp, a);
    store(&c.b_neg, &c.b_high, &c.b_low, &c.b_exp, b);
    c.dir.store(direction_code(dir), Memory::SeqCst);
    let outcome = kani::any::<u8>() % 5;
    c.outcome.store(outcome, Memory::SeqCst);
    match outcome {
        0 => {
            let r = Unpacked {
                neg: kani::any(),
                coeff: kani::any(),
                exp: kani::any(),
            };
            let Some(value) = InRange::<W>::checked(r.neg, r.coeff, i128::from(r.exp)) else {
                kani::assume(false);
                return Err(Error::InvalidInput);
            };
            store(&c.r_neg, &c.r_high, &c.r_low, &c.r_exp, r);
            Ok(value)
        }
        1 => Err(Error::Inexact),
        2 => Err(Error::Overflow),
        3 => Err(Error::DivisionByZero),
        _ => Err(Error::InvalidInput),
    }
}

/// The exact product `x*y` when it is below `2^128`, and `None` otherwise,
/// from the 64-bit limbs of the factors: a factor of at least `2^64` times
/// another gives at least `2^128` unless one factor is below `2^64`, and then
/// `x*y = s*h*2^64 + s*l` for the small factor `s` and the limbs `h`, `l` of
/// the other, each partial product below `2^128`.
fn exact_product(x: u128, y: u128) -> Option<u128> {
    let (small, other) = if x >> 64 == 0 {
        (x, y)
    } else if y >> 64 == 0 {
        (y, x)
    } else {
        return None;
    };
    let low = small * (other & u128::from(u64::MAX));
    let high = small * (other >> 64);
    if high >> 64 != 0 {
        return None;
    }
    (high << 64).checked_add(low)
}

fn same_fields(x: Unpacked, y: Unpacked) -> bool {
    x.neg == y.neg && x.coeff == y.coeff && x.exp == y.exp
}

fn any_decimal128_operand() -> Unpacked {
    let v = Unpacked {
        neg: kani::any(),
        coeff: kani::any(),
        exp: kani::any(),
    };
    kani::assume(in_decimal128_range(v));
    v
}

fn any_direction() -> Option<Rounding> {
    if kani::any() {
        None
    } else {
        Some(any_rounding())
    }
}

/// `mul` either returns, without calling `mul_general`, the exact product:
/// the XOR sign, the coefficient product and the exponent sum, which lie in
/// the bounds of `W` written out as `p10`, `qmin` and `qmax`; or calls
/// `mul_general` once with the two operands in either order and the same
/// direction, within its precondition, and returns its result unchanged.
fn check_mul_fast_path<W: Width>(p10: u128, qmin: i32, qmax: i32) {
    let a = any_decimal128_operand();
    let b = any_decimal128_operand();
    let dir = any_direction();
    let got = super::mul::<W>(a, b, dir);
    let c = &MUL_GENERAL;
    let calls = c.calls.load(Memory::SeqCst);
    kani::assert(calls <= 1, "MUL_GENERAL_AT_MOST_ONCE");
    if calls == 0 {
        let Ok(value) = got else {
            kani::assert(false, "FAST_PATH_OK");
            return;
        };
        let v = value.unpacked();
        kani::assert(
            v.neg == (a.neg != b.neg)
                && i64::from(v.exp) == i64::from(a.exp) + i64::from(b.exp)
                && exact_product(a.coeff, b.coeff) == Some(v.coeff)
                && v.coeff < p10
                && v.exp >= qmin
                && v.exp <= qmax,
            "FAST_PATH_EXACT",
        );
        kani::cover!(a.coeff >> 64 != 0, "COVER_FAST_SWAPPED");
        kani::cover!(v.coeff >= p10 / 10, "COVER_FAST_FULL_PRECISION");
    } else {
        let x = load(&c.a_neg, &c.a_high, &c.a_low, &c.a_exp);
        let y = load(&c.b_neg, &c.b_high, &c.b_low, &c.b_exp);
        kani::assert(
            (same_fields(x, a) && same_fields(y, b)) || (same_fields(x, b) && same_fields(y, a)),
            "MUL_GENERAL_OPERANDS",
        );
        kani::assert(
            c.dir.load(Memory::SeqCst) == direction_code(dir),
            "MUL_GENERAL_DIRECTION",
        );
        let same = match (got, c.outcome.load(Memory::SeqCst)) {
            (Ok(value), 0) => same_fields(
                value.unpacked(),
                load(&c.r_neg, &c.r_high, &c.r_low, &c.r_exp),
            ),
            (Err(Error::Inexact), 1)
            | (Err(Error::Overflow), 2)
            | (Err(Error::DivisionByZero), 3)
            | (Err(Error::InvalidInput), 4) => true,
            _ => false,
        };
        kani::assert(same, "MUL_GENERAL_RESULT");
        kani::cover!(
            a.coeff >> 64 == 0 && b.coeff >> 64 == 0,
            "COVER_GENERAL_SMALL_OPERANDS"
        );
        kani::cover!(
            a.coeff >> 64 != 0 && b.coeff >> 64 != 0,
            "COVER_GENERAL_WIDE_OPERANDS"
        );
    }
}

#[kani::proof]
#[kani::stub(crate::kernel::mul_general, mul_general_stub)]
fn mul_fast_path_32() {
    check_mul_fast_path::<W32>(10_000_000, -101, 90);
}

#[kani::proof]
#[kani::stub(crate::kernel::mul_general, mul_general_stub)]
fn mul_fast_path_64() {
    check_mul_fast_path::<W64>(10_000_000_000_000_000, -398, 369);
}

#[kani::proof]
#[kani::stub(crate::kernel::mul_general, mul_general_stub)]
fn mul_fast_path_128() {
    check_mul_fast_path::<W128>(P34, -6176, 6111);
}
