//! The required result of adding or subtracting finite operands, at the kernel
//! result boundary, and the proof that the kernel contract
//! `verus_model::rounded` implies it.
//!
//! The definitions before `lemma_rounded_meets_goal` are written from
//! docs/SPEC.md "Addition and Subtraction" and "Correctness Contract" and
//! IEEE 754-2019 4.3 and 5.4.1; they do not use `verus_model`.

use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::arithmetic::power::*;
use vstd::prelude::*;

use crate::layout::{InRange, Layout, Unpacked, Width};
use crate::verus_model::{
    abs_int, clamp_exp, closest_exp, exact_sum, fit_layout, fits, fits_above, is_ceil, is_floor,
    least_exp, min_exp, rounded, rounded_up, scaled_eq, scaled_le, sum_sign,
};
use crate::{Error, Rounding};

verus! {

/// `c·10^e` as a multiple of `10^t`, for `t <= e`.
pub(crate) open spec fn at(c: int, e: int, t: int) -> int {
    c * pow(10, (e - t) as nat)
}

pub(crate) open spec fn smaller(x: int, y: int) -> int {
    if x <= y { x } else { y }
}

pub(crate) open spec fn magnitude(x: int) -> int {
    if x < 0 { -x } else { x }
}

pub(crate) open spec fn distance(x: int, y: int) -> int {
    if x <= y { y - x } else { x - y }
}

/// `c1·10^e1 <= c2·10^e2`.
pub(crate) open spec fn value_le(c1: int, e1: int, c2: int, e2: int) -> bool {
    at(c1, e1, smaller(e1, e2)) <= at(c2, e2, smaller(e1, e2))
}

pub(crate) open spec fn value_eq(c1: int, e1: int, c2: int, e2: int) -> bool {
    value_le(c1, e1, c2, e2) && value_le(c2, e2, c1, e1)
}

/// A finite magnitude `c·10^e` of the format.
pub(crate) open spec fn representable(c: int, e: int, lay: Layout) -> bool {
    0 <= c < pow(10, lay.digits as nat) && lay.qmin <= e <= lay.qmax
}

/// A magnitude `c·10^e` with the format's precision and least exponent, and
/// no greatest exponent: the values a result is rounded to before overflow
/// is decided.
pub(crate) open spec fn candidate(c: int, e: int, lay: Layout) -> bool {
    0 <= c < pow(10, lay.digits as nat) && lay.qmin <= e
}

/// `c·10^e` does not exceed the largest finite value `(10^P − 1)·10^qmax`.
pub(crate) open spec fn at_most_max(c: int, e: int, lay: Layout) -> bool {
    value_le(c, e, pow(10, lay.digits as nat) - 1, lay.qmax as int)
}

/// Among the representations of the value `c·10^e`, `e` is nearest to `q`.
pub(crate) open spec fn nearest_exp(c: int, e: int, q: int, lay: Layout) -> bool {
    forall|c2: int, e2: int|
        #![trigger representable(c2, e2, lay), value_eq(c2, e2, c, e)]
        representable(c2, e2, lay) && value_eq(c2, e2, c, e) ==> distance(e, q) <= distance(e2, q)
}

/// Among the representations of the value `c·10^e`, `e` is the least.
pub(crate) open spec fn least_exponent(c: int, e: int, lay: Layout) -> bool {
    forall|c2: int, e2: int|
        #![trigger representable(c2, e2, lay), value_eq(c2, e2, c, e)]
        representable(c2, e2, lay) && value_eq(c2, e2, c, e) ==> e <= e2
}

/// `c·10^e` is the magnitude `m·10^f` rounded to a candidate, up in
/// magnitude when `up`, and down otherwise.
pub(crate) open spec fn rounds_to(c: int, e: int, m: int, f: int, up: bool, lay: Layout) -> bool {
    &&& candidate(c, e, lay)
    &&& if up {
        &&& value_le(m, f, c, e)
        &&& forall|c2: int, e2: int|
            #![trigger candidate(c2, e2, lay), value_le(m, f, c2, e2)]
            candidate(c2, e2, lay) && value_le(m, f, c2, e2) ==> value_le(c, e, c2, e2)
    } else {
        &&& value_le(c, e, m, f)
        &&& forall|c2: int, e2: int|
            #![trigger candidate(c2, e2, lay), value_le(c2, e2, m, f)]
            candidate(c2, e2, lay) && value_le(c2, e2, m, f) ==> value_le(c2, e2, c, e)
    }
}

/// The magnitude `m·10^f`, rounded to a candidate up when `up` and down
/// otherwise, exceeds the largest finite value.
pub(crate) open spec fn rounding_overflows(m: int, f: int, up: bool, lay: Layout) -> bool {
    if up {
        !exists|c: int, e: int|
            #![trigger candidate(c, e, lay), value_le(m, f, c, e)]
            candidate(c, e, lay) && value_le(m, f, c, e) && at_most_max(c, e, lay)
    } else {
        exists|c: int, e: int|
            #![trigger candidate(c, e, lay), value_le(c, e, m, f)]
            candidate(c, e, lay) && value_le(c, e, m, f) && !at_most_max(c, e, lay)
    }
}

/// The exact `a + b`, or `a − b` when `subtract`, as a multiple of
/// `10^smaller(a.exp, b.exp)`.
pub(crate) open spec fn exact_value(a: Unpacked, b: Unpacked, subtract: bool) -> int {
    let t = smaller(a.exp as int, b.exp as int);
    let x = at(a.coeff as int, a.exp as int, t);
    let y = at(b.coeff as int, b.exp as int, t);
    (if a.neg { -x } else { x }) + (if b.neg != subtract { -y } else { y })
}

/// The sign of the result: that of a nonzero exact value; for an exact zero,
/// negative when both effective signs are negative, or when they differ and
/// the direction is toward negative.
pub(crate) open spec fn result_sign(a: Unpacked, b: Unpacked, subtract: bool, dir: Option<Rounding>) -> bool {
    let s = exact_value(a, b, subtract);
    let b_neg = b.neg != subtract;
    if s != 0 {
        s < 0
    } else if a.neg == b_neg {
        a.neg
    } else {
        dir == Some(Rounding::TowardNegative)
    }
}

/// The finite result fields `v` with sign `neg`, representable, of value
/// `m·10^q` exactly, at the exponent nearest to `q`.
pub(crate) open spec fn exact_fields(v: Unpacked, neg: bool, m: int, q: int, lay: Layout) -> bool {
    let c = v.coeff as int;
    let e = v.exp as int;
    &&& v.neg == neg
    &&& representable(c, e, lay)
    &&& value_eq(c, e, m, q)
    &&& nearest_exp(c, e, q, lay)
}

/// The required result at width `W`, exact without a direction and rounded
/// with one, with an overflow reported as `Err(Error::Overflow)`.
pub(crate) open spec fn add_sub_goal<W: Width>(
    ret: Result<InRange<W>, Error>,
    a: Unpacked,
    b: Unpacked,
    subtract: bool,
    dir: Option<Rounding>,
) -> bool {
    let lay = W::LAYOUT;
    let q = smaller(a.exp as int, b.exp as int);
    let m = magnitude(exact_value(a, b, subtract));
    let neg = result_sign(a, b, subtract, dir);
    match dir {
        None => if !at_most_max(m, q, lay) {
            ret is Err && ret->Err_0 == Error::Overflow
        } else if exists|c: int, e: int|
            #![trigger representable(c, e, lay), value_eq(c, e, m, q)]
            representable(c, e, lay) && value_eq(c, e, m, q) {
            ret is Ok && exact_fields(ret->Ok_0.view(), neg, m, q, lay)
        } else {
            ret is Err && ret->Err_0 == Error::Inexact
        },
        Some(d) => {
            let up = (d == Rounding::TowardPositive) != neg;
            if rounding_overflows(m, q, up, lay) {
                ret is Err && ret->Err_0 == Error::Overflow
            } else {
                &&& ret is Ok
                &&& {
                    let v = ret->Ok_0.view();
                    let c = v.coeff as int;
                    let e = v.exp as int;
                    &&& v.neg == neg
                    &&& representable(c, e, lay)
                    &&& rounds_to(c, e, m, q, up, lay)
                    &&& if value_eq(c, e, m, q) { nearest_exp(c, e, q, lay) } else { least_exponent(c, e, lay) }
                }
            }
        },
    }
}

proof fn lemma_value_le_is_scaled_le()
    ensures
        forall|c1: int, e1: int, c2: int, e2: int|
            #![trigger value_le(c1, e1, c2, e2)]
            #![trigger scaled_le(c1, e1, c2, e2)]
            value_le(c1, e1, c2, e2) == scaled_le(c1, e1, c2, e2),
{
    assert forall|c1: int, e1: int, c2: int, e2: int|
        #![trigger value_le(c1, e1, c2, e2)]
        #![trigger scaled_le(c1, e1, c2, e2)]
        value_le(c1, e1, c2, e2) == scaled_le(c1, e1, c2, e2) by {
        crate::verus_model::lemma_scaled_base(c1, e1, c2, e2, smaller(e1, e2));
    }
}

/// Two representations `c2·10^e2 = c·10^e` with `e2 < e`: `c2 = c·10^(e − e2)`.
proof fn lemma_lower_representation(c: int, e: int, c2: int, e2: int)
    requires
        0 <= c,
        e2 < e,
        value_eq(c2, e2, c, e),
    ensures
        c2 >= 10 * c,
{
    let k = (e - e2) as nat;
    lemma_pow0(10);
    lemma_pow1(10);
    lemma_pow_increases(10, 1, k);
    assert(c2 * pow(10, 0) == c2) by (nonlinear_arith)
        requires pow(10, 0) == 1;
    assert(c2 == c * pow(10, k));
    assert(c * pow(10, k) >= 10 * c) by (nonlinear_arith)
        requires 0 <= c, pow(10, k) >= 10;
}

/// Two representations `c2·10^e2 = c·10^e` with `e < e2`: `c` is a multiple of 10.
proof fn lemma_higher_representation(c: int, e: int, c2: int, e2: int)
    requires
        e < e2,
        value_eq(c2, e2, c, e),
    ensures
        c % 10 == 0,
{
    let k = (e2 - e) as nat;
    lemma_pow0(10);
    assert(c * pow(10, 0) == c) by (nonlinear_arith)
        requires pow(10, 0) == 1;
    assert(c == c2 * pow(10, k));
    crate::verus_model::lemma_pow10_step((k - 1) as nat);
    assert(c == (c2 * pow(10, (k - 1) as nat)) * 10) by (nonlinear_arith)
        requires c == c2 * pow(10, k), pow(10, k) == 10 * pow(10, (k - 1) as nat);
    lemma_mod_multiples_basic(c2 * pow(10, (k - 1) as nat), 10);
}

/// The contract's exponent rule for an exact result gives the nearest exponent.
proof fn lemma_closest_is_nearest(c: int, e: int, q: int, lay: Layout)
    requires
        fit_layout(lay),
        fits(c, e, lay),
        closest_exp(c, e, clamp_exp(q, lay), lay),
    ensures
        nearest_exp(c, e, q, lay),
{
    let p = clamp_exp(q, lay);
    assert forall|c2: int, e2: int|
        #![trigger representable(c2, e2, lay), value_eq(c2, e2, c, e)]
        representable(c2, e2, lay) && value_eq(c2, e2, c, e) implies distance(e, q) <= distance(e2, q) by {
        if e2 < e {
            lemma_lower_representation(c, e, c2, e2);
        } else if e < e2 {
            lemma_higher_representation(c, e, c2, e2);
        }
    }
}

/// The contract's exponent rule for a rounded result gives the least exponent.
proof fn lemma_least_is_least(c: int, e: int, lay: Layout)
    requires
        fits(c, e, lay),
        least_exp(c, e, lay),
    ensures
        least_exponent(c, e, lay),
{
    assert forall|c2: int, e2: int|
        #![trigger representable(c2, e2, lay), value_eq(c2, e2, c, e)]
        representable(c2, e2, lay) && value_eq(c2, e2, c, e) implies e <= e2 by {
        if e2 < e {
            lemma_lower_representation(c, e, c2, e2);
        }
    }
}

/// A finite value of the format does not exceed the largest finite value.
proof fn lemma_finite_at_most_max(c: int, e: int, lay: Layout)
    requires
        fit_layout(lay),
        fits(c, e, lay),
    ensures
        scaled_le(c, e, pow(10, lay.digits as nat) - 1, lay.qmax as int),
{
    crate::verus_model::lemma_narrow_finite_bound(c, e, lay);
}

/// `10^(P−1)·10^(qmax+1)`, the least candidate above the largest finite
/// value, equals `10^P·10^qmax` and exceeds the largest finite value.
proof fn lemma_least_above_max(lay: Layout)
    requires
        fit_layout(lay),
    ensures
        candidate(pow(10, (lay.digits - 1) as nat), lay.qmax + 1, lay),
        scaled_eq(pow(10, lay.digits as nat), lay.qmax as int, pow(10, (lay.digits - 1) as nat), lay.qmax + 1),
        !scaled_le(pow(10, (lay.digits - 1) as nat), lay.qmax + 1, pow(10, lay.digits as nat) - 1, lay.qmax as int),
{
    let p10 = pow(10, lay.digits as nat);
    let low = pow(10, (lay.digits - 1) as nat);
    let qmax = lay.qmax as int;
    crate::verus_model::lemma_pow10_step((lay.digits - 1) as nat);
    lemma_pow0(10);
    lemma_pow1(10);
    lemma_pow_positive(10, (lay.digits - 1) as nat);
    crate::verus_model::lemma_scaled_base(p10, qmax, low, qmax + 1, qmax);
    crate::verus_model::lemma_scaled_base(low, qmax + 1, p10, qmax, qmax);
    crate::verus_model::lemma_scaled_base(low, qmax + 1, p10 - 1, qmax, qmax);
    assert(p10 * pow(10, 0) == p10) by (nonlinear_arith)
        requires pow(10, 0) == 1;
    assert((p10 - 1) * pow(10, 0) == p10 - 1) by (nonlinear_arith)
        requires pow(10, 0) == 1;
    assert(low * pow(10, 1) == p10) by (nonlinear_arith)
        requires pow(10, 1) == 10, p10 == 10 * low;
    assert(low < p10);
}

/// The kernel contract implies `add_sub_goal`.
pub(crate) proof fn lemma_rounded_meets_goal<W: Width>(
    ret: Result<InRange<W>, Error>,
    a: Unpacked,
    b: Unpacked,
    subtract: bool,
    dir: Option<Rounding>,
)
    requires
        crate::layout::bid_width(W::LAYOUT),
        rounded(ret, sum_sign(a, b, subtract, dir), abs_int(exact_sum(a, b, subtract)), min_exp(a, b), min_exp(a, b), dir),
    ensures
        add_sub_goal(ret, a, b, subtract, dir),
{
    crate::layout::lemma_layout_values();
    let lay = W::LAYOUT;
    reveal(pow);
    assert(pow(10, 7) == 10000000int) by (compute_only);
    assert(pow(10, 16) == 10000000000000000int) by (compute_only);
    assert(pow(10, 34) == 10000000000000000000000000000000000int) by (compute_only);
    assert(fit_layout(lay));
    lemma_value_le_is_scaled_le();
    let q = smaller(a.exp as int, b.exp as int);
    let s = exact_value(a, b, subtract);
    let m = magnitude(s);
    let neg = result_sign(a, b, subtract, dir);
    assert(q == min_exp(a, b));
    assert(s == exact_sum(a, b, subtract));
    assert(m == abs_int(exact_sum(a, b, subtract)));
    assert(neg == sum_sign(a, b, subtract, dir));
    let p10 = pow(10, lay.digits as nat);
    let max_c = p10 - 1;
    let qmax = lay.qmax as int;
    match ret {
        Ok(r) => {
            let c = r.view().coeff as int;
            let e = r.view().exp as int;
            assert(fits(c, e, lay));
            lemma_finite_at_most_max(c, e, lay);
            if scaled_eq(c, e, m, q) {
                lemma_closest_is_nearest(c, e, q, lay);
            } else {
                lemma_least_is_least(c, e, lay);
            }
            match dir {
                None => {
                    crate::verus_model::lemma_scaled_trans(m, q, c, e, max_c, qmax);
                    assert(representable(c, e, lay) && value_eq(c, e, m, q));
                },
                Some(d) => {
                    let up = rounded_up(neg, dir);
                    if up {
                        assert forall|c2: int, e2: int|
                            #![trigger candidate(c2, e2, lay), value_le(m, q, c2, e2)]
                            candidate(c2, e2, lay) && value_le(m, q, c2, e2) implies value_le(c, e, c2, e2) by {
                            assert(fits_above(c2, e2, lay));
                        }
                    } else {
                        assert forall|c2: int, e2: int|
                            #![trigger candidate(c2, e2, lay), value_le(c2, e2, m, q)]
                            candidate(c2, e2, lay) && value_le(c2, e2, m, q) implies value_le(c2, e2, c, e) by {
                            assert(fits_above(c2, e2, lay));
                        }
                    }
                    assert(rounds_to(c, e, m, q, up, lay));
                    if up {
                        crate::verus_model::lemma_scaled_trans(m, q, c, e, max_c, qmax);
                        assert(candidate(c, e, lay) && value_le(m, q, c, e) && at_most_max(c, e, lay));
                    } else {
                        assert forall|c2: int, e2: int|
                            #![trigger candidate(c2, e2, lay), value_le(c2, e2, m, q)]
                            candidate(c2, e2, lay) && value_le(c2, e2, m, q) implies at_most_max(c2, e2, lay) by {
                            assert(fits_above(c2, e2, lay));
                            crate::verus_model::lemma_scaled_trans(c2, e2, c, e, max_c, qmax);
                        }
                    }
                },
            }
        },
        Err(err) => {
            if err == Error::Overflow {
                if dir is Some && !rounded_up(neg, dir) {
                    lemma_least_above_max(lay);
                    let low = pow(10, (lay.digits - 1) as nat);
                    crate::verus_model::lemma_scaled_trans(low, qmax + 1, p10, qmax, m, q);
                    assert(candidate(low, qmax + 1, lay) && value_le(low, qmax + 1, m, q) && !at_most_max(low, qmax + 1, lay));
                } else {
                    assert forall|c2: int, e2: int|
                        #![trigger candidate(c2, e2, lay), value_le(m, q, c2, e2)]
                        candidate(c2, e2, lay) && value_le(m, q, c2, e2) implies !at_most_max(c2, e2, lay) by {
                        if at_most_max(c2, e2, lay) {
                            crate::verus_model::lemma_scaled_trans(m, q, c2, e2, max_c, qmax);
                        }
                    }
                }
            } else if err == Error::Inexact {
                assert forall|c2: int, e2: int|
                    #![trigger representable(c2, e2, lay), value_eq(c2, e2, m, q)]
                    representable(c2, e2, lay) implies !value_eq(c2, e2, m, q) by {
                    assert(fits(c2, e2, lay));
                }
            }
        },
    }
}

} // verus!
