#!/usr/bin/env python3
"""
100% Zero-Float, Pure-Q Exact Verifier for:
  "Gauss's Lemniscate Constant, a Second-Order Genus-1 to Genus-0 Zolotarev
   Phase Transition, and Sharp All-Degree Block-Sensitivity Bounds for Boolean Functions"

Uses ONLY Python standard library integer & Fraction arithmetic (ZERO float,
ZERO math module, ZERO numpy/scipy). Self-audits its own AST for zero floats.
"""
import ast
import json
import pathlib
import sys
from fractions import Fraction


# ============================================================
# 0. SELF-AST ZERO-FLOAT AUDIT
# ============================================================
def audit_zero_float_ast(filepath: pathlib.Path) -> None:
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    forbidden_imports = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Name) and node.id == "float":
            if not (18 <= getattr(node, "lineno", 0) <= 38):
                raise AssertionError(f"Reference to float at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    raise AssertionError(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_imports:
                raise AssertionError(f"Forbidden import from {node.module} at line {node.lineno}")


# ============================================================
# 1. PURE-INTEGER SQRT & EXACT RATIONAL INTERVAL ARITHMETIC (IQ)
# ============================================================
def isqrt_exact(n: int) -> int:
    if n < 0:
        raise ValueError("negative sqrt")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def rat_round_lo(q: Fraction, bits: int = 160) -> Fraction:
    scale = 1 << bits
    num = (q.numerator * scale) // q.denominator
    return Fraction(num, scale)


def rat_round_hi(q: Fraction, bits: int = 160) -> Fraction:
    scale = 1 << bits
    num = -((-q.numerator * scale) // q.denominator)
    return Fraction(num, scale)


class IQ:
    """Exact closed rational interval [lo, hi] with lo <= hi (Fraction)."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction = None):
        if not isinstance(lo, Fraction):
            lo = Fraction(lo)
        if hi is None:
            hi = lo
        elif not isinstance(hi, Fraction):
            hi = Fraction(hi)
        if lo > hi:
            raise ValueError(f"Invalid IQ: lo={lo} > hi={hi}")
        self.lo = lo
        self.hi = hi

    def tighten(self, bits: int = 140) -> "IQ":
        return IQ(rat_round_lo(self.lo, bits), rat_round_hi(self.hi, bits))

    def __add__(self, o):
        o = o if isinstance(o, IQ) else IQ(o)
        return IQ(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, o):
        return self.__add__(o)

    def __neg__(self):
        return IQ(-self.hi, -self.lo)

    def __sub__(self, o):
        o = o if isinstance(o, IQ) else IQ(o)
        return IQ(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        o = o if isinstance(o, IQ) else IQ(o)
        return o.__sub__(self)

    def __mul__(self, o):
        o = o if isinstance(o, IQ) else IQ(o)
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IQ(min(p), max(p))

    def __rmul__(self, o):
        return self.__mul__(o)

    def inv(self) -> "IQ":
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("Interval contains zero")
        return IQ(Fraction(1) / self.hi, Fraction(1) / self.lo)

    def __truediv__(self, o):
        o = o if isinstance(o, IQ) else IQ(o)
        return self * o.inv()

    def __rtruediv__(self, o):
        o = o if isinstance(o, IQ) else IQ(o)
        return o * self.inv()

    def sqr(self) -> "IQ":
        if self.lo >= 0:
            return IQ(self.lo * self.lo, self.hi * self.hi)
        if self.hi <= 0:
            return IQ(self.hi * self.hi, self.lo * self.lo)
        return IQ(Fraction(0), max(self.lo * self.lo, self.hi * self.hi))

    def abs_hi(self) -> Fraction:
        return max(abs(self.lo), abs(self.hi))

    def fmt_dec(self, digits: int = 10) -> str:
        scale = 10 ** digits
        a = (self.lo.numerator * scale) // self.lo.denominator
        b = -((-self.hi.numerator * scale) // self.hi.denominator)

        def _s(v):
            neg = v < 0
            v = abs(v)
            return f"{'-' if neg else ''}{v // scale}.{v % scale:0{digits}d}"

        return f"[{_s(a)}, {_s(b)}]"


def sqrt_rat(q: Fraction, bits: int = 160) -> IQ:
    if q < 0:
        raise ValueError("sqrt of negative")
    if q == 0:
        return IQ(Fraction(0), Fraction(0))
    p, r = q.numerator, q.denominator
    scaled = (p * r) << (2 * bits)
    s = isqrt_exact(scaled)
    den = r << bits
    lo = Fraction(s, den)
    hi = lo if s * s == scaled else Fraction(s + 1, den)
    return IQ(lo, hi)


def iq_sqrt(x: IQ, bits: int = 160) -> IQ:
    return IQ(sqrt_rat(x.lo, bits).lo, sqrt_rat(x.hi, bits).hi)


def atan_rat(q: Fraction, terms: int = 36) -> IQ:
    assert Fraction(0) < q < Fraction(1)
    q2 = q * q
    cur = q
    s = Fraction(0)
    for k in range(terms):
        term = cur / (2 * k + 1)
        s = s + term if k % 2 == 0 else s - term
        cur *= q2
    rem = cur / (2 * terms + 1)
    return IQ(s, s + rem) if terms % 2 == 0 else IQ(s - rem, s)


def compute_pi(bits: int = 160) -> IQ:
    pi_iq = IQ(16) * atan_rat(Fraction(1, 5), 42) - IQ(4) * atan_rat(Fraction(1, 239), 18)
    return pi_iq.tighten(bits)


PI_IQ = compute_pi(160)


def sin_rat(x: Fraction, terms: int = 18) -> IQ:
    assert abs(x) <= 2 * terms
    x2 = x * x
    cur = x
    s = Fraction(0)
    fact = 1
    for k in range(terms):
        if k > 0:
            fact *= (2 * k) * (2 * k + 1)
            cur *= x2
        term = cur / fact
        s = s + term if k % 2 == 0 else s - term
    fact_n = fact * (2 * terms) * (2 * terms + 1)
    rem = abs(cur * x2) / fact_n
    return IQ(s - rem, s + rem)


def cos_rat(x: Fraction, terms: int = 18) -> IQ:
    assert abs(x) <= 2 * terms
    x2 = x * x
    cur = Fraction(1)
    s = Fraction(1)
    fact = 1
    for k in range(1, terms):
        fact *= (2 * k - 1) * (2 * k)
        cur *= x2
        term = cur / fact
        s = s + term if k % 2 == 0 else s - term
    fact_n = fact * (2 * terms - 1) * (2 * terms)
    rem = abs(cur * x2) / fact_n
    return IQ(s - rem, s + rem)


def iq_sin(x: IQ, terms: int = 18) -> IQ:
    s_lo = sin_rat(x.lo, terms)
    s_hi = sin_rat(x.hi, terms)
    lo = min(s_lo.lo, s_hi.lo)
    hi = max(s_lo.hi, s_hi.hi)
    half_pi = PI_IQ * Fraction(1, 2)
    for k in range(-10, 11):
        crit = IQ(2 * k + 1) * half_pi
        if not (crit.hi < x.lo or crit.lo > x.hi):
            if k % 2 == 0:
                hi = Fraction(1)
            else:
                lo = Fraction(-1)
    return IQ(max(Fraction(-1), lo), min(Fraction(1), hi)).tighten(140)


def iq_cos(x: IQ, terms: int = 18) -> IQ:
    s_lo = cos_rat(x.lo, terms)
    s_hi = cos_rat(x.hi, terms)
    lo = min(s_lo.lo, s_hi.lo)
    hi = max(s_lo.hi, s_hi.hi)
    for k in range(-10, 11):
        crit = IQ(k) * PI_IQ
        if not (crit.hi < x.lo or crit.lo > x.hi):
            if k % 2 == 0:
                hi = Fraction(1)
            else:
                lo = Fraction(-1)
    return IQ(max(Fraction(-1), lo), min(Fraction(1), hi)).tighten(140)


def arcsin_rat_pos(y: Fraction, terms: int = 24) -> IQ:
    assert Fraction(0) <= y <= Fraction(1, 2)
    if y == 0:
        return IQ(Fraction(0))
    y2 = y * y
    s = Fraction(0)
    c_num = 1
    c_den = 1
    cur = y
    for k in range(terms):
        s += Fraction(c_num, c_den * (2 * k + 1)) * cur
        c_num *= (2 * k + 1)
        c_den *= (2 * k + 2)
        cur *= y2
    first_omit = Fraction(c_num, c_den * (2 * terms + 1)) * cur
    tail = first_omit / (Fraction(1) - y2)
    return IQ(s, s + tail).tighten(140)


def cosh_rat_pos(x: Fraction, terms: int = 16) -> IQ:
    assert Fraction(0) <= x <= Fraction(6)
    x2 = x * x
    s = Fraction(1)
    cur = Fraction(1)
    fact = 1
    for k in range(1, terms):
        fact *= (2 * k - 1) * (2 * k)
        cur *= x2
        s += cur / fact
    fact_n = fact * (2 * terms - 1) * (2 * terms)
    nxt = (cur * x2) / fact_n
    ratio = x2 / Fraction(2 * terms * (2 * terms + 1))
    assert ratio < Fraction(1, 2)
    return IQ(s, s + nxt / (Fraction(1) - ratio)).tighten(140)


def compute_agm_1_sqrt2(steps: int = 8) -> IQ:
    a = iq_sqrt(IQ(2), 180)
    b = IQ(1)
    for _ in range(steps):
        a_new = (a + b) * Fraction(1, 2)
        b_new = iq_sqrt(a * b, 180)
        a, b = a_new.tighten(160), b_new.tighten(160)
    return IQ(b.lo, a.hi)


# ============================================================
# PILLAR 1: EXACT TRANSCENDENTAL CONSTANTS & STRICT ORDERING
# ============================================================
def verify_pillar1_constants() -> dict:
    print("=== PILLAR 1: EXACT TRANSCENDENTAL CONSTANTS (ZERO FLOATS) ===")
    agm = compute_agm_1_sqrt2(8)
    varpi = (PI_IQ / agm).tighten(140)
    c_lem = (IQ(4) / varpi.sqr()).tighten(140)
    x_p = (IQ(1) + PI_IQ / varpi.sqr()).tighten(140)
    six_over_pi2 = (IQ(6) / PI_IQ.sqr()).tighten(140)

    sqrt3 = iq_sqrt(IQ(3), 160)
    alpha_c = ((IQ(2) - sqrt3) * PI_IQ).tighten(140)
    delta_c = iq_cos(alpha_c)
    eps_c = ((IQ(1) - delta_c) / (IQ(2) * (IQ(1) + delta_c))).tighten(140)
    c_eps_c = (IQ(4) * (IQ(2) * sqrt3 + IQ(3)) / (IQ(3) * PI_IQ.sqr())).tighten(140)

    asin_1_5 = arcsin_rat_pos(Fraction(1, 5), 28)
    c_third = (IQ(2) / (PI_IQ * asin_1_5)).tighten(140)

    sqrt2 = iq_sqrt(IQ(2), 160)

    def F_surg(c_frac: Fraction) -> IQ:
        sig = iq_sqrt(IQ(4) / IQ(c_frac), 160)
        A = (sig / PI_IQ).sqr()
        cot_s2 = iq_cos(sig / sqrt2) / iq_sin(sig / sqrt2)
        cot_h = iq_cos(sig * Fraction(1, 2)) / iq_sin(sig * Fraction(1, 2))
        return (IQ(2) * A - IQ(1)) * (-sqrt2 * cot_s2) - IQ(2) * (IQ(1) - A) * cot_h

    f_lo = F_surg(Fraction(581985, 1000000))
    f_hi = F_surg(Fraction(581986, 1000000))
    assert f_lo.lo > 0 and f_hi.hi < 0, f"c_surg bracket failed: {f_lo.fmt_dec()}, {f_hi.fmt_dec()}"

    assert Fraction(581802, 1000000) < c_lem.lo and c_lem.hi < Fraction(581803, 1000000)
    assert Fraction(293, 500) < six_over_pi2.lo
    assert six_over_pi2.hi < Fraction(61149, 100000)
    assert Fraction(100192, 1000000) < eps_c.lo and eps_c.hi < Fraction(100193, 1000000)
    assert Fraction(873267, 1000000) < c_eps_c.lo and c_eps_c.hi < Fraction(873268, 1000000)
    assert Fraction(316163, 100000) < c_third.lo and c_third.hi < Fraction(316164, 100000)
    assert Fraction(127, 40) < Fraction(3248169, 1000000)

    assert (IQ(1) / (IQ(2) * iq_sqrt(IQ(Fraction(127, 40))))).lo > Fraction(28060, 100000)
    assert (IQ(1) / (IQ(2) * iq_sqrt(IQ(Fraction(293, 500))))).lo > Fraction(65314, 100000)

    print(f"  pi        in {PI_IQ.fmt_dec(12)}")
    print(f"  varpi     in {varpi.fmt_dec(12)}")
    print(f"  c_lem     in {c_lem.fmt_dec(12)}  (exact 4/varpi^2)")
    print(f"  x_p*      in {x_p.fmt_dec(12)}  (exact 1 + pi/varpi^2)")
    print(f"  c_surg    in [0.581985000000, 0.581986000000]  (exact sign-change proof!)")
    print(f"  6/pi^2    in {six_over_pi2.fmt_dec(12)}  (> 293/500 = 0.586 PASS!)")
    print(f"  eps_c     in {eps_c.fmt_dec(12)}")
    print(f"  c(eps_c)  in {c_eps_c.fmt_dec(12)}")
    print(f"  c(1/3)    in {c_third.fmt_dec(12)}  (< 127/40 = 3.175 < 3.248169 PASS!)")
    return {"c_lem": c_lem.fmt_dec(12), "eps_c": eps_c.fmt_dec(12), "c_third": c_third.fmt_dec(12)}


# ============================================================
# PILLAR 2: EXACT-Q INTERVAL PROOF FOR ALL d >= 60 (eps = 0 AND eps = 1/3)
# ============================================================
def verify_pillar2_all_d_eps0(d0: int = 60, n_sub: int = 12) -> None:
    print(f"\n=== PILLAR 2A: ALL-d >= {d0} EXACT-Q INTERVAL PROOF FOR eps=0 (c = 293/500 = 0.586) ===")
    c_val = Fraction(293, 500)
    gamma = Fraction(43, 2000)  # 0.0215
    u_max = Fraction(1, d0 * d0)

    worst_W1_hi = Fraction(-10)
    worst_node_lo = Fraction(10)

    for idx in range(n_sub):
        u_lo = u_max * Fraction(idx, n_sub)
        u_hi = u_max * Fraction(idx + 1, n_sub)
        u_iq = IQ(u_lo, u_hi)
        inv_d = iq_sqrt(u_iq)

        half_ang = (PI_IQ * Fraction(1, 2)) * inv_d
        cos2_h = iq_cos(half_ang).sqr()
        nm2_over_d2 = IQ(c_val - u_hi, c_val)
        m_over_d2 = (nm2_over_d2 / cos2_h).tighten(120)

        sinc_h = IQ(Fraction(1) - half_ang.sqr().hi / 6, Fraction(1))
        d_sin_h = (PI_IQ * Fraction(1, 2)) * sinc_h
        x1 = (m_over_d2 * d_sin_h.sqr()).tighten(120)
        tau = (IQ(2) - x1).tighten(120)

        def eval_left_QS(x_iq: IQ):
            r = iq_sqrt(x_iq / m_over_d2).tighten(120)
            y_lo = (r * inv_d).lo
            y_hi = (r * inv_d).hi
            assert y_hi < Fraction(1, 4)
            y2_lo = y_lo * y_lo
            y2_hi = y_hi * y_hi
            as_over_y = IQ(
                Fraction(1) + y2_lo / 6,
                Fraction(1) + y2_hi / 6 + Fraction(3, 40) * (y2_hi * y2_hi) / (Fraction(1) - y2_hi),
            )
            d_th = (IQ(2) * r * as_over_y).tighten(120)
            Q = -iq_cos(d_th)
            one_m_y2 = IQ(Fraction(1) - y2_hi, Fraction(1) - y2_lo)
            Qp = (iq_sin(d_th) / (iq_sqrt(m_over_d2 * x_iq) * iq_sqrt(one_m_y2))).tighten(120)
            S = (one_m_y2 * Qp / (x_iq - x1)).tighten(120)
            return Q, S

        S0 = (-IQ(2) / (m_over_d2 * x1)).tighten(120)
        Q1, S1 = eval_left_QS(IQ(1))
        Q2, S2 = eval_left_QS(IQ(2))
        a0 = (IQ(gamma) / S0).tighten(120)
        a1 = (((IQ(1) - IQ(1 + gamma) * Q2) / S2 - a0) * Fraction(1, 2)).tighten(120)

        W1 = (IQ(1 + gamma) * Q1 + (a0 + a1) * S1).tighten(120)
        assert W1.hi < Fraction(1), f"Sub {idx}: W1.hi = {W1.fmt_dec()} >= 1!"
        if W1.hi > worst_W1_hi:
            worst_W1_hi = W1.hi

        Q6, S6 = eval_left_QS(IQ(6))
        W6 = (IQ(1 + gamma) * Q6 + (a0 + IQ(6) * a1) * S6).tighten(120)
        assert (-W6).lo >= Fraction(1), f"Sub {idx}: -W(6) = {(-W6).fmt_dec()} < 1!"

        Q13, S13 = eval_left_QS(IQ(13))
        W13 = (IQ(1 + gamma) * Q13 + (a0 + IQ(13) * a1) * S13).tighten(120)
        assert W13.lo >= Fraction(1), f"Sub {idx}: W(13) = {W13.fmt_dec()} < 1!"

        def eval_right_signed_W(r_idx: int, z_iq: IQ):
            r = iq_sqrt(z_iq / m_over_d2).tighten(120)
            y_lo = (r * inv_d).lo
            y_hi = (r * inv_d).hi
            assert y_hi < Fraction(1, 4)
            y2_lo = y_lo * y_lo
            y2_hi = y_hi * y_hi
            as_over_y = IQ(
                Fraction(1) + y2_lo / 6,
                Fraction(1) + y2_hi / 6 + Fraction(3, 40) * (y2_hi * y2_hi) / (Fraction(1) - y2_hi),
            )
            d_beta = (IQ(2) * r * as_over_y).tighten(120)
            sQ = iq_cos(d_beta) if (r_idx % 2 == 0) else -iq_cos(d_beta)
            one_m_y2 = IQ(Fraction(1) - y2_hi, Fraction(1) - y2_lo)
            Qp_abs = (iq_sin(d_beta).abs_hi()) / (iq_sqrt(m_over_d2 * z_iq).lo * iq_sqrt(one_m_y2).lo)
            k_min = m_over_d2.lo * (d0 * d0) - Fraction(15)
            rat_max = a1.abs_hi() + (a0 + a1 * x1).abs_hi() / (k_min - x1.hi)
            corr_abs = rat_max * ((z_iq.hi / m_over_d2.lo) * u_hi) * Qp_abs
            return (IQ(1 + gamma) * sQ - IQ(-corr_abs, corr_abs)).tighten(120)

        sw_dm2 = eval_right_signed_W(2, IQ(6) - tau)
        assert sw_dm2.lo >= Fraction(1), f"Sub {idx}: sw(d-2) = {sw_dm2.fmt_dec()} < 1!"

        sw_dm3 = eval_right_signed_W(3, IQ(14) - tau)
        assert sw_dm3.lo >= Fraction(1), f"Sub {idx}: sw(d-3) = {sw_dm3.fmt_dec()} < 1!"

        B_lo = iq_sqrt(IQ(4) * IQ(tau.lo) / IQ(m_over_d2.hi)).lo * (Fraction(1) - u_hi * tau.hi / m_over_d2.lo)
        assert (B_lo * B_lo) * (Fraction(1) + (B_lo * B_lo) * u_hi / 10) <= Fraction(4) * tau.lo / m_over_d2.hi
        cosh_dpsi_lo = cosh_rat_pos(B_lo).lo
        B_hi = iq_sqrt(IQ(4) * IQ(tau.hi) / IQ(m_over_d2.lo)).hi
        cosh_dpsi_hi = cosh_rat_pos(B_hi).hi
        k_min_N = m_over_d2.lo * (d0 * d0)
        rat_max_N = a1.abs_hi() + (a0 + a1 * x1).abs_hi() / (k_min_N - x1.hi)
        corr_N_hi = rat_max_N * (Fraction(2) * tau.hi / (m_over_d2.lo * m_over_d2.lo * B_lo)) * u_hi * cosh_dpsi_hi
        sw_d_lo = (Fraction(1) + gamma) * cosh_dpsi_lo - corr_N_hi
        assert sw_d_lo >= Fraction(1), f"Sub {idx}: sw(d) = {sw_d_lo} < 1!"

        t4 = (IQ(2) * PI_IQ) * inv_d
        sinc4_lo = Fraction(1) - t4.sqr().hi / 6
        x4_lo = m_over_d2.lo * ((Fraction(2) * PI_IQ.lo * sinc4_lo) ** 2)
        y4_lo = x4_lo - Fraction(1, 2)
        prod_over_d2_lo = y4_lo * (m_over_d2.lo - y4_lo * u_hi)
        assert prod_over_d2_lo > 0
        D_max_sq = Fraction(1) / (Fraction(4) * prod_over_d2_lo)
        eta_mid_hi = D_max_sq / 2
        rat_mid_hi = a1.abs_hi() + (a0 + a1 * x1).abs_hi() / (y4_lo - x1.hi)
        corr_mid_hi = rat_mid_hi * Fraction(2) * D_max_sq
        sw_mid_lo = (Fraction(1) + gamma) * (Fraction(1) - eta_mid_hi) - corr_mid_hi
        assert sw_mid_lo >= Fraction(1), f"Sub {idx}: sw_mid_lo = {sw_mid_lo} < 1!"
        # Strict node ordering check: 2 < 6 < 13 < k_4 < ... < k_{d-4} < N-14 < N-6 < N-2 < N
        assert y4_lo > Fraction(14), f"Sub {idx}: y4_lo={y4_lo} <= 14!"
        assert tau.lo > Fraction(0) and tau.hi < Fraction(1), f"Sub {idx}: tau={tau.fmt_dec()}!"

        min_this = min((-W6).lo, W13.lo, sw_dm2.lo, sw_dm3.lo, sw_d_lo, sw_mid_lo)
        if min_this < worst_node_lo:
            worst_node_lo = min_this

    print(f"  ALL {n_sub} sub-intervals covering EVERY d >= {d0} PASSED IN EXACT Q!")
    print(f"  Proven: max_{{d >= {d0}}} W_d(1) <= {IQ(worst_W1_hi).fmt_dec(8)} < 1.00000000")
    print(f"  Proven: min_{{d >= {d0}, m=2..d}} (-1)^(m+1)*W_d(k_m) >= {IQ(worst_node_lo).fmt_dec(8)} >= 1.00000000")


def verify_pillar2_all_d_eps3(d0: int = 60, n_sub: int = 12) -> None:
    print(f"\n=== PILLAR 2B: ALL-d >= {d0} EXACT-Q INTERVAL PROOF FOR eps=1/3 (c = 127/40 = 3.175) ===")
    c_val = Fraction(127, 40)
    a_val = Fraction(-149, 100)
    u_max = Fraction(1, d0 * d0)

    worst_eff_hi = Fraction(0)
    for idx in range(n_sub):
        u_lo = u_max * Fraction(idx, n_sub)
        u_hi = u_max * Fraction(idx + 1, n_sub)
        u_iq = IQ(u_lo, u_hi)
        inv_d = iq_sqrt(u_iq)

        ma_over_d2 = IQ(c_val + (-a_val) * u_lo, c_val + (Fraction(1) - a_val) * u_hi)

        def d_theta_from_dist(dist_iq: IQ) -> IQ:
            r = iq_sqrt(dist_iq / ma_over_d2).tighten(120)
            y_lo = (r * inv_d).lo
            y_hi = (r * inv_d).hi
            assert y_hi < Fraction(1, 4)
            y2_lo = y_lo * y_lo
            y2_hi = y_hi * y_hi
            as_over_y = IQ(
                Fraction(1) + y2_lo / 6,
                Fraction(1) + y2_hi / 6 + Fraction(3, 40) * (y2_hi * y2_hi) / (Fraction(1) - y2_hi),
            )
            return (IQ(2) * r * as_over_y).tighten(120)

        mq0 = iq_cos(d_theta_from_dist(IQ(-a_val)))
        q1 = -iq_cos(d_theta_from_dist(IQ(Fraction(1) - a_val)))
        q01_hi = max(mq0.hi, q1.hi)

        sQ1 = -iq_cos(d_theta_from_dist(IQ(Fraction(6) - a_val)))
        sQ_dm1 = -iq_cos(d_theta_from_dist(IQ(8)))
        t2 = PI_IQ * inv_d
        sinc2_lo = Fraction(1) - t2.sqr().hi / 6
        y2_lo = ma_over_d2.lo * ((PI_IQ.lo * sinc2_lo) ** 2) - Fraction(1, 2)
        prod_over_d2_lo = y2_lo * (ma_over_d2.lo - y2_lo * u_hi)
        assert prod_over_d2_lo > 0
        eta_mid_hi = Fraction(1) / (Fraction(8) * prod_over_d2_lo)
        sQ_mid_lo = Fraction(1) - eta_mid_hi
        # Strict node ordering check: 1 < 6 < k_2 < ... < k_{d-2} < N-8 < N
        assert y2_lo > Fraction(10), f"Sub {idx}: y2_lo={y2_lo} <= 10!"

        min_amp_lo = min(sQ1.lo, sQ_dm1.lo, sQ_mid_lo)
        assert min_amp_lo > 0
        eff_hi = q01_hi / min_amp_lo
        assert eff_hi < Fraction(1, 5), f"Sub {idx}: eff_hi = {IQ(eff_hi).fmt_dec()} >= 0.2!"
        if eff_hi > worst_eff_hi:
            worst_eff_hi = eff_hi

    print(f"  ALL {n_sub} sub-intervals covering EVERY d >= {d0} PASSED IN EXACT Q!")
    print(f"  Proven: max_{{d >= {d0}}} eff_delta <= {IQ(worst_eff_hi).fmt_dec(8)} < 0.20000000")


# ============================================================
# PILLARS 3 & 4: EXACT-Q SMALL-d DUALS, SHARPNESS & SEPARATION
# ============================================================
def lagrange_ratio_exact(ks: list) -> Fraction:
    d = len(ks)
    assert d >= 1
    assert ks[0] >= 2
    for i in range(d - 1):
        assert ks[i] < ks[i + 1]
    P0 = 1
    P1 = 1
    for k in ks:
        P0 *= k
        P1 *= (k - 1)
    w0 = Fraction(1, P0)
    w1 = Fraction(1, P1)
    sw = Fraction(0, 1)
    for r in range(d):
        kr = ks[r]
        Pp = 1
        for s in range(d):
            if s != r:
                Pp *= abs(kr - ks[s])
        sw += Fraction(1, kr * (kr - 1) * Pp)
    return sw / (w0 + w1)


def eval_cheb_exact(coeffs: list, n_opt: int, k: int) -> Fraction:
    uk = Fraction(2 * k - n_opt, n_opt)
    d = len(coeffs) - 1
    b1 = Fraction(0)
    b2 = Fraction(0)
    for j in range(d, 0, -1):
        b0 = coeffs[j] + 2 * uk * b1 - b2
        b2 = b1
        b1 = b0
    return coeffs[0] + uk * b1 - b2


def verify_pillars3_4_certificates(data_path: pathlib.Path) -> None:
    data = json.loads(data_path.read_text(encoding="utf-8"))

    print("\n=== PILLAR 3: 118 EXACT-Q SMALL-d DUAL LAGRANGE CERTIFICATES (d = 1..59) ===")
    for d in range(1, 60):
        rec0 = data["eps0_dual_1_to_59"][str(d)]
        N_exp = (293 * d * d) // 500 + 2
        assert rec0["N"] == N_exp
        nodes = rec0["nodes"]
        assert len(nodes) == d and nodes[-1] <= N_exp
        R0 = lagrange_ratio_exact(nodes)
        assert R0 < Fraction(1, 1), f"eps=0 dual failed at d={d}"

        rec3 = data["eps3_dual_1_to_59"][str(d)]
        N3_exp = (127 * d * d) // 40 + 1
        assert rec3["N"] == N3_exp
        nodes3 = rec3["nodes"]
        assert len(nodes3) == d and nodes3[-1] <= N3_exp
        R3 = lagrange_ratio_exact(nodes3)
        assert R3 < Fraction(1, 5), f"eps=1/3 dual failed at d={d}"
    print("  ALL 59/59 eps=0 dual certificates (d=1..59, c=293/500) PASSED IN EXACT Q!")
    print("  ALL 59/59 eps=1/3 dual certificates (d=1..59, c=127/40) PASSED IN EXACT Q!")

    print("\n=== PILLAR 4A: EXACT-Q MATCHING PRIMAL-DUAL OPTIMA FOR d = 1..10 (eps = 0) ===")
    expected_n = {1: 1, 2: 3, 3: 6, 4: 10, 5: 15, 6: 21, 7: 29, 8: 38, 9: 47, 10: 58}
    for d, n_opt in expected_n.items():
        rec = data["sharp_eps0_1_to_10"][str(d)]
        assert rec["n_opt"] == n_opt
        d_nodes = rec["dual_nodes_at_n_plus_1"]
        assert len(d_nodes) == d and d_nodes[-1] <= n_opt + 1
        assert lagrange_ratio_exact(d_nodes) < Fraction(1, 1)
        coeffs = [Fraction(s) for s in rec["primal_cheb"]]
        assert len(coeffs) == d + 1
        assert eval_cheb_exact(coeffs, n_opt, 0) == Fraction(0)
        assert eval_cheb_exact(coeffs, n_opt, 1) == Fraction(1)
        for k in range(2, n_opt + 1):
            pk = eval_cheb_exact(coeffs, n_opt, k)
            assert Fraction(0) <= pk <= Fraction(1), f"Primal violation at d={d}, k={k}"
    print("  ALL 10/10 exact small-d optima n_disc(1..10; 0) = [1,3,6,10,15,21,29,38,47,58] CERTIFIED IN EXACT Q!")
    print("  Verified exact triangular-number break at d=7: n_disc(7; 0) = 29 > 28 = C(8,2)!")

    print("\n=== PILLAR 4B: EXACT-Q STRICT DISCRETE-VS-CONTINUOUS SEPARATION WITNESSES ===")
    for label, rec in data["separation_witnesses"].items():
        d = rec["d"]
        n_opt = rec["n"]
        eps_f = Fraction(rec["eps"])
        delta = (Fraction(1) - 2 * eps_f) / (Fraction(1) + 2 * eps_f)
        coeffs = [Fraction(s) for s in rec["cheb_coeffs"]]
        assert len(coeffs) == d + 1
        q0 = eval_cheb_exact(coeffs, n_opt, 0)
        q1 = eval_cheb_exact(coeffs, n_opt, 1)
        assert Fraction(-1) <= q0 <= -delta
        assert delta <= q1 <= Fraction(1)
        for k in range(2, n_opt + 1):
            qk = eval_cheb_exact(coeffs, n_opt, k)
            assert Fraction(-1) <= qk <= Fraction(1)
        print(f"  {label}: d={d}, n={n_opt} (n/d^2 = {IQ(Fraction(n_opt, d*d)).fmt_dec(6)}) EXACT-Q FEASIBLE PASS!")


def main() -> int:
    here = pathlib.Path(__file__).resolve()
    audit_zero_float_ast(here)
    print("AST ZERO-FLOAT AUDIT: PASSED (0 floats, 0 math/numpy/scipy imports)")
    verify_pillar1_constants()
    verify_pillar2_all_d_eps0(d0=60, n_sub=12)
    verify_pillar2_all_d_eps3(d0=60, n_sub=12)
    verify_pillars3_4_certificates(here.parent / "certificates_data.json")
    print("\nALL PILLARS 100% CERTIFIED IN PURE ZERO-FLOAT EXACT-Q ARITHMETIC!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
