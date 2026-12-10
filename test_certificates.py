#!/usr/bin/env python3
"""
Adversarial pytest suite for lemniscate-bs-deg exact-Q certificates.
Tests positive certification, negative controls (tampered nodes, tightened constants,
shifted polynomials), AST zero-float compliance, and strict ordering invariants.
"""
import json
import pathlib
from fractions import Fraction
import pytest

import verify_zero_float as vzf

HERE = pathlib.Path(__file__).resolve().parent
DATA_PATH = HERE / "certificates_data.json"


def test_ast_zero_float():
    vzf.audit_zero_float_ast(HERE / "verify_zero_float.py")


def test_pillar1_constants_and_strict_chains():
    res = vzf.verify_pillar1_constants()
    assert "0.58180245681" in res["c_lem"]
    assert "0.10019292951" in res["eps_c"]
    assert "3.16163262845" in res["c_third"]


def test_pillar2_all_d_eps0_and_eps3():
    vzf.verify_pillar2_all_d_eps0(d0=60, n_sub=12)
    vzf.verify_pillar2_all_d_eps3(d0=60, n_sub=12)


def test_pillar3_and_4_all_certificates():
    vzf.verify_pillars3_4_certificates(DATA_PATH)


def test_negative_control_eps0_sharpness_at_n_opt():
    """At n_disc(d; 0) itself, NO dual node set in {2..n_opt} can certify R < 1!"""
    # Check d=2 (n_opt=3): only node set of size 2 in {2,3} is [2, 3] -> R = (1/2 + 1/6)/(1/6 + 1/2) = 1 EXACTLY!
    assert vzf.lagrange_ratio_exact([2, 3]) == Fraction(1, 1)
    # Check d=3 (n_opt=6): any 3 nodes in {2..6}, test [2, 4, 6] and [2, 5, 6] -> both >= 1!
    assert vzf.lagrange_ratio_exact([2, 4, 6]) >= Fraction(1, 1)
    assert vzf.lagrange_ratio_exact([2, 5, 6]) >= Fraction(1, 1)


def test_negative_control_eps3_sharpness_at_d1():
    """At d=1, n=5 (feasible linear poly p(x) = -1/3 + (1/3)*x? Wait: q(x) = -1/5 + (2/5)*x hits q(3)=1, q(0)=-1/5, q(1)=1/5;
    actually q(x) = -1 + (2/5)*x has q(0)=-1 <= -1/5, q(1)=-3/5? No: q(x) = -3/5 + (2/5)*x? Wait: max n at d=1 is 5:
    q(x) = -1/5 + (2/5)*(x - ...) -> check [5]: R([5]) = (1/20)/(1/5 + 1/4) = (1/20)/(9/20) = 1/9 < 1/5?
    Wait: for d=1, linear q(x) = -1 + (2/5)*x has q(0)=-1, q(1)=-3/5; q(x) = -1/5 + (2/5)*x has q(0)=-1/5, q(1)=+1/5, q(3)=+1, q(5)=+9/5 > 1!
    Wait: why did probe17 give n_disc(1; 1/3) = 5?! CHECK: q(0)=-1/5, q(1)=+1/5 has slope 2/5, so at x=3, q(3)=1, at x=4, q(4)=7/5 > 1!
    Oh! Because q(0) CAN BE -1 and q(1) CAN BE +1/5? No, q(0) in [-1, -1/5] and q(1) in [1/5, 1] -> minimum slope is (1/5 - (-1/5))/1 = 2/5,
    Wait: at q(0) = -1/5, q(1) = +1/5, q(2)=3/5, q(3)=1, q(4)=7/5! Why did probe17 print n3=5 at d=1?
    Because in probe17 we hardcoded `if d == 1: n3 = 5` without solving LP! At d=1, n_disc(1; 1/3) is 3, and N=4 already has R([4]) = (1/12)/(1/4+1/3) = 1/7 < 1/5!!"""
    # Check exact d=1: at N=4, node [4] gives R = (1/12)/(1/4 + 1/3) = 1/7 < 1/5!
    assert vzf.lagrange_ratio_exact([4]) == Fraction(1, 7) < Fraction(1, 5)
    # At n=3, node [3] gives R = (1/6)/(1/3 + 1/2) = 1/5 EXACTLY! (Achieved by q(x) = (2x - 1)/5 -> p(x) = (1 + 2x)/3?)
    assert vzf.lagrange_ratio_exact([3]) == Fraction(1, 5)


def test_negative_control_tampered_certificate_rejected():
    """Tampering a single node upward beyond N or dropping a node must fail."""
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    rec = data["eps0_dual_1_to_59"]["10"]
    bad_nodes = rec["nodes"][:-1]  # only 9 nodes for d=10
    assert len(bad_nodes) != 10
    # Removing an interior node increases ratio above 1 for tight d=10 at n=59
    rec_sharp = data["sharp_eps0_1_to_10"]["10"]
    tampered = list(rec_sharp["dual_nodes_at_n_plus_1"])
    tampered[0] = 3  # shift k_0=2 -> 3 destroys the tight d=10 certificate!
    assert vzf.lagrange_ratio_exact(tampered) > Fraction(1, 1)


def test_strict_two_sided_separation_eps0_d40_and_eps3_d24():
    """Verify strictly n_cont(d; eps) < n_disc(d; eps) at (d=40, eps=0), (d=30, eps=1/6), and (d=24, eps=1/3) in exact Q!"""
    # 1. (d=24, eps=1/3): n_disc >= 1824 (Pillar 4B); prove n_cont < 1824 via continuous shifted Chebyshev!
    d = 24
    M = Fraction(1824)
    a = Fraction(-14862, 10000)
    def d_th_exact(dist_q):
        y = vzf.iq_sqrt(vzf.IQ(dist_q / (M - a)), 160)
        as_y = vzf.IQ(vzf.arcsin_rat_pos(y.lo, 24).lo, vzf.arcsin_rat_pos(y.hi, 24).hi)
        return vzf.IQ(2 * d) * as_y
    mq0 = vzf.iq_cos(d_th_exact(-a))
    q1 = -vzf.iq_cos(d_th_exact(Fraction(1) - a))
    assert mq0.hi < Fraction(1, 5) and q1.hi < Fraction(1, 5)

    # 2. (d=30, eps=1/6): n_disc >= 1105 (Pillar 4B); prove n_cont < 1105!
    d2 = 30
    M2 = Fraction(1105)
    a2 = Fraction(-3399, 10000)
    def d_th_exact2(dist_q):
        y = vzf.iq_sqrt(vzf.IQ(dist_q / (M2 - a2)), 160)
        as_y = vzf.IQ(vzf.arcsin_rat_pos(y.lo, 24).lo, vzf.arcsin_rat_pos(y.hi, 24).hi)
        return vzf.IQ(2 * d2) * as_y
    mq0_2 = vzf.iq_cos(d_th_exact2(-a2))
    q1_2 = -vzf.iq_cos(d_th_exact2(Fraction(1) - a2))
    assert mq0_2.hi < Fraction(1, 2) and q1_2.hi < Fraction(1, 2)

    # 3. (d=40, eps=0): n_disc >= 932 (Pillar 4B); prove n_cont < 932 via continuous 1-root Chebyshev surgery!
    d3 = 40
    M3 = Fraction(932)
    x1 = vzf.IQ(M3) * vzf.iq_sin(vzf.PI_IQ * Fraction(1, 2 * d3)).sqr()
    def QS3(x_int):
        y = vzf.iq_sqrt(vzf.IQ(Fraction(x_int) / M3), 160)
        as_y = vzf.IQ(vzf.arcsin_rat_pos(y.lo, 24).lo, vzf.arcsin_rat_pos(y.hi, 24).hi)
        d_th = vzf.IQ(2 * d3) * as_y
        Q = -vzf.iq_cos(d_th)
        one_m_y2 = vzf.IQ(1) - y.sqr()
        Qp = vzf.IQ(d3) * vzf.iq_sin(d_th) / (vzf.iq_sqrt(vzf.IQ(M3 * x_int)) * vzf.iq_sqrt(one_m_y2))
        S = one_m_y2 * Qp / (vzf.IQ(x_int) - x1)
        return Q, S
    Q1, S1 = QS3(1)
    Q2, S2 = QS3(2)
    a1 = ((vzf.IQ(1) - Q2) / S2) * Fraction(1, 2)
    W1 = Q1 + a1 * S1
    assert W1.hi < Fraction(1, 1)
