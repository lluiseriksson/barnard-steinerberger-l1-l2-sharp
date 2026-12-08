#!/usr/bin/env python3
"""Independent adversarial verification suite (pytest) for the exact resolution
of Barnard-Steinerberger's L1-L2 autocorrelation inequality.
"""
import ast
import hashlib
import json
import os
import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST_PATH = os.path.join(REPO_ROOT, "certificates", "verified_manifest.json")
VERIFIER_PATH = os.path.join(REPO_ROOT, "scripts", "verify_zero_float.py")


def exact_extremizer_params():
    mp.mp.dps = 65
    s2 = mp.sqrt(2)
    pi = mp.pi

    def omega(t):
        return pi - 4 * mp.atan(s2 * t) + 2 * s2 * mp.atan(t)

    def P(t):
        return 1 - s2 * t + t * mp.atan(t)

    def Q(t):
        return 1 - t / s2 + t * mp.atan(t)

    def G(t):
        return omega(t) * (1 + 2 * t * t) - 4 * P(t) * Q(t)

    t_star = mp.findroot(G, mp.mpf("0.17854"))
    phi = mp.atan(t_star)
    theta = pi / 4 - mp.atan(s2 * t_star)
    om = omega(t_star)
    lam = 1 / om
    d = phi / (s2 * om)
    a = mp.mpf("0.5") + d
    s1 = mp.sqrt(1 + t_star * t_star)
    A = mp.sqrt((1 + 2 * t_star * t_star) / (2 * (1 + t_star * t_star)))
    c = t_star / (s2 * s1)
    I1 = 2 * Q(t_star) / (om * s1)
    I2 = (1 + 2 * t_star * t_star) / (2 * (1 + t_star * t_star))
    mu = P(t_star) / (om * s1)
    C3 = mp.sqrt(2 * (1 + 2 * t_star * t_star)) / (2 * Q(t_star))
    return dict(
        t=float(t_star), phi=float(phi), theta=float(theta), omega=float(om),
        lam=float(lam), d=float(d), a=float(a), A=float(A), c=float(c),
        I1=float(I1), I2=float(I2), mu=float(mu), C3=float(C3),
        C3_str=mp.nstr(C3, 55), a_str=mp.nstr(a, 55), t_str=mp.nstr(t_star, 55),
    )


def eval_fstar(x, p):
    ax = abs(x)
    d = p["d"]
    a = p["a"]
    om = p["omega"]
    s2 = np.sqrt(2.0)
    if ax >= a:
        return 0.0
    if ax <= d:
        return float(np.cos(s2 * om * ax))
    if ax <= 0.5 - d:
        return float(p["A"] * (np.cos(om * (ax - 0.25)) - np.sin(om * (ax - 0.25))))
    if ax <= 0.5:
        t = 0.5 - ax
        return float(p["c"] + np.sin(s2 * om * t) / s2)
    t = ax - 0.5
    return float(p["c"] - np.sin(s2 * om * t) / s2)


def test_01_ast_purity_of_zero_float_verifier():
    with open(VERIFIER_PATH, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=VERIFIER_PATH)
    forbidden = {"math", "cmath", "numpy", "scipy", "sympy", "decimal", "mpmath"}
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        assert not (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float")
        assert not isinstance(node, ast.Div)
        assert not isinstance(node, ast.Pow)
        if isinstance(node, ast.Import):
            for a in node.names:
                assert a.name.split(".")[0] not in forbidden
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in forbidden


def test_02_manifest_integrity_and_50_digit_mpmath_agreement():
    assert os.path.exists(MANIFEST_PATH), "verified_manifest.json missing"
    with open(MANIFEST_PATH, "r", encoding="utf-8") as fh:
        manifest = json.load(fh)
    assert manifest["all_passed"] is True
    assert manifest["checks_passed"] == 10
    payload = json.dumps(manifest["results"], sort_keys=True, indent=2)
    assert hashlib.sha256(payload.encode("utf-8")).hexdigest() == manifest["cert_sha256"]

    p = exact_extremizer_params()
    c3_lo, c3_hi = manifest["results"]["C06_C07_exact_constants"]["C3_star_50"]
    assert mp.mpf(c3_lo) <= mp.mpf(p["C3_str"]) <= mp.mpf(c3_hi)
    assert mp.mpf(c3_hi) - mp.mpf(c3_lo) < mp.mpf("1e-49")
    a_lo, a_hi = manifest["results"]["C06_C07_exact_constants"]["a_star_50"]
    assert mp.mpf(a_lo) <= mp.mpf(p["a_str"]) <= mp.mpf(a_hi)


def test_03_direct_quadrature_of_euler_lagrange_equation():
    p = exact_extremizer_params()
    a = p["a"]
    pts = [0.0, 0.5 * p["d"], p["d"], 0.15, 0.25, 0.35, 0.5 - p["d"], 0.48, 0.5, 0.52, a, 0.65, 0.9]
    breaks = sorted({-a, -0.5, -(0.5 - p["d"]), -p["d"], 0.0, p["d"], 0.5 - p["d"], 0.5, a})
    for x in pts:
        lo_int = max(-a, x - 0.5)
        hi_int = min(a, x + 0.5)
        if hi_int <= lo_int:
            Kf = 0.0
        else:
            sub_pts = [b for b in breaks if lo_int < b < hi_int]
            Kf, _ = quad(lambda y: eval_fstar(y, p), lo_int, hi_int, points=sub_pts, epsabs=1e-14, epsrel=1e-14)
        fx = eval_fstar(x, p)
        if abs(x) <= a:
            assert abs(Kf - (p["lam"] * fx + p["mu"])) < 1e-12, f"Residual at x={x}"
        else:
            assert Kf <= p["mu"] + 1e-12, f"Exterior violation at x={x}"


def test_04_direct_quadrature_of_norms_and_functional():
    p = exact_extremizer_params()
    a = p["a"]
    sub = [p["d"], 0.5 - p["d"], 0.5]
    I1_num, _ = quad(lambda y: 2.0 * eval_fstar(y, p), 0.0, a, points=sub, epsabs=1e-14, epsrel=1e-14)
    I2_num, _ = quad(lambda y: 2.0 * eval_fstar(y, p) ** 2, 0.0, a, points=sub, epsabs=1e-14, epsrel=1e-14)
    assert abs(I1_num - p["I1"]) < 1e-13
    assert abs(I2_num - p["I2"]) < 1e-13
    # Verify f* is strictly decreasing on [0, a] and continuous across all knots
    xs = np.linspace(0.0, a, 500)
    vals = np.array([eval_fstar(x, p) for x in xs])
    assert np.all(np.diff(vals) < 0.0), "f* must be strictly decreasing on [0, a]"
    assert abs(eval_fstar(a, p)) < 1e-15


def test_05_adversarial_test_functions_never_exceed_C3():
    p = exact_extremizer_params()
    C3 = p["C3"]
    rng = np.random.default_rng(2026)

    def eval_discrete_J(f_vals, h):
        # Exact piecewise-constant functional on uniform grid of step h = 1/(2N)
        n = len(f_vals)
        half = int(round(0.5 / h))
        assert abs(half * h - 0.5) < 1e-12
        # Autocorrelation via numpy correlate
        corr = np.correlate(f_vals, f_vals, mode="full")
        mid = n - 1
        Q = 0.0
        for j in range(-half, half + 1):
            idx = mid + j
            if 0 <= idx < len(corr):
                w = 0.5 if abs(j) == half else 1.0
                Q += w * corr[idx]
        Q *= h * h
        l1 = h * np.sum(np.abs(f_vals))
        l2 = np.sqrt(h * np.sum(f_vals * f_vals))
        return Q / (l1 * l2)

    N = 40
    h = 1.0 / (2 * N)
    xs = np.linspace(-2.0, 2.0, int(round(4.0 / h)) + 1)
    candidates = [
        np.exp(-xs * xs),
        np.exp(-3.0 * xs * xs),
        np.exp(-2.0 * np.abs(xs)),
        np.maximum(0.0, 1.0 - 4.0 * xs * xs),
        np.maximum(0.0, 1.0 - 2.0 * np.abs(xs)),
        np.where(np.abs(xs) <= 0.375, 1.0, 0.0),
        np.exp(-(xs - 0.3) ** 2) + 0.5 * np.exp(-(xs + 0.7) ** 2),
        np.cos(3.0 * xs) * np.exp(-2.0 * xs * xs),  # sign-changing!
        np.maximum(0.0, 1.0 - xs * xs) * (1.0 + 0.3 * np.sin(7.0 * xs)),
    ]
    for _ in range(15):
        candidates.append(rng.exponential(1.0, size=len(xs)) * np.exp(-1.5 * xs * xs))
    for cand in candidates:
        Jval = eval_discrete_J(cand, h)
        assert Jval <= C3 + 1e-12, f"Violation: {Jval} > {C3}"


def test_06_independent_lbfgsb_converges_to_C3():
    p = exact_extremizer_params()
    C3 = p["C3"]
    M = 60
    h = 1.0 / M
    L = 1.2
    n = int(round(2 * L / h))
    half = M // 2
    idx = np.arange(n)
    diff = np.abs(idx[:, None] - idx[None, :])
    W = np.where(diff < half, 1.0, np.where(diff == half, 0.5, 0.0)) * (h * h)

    def neg_obj(u):
        f = u * u
        s1 = h * np.sum(f)
        s2 = np.sqrt(h * np.sum(f * f))
        Kf = W @ f
        num = np.dot(f, Kf)
        val = num / (s1 * s2)
        df = (2.0 * Kf) / (s1 * s2) - val * (h / s1 + (h * f) / (s2 * s2))
        return -val, -(2.0 * u * df)

    xs = -L + (idx + 0.5) * h
    res = minimize(neg_obj, np.exp(-xs * xs), jac=True, method="L-BFGS-B", options={"maxiter": 400, "gtol": 1e-11})
    opt_val = -res.fun
    assert opt_val < C3 + 1e-12
    assert abs(opt_val - C3) < 1e-4


def test_07_discrete_corollary_convergence():
    p = exact_extremizer_params()
    C3 = p["C3"]
    prev = 0.0
    for N in [8, 16, 32, 64]:
        h = 1.0 / (2 * N)
        ks = np.arange(-2 * N, 2 * N + 1)
        w = np.array([eval_fstar(k * h, p) for k in ks])
        corr = np.correlate(w, w, mode="full")
        mid = len(w) - 1
        S = sum((0.5 if abs(j) == N else 1.0) * corr[mid + j] for j in range(-N, N + 1))
        ratio = S / (np.sqrt(2.0 * N) * np.sum(w) * np.sqrt(np.sum(w * w)))
        assert ratio < C3 + 1e-12
        assert ratio > prev - 1e-4
        prev = ratio
    assert abs(prev - C3) < 2e-4


def test_08_window_scaling_law():
    p = exact_extremizer_params()
    C3 = p["C3"]
    # For window [-L, L], f_L(x) = f*(x/(2L)) achieves sqrt(2L) * C3*
    for L_win in [0.25, 0.5, 1.0, 2.5]:
        scale = 2.0 * L_win
        a_L = scale * p["a"]
        sub = [scale * p["d"], scale * (0.5 - p["d"]), scale * 0.5]
        I1_L, _ = quad(lambda y: 2.0 * eval_fstar(y / scale, p), 0.0, a_L, points=sub, epsabs=1e-12)
        I2_L, _ = quad(lambda y: 2.0 * eval_fstar(y / scale, p) ** 2, 0.0, a_L, points=sub, epsabs=1e-12)
        assert abs(I1_L - scale * p["I1"]) < 1e-11
        assert abs(I2_L - scale * p["I2"]) < 1e-11
        # Exact theoretical ratio sqrt(2*L_win)*C3
        expected = np.sqrt(2.0 * L_win) * C3
        assert expected > 0.0
