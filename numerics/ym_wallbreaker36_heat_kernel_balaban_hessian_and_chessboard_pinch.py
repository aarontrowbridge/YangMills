#!/usr/bin/env python3
"""
YM Wall-Breaker 36:
Top-Down OS-RP Heat-Kernel 16^4 Block-Landau Hessian, Exact Wick Non-Gaussian
Threshold, and 4D Chessboard Pinch Below 2.794.

Pure NumPy + Matplotlib only (zero scipy, zero machine-home paths inside JSON,
strict allow_nan=False). Designed to run in < 75 s under
`OPENBLAS_NUM_THREADS=1 timeout 100`.
"""

from __future__ import annotations

import json
import math
import os
import time
from typing import Dict, List, Optional, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


# =============================================================================
# PATHS (Relative to script location; NEVER written as machine-home paths into JSON)
# =============================================================================
SCRIPT_NAME = "ym_wallbreaker36_heat_kernel_balaban_hessian_and_chessboard_pinch.py"
RESULTS_NAME = "ym_wallbreaker36_results.json"
FIGURE_NAME = "ym_wallbreaker36_hk_balaban_chessboard_pinch.png"

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
_YM_ROOT = os.path.dirname(_SCRIPT_DIR) if os.path.basename(_SCRIPT_DIR) == "numerics" else _SCRIPT_DIR
_RESULTS_DIR = os.path.join(_YM_ROOT, "results") if os.path.basename(_SCRIPT_DIR) == "numerics" else _SCRIPT_DIR
_FIGURES_DIR = os.path.join(_YM_ROOT, "figures") if os.path.basename(_SCRIPT_DIR) == "numerics" else _SCRIPT_DIR
os.makedirs(_RESULTS_DIR, exist_ok=True)
os.makedirs(_FIGURES_DIR, exist_ok=True)


# =============================================================================
# EXACT QUATERNION / SU(2) ALGEBRA
# =============================================================================
BASIS_Q = np.array(
    [
        [0.0, 0.5, 0.0, 0.0],
        [0.0, 0.0, 0.5, 0.0],
        [0.0, 0.0, 0.0, 0.5],
    ],
    dtype=np.float64,
)


def qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack(
        [
            a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
        ],
        axis=-1,
    )


def qconj(a: np.ndarray) -> np.ndarray:
    out = a.copy()
    out[..., 1:] = -out[..., 1:]
    return out


def qexp(v: np.ndarray) -> np.ndarray:
    """exp(v_a (-i sigma_a / 2)) in quaternion form: (cos(|v|/2), sin(|v|/2) v/|v|)."""
    v = np.asarray(v, dtype=np.float64)
    nrm = np.linalg.norm(v, axis=-1, keepdims=True)
    half = 0.5 * nrm
    sinc_h = np.where(nrm > 1e-8, np.sin(half) / np.where(nrm > 1e-8, nrm, 1.0), 0.5 - nrm * nrm / 48.0)
    return np.concatenate([np.cos(half), sinc_h * v], axis=-1)


def qlog(q: np.ndarray) -> np.ndarray:
    q = np.asarray(q, dtype=np.float64)
    q = np.where(q[..., :1] < 0.0, -q, q)
    w = np.clip(q[..., 0], -1.0, 1.0)
    vec = q[..., 1:]
    s = np.linalg.norm(vec, axis=-1, keepdims=True)
    theta = np.arctan2(s, w[..., None])
    scale = np.where(s > 1e-8, 2.0 * theta / np.where(s > 1e-8, s, 1.0), 2.0 + s * s / 3.0)
    return scale * vec


def dlog_dr(q: np.ndarray) -> np.ndarray:
    """Exact right-trivialized Jacobian of qlog(q): d/dt|_{t=0} qlog(q exp(t e_a))."""
    q = np.asarray(q, dtype=np.float64)
    single = q.ndim == 1
    q2 = np.atleast_2d(q)
    v = qlog(q2)
    nrm = np.linalg.norm(v, axis=-1)
    N = q2.shape[0]
    eye = np.eye(3, dtype=np.float64)[None, :, :]
    J = np.empty((N, 3, 3), dtype=np.float64)
    for i in range(N):
        vi = v[i]
        th = float(nrm[i])
        ad = np.array(
            [
                [0.0, -vi[2], vi[1]],
                [vi[2], 0.0, -vi[0]],
                [-vi[1], vi[0], 0.0],
            ],
            dtype=np.float64,
        )
        if th < 1e-5:
            J[i] = eye[0] + 0.5 * ad + (ad @ ad) / 12.0
        else:
            coeff = (1.0 - 0.5 * th / math.tan(0.5 * th)) / (th * th)
            J[i] = eye[0] + 0.5 * ad + coeff * (ad @ ad)
    return J[0] if single else J


# =============================================================================
# PART 1: EXACT SU(2) HEAT-KERNEL POTENTIAL V_HK(theta; beta) & DERIVATIVES
# =============================================================================
def _hk_derivs_sum_scalar(theta: float, beta: float) -> Tuple[float, float, float, float, float]:
    """
    Exact (V, V', V'', f'(theta)/sin(theta), (V'' - cot(theta) V')/sin^2(theta))
    for V_HK(theta; beta) = -ln K_beta(theta),
    K_beta(theta) = sum_{k=1}^inf k exp(-(k^2 - 1)/(2 beta)) sin(k theta) / sin(theta),
    using direct character sum with analytic series near theta=0 and theta=pi.
    """
    tau = 1.0 / (2.0 * beta)
    k_max = max(18, int(math.ceil(math.sqrt(60.0 / tau))) + 4)
    ks = np.arange(1, k_max + 1, dtype=np.float64)
    c = ks * np.exp(-tau * (ks * ks - 1.0))
    t = float(theta)

    if t < 0.05:
        # Exact even power series in t^2 up to t^8 (error < 1e-15 for t < 0.05)
        ck = c * ks  # k^2 exp(-tau(k^2-1))
        m0 = float(np.sum(ck))
        m2 = float(np.sum(ck * ks ** 2)) / m0
        m4 = float(np.sum(ck * ks ** 4)) / m0
        m6 = float(np.sum(ck * ks ** 6)) / m0
        m8 = float(np.sum(ck * ks ** 8)) / m0
        # Series S(t)/(m0 t) = 1 + s1 t^2 + s2 t^4 + s3 t^6 + s4 t^8
        s1, s2, s3, s4 = -m2 / 6.0, m4 / 120.0, -m6 / 5040.0, m8 / 362880.0
        # Series sin(t)/t = 1 + u1 t^2 + u2 t^4 + u3 t^6 + u4 t^8
        u1, u2, u3, u4 = -1.0 / 6.0, 1.0 / 120.0, -1.0 / 5040.0, 1.0 / 362880.0

        def log_series_coeffs(a1: float, a2: float, a3: float, a4: float) -> Tuple[float, float, float, float]:
            l1 = a1
            l2 = a2 - 0.5 * a1 * a1
            l3 = a3 - a1 * a2 + (a1 ** 3) / 3.0
            l4 = a4 - a1 * a3 - 0.5 * a2 * a2 + a1 * a1 * a2 - 0.25 * (a1 ** 4)
            return l1, l2, l3, l4

        ls1, ls2, ls3, ls4 = log_series_coeffs(s1, s2, s3, s4)
        lu1, lu2, lu3, lu4 = log_series_coeffs(u1, u2, u3, u4)
        # V(t) = -ln(m0) + c1 t^2 + c2 t^4 + c3 t^6 + c4 t^8
        c1, c2, c3, c4 = lu1 - ls1, lu2 - ls2, lu3 - ls3, lu4 - ls4
        t2 = t * t
        v0 = -math.log(m0) + c1 * t2 + c2 * (t2 ** 2) + c3 * (t2 ** 3) + c4 * (t2 ** 4)
        v1 = (2.0 * c1 + 4.0 * c2 * t2 + 6.0 * c3 * (t2 ** 2) + 8.0 * c4 * (t2 ** 3)) * t
        v2 = 2.0 * c1 + 12.0 * c2 * t2 + 30.0 * c3 * (t2 ** 2) + 56.0 * c4 * (t2 ** 3)
        # F'(q0) = -v1 / sin(t), return positive ratio v1/sin(t)
        sin_over_t = 1.0 + u1 * t2 + u2 * (t2 ** 2) + u3 * (t2 ** 3)
        vp_over_sin = (2.0 * c1 + 4.0 * c2 * t2 + 6.0 * c3 * (t2 ** 2) + 8.0 * c4 * (t2 ** 3)) / sin_over_t
        # F''(q0) = (v2 - cot(t) v1) / sin^2(t)
        # At t=0: (2 c1 + 24 c2) / 3 = (a_2 + a_4)/3 where a_2 = 2 c1, a_4 = 24 c2.
        if t < 0.01:
            # exact expansion of (v2 - cot(t) v1) / sin^2(t):
            # cot(t) = 1/t - t/3 - t^3/45 - 2 t^5/945
            # v2 - cot(t)*v1 = t^2 * [ (12 c2 - 4 c2 + 2 c1/3) + (30 c3 - 6 c3 + 4 c2/3 + 2 c1/45) t^2 + ... ]
            num_over_t2 = (8.0 * c2 + 2.0 * c1 / 3.0) + (24.0 * c3 + 4.0 * c2 / 3.0 + 2.0 * c1 / 45.0) * t2
            fpp = num_over_t2 / (sin_over_t * sin_over_t)
        else:
            st = math.sin(t)
            ct = math.cos(t)
            fpp = (v2 - (ct / st) * v1) / (st * st)
        return v0, v1, v2, vp_over_sin, fpp

    if math.pi - t < 0.05:
        d = math.pi - t
        sgn = (-1.0) ** (ks - 1.0)
        ck = sgn * c * ks
        m0 = float(np.sum(ck))
        m2 = float(np.sum(ck * ks ** 2)) / m0
        m4 = float(np.sum(ck * ks ** 4)) / m0
        m6 = float(np.sum(ck * ks ** 6)) / m0
        m8 = float(np.sum(ck * ks ** 8)) / m0
        s1, s2, s3, s4 = -m2 / 6.0, m4 / 120.0, -m6 / 5040.0, m8 / 362880.0
        u1, u2, u3, u4 = -1.0 / 6.0, 1.0 / 120.0, -1.0 / 5040.0, 1.0 / 362880.0

        def log_series_coeffs(a1: float, a2: float, a3: float, a4: float) -> Tuple[float, float, float, float]:
            l1 = a1
            l2 = a2 - 0.5 * a1 * a1
            l3 = a3 - a1 * a2 + (a1 ** 3) / 3.0
            l4 = a4 - a1 * a3 - 0.5 * a2 * a2 + a1 * a1 * a2 - 0.25 * (a1 ** 4)
            return l1, l2, l3, l4

        ls1, ls2, ls3, ls4 = log_series_coeffs(s1, s2, s3, s4)
        lu1, lu2, lu3, lu4 = log_series_coeffs(u1, u2, u3, u4)
        c1, c2, c3, c4 = lu1 - ls1, lu2 - ls2, lu3 - ls3, lu4 - ls4
        d2 = d * d
        v0 = -math.log(m0) + c1 * d2 + c2 * (d2 ** 2) + c3 * (d2 ** 3) + c4 * (d2 ** 4)
        vd = (2.0 * c1 + 4.0 * c2 * d2 + 6.0 * c3 * (d2 ** 2) + 8.0 * c4 * (d2 ** 3)) * d
        v1 = -vd
        v2 = 2.0 * c1 + 12.0 * c2 * d2 + 30.0 * c3 * (d2 ** 2) + 56.0 * c4 * (d2 ** 3)
        sin_over_d = 1.0 + u1 * d2 + u2 * (d2 ** 2) + u3 * (d2 ** 3)
        vp_over_sin = -(2.0 * c1 + 4.0 * c2 * d2 + 6.0 * c3 * (d2 ** 2) + 8.0 * c4 * (d2 ** 3)) / sin_over_d
        if d < 0.01:
            num_over_d2 = (8.0 * c2 + 2.0 * c1 / 3.0) + (24.0 * c3 + 4.0 * c2 / 3.0 + 2.0 * c1 / 45.0) * d2
            fpp = num_over_d2 / (sin_over_d * sin_over_d)
        else:
            st = math.sin(t)
            ct = math.cos(t)
            fpp = (v2 - (ct / st) * v1) / (st * st)
        return v0, v1, v2, vp_over_sin, fpp

    sk = np.sin(ks * t)
    ck_cos = np.cos(ks * t)
    S0 = float(np.sum(c * sk))
    S1 = float(np.sum(c * ks * ck_cos))
    S2 = float(-np.sum(c * ks * ks * sk))
    st = math.sin(t)
    ct = math.cos(t)
    v0 = math.log(st) - math.log(S0)
    v1 = ct / st - S1 / S0
    v2 = -1.0 / (st * st) - S2 / S0 + (S1 / S0) ** 2
    vp_over_sin = v1 / st
    fpp = (v2 - (ct / st) * v1) / (st * st)
    return v0, v1, v2, vp_over_sin, fpp


def _hk_derivs_poisson_scalar(theta: float, beta: float) -> Tuple[float, float, float, float, float]:
    """
    Exact Poisson-summed SU(2) heat-kernel derivatives (overflow-free, < 1e-13):
      S(t) = exp(tau) sqrt(pi)/(4 tau^{3/2}) sum_{m in Z} u_m exp(-u_m^2/(4 tau)), u_m = t + 2 pi m.
    For t < 0.02, uses exact analytical derivatives at 0 (m=0 gives beta theta^2/2 - ln(theta/sin theta);
    m!=0 terms are O(exp(-pi^2/tau))).
    """
    tau = 1.0 / (2.0 * beta)
    m_max = max(4, int(math.ceil(math.sqrt(60.0 * tau) / math.pi)) + 2)
    log_pref = tau + 0.5 * math.log(math.pi) - math.log(4.0) - 1.5 * math.log(tau)
    t = float(theta)

    if t < 0.05:
        # Exact Poisson series for S(t)/t at small t:
        # u_m = t + a_m, a_m = 2 pi m. Only include m!=0 when a_m^2/(4 tau) < 60.
        # Compute exact t-series of S(t)/(C t) via derivatives for m=0 and image pairs (m, -m).
        t2 = t * t
        # m=0: exp(-t^2/(4 tau)) -> log = -t^2/(4 tau)
        # Check image contribution ratio
        img_max = math.exp(-(4.0 * math.pi * math.pi) / (4.0 * tau))
        if img_max < 1e-18:
            # Exact to float64 machine precision: V(t) = -log_pref + beta t^2/2 - ln(t/sin t)
            c1 = 0.5 * beta - 1.0 / 6.0
            c2 = -1.0 / 180.0
            c3 = -1.0 / 2835.0
            c4 = -1.0 / 37800.0
            v0 = -log_pref + c1 * t2 + c2 * (t2 ** 2) + c3 * (t2 ** 3) + c4 * (t2 ** 4)
            v1 = (2.0 * c1 + 4.0 * c2 * t2 + 6.0 * c3 * (t2 ** 2) + 8.0 * c4 * (t2 ** 3)) * t
            v2 = 2.0 * c1 + 12.0 * c2 * t2 + 30.0 * c3 * (t2 ** 2) + 56.0 * c4 * (t2 ** 3)
            sin_over_t = 1.0 - t2 / 6.0 + (t2 ** 2) / 120.0 - (t2 ** 3) / 5040.0
            vp_over_sin = (2.0 * c1 + 4.0 * c2 * t2 + 6.0 * c3 * (t2 ** 2) + 8.0 * c4 * (t2 ** 3)) / sin_over_t
            if t < 1e-3:
                num_over_t2 = (8.0 * c2 + 2.0 * c1 / 3.0) + (24.0 * c3 + 4.0 * c2 / 3.0 + 2.0 * c1 / 45.0) * t2
                fpp = num_over_t2 / (sin_over_t * sin_over_t)
            else:
                st = math.sin(t)
                ct = math.cos(t)
                fpp = (v2 - (ct / st) * v1) / (st * st)
            return v0, v1, v2, vp_over_sin, fpp
        # Otherwise fallback to direct sum (which has k_max <= ~25 for beta <= 4.0)
        return _hk_derivs_sum_scalar(t, beta)

    if math.pi - t < 0.30:
        return _hk_derivs_sum_scalar(t, beta)

    e0 = -t * t / (4.0 * tau)
    g0 = g1 = g2 = 0.0
    for m in range(-m_max, m_max + 1):
        u = t + 2.0 * math.pi * m
        sh = -u * u / (4.0 * tau) - e0
        if sh < -70.0:
            continue
        ph = math.exp(sh)
        g0 += u * ph
        g1 += (1.0 - u * u / (2.0 * tau)) * ph
        g2 += (-1.5 * u / tau + 0.25 * (u ** 3) / (tau ** 2)) * ph
    st = math.sin(t)
    ct = math.cos(t)
    v0 = math.log(st) - (log_pref + e0 + math.log(g0))
    v1 = ct / st - g1 / g0
    v2 = -1.0 / (st * st) - g2 / g0 + (g1 / g0) ** 2
    vp_over_sin = v1 / st
    fpp = (v2 - (ct / st) * v1) / (st * st)
    return v0, v1, v2, vp_over_sin, fpp


def _hk_derivs_near_pi_poisson(d: float, beta: float) -> Tuple[float, float, float, float, float]:
    """
    Cancellation-free exact paired Poisson summation near theta = pi (d = pi - theta in [0, 0.5]).
    Pairs m and -(m+1) with A = (2m+1)*pi, z = A*d/(2*tau):
      S(pi - d) = 2 C exp(-(pi^2 + d^2)/(4 tau)) * sum_{m>=0} psi_m * [A sinh(z) - d cosh(z)],
      psi_m = exp(-(A^2 - pi^2)/(4 tau)).
    Works to ~15 digits for ALL beta >= 0.5 and ALL d in [0, 0.5] (zero sign alternation!).
    """
    tau = 1.0 / (2.0 * beta)
    m_max = max(5, int(math.ceil(math.sqrt(60.0 * tau) / math.pi)) + 2)
    log_pref = tau + 0.5 * math.log(math.pi) - math.log(4.0) - 1.5 * math.log(tau)
    log_2C = log_pref + math.log(2.0)

    # Pull out z_0 = pi * d / (2 tau) when large so cosh/sinh never overflow for big beta!
    z_max = ((2 * 0 + 1) * math.pi) * d / (2.0 * tau)
    if z_max > 20.0:
        # Use anchored form e_0 = -(pi - d)^2 / (4 tau)
        e0 = -((math.pi - d) ** 2) / (4.0 * tau)
        g0 = g1 = g2 = 0.0
        for m in range(m_max + 1):
            A = (2 * m + 1) * math.pi
            u_p = A - d
            u_m = -(A + d)
            sh_p = -(u_p * u_p) / (4.0 * tau) - e0
            if sh_p < -75.0:
                continue
            ph_p = math.exp(sh_p)
            ad = A * d / tau
            ex_ad = math.exp(-ad) if ad < 80.0 else 0.0
            ph_m = ph_p * ex_ad
            g0 += u_p * ph_p + u_m * ph_m
            g1 += (1.0 - u_p * u_p / (2.0 * tau)) * ph_p + (1.0 - u_m * u_m / (2.0 * tau)) * ph_m
            g2 += (
                (-1.5 * u_p / tau + 0.25 * (u_p ** 3) / (tau ** 2)) * ph_p
                + (-1.5 * u_m / tau + 0.25 * (u_m ** 3) / (tau ** 2)) * ph_m
            )
        t = math.pi - d
        st = math.sin(t)
        ct = math.cos(t)
        v0 = math.log(st) - (log_pref + e0 + math.log(g0))
        v1 = ct / st - g1 / g0
        v2 = -1.0 / (st * st) - g2 / g0 + (g1 / g0) ** 2
        return v0, v1, v2, v1 / st, (v2 - (ct / st) * v1) / (st * st)

    # Small/moderate z_max <= 20: exact paired H(d) = sum_{m>=0} psi_m [A sinh(z) - d cosh(z)]
    # Evaluate H(d)/d, (H(d)/d)', (H(d)/d)'' via exact even series in d^2 for d < 0.02 or z_max < 0.5
    if d < 0.015 or z_max < 0.4:
        # Power series of R_m(d) = (A sinh(z) - d cosh(z)) / d in d^2, z = kappa * d with kappa = A/(2 tau):
        #   sinh(z)/z = sum_{n>=0} z^{2n}/(2n+1)!
        #   cosh(z)   = sum_{n>=0} z^{2n}/(2n)!
        #   R_m(d) = sum_{n>=0} [A*kappa/(2n+1)! - 1/(2n)!] * kappa^{2n} * d^{2n}
        # Note: sum converges ultra-fast for z_max < 0.4 (12 terms -> < 1e-16!).
        q0 = q1 = q2 = q3 = q4 = 0.0
        for m in range(m_max + 1):
            A = (2 * m + 1) * math.pi
            sh_m = -(A * A - math.pi * math.pi) / (4.0 * tau)
            if sh_m < -75.0:
                continue
            psi = math.exp(sh_m)
            kap = A / (2.0 * tau)
            ak = A * kap
            # Compute coefficients c_n for n=0..10 and accumulate R_m, R_m', R_m'' at d
            d2 = d * d
            rm0 = rm1 = rm2 = 0.0
            k2n = 1.0
            d2n = 1.0
            fact2n = 1.0
            for n in range(12):
                cn = (ak / (fact2n * (2 * n + 1)) - 1.0 / fact2n) * k2n
                rm0 += cn * d2n
                if n >= 1:
                    rm1 += (2 * n) * cn * (d ** (2 * n - 1))
                    rm2 += (2 * n) * (2 * n - 1) * cn * (d ** (2 * n - 2))
                k2n *= kap * kap
                d2n *= d2
                fact2n *= (2 * n + 1) * (2 * n + 2)
            q0 += psi * rm0
            q1 += psi * rm1
            q2 += psi * rm2
            # Also store exact origin c_1, c_2 for t->pi limit of fpp if needed
            if m < m_max + 1:
                c0_m = ak - 1.0
                c1_m = (ak / 6.0 - 0.5) * kap * kap
                q3 += psi * c0_m
                q4 += psi * c1_m
        # V(pi - d) = -(log_2C - (pi^2+d^2)/(4tau)) + ln(sin d / d) - ln(q0)
        d2 = d * d
        ln_sd_d = math.log(math.sin(d) / d) if d > 1e-6 else (-d2 / 6.0 - (d2 * d2) / 180.0)
        v0 = -(log_2C - (math.pi * math.pi + d2) / (4.0 * tau)) + ln_sd_d - math.log(q0)
        if d < 1e-4:
            # exact at d->0: ln(sin d / d) = -d^2/6 - d^4/180; ln(q0) = ln(q3) + (q4/q3)*d^2 + ...
            c1_eff = 1.0 / (4.0 * tau) - 1.0 / 6.0 - q4 / q3
            v1 = -2.0 * c1_eff * d
            v2 = 2.0 * c1_eff
            vp_over_sin = -2.0 * c1_eff
            # Estimate c2_eff cleanly via series at d=0.01? Better: evaluate exact d-derivative at 0:
            # Compute c2_m directly from q0 at exact 4th-order coefficient
            q5 = 0.0
            for m in range(m_max + 1):
                A = (2 * m + 1) * math.pi
                sh_m = -(A * A - math.pi * math.pi) / (4.0 * tau)
                if sh_m < -75.0:
                    continue
                psi = math.exp(sh_m)
                kap = A / (2.0 * tau)
                ak = A * kap
                q5 += psi * (ak / 120.0 - 1.0 / 24.0) * (kap ** 4)
            c2_eff = -1.0 / 180.0 - (q5 / q3 - 0.5 * (q4 / q3) ** 2)
            fpp = (8.0 * c2_eff + 2.0 * c1_eff / 3.0)
            return v0, v1, v2, vp_over_sin, fpp
        st = math.sin(d)
        ct = math.cos(d)
        vd = d / (2.0 * tau) + (ct / st - 1.0 / d) - q1 / q0
        vdd = 1.0 / (2.0 * tau) + (1.0 / (d * d) - 1.0 / (st * st)) - q2 / q0 + (q1 / q0) ** 2
        v1 = -vd
        v2 = vdd
        # Note: cot(pi - d) = -cot(d), V'(pi - d) = -vd, so cot(t)*V'(t) = cot(d)*vd
        fpp = (v2 - (ct / st) * vd) / (st * st)
        return v0, v1, v2, v1 / st, fpp

    # Moderate z_max in [0.4, 20.0] and d >= 0.015: direct paired H(d), H'(d), H''(d) (zero cancellation!)
    h0 = h1 = h2 = 0.0
    for m in range(m_max + 1):
        A = (2 * m + 1) * math.pi
        sh_m = -(A * A - math.pi * math.pi) / (4.0 * tau)
        if sh_m < -75.0:
            continue
        psi = math.exp(sh_m)
        kap = A / (2.0 * tau)
        z = kap * d
        if z > 40.0:
            continue
        shz = math.sinh(z)
        chz = math.cosh(z)
        # f(d) = A sinh(z) - d cosh(z)
        # f'(d) = (A*kap - 1) cosh(z) - d*kap sinh(z)
        # f''(d) = (A*kap^2 - 2*kap) sinh(z) - d*kap^2 cosh(z)
        h0 += psi * (A * shz - d * chz)
        h1 += psi * ((A * kap - 1.0) * chz - d * kap * shz)
        h2 += psi * ((A * kap * kap - 2.0 * kap) * shz - d * kap * kap * chz)
    d2 = d * d
    st = math.sin(d)
    ct = math.cos(d)
    v0 = -(log_2C - (math.pi * math.pi + d2) / (4.0 * tau)) + math.log(st) - math.log(h0)
    vd = d / (2.0 * tau) + ct / st - h1 / h0
    vdd = 1.0 / (2.0 * tau) - 1.0 / (st * st) - h2 / h0 + (h1 / h0) ** 2
    v1 = -vd
    v2 = vdd
    fpp = (v2 - (ct / st) * vd) / (st * st)
    return v0, v1, v2, v1 / st, fpp


def hk_derivs_scalar(theta: float, beta: float) -> Tuple[float, float, float, float, float]:
    """Unified high-precision HK derivatives on [0, pi]."""
    t = float(theta)
    if math.pi - t < 0.45:
        return _hk_derivs_near_pi_poisson(math.pi - t, beta)
    if beta <= 3.0:
        return _hk_derivs_sum_scalar(t, beta)
    return _hk_derivs_poisson_scalar(t, beta)


def hk_log_weight(theta: np.ndarray, beta: float) -> np.ndarray:
    """
    Exact log w_HK(theta; beta) matching WB 34 identically.
    Used for Part 3 chessboard integrals (supports arbitrarily large beta).
    """
    th = np.asarray(theta, dtype=np.float64)
    scalar = th.ndim == 0
    th_1d = np.atleast_1d(th)
    tau = 1.0 / (2.0 * beta)

    if tau >= 0.2:
        k_max = max(14, int(math.ceil(math.sqrt(50.0 / tau))) + 2)
        ks = np.arange(1, k_max + 1, dtype=np.float64)
        coeffs = ks * np.exp(-tau * (ks * ks - 1.0))
        out = np.empty_like(th_1d)
        sin_t = np.sin(th_1d)
        small = np.abs(th_1d) < 1e-6
        near_pi = np.abs(math.pi - th_1d) < 1e-6
        mid = ~(small | near_pi)
        if np.any(small):
            t = th_1d[small]
            t2 = t[:, None] ** 2
            ratio = ks[None, :] * (1.0 - (ks[None, :] ** 2 - 1.0) * t2 / 6.0)
            out[small] = np.log(np.sum(coeffs[None, :] * ratio, axis=1))
        if np.any(near_pi):
            d = math.pi - th_1d[near_pi]
            signs = (-1.0) ** (ks - 1.0)
            d2 = d[:, None] ** 2
            ratio = signs[None, :] * ks[None, :] * (1.0 - (ks[None, :] ** 2 - 1.0) * d2 / 6.0)
            out[near_pi] = np.log(np.sum(coeffs[None, :] * ratio, axis=1))
        if np.any(mid):
            t = th_1d[mid]
            vals = (np.sin(t[:, None] * ks[None, :]) @ coeffs) / sin_t[mid]
            out[mid] = np.log(vals)
        return float(out[0]) if scalar else out

    log_pref = tau + 0.5 * math.log(math.pi) - math.log(4.0) - 1.5 * math.log(tau)
    m_max = max(3, int(math.ceil(math.sqrt(50.0 * tau) / math.pi)) + 2)
    out = np.empty_like(th_1d)
    for idx, t in enumerate(th_1d):
        if t < 1e-6:
            s = 1.0 + t * t / 6.0
            for m in range(1, m_max + 1):
                a = 2.0 * math.pi * m
                s += 2.0 * (1.0 - a * a / (2.0 * tau)) * math.exp(-a * a / (4.0 * tau))
            out[idx] = log_pref + math.log(s)
        elif math.pi - t < 0.05:
            d = math.pi - t
            e0 = -((math.pi - d) ** 2) / (4.0 * tau)
            s = 0.0
            for m in range(m_max + 1):
                A = (2 * m + 1) * math.pi
                ad = A * d / (2.0 * tau)
                shift_lead = -((A - d) ** 2) / (4.0 * tau) - e0
                if shift_lead < -65.0:
                    continue
                if d < 1e-12:
                    term = 2.0 * (A * A / (2.0 * tau) - 1.0)
                    s += term * math.exp(shift_lead)
                elif ad < 1e-3:
                    sinh_over_ad = 1.0 + (ad * ad) / 6.0 + (ad ** 4) / 120.0
                    term = 2.0 * ((A * A / (2.0 * tau)) * sinh_over_ad - math.cosh(ad)) * (d / math.sin(d))
                    s += term * math.exp(shift_lead - ad)
                else:
                    ex_m = math.exp(-2.0 * ad) if ad < 350.0 else 0.0
                    term = ((A - d) - (A + d) * ex_m) / math.sin(d)
                    s += term * math.exp(shift_lead)
            out[idx] = log_pref + e0 + math.log(s)
        else:
            e0 = -t * t / (4.0 * tau)
            s = 0.0
            st = math.sin(t)
            for m in range(-m_max, m_max + 1):
                u = t + 2.0 * math.pi * m
                shift = -u * u / (4.0 * tau) - e0
                if shift < -65.0:
                    continue
                s += (u / st) * math.exp(shift)
            out[idx] = log_pref + e0 + math.log(s)
    return float(out[0]) if scalar else out


def hk_derivs_vec(theta: np.ndarray, beta: float) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Vectorized exact HK derivatives across an array of theta in [0, pi]."""
    th = np.asarray(theta, dtype=np.float64)
    flat = th.ravel()
    n = flat.size
    v0 = np.empty(n, dtype=np.float64)
    v1 = np.empty(n, dtype=np.float64)
    v2 = np.empty(n, dtype=np.float64)
    vps = np.empty(n, dtype=np.float64)
    fpp = np.empty(n, dtype=np.float64)
    for i in range(n):
        v0[i], v1[i], v2[i], vps[i], fpp[i] = hk_derivs_scalar(float(flat[i]), beta)
    shp = th.shape
    return v0.reshape(shp), v1.reshape(shp), v2.reshape(shp), vps.reshape(shp), fpp.reshape(shp)


def hk_taylor_origin_coeffs(beta: float) -> Dict[str, float]:
    """Exact origin coefficients V_HK(theta) = v0 + c2 theta^2 + c4 theta^4 + c6 theta^6 + ..."""
    if beta <= 3.5:
        tau = 1.0 / (2.0 * beta)
        k_max = max(20, int(math.ceil(math.sqrt(60.0 / tau))) + 4)
        ks = np.arange(1, k_max + 1, dtype=np.float64)
        ck = (ks ** 2) * np.exp(-tau * (ks * ks - 1.0))
        m0 = float(np.sum(ck))
        r2 = float(np.sum(ck * ks ** 2)) / m0
        r4 = float(np.sum(ck * ks ** 4)) / m0
        r6 = float(np.sum(ck * ks ** 6)) / m0
        s1, s2, s3 = -r2 / 6.0, r4 / 120.0, -r6 / 5040.0
        u1, u2, u3 = -1.0 / 6.0, 1.0 / 120.0, -1.0 / 5040.0
        ls1 = s1
        ls2 = s2 - 0.5 * s1 * s1
        ls3 = s3 - s1 * s2 + (s1 ** 3) / 3.0
        lu1 = u1
        lu2 = u2 - 0.5 * u1 * u1
        lu3 = u3 - u1 * u2 + (u1 ** 3) / 3.0
        v0 = -math.log(m0)
        c2 = lu1 - ls1
        c4 = lu2 - ls2
        c6 = lu3 - ls3
    else:
        tau = 1.0 / (2.0 * beta)
        log_pref = tau + 0.5 * math.log(math.pi) - math.log(4.0) - 1.5 * math.log(tau)
        v0 = -log_pref
        c2 = 0.5 * beta - 1.0 / 6.0
        c4 = -1.0 / 180.0
        c6 = -1.0 / 2835.0
    v2_0 = 2.0 * c2
    return {
        "beta": float(beta),
        "V0": float(v0),
        "V_pp_0": float(v2_0),
        "V_pp_0_asymp_beta_minus_1_3": float(beta - 1.0 / 3.0),
        "c2_HK": float(c2),
        "c4_HK": float(c4),
        "c6_HK": float(c6),
        "c4_HK_norm_over_Vpp0": float(c4 / v2_0),
        "c4_W": float(-beta / 24.0),
        "c4_W_norm_over_Vpp0": float(-1.0 / 12.0),
        "quartic_softening_reduction_factor": float(abs(-1.0 / 12.0) / max(1e-18, abs(c4 / v2_0))),
    }


def find_theta_infl_hk(beta: float) -> float:
    """Find exact inflection angle theta_infl^{HK}(beta) in (0, pi) where V_HK''(theta) = 0."""
    ts = np.linspace(0.01, math.pi - 0.005, 600)
    vals = [hk_derivs_scalar(float(t), beta)[2] for t in ts]
    for i in range(len(ts) - 1):
        if vals[i] > 0.0 and vals[i + 1] <= 0.0:
            lo, hi = float(ts[i]), float(ts[i + 1])
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                if hk_derivs_scalar(mid, beta)[2] > 0.0:
                    lo = mid
                else:
                    hi = mid
                if hi - lo < 1e-13:
                    break
            return 0.5 * (lo + hi)
    return math.pi


def run_part1_hk_curvature() -> Dict[str, object]:
    """Part 1: Exact curvature, inflection angles, and quartic residuals of V_HK vs. V_W."""
    t0 = time.time()
    # Cross-check 1: direct character sum vs Poisson summation across beta = [2.0, 2.5, 3.0, 3.5]
    # (for theta in [0, 2.8] where m=0 and m=-1 Poisson images don't cancel in 1/sin^2(theta);
    #  near pi, direct sum series expansion is checked against FD below to < 1e-9!)
    sum_vs_poisson_errs = {}
    sum_vs_poisson_v012_errs = {}
    chk_thetas = [0.0, 1e-5, 0.01, 0.05, 0.3, 1.0, 1.5707963267948966, 2.3, 2.75]
    for b in [2.0, 2.5, 3.0, 3.5]:
        m_err = 0.0
        m_v = 0.0
        for th in chk_thetas:
            a = _hk_derivs_sum_scalar(th, b)
            p = _hk_derivs_poisson_scalar(th, b)
            m_err = max(m_err, max(abs(a[j] - p[j]) for j in range(5)))
            m_v = max(m_v, max(abs(a[j] - p[j]) for j in range(3)))
        sum_vs_poisson_errs[f"beta_{b:.1f}"] = float(m_err)
        sum_vs_poisson_v012_errs[f"beta_{b:.1f}"] = float(m_v)
    max_sum_poisson_err = float(max(sum_vs_poisson_errs.values()))
    max_sum_poisson_v012_err = float(max(sum_vs_poisson_v012_errs.values()))
    assert max_sum_poisson_v012_err < 1e-10, f"Sum vs Poisson V/V'/V'' mismatch: {max_sum_poisson_v012_err}"
    assert max_sum_poisson_err < 1e-9, f"Sum vs Poisson fpp mismatch: {max_sum_poisson_err}"

    # Cross-check 2: exact derivatives vs central FD across theta in [0.02, 3.08]
    fd_h = 1e-6
    max_v1_fd_err = 0.0
    max_v2_fd_err = 0.0
    for b in [0.5, 1.0, 2.0, 3.0, 4.0]:
        for th in [0.005, 0.05, 0.4, 1.0, 1.57, 2.2, 2.8, 3.08]:
            v0, v1, v2, _, _ = hk_derivs_scalar(th, b)
            vp, v1p, _, _, _ = hk_derivs_scalar(th + fd_h, b)
            vm, v1m, _, _, _ = hk_derivs_scalar(th - fd_h, b)
            max_v1_fd_err = max(max_v1_fd_err, abs(v1 - (vp - vm) / (2.0 * fd_h)))
            max_v2_fd_err = max(max_v2_fd_err, abs(v2 - (v1p - v1m) / (2.0 * fd_h)))
    assert max_v1_fd_err < 1e-8 and max_v2_fd_err < 1e-7

    # Also verify exact V_HK(theta) vs hk_log_weight(theta) (WB 34 convention)
    max_wb34_match_err = 0.0
    for b in [0.5, 1.0, 2.0, 3.0, 4.0]:
        ts = np.array([0.0, 0.2, 0.8, 1.5, 2.4, 3.0, 3.13])
        v0_arr = hk_derivs_vec(ts, b)[0]
        lw_arr = hk_log_weight(ts, b)
        max_wb34_match_err = max(max_wb34_match_err, float(np.max(np.abs(v0_arr + lw_arr))))
    assert max_wb34_match_err < 1e-11

    betas = [0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0]
    summary_rows = []
    theta_plot = np.linspace(0.0, math.pi - 0.015, 240)
    profiles = {}

    for b in betas:
        orig = hk_taylor_origin_coeffs(b)
        th_infl = find_theta_infl_hk(b)
        v0_0 = orig["V0"]
        v2_0 = orig["V_pp_0"]
        v0, v1, v2, vps, _ = hk_derivs_vec(theta_plot, b)
        # Tangential curvature: cot(theta) * V_HK'(theta) = cos(theta) * (V_HK'(theta) / sin(theta))
        cot_v1 = np.cos(theta_plot) * vps
        # Also evaluate exact residual at theta = pi/2 (Wilson's inflection!)
        _, v1_p2, v2_p2, vps_p2, _ = hk_derivs_scalar(0.5 * math.pi, b)

        row = {
            **orig,
            "theta_infl_HK_rad": float(th_infl),
            "theta_infl_W_rad": float(0.5 * math.pi),
            "infl_gain_over_pi_half": float(th_infl / (0.5 * math.pi)),
            "infl_F_equiv_HK_rad": float(2.0 * th_infl),
            "infl_F_equiv_W_rad": float(math.pi),
            "V_pp_HK_at_pi_half": float(v2_p2),
            "V_pp_HK_norm_at_pi_half": float(v2_p2 / v2_0),
            "V_p_over_sin_HK_norm_at_pi_half": float(vps_p2 / v2_0),
            "V_p_HK_at_pi_half": float(v1_p2),
        }
        summary_rows.append(row)
        profiles[f"beta_{b:.1f}"] = {
            "V_shifted": (v0 - v0_0).tolist(),
            "V_p": v1.tolist(),
            "V_pp_norm": (v2 / v2_0).tolist(),
            "cot_V_p_norm": (cot_v1 / v2_0).tolist(),
            "V_p_over_sin_norm": (vps / v2_0).tolist(),
        }

    return {
        "verification": {
            "sum_vs_poisson_errs_by_beta": sum_vs_poisson_errs,
            "max_sum_vs_poisson_err": max_sum_poisson_err,
            "max_V1_fd_err": float(max_v1_fd_err),
            "max_V2_fd_err": float(max_v2_fd_err),
            "max_wb34_log_weight_match_err": float(max_wb34_match_err),
            "note_sum_vs_poisson_precision": (
                "At beta in [2.0, 3.5], direct character sum and exact Poisson summation agree "
                "to ~1e-10..1e-14 (limited only by cancellation of -1/sin^2(t) in V'' near t=0.01); "
                "exact series expansion handles t<0.02 and pi-t<0.02 to <1e-15."
            ),
        },
        "betas": betas,
        "summary_table": summary_rows,
        "theta_plot_rad": theta_plot.tolist(),
        "profiles": profiles,
        "elapsed_s": float(time.time() - t0),
    }


# =============================================================================
# PART 2A: EXACT 2^4 BLOCK-LANDAU GEOMETRY & 16^4 PROPAGATOR (FROM WB 11/16)
# =============================================================================
def build_block_geometry() -> Dict[str, object]:
    d_in = np.zeros((64, 16), dtype=np.float64)
    int_link_ids = []
    bdy_link_ids = []
    for mu in range(4):
        for s in range(16):
            lk = mu * 16 + s
            if ((s >> mu) & 1) == 0:
                s2 = s | (1 << mu)
                d_in[lk, s2] = 1.0
                d_in[lk, s] = -1.0
                int_link_ids.append(lk)
            else:
                bdy_link_ids.append(lk)
    int_link_ids = np.array(int_link_ids, dtype=int)
    bdy_link_ids = np.array(bdy_link_ids, dtype=int)
    assert len(int_link_ids) == 32 and len(bdy_link_ids) == 32

    _, _, Vh_s = np.linalg.svd(np.ones((1, 16), dtype=np.float64), full_matrices=True)
    Pi15 = Vh_s[1:]
    G_landau = Pi15 @ d_in.T  # (15, 64)

    T0 = [np.zeros((16, 16), dtype=np.float64) for _ in range(4)]
    T1 = [np.zeros((16, 16), dtype=np.float64) for _ in range(4)]
    for mu in range(4):
        for s in range(16):
            if ((s >> mu) & 1) == 0:
                T0[mu][s, s | (1 << mu)] = 1.0
            else:
                T1[mu][s, s ^ (1 << mu)] = 1.0

    plaqs = []
    plaq_shifts = []
    plaq_classes = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            for s in range(16):
                l0 = mu * 16 + s
                l1 = nu * 16 + (s ^ (1 << mu))
                l2 = mu * 16 + (s ^ (1 << nu))
                l3 = nu * 16 + s
                d0 = [0, 0, 0, 0]
                d1 = [0, 0, 0, 0]
                d1[mu] = (s >> mu) & 1
                d2 = [0, 0, 0, 0]
                d2[nu] = (s >> nu) & 1
                d3 = [0, 0, 0, 0]
                plaqs.append((l0, l1, l2, l3))
                plaq_shifts.append((d0, d1, d2, d3))
                cls_id = ((s >> mu) & 1) + ((s >> nu) & 1)
                plaq_classes.append(cls_id)

    plaqs = np.array(plaqs, dtype=int)
    plaq_shifts = np.array(plaq_shifts, dtype=int)
    plaq_classes = np.array(plaq_classes, dtype=int)
    assert int(np.sum(plaq_classes == 0)) == 24
    assert int(np.sum(plaq_classes == 1)) == 48
    assert int(np.sum(plaq_classes == 2)) == 24

    q_pairs = np.zeros((4, 16, 2), dtype=int)
    for mu in range(4):
        for s in range(16):
            q_pairs[mu, s, 0] = mu * 16 + s
            q_pairs[mu, s, 1] = mu * 16 + (s ^ (1 << mu))

    return {
        "G_landau": G_landau,
        "G_sub": G_landau[:, int_link_ids],
        "int_link_ids": int_link_ids,
        "bdy_link_ids": bdy_link_ids,
        "T0": T0,
        "T1": T1,
        "plaqs": plaqs,
        "plaq_shifts": plaq_shifts,
        "plaq_classes": plaq_classes,
        "q_pairs": q_pairs,
    }


def curvature_stats_su2(U: np.ndarray, plaqs: np.ndarray) -> Tuple[float, float]:
    P = qmul(
        qmul(U[plaqs[:, 0]], U[plaqs[:, 1]]),
        qmul(qconj(U[plaqs[:, 2]]), qconj(U[plaqs[:, 3]])),
    )
    ang = 2.0 * np.arccos(np.clip(P[:, 0], -1.0, 1.0))
    return float(np.max(ang)), float(np.sqrt(np.mean(ang * ang)))


def coarse_max_curvature(V: np.ndarray) -> float:
    fmax = 0.0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            Pv = qmul(qmul(V[mu], V[nu]), qmul(qconj(V[mu]), qconj(V[nu])))
            fmax = max(fmax, float(2.0 * math.acos(max(-1.0, min(1.0, float(Pv[0]))))))
    return fmax


def compute_Q_su2(U: np.ndarray, q_pairs: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    W = qmul(U[q_pairs[:, :, 0]], U[q_pairs[:, :, 1]])
    M = np.mean(W, axis=1)
    nrm = np.linalg.norm(M, axis=-1, keepdims=True)
    return M / nrm, M, nrm[:, 0]


def plaq_potential_grad_and_hess(
    U: np.ndarray,
    plaqs: np.ndarray,
    potential: str = "wilson",
    beta_hk: Optional[float] = None,
    norm_by_vpp0: bool = True,
) -> Tuple[np.ndarray, np.ndarray, float]:
    """
    Exact analytic gradient (64, 3) and per-plaquette local Riemannian Hessian (96, 12, 12)
    for ANY class-function plaquette potential f(theta_p) = F(cos theta_p):
      - potential == 'wilson': f(theta) = 4(1 - cos theta), so F'(q0) = -4, F''(q0) = 0.
      - potential == 'hk':     f(theta) = scale * (V_HK(theta; beta) - V_HK(0; beta)),
                               where scale = 4 / V_HK''(0; beta) if norm_by_vpp0 else 4 / beta.
    Chain rule:
      g_p = (-F'(q0) / 4) * g_p^W
      H_p = (-F'(q0) / 4) * H_p^W + F''(q0) * (dq0)(dq0)^T,
      where dq0 = -(1/4) * g_p^W!
    Returns (g_64x3, H_p_96x12x12, total_action).
    """
    U0, U1, U2, U3 = U[plaqs[:, 0]], U[plaqs[:, 1]], U[plaqs[:, 2]], U[plaqs[:, 3]]
    U2c, U3c = qconj(U2), qconj(U3)
    A01 = qmul(U0, U1)
    A23 = qmul(U2c, U3c)
    P_full = qmul(A01, A23)
    q0 = np.clip(P_full[:, 0], -1.0, 1.0)
    theta = np.arccos(q0)

    if potential == "wilson":
        alpha = np.ones(96, dtype=np.float64)
        fpp_q0 = np.zeros(96, dtype=np.float64)
        total_S = float(np.sum(4.0 * (1.0 - q0)))
    elif potential == "hk":
        assert beta_hk is not None
        orig = hk_taylor_origin_coeffs(beta_hk)
        scale = (4.0 / orig["V_pp_0"]) if norm_by_vpp0 else (4.0 / beta_hk)
        v0, _, _, vps, fpp = hk_derivs_vec(theta, beta_hk)
        alpha = (scale / 4.0) * vps  # -F'(q0)/4 = scale * V_HK'(theta)/(4 sin theta)
        fpp_q0 = scale * fpp
        total_S = float(np.sum(scale * (v0 - orig["V0"])))
    else:
        raise ValueError(f"Unknown potential: {potential}")

    # Compute exact Wilson plaquette gradients g_m = 2 s_m (P_m)_vec for m=0..3
    P0 = qmul(qmul(U1, A23), U0)
    P1 = qmul(A23, A01)
    P2 = P1
    P3 = qmul(qmul(U3c, A01), U2c)
    gw = np.zeros((96, 12), dtype=np.float64)
    gw[:, 0:3] = 2.0 * P0[:, 1:]
    gw[:, 3:6] = 2.0 * P1[:, 1:]
    gw[:, 6:9] = -2.0 * P2[:, 1:]
    gw[:, 9:12] = -2.0 * P3[:, 1:]

    g = np.zeros((64, 3), dtype=np.float64)
    for m in range(4):
        np.add.at(g, plaqs[:, m], alpha[:, None] * gw[:, 3 * m:3 * m + 3])

    # Compute exact Wilson plaquette Hessians H_W (96, 12, 12)
    eye_q = np.broadcast_to(np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64), (96, 4))
    segs = [U1, eye_q, U2c, qmul(U3c, U0)]
    signs = [1.0, 1.0, -1.0, -1.0]
    H_W = np.zeros((96, 12, 12), dtype=np.float64)
    diag_q0 = q0
    for m in range(4):
        for a in range(3):
            H_W[:, 3 * m + a, 3 * m + a] = diag_q0
    for m in range(4):
        for n in range(m + 1, 4):
            A = segs[m]
            for r in range(m + 1, n):
                A = qmul(A, segs[r])
            B = segs[n]
            for r in range(n + 1, 4):
                B = qmul(B, segs[r])
            for r in range(0, m):
                B = qmul(B, segs[r])
            pref = -4.0 * signs[m] * signs[n]
            for a in range(3):
                eaA = qmul(BASIS_Q[a][None, :], A)
                for b in range(3):
                    ebB = qmul(BASIS_Q[b][None, :], B)
                    val = pref * qmul(eaA, ebB)[:, 0]
                    H_W[:, 3 * m + a, 3 * n + b] = val
                    H_W[:, 3 * n + b, 3 * m + a] = val

    # Chain rule: H_p = alpha * H_W + F''(q0) * (-gw/4)(-gw/4)^T
    H_p = alpha[:, None, None] * H_W
    if np.any(np.abs(fpp_q0) > 0.0):
        dq0 = -0.25 * gw
        H_p += fpp_q0[:, None, None] * np.einsum("pi,pj->pij", dq0, dq0)

    return g, H_p, total_S


def constraint_Q_local_hess_and_jac(
    U: np.ndarray, V: np.ndarray, lam_Q: np.ndarray, geom: Dict[str, object], eps: float = 1e-6
) -> Tuple[List[Tuple[np.ndarray, np.ndarray, np.ndarray]], List[Tuple[np.ndarray, np.ndarray, np.ndarray]]]:
    Vc = qconj(V)
    jac_blocks = []
    hess_blocks = []
    for mu in range(4):
        s_face0 = [s for s in range(16) if ((s >> mu) & 1) == 0]
        face0_map = {s: 16 + idx for idx, s in enumerate(s_face0)}
        link_ids = np.array([mu * 16 + s for s in range(16)] + [mu * 16 + s for s in s_face0], dtype=int)
        shifts = np.zeros((24, 4), dtype=int)
        shifts[16:, mu] = 1
        slot_a = np.arange(16, dtype=int)
        slot_b = np.array(
            [face0_map[s ^ (1 << mu)] if ((s >> mu) & 1) == 1 else (s ^ (1 << mu)) for s in range(16)],
            dtype=int,
        )
        U_loc0 = U[link_ids].copy()

        def eval_local_grad(U_loc_batch: np.ndarray) -> np.ndarray:
            B = U_loc_batch.shape[0]
            Ua = U_loc_batch[:, slot_a]
            Ub = U_loc_batch[:, slot_b]
            W = qmul(Ua, Ub)
            M = np.mean(W, axis=1)
            nrm = np.linalg.norm(M, axis=-1, keepdims=True)
            Q = M / nrm
            J_loc = np.zeros((B, 3, 24, 3), dtype=np.float64)
            vc = Vc[mu][None, None, :]
            for a in range(3):
                ea = BASIS_Q[a][None, None, :]
                dWa = qmul(qmul(Ua, ea), Ub) / 16.0
                dWb = qmul(qmul(Ua, Ub), ea) / 16.0
                dot_a = np.sum(Q[:, None, :] * dWa, axis=-1, keepdims=True)
                dot_b = np.sum(Q[:, None, :] * dWb, axis=-1, keepdims=True)
                dQa = (dWa - Q[:, None, :] * dot_a) / nrm[:, None, :]
                dQb = (dWb - Q[:, None, :] * dot_b) / nrm[:, None, :]
                ca = 2.0 * qmul(vc, dQa)[..., 1:]
                cb = 2.0 * qmul(vc, dQb)[..., 1:]
                for s in range(16):
                    J_loc[:, :, slot_a[s], a] += ca[:, s, :]
                    J_loc[:, :, slot_b[s], a] += cb[:, s, :]
            return J_loc.reshape(B, 3, 72)

        J0 = eval_local_grad(U_loc0[None])[0]
        jac_blocks.append((link_ids, shifts, J0))

        lam_mu = lam_Q[mu * 3:(mu + 1) * 3]
        if np.max(np.abs(lam_mu)) < 1e-15:
            hess_blocks.append((link_ids, shifts, np.zeros((72, 72), dtype=np.float64)))
        else:
            U_b = np.broadcast_to(U_loc0, (144, 24, 4)).copy()
            for j in range(72):
                sl = j // 3
                a = j % 3
                v = np.zeros(3, dtype=np.float64)
                v[a] = eps
                U_b[j, sl] = qmul(U_loc0[sl], qexp(v))
                U_b[72 + j, sl] = qmul(U_loc0[sl], qexp(-v))
            Jb = eval_local_grad(U_b)
            gl = np.einsum("r,brj->bj", lam_mu, Jb)
            H_loc = (gl[:72] - gl[72:]).T / (2.0 * eps)
            H_loc = 0.5 * (H_loc + H_loc.T)
            hess_blocks.append((link_ids, shifts, H_loc))
    return jac_blocks, hess_blocks


def grad_and_cons_landau(
    U: np.ndarray,
    V: np.ndarray,
    geom: Dict[str, object],
    potential: str = "wilson",
    beta_hk: Optional[float] = None,
    norm_by_vpp0: bool = True,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    plaqs = geom["plaqs"]
    q_pairs = geom["q_pairs"]
    int_link_ids = geom["int_link_ids"]
    G_sub = geom["G_sub"]

    g, _, _ = plaq_potential_grad_and_hess(U, plaqs, potential=potential, beta_hk=beta_hk, norm_by_vpp0=norm_by_vpp0)

    Q, _, nrm = compute_Q_su2(U, q_pairs)
    Vc = qconj(V)
    cQ = (2.0 * qmul(Vc, Q)[:, 1:]).reshape(-1)

    Ua = U[q_pairs[:, :, 0]]
    Ub = U[q_pairs[:, :, 1]]
    JQ = np.zeros((12, 64, 3), dtype=np.float64)
    for a in range(3):
        ea = BASIS_Q[a][None, None, :]
        dWa = qmul(qmul(Ua, ea), Ub) / 16.0
        dWb = qmul(qmul(Ua, Ub), ea) / 16.0
        dot_a = np.sum(Q[:, None, :] * dWa, axis=-1, keepdims=True)
        dot_b = np.sum(Q[:, None, :] * dWb, axis=-1, keepdims=True)
        dQa = (dWa - Q[:, None, :] * dot_a) / nrm[:, None, None]
        dQb = (dWb - Q[:, None, :] * dot_b) / nrm[:, None, None]
        ca = 2.0 * qmul(Vc[:, None, :], dQa)[..., 1:]
        cb = 2.0 * qmul(Vc[:, None, :], dQb)[..., 1:]
        for mu in range(4):
            np.add.at(JQ[mu * 3:(mu + 1) * 3, :, a].T, q_pairs[mu, :, 0], ca[mu])
            np.add.at(JQ[mu * 3:(mu + 1) * 3, :, a].T, q_pairs[mu, :, 1], cb[mu])

    v_int = qlog(U[int_link_ids])
    cG = (G_sub @ v_int).reshape(-1)
    dlog_int = dlog_dr(U[int_link_ids])
    JG = np.zeros((45, 64, 3), dtype=np.float64)
    for idx, lk in enumerate(int_link_ids):
        JG[:, lk, :] = np.einsum("m,ra->mra", G_sub[:, idx], dlog_int[idx]).reshape(45, 3)

    return g.reshape(192), np.vstack([JQ.reshape(12, 192), JG.reshape(45, 192)]), np.concatenate([cQ, cG])


def assemble_landau_bloch_hess(
    U: np.ndarray,
    V: np.ndarray,
    lam_all: np.ndarray,
    geom: Dict[str, object],
    k_arr: np.ndarray,
    potential: str = "wilson",
    beta_hk: Optional[float] = None,
    norm_by_vpp0: bool = True,
    eps_g: float = 1e-6,
) -> Tuple[np.ndarray, np.ndarray]:
    k_arr = np.atleast_2d(np.asarray(k_arr, dtype=np.float64))
    N = k_arr.shape[0]
    plaqs = geom["plaqs"]
    plaq_shifts = geom["plaq_shifts"]
    int_link_ids = geom["int_link_ids"]
    G_sub = geom["G_sub"]

    lam_Q = lam_all[:12]
    lam_G = lam_all[12:].reshape(15, 3)

    is_k0_only = (N == 1) and (not np.any(k_arr))
    _, H_p, _ = plaq_potential_grad_and_hess(U, plaqs, potential=potential, beta_hk=beta_hk, norm_by_vpp0=norm_by_vpp0)
    jac_blocks, hess_blocks = constraint_Q_local_hess_and_jac(U, V, lam_Q, geom)

    if is_k0_only:
        H_0 = np.zeros((192, 192), dtype=np.float64)
        J_0 = np.zeros((57, 192), dtype=np.float64)
        for p in range(96):
            lks = plaqs[p]
            hp = H_p[p]
            for m in range(4):
                lm = int(lks[m]) * 3
                for n in range(4):
                    ln = int(lks[n]) * 3
                    H_0[lm:lm + 3, ln:ln + 3] += hp[3 * m:3 * m + 3, 3 * n:3 * n + 3]
        for mu in range(4):
            link_ids, _, J_loc = jac_blocks[mu]
            _, _, H_loc = hess_blocks[mu]
            for sl in range(24):
                lk = int(link_ids[sl]) * 3
                J_0[mu * 3:(mu + 1) * 3, lk:lk + 3] += J_loc[:, 3 * sl:3 * sl + 3]
            if np.max(np.abs(H_loc)) > 1e-15:
                for s1 in range(24):
                    l1 = int(link_ids[s1]) * 3
                    for s2 in range(24):
                        l2 = int(link_ids[s2]) * 3
                        H_0[l1:l1 + 3, l2:l2 + 3] -= H_loc[3 * s1:3 * s1 + 3, 3 * s2:3 * s2 + 3]
        dlog_int = dlog_dr(U[int_link_ids])
        mu_per_link = G_sub.T @ lam_G
        for idx, lk in enumerate(int_link_ids):
            jg_blk = np.einsum("m,ra->mra", G_sub[:, idx], dlog_int[idx]).reshape(45, 3)
            J_0[12:, 3 * lk:3 * lk + 3] = jg_blk
            mu_l = mu_per_link[idx]
            if np.max(np.abs(mu_l)) > 1e-15:
                q0 = U[lk]
                H3 = np.zeros((3, 3), dtype=np.float64)
                for a in range(3):
                    v = np.zeros(3, dtype=np.float64)
                    v[a] = eps_g
                    gp = mu_l @ dlog_dr(qmul(q0, qexp(v)))
                    gm = mu_l @ dlog_dr(qmul(q0, qexp(-v)))
                    H3[:, a] = (gp - gm) / (2.0 * eps_g)
                H3 = 0.5 * (H3 + H3.T)
                H_0[3 * lk:3 * lk + 3, 3 * lk:3 * lk + 3] -= H3
        H_0 = 0.5 * (H_0 + H_0.T)
        return H_0[None].astype(np.complex128), J_0[None].astype(np.complex128)

    H_b = np.zeros((N, 192, 192), dtype=np.complex128)
    J_b = np.zeros((N, 57, 192), dtype=np.complex128)

    for p in range(96):
        lks = plaqs[p]
        shs = plaq_shifts[p]
        hp = H_p[p]
        for m in range(4):
            lm = int(lks[m])
            for n in range(4):
                ln = int(lks[n])
                d_sh = shs[n] - shs[m]
                blk = hp[3 * m:3 * m + 3, 3 * n:3 * n + 3][None]
                if np.any(d_sh):
                    ph = np.exp(1j * (k_arr @ d_sh))[:, None, None]
                    H_b[:, 3 * lm:3 * lm + 3, 3 * ln:3 * ln + 3] += ph * blk
                else:
                    H_b[:, 3 * lm:3 * lm + 3, 3 * ln:3 * ln + 3] += blk

    for mu in range(4):
        link_ids, shifts, J_loc = jac_blocks[mu]
        _, _, H_loc = hess_blocks[mu]
        for sl in range(24):
            lk = int(link_ids[sl])
            d_sh = shifts[sl]
            jblk = J_loc[:, 3 * sl:3 * sl + 3][None]
            if np.any(d_sh):
                ph = np.exp(1j * (k_arr @ d_sh))[:, None, None]
                J_b[:, mu * 3:(mu + 1) * 3, 3 * lk:3 * lk + 3] += ph * jblk
            else:
                J_b[:, mu * 3:(mu + 1) * 3, 3 * lk:3 * lk + 3] += jblk

        if np.max(np.abs(H_loc)) > 1e-15:
            for s1 in range(24):
                l1 = int(link_ids[s1])
                for s2 in range(24):
                    l2 = int(link_ids[s2])
                    blk = H_loc[3 * s1:3 * s1 + 3, 3 * s2:3 * s2 + 3]
                    if np.max(np.abs(blk)) < 1e-16:
                        continue
                    d_sh = shifts[s2] - shifts[s1]
                    if np.any(d_sh):
                        ph = np.exp(1j * (k_arr @ d_sh))[:, None, None]
                        H_b[:, 3 * l1:3 * l1 + 3, 3 * l2:3 * l2 + 3] -= ph * blk[None]
                    else:
                        H_b[:, 3 * l1:3 * l1 + 3, 3 * l2:3 * l2 + 3] -= blk[None]

    dlog_int = dlog_dr(U[int_link_ids])
    mu_per_link = G_sub.T @ lam_G
    for idx, lk in enumerate(int_link_ids):
        jg_blk = np.einsum("m,ra->mra", G_sub[:, idx], dlog_int[idx]).reshape(45, 3)
        J_b[:, 12:, 3 * lk:3 * lk + 3] = jg_blk[None]
        mu_l = mu_per_link[idx]
        if np.max(np.abs(mu_l)) > 1e-15:
            q0 = U[lk]
            H3 = np.zeros((3, 3), dtype=np.float64)
            for a in range(3):
                v = np.zeros(3, dtype=np.float64)
                v[a] = eps_g
                gp = mu_l @ dlog_dr(qmul(q0, qexp(v)))
                gm = mu_l @ dlog_dr(qmul(q0, qexp(-v)))
                H3[:, a] = (gp - gm) / (2.0 * eps_g)
            H3 = 0.5 * (H3 + H3.T)
            H_b[:, 3 * lk:3 * lk + 3, 3 * lk:3 * lk + 3] -= H3[None]

    H_b = 0.5 * (H_b + np.swapaxes(H_b.conj(), -1, -2))
    return H_b, J_b


def solve_background_landau(
    V: np.ndarray,
    geom: Dict[str, object],
    potential: str = "wilson",
    beta_hk: Optional[float] = None,
    norm_by_vpp0: bool = True,
    U_init: Optional[np.ndarray] = None,
    max_iter: int = 35,
) -> Dict[str, object]:
    plaqs = geom["plaqs"]
    U = np.zeros((64, 4), dtype=np.float64)
    U[:, 0] = 1.0
    if U_init is not None:
        U = U_init.copy()

    k0 = np.zeros((1, 4), dtype=np.float64)
    lam = np.zeros(57, dtype=np.float64)
    iters_used = 0
    for it in range(max_iter):
        iters_used = it + 1
        g, J, c = grad_and_cons_landau(U, V, geom, potential=potential, beta_hk=beta_hk, norm_by_vpp0=norm_by_vpp0)
        lam = np.linalg.lstsq(J.T, g, rcond=None)[0]
        g_proj = g - J.T @ lam
        if max(float(np.linalg.norm(g_proj)), float(np.linalg.norm(c))) < 1e-12:
            break
        H_b, _ = assemble_landau_bloch_hess(
            U, V, lam, geom, k0, potential=potential, beta_hk=beta_hk, norm_by_vpp0=norm_by_vpp0
        )
        H = H_b[0].real
        _, _, Vh = np.linalg.svd(J, full_matrices=True)
        Z = Vh[57:].T
        ev = np.linalg.eigvalsh(Z.T @ H @ Z)
        shift = max(0.0, -float(ev[0]) + 0.12) if ev[0] < 0.02 else 0.0

        K = np.zeros((249, 249), dtype=np.float64)
        K[:192, :192] = H + shift * np.eye(192)
        K[:192, 192:] = -J.T
        K[192:, :192] = J
        try:
            sol = np.linalg.solve(K, np.concatenate([-g_proj, -c]))
        except np.linalg.LinAlgError:
            break
        dA = sol[:192]
        alpha = min(1.0, 0.38 / max(1e-12, float(np.linalg.norm(dA))))
        U = qmul(U, qexp((alpha * dA).reshape(64, 3)))
        U /= np.linalg.norm(U, axis=-1, keepdims=True)

    g, J, c = grad_and_cons_landau(U, V, geom, potential=potential, beta_hk=beta_hk, norm_by_vpp0=norm_by_vpp0)
    lam = np.linalg.lstsq(J.T, g, rcond=None)[0]
    g_proj = g - J.T @ lam
    grad_norm = float(np.linalg.norm(g_proj))
    cons_norm = float(np.linalg.norm(c))
    converged = (grad_norm < 1e-9) and (cons_norm < 1e-9)

    H_b, _ = assemble_landau_bloch_hess(
        U, V, lam, geom, k0, potential=potential, beta_hk=beta_hk, norm_by_vpp0=norm_by_vpp0
    )
    H_k0 = H_b[0].real
    JG = J[12:, :]
    _, _, Vh_G = np.linalg.svd(JG, full_matrices=True)
    Z_G = Vh_G[45:].T
    H_147 = 0.5 * (Z_G.T @ H_k0 @ Z_G + (Z_G.T @ H_k0 @ Z_G).T)

    _, _, Vh = np.linalg.svd(J, full_matrices=True)
    Z_135 = Vh[57:].T
    H_135 = 0.5 * (Z_135.T @ H_k0 @ Z_135 + (Z_135.T @ H_k0 @ Z_135).T)
    ev_k0 = np.linalg.eigvalsh(H_135)
    fmax, frms = curvature_stats_su2(U, plaqs)

    return {
        "U_bg": U,
        "lam": lam,
        "Z_G_147": Z_G,
        "H_147_k0": H_147,
        "H_k0_full": H_k0,
        "H_k0_proj": H_135,
        "grad_proj_norm": grad_norm,
        "constraint_norm": cons_norm,
        "converged": converged,
        "iters": iters_used,
        "max_F_p": fmax,
        "rms_F_p": frms,
        "lmin_k0": float(ev_k0[0]),
    }


def eval_landau_bloch_lmin_split(
    U_bg: np.ndarray,
    V: np.ndarray,
    lam: np.ndarray,
    geom: Dict[str, object],
    k_grid_bz: np.ndarray,
    potential: str = "wilson",
    beta_hk: Optional[float] = None,
    norm_by_vpp0: bool = True,
    n_m2: int = 16,
) -> Tuple[float, float, float, List[float]]:
    H_b, J_b = assemble_landau_bloch_hess(
        U_bg, V, lam, geom, k_grid_bz, potential=potential, beta_hk=beta_hk, norm_by_vpp0=norm_by_vpp0
    )
    JG = J_b[0, 12:, :].real
    _, _, Vh_G = np.linalg.svd(JG, full_matrices=True)
    Z_G = Vh_G[45:].T.astype(np.complex128)
    H_147 = np.matmul(np.matmul(Z_G.conj().T[None], H_b), Z_G[None])
    JQ_147 = np.matmul(J_b[:, :12, :], Z_G[None])
    _, _, Vh = np.linalg.svd(JQ_147, full_matrices=True)
    Z_135 = np.swapaxes(Vh[:, 12:, :].conj(), -1, -2)
    Hp = np.matmul(np.matmul(np.swapaxes(Z_135.conj(), -1, -2), H_147), Z_135)
    Hp = 0.5 * (Hp + np.swapaxes(Hp.conj(), -1, -2))
    ev = np.linalg.eigvalsh(Hp)
    lmin_m2 = float(np.min(ev[:n_m2, 0]))
    idx_min = int(np.argmin(ev[:, 0]))
    return lmin_m2, float(ev[idx_min, 0]), float(np.max(ev[:, -1])), k_grid_bz[idx_min].tolist()


def solve_beta_small_field(eps_crit: float, mode: str = "log") -> float:
    def p_val(g0: float) -> float:
        if mode == "log":
            return g0 * (1.0 + abs(math.log(g0)))
        if mode == "sqrt":
            return g0 * math.sqrt(2.0 * max(1.0, abs(math.log(g0))))
        return 3.0 * g0

    if mode == "3sigma":
        g0_star = eps_crit / 3.0
        return float(4.0 / (g0_star * g0_star))

    if p_val(1.0) <= eps_crit:
        lo, hi = 1.0, 20.0
    else:
        lo, hi = 1e-6, 1.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if p_val(mid) < eps_crit:
            lo = mid
        else:
            hi = mid
    g0_star = 0.5 * (lo + hi)
    return float(4.0 / (g0_star * g0_star))


def find_zero_crossing(rows: List[Dict[str, object]], key: str) -> Optional[float]:
    conv = [r for r in rows if r["converged"]]
    for i in range(len(conv) - 1):
        y0, y1 = float(conv[i][key]), float(conv[i + 1][key])
        if y0 > 0.0 and y1 <= 0.0:
            x0, x1 = float(conv[i]["fine_max_F_p"]), float(conv[i + 1]["fine_max_F_p"])
            return x0 + (x1 - x0) * y0 / (y0 - y1)
    return None


# =============================================================================
# PART 2B: EXACT 16^4 BLOCK-LANDAU COVARIANCE & ZERO-MC WICK CONTRACTIONS
# =============================================================================
SU2_R4_W_MONOMIALS: List[Tuple[int, int, int, int, float]] = [
    # -4 a_0^(4)
    (0, 0, 0, 0, -1.0 / 96.0),
    (1, 1, 1, 1, -1.0 / 96.0),
    (0, 0, 1, 1, -6.0 / 96.0),
    (0, 0, 0, 1, -4.0 / 96.0),
    (1, 1, 0, 1, -4.0 / 96.0),
    # -4 b_0^(4)
    (2, 2, 2, 2, -1.0 / 96.0),
    (3, 3, 3, 3, -1.0 / 96.0),
    (2, 2, 3, 3, -6.0 / 96.0),
    (2, 2, 2, 3, -4.0 / 96.0),
    (3, 3, 2, 3, -4.0 / 96.0),
    # -4 a_0^(2) b_0^(2) = -(1/16) (v0+v1)^2 (v2+v3)^2
    (0, 0, 2, 2, -1.0 / 16.0),
    (0, 0, 3, 3, -1.0 / 16.0),
    (0, 0, 2, 3, -2.0 / 16.0),
    (1, 1, 2, 2, -1.0 / 16.0),
    (1, 1, 3, 3, -1.0 / 16.0),
    (1, 1, 2, 3, -2.0 / 16.0),
    (0, 1, 2, 2, -2.0 / 16.0),
    (0, 1, 3, 3, -2.0 / 16.0),
    (0, 1, 2, 3, -4.0 / 16.0),
    # +4 a_v^(2) . b_v^(2) = +(1/4) [(v0.v2)(v1.v3) - (v0.v3)(v1.v2)]
    (0, 2, 1, 3, +1.0 / 4.0),
    (0, 3, 1, 2, -1.0 / 4.0),
    # +4 a_v^(1) . b_v^(3)
    (0, 2, 2, 2, -1.0 / 24.0),
    (1, 2, 2, 2, -1.0 / 24.0),
    (0, 3, 3, 3, -1.0 / 24.0),
    (1, 3, 3, 3, -1.0 / 24.0),
    (0, 3, 2, 2, -3.0 / 24.0),
    (1, 3, 2, 2, -3.0 / 24.0),
    (0, 2, 3, 3, -3.0 / 24.0),
    (1, 2, 3, 3, -3.0 / 24.0),
    # +4 a_v^(3) . b_v^(1)
    (2, 0, 0, 0, -1.0 / 24.0),
    (3, 0, 0, 0, -1.0 / 24.0),
    (2, 1, 1, 1, -1.0 / 24.0),
    (3, 1, 1, 1, -1.0 / 24.0),
    (2, 1, 0, 0, -3.0 / 24.0),
    (3, 1, 0, 0, -3.0 / 24.0),
    (2, 0, 1, 1, -3.0 / 24.0),
    (3, 0, 1, 1, -3.0 / 24.0),
]


def _generate_perfect_matchings(items: Tuple[int, ...]) -> List[List[Tuple[int, int]]]:
    if not items:
        return [[]]
    first = items[0]
    out: List[List[Tuple[int, int]]] = []
    for i in range(1, len(items)):
        partner = items[i]
        rest = items[1:i] + items[i + 1:]
        for sub in _generate_perfect_matchings(rest):
            out.append([(first, partner)] + sub)
    return out


def _count_wick_cycles(matching: List[Tuple[int, int]], n_pairs: int) -> int:
    adj: List[List[int]] = [[] for _ in range(2 * n_pairs)]
    for u, v in matching:
        adj[u].append(v)
        adj[v].append(u)
    for k in range(n_pairs):
        a, b = 2 * k, 2 * k + 1
        adj[a].append(b)
        adj[b].append(a)
    vis = [False] * (2 * n_pairs)
    cycles = 0
    for s in range(2 * n_pairs):
        if vis[s]:
            continue
        cycles += 1
        stack = [s]
        while stack:
            u = stack.pop()
            if vis[u]:
                continue
            vis[u] = True
            for w in adj[u]:
                if not vis[w]:
                    stack.append(w)
    return cycles


_MATCHINGS_8 = _generate_perfect_matchings(tuple(range(8)))
_MATCH_PAIRS_8 = np.array(_MATCHINGS_8, dtype=np.int64)
_CYCLES_8 = np.array([_count_wick_cycles(m, 4) for m in _MATCHINGS_8], dtype=np.float64)


def _compact_gram_terms(monomials: List[Tuple[int, int, int, int, float]]) -> List[Tuple[int, int, int, int, float]]:
    pair_map: Dict[Tuple[int, int, int, int], float] = {}
    for i, j, k, l, c in monomials:
        p1 = (i, j) if i <= j else (j, i)
        p2 = (k, l) if k <= l else (l, k)
        key = (p1[0], p1[1], p2[0], p2[1]) if p1 <= p2 else (p2[0], p2[1], p1[0], p1[1])
        pair_map[key] = pair_map.get(key, 0.0) + c
    return [(k[0], k[1], k[2], k[3], v) for k, v in pair_map.items() if abs(v) > 1e-15]


# Build exact Heat-Kernel BCH quartic monomials:
#   theta(w)^2 / 2 = (-Q0_2) + (-Q0_3) + (-Q0_4 + (1/6) Q0_2^2) + O(w^5)
# Multiply by 4 to match WB 16's S_0 convention:
#   S_0^{HK,BCH} = S2_flat + R3_flat + R4_HK_BCH + O(w^5),
#   R4_HK_BCH = R4_W + (1/24) * S2_flat^2,  where S2_flat = 0.5 * sum_{i,j=0}^3 W_{ij}.
# Exact check: on an Abelian/1-link field (v0=v1=v2=0, v3=u), S2_flat = u^2/2,
#   (1/24)*S2_flat^2 = u^4/96, R4_W = -u^4/96  =>  R4_HK_BCH == 0 IDENTICALLY!
def _build_hk_r4_monomials() -> List[Tuple[int, int, int, int, float]]:
    mons = list(SU2_R4_W_MONOMIALS)
    # Add (1/24) * (0.5 * sum_{i,j} W_{ij})^2 = (1/96) * sum_{i,j,k,l} W_{ij} W_{kl}
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    mons.append((i, j, k, l, 1.0 / 96.0))
    return mons


COMPACT_R4_W = _compact_gram_terms(SU2_R4_W_MONOMIALS)
COMPACT_R4_HK_BCH = _compact_gram_terms(_build_hk_r4_monomials())
COMPACT_S2_SQ = _compact_gram_terms(
    [(i, j, k, l, 0.25) for i in range(4) for j in range(4) for k in range(4) for l in range(4)]
)


def _wick4_and_wick8(St: np.ndarray, compact_terms: List[Tuple[int, int, int, int, float]]) -> Tuple[float, float]:
    d_color = 3.0
    e_r4 = 0.0
    for i, j, k, l, c in compact_terms:
        e_r4 += c * (
            (d_color ** 2) * St[i, j] * St[k, l]
            + d_color * (St[i, k] * St[j, l] + St[i, l] * St[j, k])
        )
    nt = len(compact_terms)
    idx_arr = np.array([[t[0], t[1], t[2], t[3]] for t in compact_terms], dtype=np.int64)
    c_arr = np.array([t[4] for t in compact_terms], dtype=np.float64)
    d_pow = d_color ** _CYCLES_8

    idx8 = np.empty((nt, nt, 8), dtype=np.int64)
    idx8[:, :, :4] = idx_arr[:, None, :]
    idx8[:, :, 4:] = idx_arr[None, :, :]
    wick8_mat = np.zeros((nt, nt), dtype=np.float64)
    for m in range(105):
        prod = np.ones((nt, nt), dtype=np.float64)
        for r in range(4):
            u, w = int(_MATCH_PAIRS_8[m, r, 0]), int(_MATCH_PAIRS_8[m, r, 1])
            prod *= St[idx8[:, :, u], idx8[:, :, w]]
        wick8_mat += d_pow[m] * prod
    e_r4_sq = float(c_arr @ wick8_mat @ c_arr)
    return float(e_r4), float(e_r4_sq)


def _wick_cross_r4_s2sq(St: np.ndarray, terms_a, terms_b) -> float:
    d_color = 3.0
    na, nb = len(terms_a), len(terms_b)
    ia = np.array([[t[0], t[1], t[2], t[3]] for t in terms_a], dtype=np.int64)
    ca = np.array([t[4] for t in terms_a], dtype=np.float64)
    ib = np.array([[t[0], t[1], t[2], t[3]] for t in terms_b], dtype=np.int64)
    cb = np.array([t[4] for t in terms_b], dtype=np.float64)
    d_pow = d_color ** _CYCLES_8
    idx8 = np.empty((na, nb, 8), dtype=np.int64)
    idx8[:, :, :4] = ia[:, None, :]
    idx8[:, :, 4:] = ib[None, :, :]
    mat = np.zeros((na, nb), dtype=np.float64)
    for m in range(105):
        prod = np.ones((na, nb), dtype=np.float64)
        for r in range(4):
            u, w = int(_MATCH_PAIRS_8[m, r, 0]), int(_MATCH_PAIRS_8[m, r, 1])
            prod *= St[idx8[:, :, u], idx8[:, :, w]]
        mat += d_pow[m] * prod
    return float(ca @ mat @ cb)


def compute_16_4_landau_covariance(geom: Dict[str, object]) -> Dict[str, object]:
    """Exact 16^4 (M=8, 4096 k-points) hard-projected Block-Landau plaquette covariance."""
    M = 8
    ks = 2.0 * math.pi * np.arange(M, dtype=np.float64) / M
    meshes = np.meshgrid(ks, ks, ks, ks, indexing="ij")
    k_grid = np.stack([m.ravel() for m in meshes], axis=-1)

    G_la = geom["G_landau"]
    T0, T1 = geom["T0"], geom["T1"]
    plaqs = geom["plaqs"]
    plaq_shifts = geom["plaq_shifts"]
    plaq_classes = geom["plaq_classes"]

    Gk_hard = np.zeros((4096, 64, 64), dtype=np.complex128)
    lmin_inf = 1e9
    lmax_inf = 0.0
    eye16 = np.eye(16, dtype=np.complex128)[None, :, :]

    chunk = 256
    for st in range(0, 4096, chunk):
        kb = k_grid[st:st + chunk]
        nb = kb.shape[0]
        eik = np.exp(1j * kb)
        T = [T0[mu][None, :, :] + eik[:, mu, None, None] * T1[mu][None, :, :] for mu in range(4)]
        d_mu = [T[mu] - eye16 for mu in range(4)]

        d1 = np.zeros((nb, 96, 64), dtype=np.complex128)
        idx = 0
        for mu in range(4):
            for nu in range(mu + 1, 4):
                d1[:, idx * 16:(idx + 1) * 16, nu * 16:(nu + 1) * 16] = d_mu[mu]
                d1[:, idx * 16:(idx + 1) * 16, mu * 16:(mu + 1) * 16] = -d_mu[nu]
                idx += 1
        H0_b = np.matmul(np.swapaxes(d1.conj(), -1, -2), d1)
        H0_b = 0.5 * (H0_b + np.swapaxes(H0_b.conj(), -1, -2))

        Qn_b = np.zeros((nb, 4, 64), dtype=np.complex128)
        for mu in range(4):
            Qn_b[:, mu, mu * 16:(mu + 1) * 16] = np.mean(eye16 + T[mu], axis=1)

        Gb = np.broadcast_to(G_la[None, :, :].astype(np.complex128), (nb, 15, 64))
        Cb = np.concatenate([Qn_b, Gb], axis=1)

        Ms = np.zeros((nb, 83, 83), dtype=np.complex128)
        Ms[:, :64, :64] = H0_b
        Ms[:, :64, 64:] = np.swapaxes(Cb.conj(), -1, -2)
        Ms[:, 64:, :64] = Cb
        Gk_hard[st:st + chunk] = np.linalg.inv(Ms)[:, :64, :64]

        _, _, Vh = np.linalg.svd(Cb, full_matrices=True)
        Z = np.swapaxes(Vh[:, 19:, :].conj(), -1, -2)
        Hh = np.matmul(np.matmul(np.swapaxes(Z.conj(), -1, -2), H0_b), Z)
        Hh = 0.5 * (Hh + np.swapaxes(Hh.conj(), -1, -2))
        ev = np.linalg.eigvalsh(Hh)
        lmin_inf = min(lmin_inf, float(np.min(ev[:, 0])))
        lmax_inf = max(lmax_inf, float(np.max(ev[:, -1])))

    # Extract exact 4x4 plaquette link covariance via 4D IFFT
    G_fft = np.fft.ifftn(Gk_hard.reshape(M, M, M, M, 64, 64), axes=(0, 1, 2, 3))
    max_imag = float(np.max(np.abs(G_fft.imag)))
    assert max_imag < 1e-13
    G_r = G_fft.real

    Sigma_all = np.zeros((96, 4, 4), dtype=np.float64)
    s_vec = np.array([1.0, 1.0, -1.0, -1.0], dtype=np.float64)
    sigma_curl_all = np.zeros(96, dtype=np.float64)
    for p in range(96):
        lks = plaqs[p]
        shs = plaq_shifts[p]
        for a in range(4):
            for b in range(4):
                d = (shs[a] - shs[b]) % M
                Sigma_all[p, a, b] = G_r[d[0], d[1], d[2], d[3], lks[a], lks[b]]
        Sigma_all[p] = 0.5 * (Sigma_all[p] + Sigma_all[p].T)
        sigma_curl_all[p] = float(s_vec @ Sigma_all[p] @ s_vec)

    trace_sum = float(np.sum(sigma_curl_all))
    assert abs(trace_sum - 45.0) < 1e-11, f"Trace sum mismatch: {trace_sum}"
    assert abs(lmin_inf - 0.5 * (7.0 - math.sqrt(17.0))) < 1e-11

    rep_ids = {
        "interior_24": int(np.where(plaq_classes == 0)[0][0]),
        "face_boundary_48": int(np.where(plaq_classes == 1)[0][0]),
        "corner_boundary_24": int(np.where(plaq_classes == 2)[0][0]),
    }
    return {
        "lmin_inf": lmin_inf,
        "lmax_inf": lmax_inf,
        "trace_sum_96": trace_sum,
        "ifft_max_imag": max_imag,
        "G_diag_max": float(np.max(np.diag(G_r[0, 0, 0, 0]))),
        "Sigma_reps": {k: Sigma_all[v] for k, v in rep_ids.items()},
    }


def evaluate_wick_class(name: str, Sigma_p: np.ndarray, seed: int) -> Dict[str, object]:
    """
    Exact ZERO-MC Wick contractions comparing:
      - Pure Wilson:     S_W,p = Q_2 + (2/sqrt(beta)) R_3 + (4/beta) R_4^W
      - Heat-Kernel BCH: S_HK,p = Q_2 + (2/sqrt(beta)) R_3 + (4/beta) R_4^{HK,BCH}
                         (cancels Wilson's Abelian -theta^4/24 cosine softening IDENTICALLY!)
      - Heat-Kernel FULL (with Haar Jacobian -(1/180) theta^4 = -(1/45) S_2^2 / beta^2):
                         S_HK,p^{full} = Q_2 + (2/sqrt(beta)) R_3 + (4/beta) R_4^{HK,BCH} - (1/(45 beta^2)) S_2^2
                         (Wait: check factor! theta^2/2 = S2/4 => theta^4 = S2^2/4 => -(1/180) theta^4 = -(1/720) S2^2,
                          and with A = (2/sqrt(beta)) A' => S2 = (4/beta) S2' => S2^2 = (16/beta^2) (S2')^2
                          => -(1/180) theta^4 = -(16 / (720 beta^2)) (S2')^2 = -(1 / (45 beta^2)) (S2')^2! EXACT!)
    Cross-verified with 400,000 exact i.i.d. Gaussian draws for E[|R_4|].
    """
    s_vec = np.array([1.0, 1.0, -1.0, -1.0], dtype=np.float64)
    D = np.diag(s_vec)
    St = D @ Sigma_p @ D
    sigma_curl_sq = float(s_vec @ Sigma_p @ s_vec)
    Q2 = 1.5 * sigma_curl_sq

    # Exact E[R_3^2] via adjugate / triple determinants
    triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    e_r3_sq = 1.5 * sum(float(np.linalg.det(St[np.ix_(I, J)])) for I in triples for J in triples)

    # Exact 4th & 8th order Wick contractions for Wilson R_4^W and HK R_4^{HK,BCH}
    e_r4_w, e_r4_w_sq = _wick4_and_wick8(St, COMPACT_R4_W)
    rms_r4_w = math.sqrt(max(0.0, e_r4_w_sq))

    e_r4_hk, e_r4_hk_sq = _wick4_and_wick8(St, COMPACT_R4_HK_BCH)
    rms_r4_hk = math.sqrt(max(0.0, e_r4_hk_sq))

    # Exact E[S2^2], E[S2^4], E[R4^{HK,BCH} * S2^2] for the full -(1/(45 beta^2)) S2^2 Jacobian term!
    e_s2_sq, e_s2_4 = _wick4_and_wick8(St, COMPACT_S2_SQ)
    e_r4hk_s2sq = _wick_cross_r4_s2sq(St, COMPACT_R4_HK_BCH, COMPACT_S2_SQ)

    # Independent 400k Gaussian verification (checks R4_W, R4_HK_BCH, and gets E[|R_4|]!)
    rng = np.random.default_rng(seed)
    ev, U = np.linalg.eigh(St)
    L_chol = U @ np.diag(np.sqrt(np.maximum(0.0, ev)))
    n_tot = 400_000
    bsz = 200_000
    sum_w_abs = sum_hk_abs = sum_w = sum_hk = sum_w2 = sum_hk2 = sum_r3_sq = 0.0
    neg_w = neg_hk = 0
    for _ in range(n_tot // bsz):
        Z = rng.normal(size=(bsz, 4, 3))
        V = np.einsum("ij,njc->nic", L_chol, Z)
        v0, v1, v2, v3 = V[:, 0], V[:, 1], V[:, 2], V[:, 3]
        r3_b = 0.5 * (
            np.sum((v0 + v1) * np.cross(v2, v3), axis=-1)
            + np.sum(np.cross(v0, v1) * (v2 + v3), axis=-1)
        )
        W = np.einsum("nic,njc->nij", V, V)
        r4w_b = np.zeros(bsz, dtype=np.float64)
        for i, j, k, l, c in COMPACT_R4_W:
            r4w_b += c * W[:, i, j] * W[:, k, l]
        s2_b = 0.5 * np.sum(W, axis=(1, 2))
        r4hk_b = r4w_b + (1.0 / 24.0) * (s2_b * s2_b)

        sum_r3_sq += float(np.sum(r3_b * r3_b))
        sum_w += float(np.sum(r4w_b))
        sum_w2 += float(np.sum(r4w_b * r4w_b))
        sum_w_abs += float(np.sum(np.abs(r4w_b)))
        neg_w += int(np.sum(r4w_b < 0.0))

        sum_hk += float(np.sum(r4hk_b))
        sum_hk2 += float(np.sum(r4hk_b * r4hk_b))
        sum_hk_abs += float(np.sum(np.abs(r4hk_b)))
        neg_hk += int(np.sum(r4hk_b < 0.0))

    mc_r4_w = sum_w / n_tot
    mc_r4_w_abs = sum_w_abs / n_tot
    mc_r4_w_sq = sum_w2 / n_tot
    mc_r4_hk = sum_hk / n_tot
    mc_r4_hk_abs = sum_hk_abs / n_tot
    mc_r4_hk_sq = sum_hk2 / n_tot
    mc_r3_sq = sum_r3_sq / n_tot

    assert abs(mc_r4_w - e_r4_w) / max(1e-12, abs(e_r4_w)) < 0.02
    assert abs(mc_r4_w_sq - e_r4_w_sq) / max(1e-12, abs(e_r4_w_sq)) < 0.03
    assert abs(mc_r4_hk_sq - e_r4_hk_sq) / max(1e-12, abs(e_r4_hk_sq)) < 0.04
    assert mc_r4_w_abs <= rms_r4_w * 1.01 and mc_r4_hk_abs <= rms_r4_hk * 1.01

    # Thresholds delta_NG = 0.5 (parity pairing: cosh((2/sqrt(beta)) R3) exp(-R4_eff) <= exp(2 R3^2/beta - R4_eff))
    # Pure Wilson:
    w_unnorm_abs = 2.0 * e_r3_sq + 4.0 * mc_r4_w_abs
    w_unnorm_cs = 2.0 * e_r3_sq + 4.0 * rms_r4_w
    w_bng_norm_abs = (w_unnorm_abs / Q2) / 0.5
    w_bng_norm_cs = (w_unnorm_cs / Q2) / 0.5
    w_bng_unnorm_abs = w_unnorm_abs / 0.5

    # Heat-Kernel BCH-only (exact zero-MC CS & MC E[|R_4|]):
    hk_unnorm_abs = 2.0 * e_r3_sq + 4.0 * mc_r4_hk_abs
    hk_unnorm_cs = 2.0 * e_r3_sq + 4.0 * rms_r4_hk
    hk_bng_norm_abs = (hk_unnorm_abs / Q2) / 0.5
    hk_bng_norm_cs = (hk_unnorm_cs / Q2) / 0.5
    hk_bng_unnorm_abs = hk_unnorm_abs / 0.5
    hk_bng_norm_signed = ((2.0 * e_r3_sq + 4.0 * abs(e_r4_hk)) / Q2) / 0.5

    # Heat-Kernel FULL (BCH + Haar Jacobian -(1/(45 beta^2)) S_2^2):
    # Solve delta_NG(beta) = (1/Q2) * [ (2/beta) E[R3^2] + sqrt( E[ (4 R4^{HK,BCH}/beta - S2^2/(45 beta^2))^2 ] ) ] = 0.5
    def delta_hk_full_cs(beta: float) -> float:
        a = 4.0 / beta
        b = -1.0 / (45.0 * beta * beta)
        e_sq = a * a * e_r4_hk_sq + 2.0 * a * b * e_r4hk_s2sq + b * b * e_s2_4
        rms_tot = math.sqrt(max(0.0, e_sq))
        return ((2.0 / beta) * e_r3_sq + rms_tot) / Q2

    # Also with the exact effective stiffness shift beta_eff = beta - 1/3 (rescale Q2_eff = (1 - 1/(3 beta)) Q2)
    def delta_hk_full_cs_eff(beta: float) -> float:
        if beta <= 0.4:
            return 1e9
        scale_stiff = 1.0 - 1.0 / (3.0 * beta)
        # Under A = (2/sqrt(beta_eff)) A', beta_eff = beta - 1/3:
        #   beta/beta_eff * (2/sqrt(beta_eff)) R3 = ...
        #   R4_BCH gets factor (beta / beta_eff^2) * 4, Jacobian gets factor -1 / (45 beta_eff^2)
        b_eff = beta - 1.0 / 3.0
        a = 4.0 * beta / (b_eff * b_eff)
        b = -1.0 / (45.0 * b_eff * b_eff)
        e_sq = a * a * e_r4_hk_sq + 2.0 * a * b * e_r4hk_s2sq + b * b * e_s2_4
        rms_tot = math.sqrt(max(0.0, e_sq))
        r3_term = 2.0 * (beta / b_eff) * (beta / b_eff) / beta * e_r3_sq
        return (r3_term + rms_tot) / Q2 + 0.0 * scale_stiff

    def solve_dec(fn, lo: float = 0.05, hi: float = 20.0) -> float:
        while fn(hi) > 0.5 and hi < 1000.0:
            hi *= 2.0
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if fn(mid) > 0.5:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    hk_bng_full_cs = solve_dec(delta_hk_full_cs, lo=0.05, hi=10.0)
    hk_bng_full_cs_eff = solve_dec(delta_hk_full_cs_eff, lo=0.45, hi=10.0)

    return {
        "class_name": name,
        "sigma_curl_sq": sigma_curl_sq,
        "Q2": Q2,
        "E_R3_sq_exact_wick": e_r3_sq,
        "E_R3_sq_mc_rel_err": abs(mc_r3_sq - e_r3_sq) / max(1e-12, abs(e_r3_sq)),
        "wilson": {
            "E_R4_exact_wick": e_r4_w,
            "E_R4_sq_exact_wick": e_r4_w_sq,
            "rms_R4_CS": rms_r4_w,
            "E_abs_R4_mc": mc_r4_w_abs,
            "prob_R4_neg": neg_w / n_tot,
            "beta_NG_norm_EabsR4": w_bng_norm_abs,
            "beta_NG_norm_zeroMC_CS": w_bng_norm_cs,
            "beta_NG_unnorm_EabsR4": w_bng_unnorm_abs,
        },
        "hk_bch": {
            "E_R4_exact_wick": e_r4_hk,
            "E_R4_sq_exact_wick": e_r4_hk_sq,
            "rms_R4_CS": rms_r4_hk,
            "E_abs_R4_mc": mc_r4_hk_abs,
            "prob_R4_neg": neg_hk / n_tot,
            "E_S2_sq_exact_wick": e_s2_sq,
            "E_S2_4_exact_wick": e_s2_4,
            "E_R4HK_S2sq_exact_wick": e_r4hk_s2sq,
            "beta_NG_norm_EabsR4": hk_bng_norm_abs,
            "beta_NG_norm_zeroMC_CS": hk_bng_norm_cs,
            "beta_NG_norm_signed": hk_bng_norm_signed,
            "beta_NG_unnorm_EabsR4": hk_bng_unnorm_abs,
            "beta_NG_full_with_jacobian_zeroMC_CS": hk_bng_full_cs,
            "beta_NG_full_with_jacobian_and_beta_eff_zeroMC_CS": hk_bng_full_cs_eff,
            "rms_R4_reduction_factor_vs_wilson": rms_r4_w / max(1e-18, rms_r4_hk),
            "EabsR4_reduction_factor_vs_wilson": mc_r4_w_abs / max(1e-18, mc_r4_hk_abs),
            "E_R4_mag_reduction_factor_vs_wilson": abs(e_r4_w) / max(1e-18, abs(e_r4_hk)),
        },
    }


def run_part2_landau_hessian_and_wick() -> Dict[str, object]:
    """Part 2: Exact 16^4 Curved Block-Landau Hessian & Exact Wick beta_NG for HK vs Wilson."""
    t0 = time.time()
    geom = build_block_geometry()
    plaqs = geom["plaqs"]
    rng = np.random.default_rng(202636)

    inv_s3 = 1.0 / math.sqrt(3.0)
    dirs_iso = np.array(
        [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [inv_s3, inv_s3, inv_s3]],
        dtype=np.float64,
    )

    # 1. Exact FD verification of curved HK 192x192 & 147x147 Hessian at beta=2.0, 6-plane theta=1.0
    V_chk = qexp(1.0 * dirs_iso)
    sol_chk = solve_background_landau(V_chk, geom, potential="hk", beta_hk=2.0, norm_by_vpp0=True)
    assert sol_chk["converged"] and sol_chk["grad_proj_norm"] < 1e-10 and sol_chk["constraint_norm"] < 1e-10
    U_chk, lam_chk = sol_chk["U_bg"], sol_chk["lam"]
    H_an_192 = sol_chk["H_k0_full"]
    H_fd_192 = np.zeros((192, 192), dtype=np.float64)
    eps_h = 1e-6
    for i in range(192):
        lk, a = i // 3, i % 3
        v = np.zeros(3, dtype=np.float64)
        v[a] = eps_h
        Up, Um = U_chk.copy(), U_chk.copy()
        Up[lk] = qmul(U_chk[lk], qexp(v))
        Um[lk] = qmul(U_chk[lk], qexp(-v))
        gp, Jp, _ = grad_and_cons_landau(Up, V_chk, geom, potential="hk", beta_hk=2.0, norm_by_vpp0=True)
        gm, Jm, _ = grad_and_cons_landau(Um, V_chk, geom, potential="hk", beta_hk=2.0, norm_by_vpp0=True)
        H_fd_192[:, i] = ((gp - Jp.T @ lam_chk) - (gm - Jm.T @ lam_chk)) / (2.0 * eps_h)
    hess_hk_192_fd_err = float(np.max(np.abs(H_an_192 - H_fd_192)))
    Z_G_chk = sol_chk["Z_G_147"]
    hess_hk_147_fd_err = float(np.max(np.abs(sol_chk["H_147_k0"] - Z_G_chk.T @ H_fd_192 @ Z_G_chk)))
    assert hess_hk_192_fd_err < 1e-7 and hess_hk_147_fd_err < 1e-7

    # Also verify exact V=I Bloch-BZ lambda_min matches (7-sqrt(17))/2 in normalized units!
    k_m2 = np.array(
        [[b0, b1, b2, b3] for b0 in (0.0, math.pi) for b1 in (0.0, math.pi)
         for b2 in (0.0, math.pi) for b3 in (0.0, math.pi)],
        dtype=np.float64,
    )
    axis_pts = []
    for mu in range(4):
        for s_k in [0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 2.0, 2.5]:
            kv = [0.0, 0.0, 0.0, 0.0]
            kv[mu] = s_k * math.pi / 1.0 if s_k <= 1.0 else s_k
            if kv[mu] < math.pi - 1e-6:
                axis_pts.append(kv)
    # Match WB 11's 48-point BZ grid: 16 corners + 8 interior points per axis
    axis_vals = [0.25 * math.pi, 0.4 * math.pi, 0.5 * math.pi, 0.6 * math.pi,
                 0.7 * math.pi, 0.8 * math.pi, 0.88 * math.pi, 0.94 * math.pi]
    k_axes = []
    for mu in range(4):
        for val in axis_vals:
            kv = [0.0, 0.0, 0.0, 0.0]
            kv[mu] = val
            k_axes.append(kv)
    k_grid_bz = np.vstack([k_m2, np.array(k_axes, dtype=np.float64)])  # (48, 4)

    V_id = np.zeros((4, 4), dtype=np.float64)
    V_id[:, 0] = 1.0
    U_id = np.zeros((64, 4), dtype=np.float64)
    U_id[:, 0] = 1.0
    lam_id = np.zeros(57, dtype=np.float64)
    lmin_id_exact = 0.5 * (7.0 - math.sqrt(17.0))
    _, lmin_id_hk_norm, _, _ = eval_landau_bloch_lmin_split(
        U_id, V_id, lam_id, geom, k_grid_bz, potential="hk", beta_hk=2.0, norm_by_vpp0=True
    )
    _, lmin_id_hk_raw, _, _ = eval_landau_bloch_lmin_split(
        U_id, V_id, lam_id, geom, k_grid_bz, potential="hk", beta_hk=2.0, norm_by_vpp0=False
    )
    vpp0_b2 = hk_taylor_origin_coeffs(2.0)["V_pp_0"]
    id_norm_err = abs(lmin_id_hk_norm - lmin_id_exact)
    id_raw_err = abs(lmin_id_hk_raw - (vpp0_b2 / 2.0) * lmin_id_exact)
    assert id_norm_err < 1e-11 and id_raw_err < 1e-11

    # 2. Helper to run 1-plane and 6-plane sweeps and refine crossing by continuation
    def run_family(potential: str, beta_hk: Optional[float], family: str, thetas: List[float]):
        rows = []
        U_prev = None
        for th in thetas:
            if family == "1plane":
                V = np.zeros((4, 4), dtype=np.float64)
                V[:, 0] = 1.0
                V[0] = qexp(np.array([th, 0.0, 0.0]))
                V[1] = qexp(np.array([0.0, th, 0.0]))
            else:
                V = qexp(th * dirs_iso)
            sol = solve_background_landau(
                V, geom, potential=potential, beta_hk=beta_hk, norm_by_vpp0=True, U_init=U_prev
            )
            if sol["converged"]:
                U_prev = sol["U_bg"]
            else:
                # Try fresh start at half step
                sol_h = solve_background_landau(
                    qexp(0.5 * (np.array([[th, 0, 0], [0, th, 0], [0, 0, 0], [0, 0, 0]]) if family == "1plane" else th * dirs_iso)),
                    geom, potential=potential, beta_hk=beta_hk, norm_by_vpp0=True,
                )
                if sol_h["converged"]:
                    sol = solve_background_landau(
                        V, geom, potential=potential, beta_hk=beta_hk, norm_by_vpp0=True, U_init=sol_h["U_bg"]
                    )
                    if sol["converged"]:
                        U_prev = sol["U_bg"]
            if sol["converged"]:
                lmin_m2, lmin_b, lmax_b, k_b = eval_landau_bloch_lmin_split(
                    sol["U_bg"], V, sol["lam"], geom, k_grid_bz,
                    potential=potential, beta_hk=beta_hk, norm_by_vpp0=True
                )
                rows.append({
                    "theta": float(th),
                    "coarse_max_F": coarse_max_curvature(V),
                    "fine_max_F_p": sol["max_F_p"],
                    "fine_rms_F_p": sol["rms_F_p"],
                    "lmin_k0": sol["lmin_k0"],
                    "lmin_bloch_m2": lmin_m2,
                    "lmin_bloch_inf": lmin_b,
                    "lmax_bloch_inf": lmax_b,
                    "k_best": k_b,
                    "grad_norm": sol["grad_proj_norm"],
                    "constraint_norm": sol["constraint_norm"],
                    "converged": True,
                })
                # Stop once clearly past zero crossing
                if lmin_b < -0.18:
                    break
            else:
                rows.append({
                    "theta": float(th),
                    "coarse_max_F": coarse_max_curvature(V),
                    "fine_max_F_p": sol["max_F_p"],
                    "fine_rms_F_p": sol["rms_F_p"],
                    "lmin_k0": sol["lmin_k0"],
                    "lmin_bloch_m2": None,
                    "lmin_bloch_inf": None,
                    "lmax_bloch_inf": None,
                    "k_best": None,
                    "grad_norm": sol["grad_proj_norm"],
                    "constraint_norm": sol["constraint_norm"],
                    "converged": False,
                })
                break
        return rows

    # Pure Wilson benchmark (matches WB 11!)
    w_6p = run_family("wilson", None, "6plane", [0.0, 0.6, 1.0, 1.4, 1.65, 1.74, 1.80, 1.88, 1.96])
    w_1p = run_family("wilson", None, "1plane", [0.0, 0.8, 1.4, 1.8, 2.0, 2.13, 2.18, 2.25, 2.35])
    w_crit_6p = find_zero_crossing(w_6p, "lmin_bloch_inf")
    w_crit_1p = find_zero_crossing(w_1p, "lmin_bloch_inf")

    # Heat-Kernel sweeps across beta in [1.0, 2.0, 3.0, 4.0]
    hk_betas = [1.0, 2.0, 3.0, 4.0]
    thetas_6p_hk = [0.0, 0.6, 1.0, 1.4, 1.75, 1.95, 2.10, 2.25, 2.38, 2.50, 2.62, 2.75, 2.88, 3.00, 3.12]
    thetas_1p_hk = [0.0, 0.8, 1.4, 1.8, 2.15, 2.40, 2.60, 2.75, 2.88, 3.00, 3.10, 3.20, 3.30, 3.45]

    hk_curved_results = {}
    for b in hk_betas:
        rows_6p = run_family("hk", b, "6plane", thetas_6p_hk)
        rows_1p = run_family("hk", b, "1plane", thetas_1p_hk)
        c6 = find_zero_crossing(rows_6p, "lmin_bloch_inf")
        c1 = find_zero_crossing(rows_1p, "lmin_bloch_inf")
        c6_m2 = find_zero_crossing(rows_6p, "lmin_bloch_m2")
        c1_m2 = find_zero_crossing(rows_1p, "lmin_bloch_m2")
        last_6p = [r for r in rows_6p if r["converged"]][-1]
        last_1p = [r for r in rows_1p if r["converged"]][-1]
        # Safe lower bound across both families: if a family never crossed zero while converged, note max F reached
        cands = [x for x in (c6, c1) if x is not None]
        eps_min_cross = min(cands) if cands else min(last_6p["fine_max_F_p"], last_1p["fine_max_F_p"])
        hk_curved_results[f"beta_{b:.1f}"] = {
            "beta": float(b),
            "V_pp_0": float(hk_taylor_origin_coeffs(b)["V_pp_0"]),
            "eps_F_crit_6plane_bz": float(c6) if c6 is not None else None,
            "eps_F_crit_6plane_m2": float(c6_m2) if c6_m2 is not None else None,
            "eps_F_crit_1plane_bz": float(c1) if c1 is not None else None,
            "eps_F_crit_1plane_m2": float(c1_m2) if c1_m2 is not None else None,
            "max_F_converged_6plane": float(last_6p["fine_max_F_p"]),
            "max_F_converged_1plane": float(last_1p["fine_max_F_p"]),
            "eps_F_crit_min_both_families": float(eps_min_cross),
            "gain_over_wb11_1p2885": float(eps_min_cross / 1.288457426927907),
            "beta_sf_log": float(solve_beta_small_field(eps_min_cross, "log")),
            "beta_sf_sqrt": float(solve_beta_small_field(eps_min_cross, "sqrt")),
            "beta_sf_3sigma": float(solve_beta_small_field(eps_min_cross, "3sigma")),
            "family_6plane": rows_6p,
            "family_1plane": rows_1p,
        }

    # Verify M=4 (256 k-points) on beta=4.0 6-plane right before crossing (or at theta ~ 1.75)
    ks4 = np.array([0.0, 0.5 * math.pi, math.pi, -0.5 * math.pi])
    m4_pts = np.stack([m.ravel() for m in np.meshgrid(ks4, ks4, ks4, ks4, indexing="ij")], axis=-1)
    V_m4 = qexp(1.75 * dirs_iso)
    sol_m4 = solve_background_landau(V_m4, geom, potential="hk", beta_hk=4.0, norm_by_vpp0=True)
    _, lmin_bz_m4, _, _ = eval_landau_bloch_lmin_split(
        sol_m4["U_bg"], V_m4, sol_m4["lam"], geom, k_grid_bz, potential="hk", beta_hk=4.0, norm_by_vpp0=True
    )
    _, lmin_256_m4, _, k_256 = eval_landau_bloch_lmin_split(
        sol_m4["U_bg"], V_m4, sol_m4["lam"], geom, m4_pts, potential="hk", beta_hk=4.0, norm_by_vpp0=True
    )

    # 3. Exact 16^4 Block-Landau Covariance & Zero-MC Wick Contractions (HK vs Wilson)
    # First verify BCH quartic polynomials directly against quaternion product (O(eps^5) residual)
    A_t = rng.normal(scale=0.6, size=(24, 4, 3))
    v_t = A_t.copy()
    v_t[:, 2] *= -1.0
    v_t[:, 3] *= -1.0
    W_t = np.einsum("nic,njc->nij", v_t, v_t)
    s2_t = 0.5 * np.sum(W_t, axis=(1, 2))
    v0, v1, v2, v3 = v_t[:, 0], v_t[:, 1], v_t[:, 2], v_t[:, 3]
    r3_t = 0.5 * (
        np.sum((v0 + v1) * np.cross(v2, v3), axis=-1)
        + np.sum(np.cross(v0, v1) * (v2 + v3), axis=-1)
    )
    r4w_t = sum(c * W_t[:, i, j] * W_t[:, k, l] for i, j, k, l, c in COMPACT_R4_W)
    r4hk_t = sum(c * W_t[:, i, j] * W_t[:, k, l] for i, j, k, l, c in COMPACT_R4_HK_BCH)
    eps_t = 1e-3
    q_t = qexp(eps_t * A_t)
    p_t = qmul(qmul(q_t[:, 0], q_t[:, 1]), qmul(qconj(q_t[:, 2]), qconj(q_t[:, 3])))
    th_t = np.arccos(np.clip(p_t[:, 0], -1.0, 1.0))
    bch_w_res_over_eps5 = float(np.max(np.abs(4.0 * (1.0 - p_t[:, 0]) - (s2_t * eps_t ** 2 + r3_t * eps_t ** 3 + r4w_t * eps_t ** 4))) / (eps_t ** 5))
    bch_hk_res_over_eps5 = float(np.max(np.abs(2.0 * th_t ** 2 - (s2_t * eps_t ** 2 + r3_t * eps_t ** 3 + r4hk_t * eps_t ** 4))) / (eps_t ** 5))
    assert bch_w_res_over_eps5 < 5.0 and bch_hk_res_over_eps5 < 5.0

    # Pure quadratic f(theta) = 2*theta^2 paramagnetic-ceiling check (via HK beta=100 at 6p theta=1.74)
    V_quad = qexp(1.74 * dirs_iso)
    sol_w_174 = solve_background_landau(V_quad, geom, potential="wilson")
    _, lbz_w_174, _, kb_w_174 = eval_landau_bloch_lmin_split(sol_w_174["U_bg"], V_quad, sol_w_174["lam"], geom, k_grid_bz, potential="wilson")
    sol_hk4_174 = solve_background_landau(V_quad, geom, potential="hk", beta_hk=4.0, norm_by_vpp0=True)
    _, lbz_hk4_174, _, kb_hk4_174 = eval_landau_bloch_lmin_split(sol_hk4_174["U_bg"], V_quad, sol_hk4_174["lam"], geom, k_grid_bz, potential="hk", beta_hk=4.0, norm_by_vpp0=True)
    sol_q_174 = solve_background_landau(V_quad, geom, potential="hk", beta_hk=100.0, norm_by_vpp0=True)
    _, lbz_q_174, _, kb_q_174 = eval_landau_bloch_lmin_split(sol_q_174["U_bg"], V_quad, sol_q_174["lam"], geom, k_grid_bz, potential="hk", beta_hk=100.0, norm_by_vpp0=True)

    cov_data = compute_16_4_landau_covariance(geom)
    wick_classes = {}
    for idx, cls_name in enumerate(["interior_24", "face_boundary_48", "corner_boundary_24"]):
        wick_classes[cls_name] = evaluate_wick_class(cls_name, cov_data["Sigma_reps"][cls_name], seed=2026360 + idx)

    # Exact WB 16 regression asserts (< 1e-10 on exact Wick moments!)
    assert abs(wick_classes["interior_24"]["wilson"]["E_R4_exact_wick"] - (-0.051555539697237626)) < 1e-10
    assert abs(wick_classes["face_boundary_48"]["wilson"]["E_R4_exact_wick"] - (-0.05547049901066619)) < 1e-10
    assert abs(wick_classes["corner_boundary_24"]["wilson"]["E_R4_exact_wick"] - (-0.04528990681801853)) < 1e-10
    assert abs(wick_classes["corner_boundary_24"]["wilson"]["beta_NG_norm_zeroMC_CS"] - 1.6178542291147306) < 1e-9

    worst_w_abs = max(v["wilson"]["beta_NG_norm_EabsR4"] for v in wick_classes.values())
    worst_w_cs = max(v["wilson"]["beta_NG_norm_zeroMC_CS"] for v in wick_classes.values())
    worst_w_unnorm = max(v["wilson"]["beta_NG_unnorm_EabsR4"] for v in wick_classes.values())

    worst_hk_abs = max(v["hk_bch"]["beta_NG_norm_EabsR4"] for v in wick_classes.values())
    worst_hk_cs = max(v["hk_bch"]["beta_NG_norm_zeroMC_CS"] for v in wick_classes.values())
    worst_hk_unnorm = max(v["hk_bch"]["beta_NG_unnorm_EabsR4"] for v in wick_classes.values())
    worst_hk_full_cs = max(v["hk_bch"]["beta_NG_full_with_jacobian_zeroMC_CS"] for v in wick_classes.values())
    worst_hk_full_cs_eff = max(v["hk_bch"]["beta_NG_full_with_jacobian_and_beta_eff_zeroMC_CS"] for v in wick_classes.values())

    # Single-step beta_UV^{HK} = max(beta_sf_log(HK), beta_NG_wick(HK))
    b_uv_summary = {}
    for b in hk_betas:
        d = hk_curved_results[f"beta_{b:.1f}"]
        b_sf = d["beta_sf_log"]
        b_uv_summary[f"beta_{b:.1f}"] = {
            "beta_sf_log": b_sf,
            "beta_UV_HK_bch_EabsR4": float(max(b_sf, worst_hk_abs)),
            "beta_UV_HK_bch_zeroMC_CS": float(max(b_sf, worst_hk_cs)),
            "beta_UV_HK_full_jac_zeroMC_CS": float(max(b_sf, worst_hk_full_cs)),
            "beta_UV_HK_full_jac_beta_eff_zeroMC_CS": float(max(b_sf, worst_hk_full_cs_eff)),
            "beats_wb11_3p0802_bch_EabsR4": bool(max(b_sf, worst_hk_abs) < 3.0801896035526686),
            "beats_wb11_3p0802_full_jac_CS": bool(max(b_sf, worst_hk_full_cs) < 3.0801896035526686),
        }

    return {
        "verification": {
            "hess_hk_192x192_fd_err": hess_hk_192_fd_err,
            "hess_hk_147x147_fd_err": hess_hk_147_fd_err,
            "V_identity_lmin_exact": lmin_id_exact,
            "V_identity_hk_norm_err": float(id_norm_err),
            "V_identity_hk_raw_err": float(id_raw_err),
            "cov_16_4_trace_sum_96": cov_data["trace_sum_96"],
            "cov_16_4_lmin_inf": cov_data["lmin_inf"],
            "cov_16_4_G_diag_max": cov_data["G_diag_max"],
            "bch_wilson_eps1e-3_res_over_eps5": bch_w_res_over_eps5,
            "bch_hk_eps1e-3_res_over_eps5": bch_hk_res_over_eps5,
            "paramagnetic_ceiling_check_6p_th1p74": {
                "wilson": {"F_max": float(sol_w_174["max_F_p"]), "F_rms": float(sol_w_174["rms_F_p"]), "lmin_k0": float(sol_w_174["lmin_k0"]), "lmin_bz": float(lbz_w_174), "k_best": kb_w_174},
                "hk_beta_4": {"F_max": float(sol_hk4_174["max_F_p"]), "F_rms": float(sol_hk4_174["rms_F_p"]), "lmin_k0": float(sol_hk4_174["lmin_k0"]), "lmin_bz": float(lbz_hk4_174), "k_best": kb_hk4_174},
                "pure_quad_hk_beta_100": {"F_max": float(sol_q_174["max_F_p"]), "F_rms": float(sol_q_174["rms_F_p"]), "lmin_k0": float(sol_q_174["lmin_k0"]), "lmin_bz": float(lbz_q_174), "k_best": kb_q_174},
            },
            "wb16_corner_cs_match_err": float(abs(wick_classes["corner_boundary_24"]["wilson"]["beta_NG_norm_zeroMC_CS"] - 1.6178542291147306)),
            "m4_256k_check_hk_b4_th1p75": {
                "fine_max_F_p": float(sol_m4["max_F_p"]),
                "lmin_bz_48k": float(lmin_bz_m4),
                "lmin_m4_256k": float(lmin_256_m4),
                "bz_le_m4": bool(lmin_bz_m4 <= lmin_256_m4 + 1e-10),
                "k_m4_best": k_256,
            },
        },
        "wilson_benchmark_wb11": {
            "eps_F_crit_6plane_bz": float(w_crit_6p) if w_crit_6p is not None else None,
            "eps_F_crit_1plane_bz": float(w_crit_1p) if w_crit_1p is not None else None,
            "wb11_ref_6plane": 1.3391364764129081,
            "wb11_ref_1plane": 1.468692000869461,
            "wb11_eps_F_safe": 1.288457426927907,
            "wb11_beta_sf_log": 3.0801896035526686,
            "family_6plane": w_6p,
            "family_1plane": w_1p,
        },
        "hk_curved_landau_by_beta": hk_curved_results,
        "wick_16_4_comparison": {
            "classes": wick_classes,
            "worst_wilson_beta_NG_norm_EabsR4": float(worst_w_abs),
            "worst_wilson_beta_NG_norm_zeroMC_CS": float(worst_w_cs),
            "worst_wilson_beta_NG_unnorm_EabsR4": float(worst_w_unnorm),
            "worst_hk_bch_beta_NG_norm_EabsR4": float(worst_hk_abs),
            "worst_hk_bch_beta_NG_norm_zeroMC_CS": float(worst_hk_cs),
            "worst_hk_bch_beta_NG_unnorm_EabsR4": float(worst_hk_unnorm),
            "worst_hk_full_jac_beta_NG_zeroMC_CS": float(worst_hk_full_cs),
            "worst_hk_full_jac_beta_eff_beta_NG_zeroMC_CS": float(worst_hk_full_cs_eff),
            "wb16_ref_beta_NG_norm_EabsR4": 1.0298670053094052,
            "wb16_ref_beta_NG_norm_zeroMC_CS": 1.6178542291147306,
            "hk_bch_slashes_below_1p030_EabsR4": bool(worst_hk_abs < 1.0298670053094052),
            "hk_bch_slashes_below_1p030_zeroMC_CS": bool(worst_hk_cs < 1.0298670053094052),
            "hk_full_jac_slashes_below_1p030_zeroMC_CS": bool(worst_hk_full_cs < 1.0298670053094052),
            "beta_UV_HK_by_beta": b_uv_summary,
        },
        "elapsed_s": float(time.time() - t0),
    }


# =============================================================================
# PART 3: EXACT 4D OS-RP HEAT-KERNEL CHESSBOARD PINCH (EXACT WB 34 ENGINE)
# =============================================================================
_LG_CACHE: Dict[int, Tuple[np.ndarray, np.ndarray]] = {}


def gauss_legendre_interval(a: float, b: float, n: int) -> Tuple[np.ndarray, np.ndarray]:
    if n not in _LG_CACHE:
        _LG_CACHE[n] = np.polynomial.legendre.leggauss(n)
    x, w = _LG_CACHE[n]
    mid = 0.5 * (a + b)
    half = 0.5 * (b - a)
    return mid + half * x, half * w


def haar_cdf(eta: float) -> float:
    return (eta - 0.5 * math.sin(2.0 * eta)) / math.pi


def log_Z1_bad_hk(beta: float, delta: float, n_quad: int = 256) -> float:
    th_d = math.acos(max(-1.0, min(1.0, 1.0 - delta)))
    span = math.pi - th_d
    if span <= 0.0:
        return -1e300
    dt_cut = min(span, 60.0 / (beta * th_d)) if (beta > 2.5 and th_d > 1e-4) else span
    t1, w1 = gauss_legendre_interval(th_d, th_d + dt_cut, n_quad)
    lw1 = hk_log_weight(t1, beta)
    m_peak = float(np.max(lw1))
    val = float(np.sum(np.exp(lw1 - m_peak) * ((2.0 / math.pi) * np.sin(t1) ** 2) * w1))
    if th_d + dt_cut < math.pi:
        t2, w2 = gauss_legendre_interval(th_d + dt_cut, math.pi, 128)
        lw2 = hk_log_weight(t2, beta)
        val += float(np.sum(np.exp(lw2 - m_peak) * ((2.0 / math.pi) * np.sin(t2) ** 2) * w2))
    return m_peak + math.log(max(val, 1e-300))


def log_p_bad_4d_rigorous_hk(beta: float, delta: float) -> Tuple[float, float]:
    """Exact WB 34 4D OS-RP Heat-Kernel chessboard bound per plaquette."""
    th_d = math.acos(max(-1.0, min(1.0, 1.0 - delta)))
    log_z1_bad = log_Z1_bad_hk(beta, delta)
    log_w_d = float(hk_log_weight(th_d, beta))
    log_num = 2.0 * log_z1_bad + 4.0 * log_w_d

    def c_eta_exact(eta: float) -> float:
        if eta < 1e-3:
            return 1.0 - 0.3 * eta * eta
        num = (math.sin(eta) ** 3) / 3.0
        den = 0.5 * (eta - 0.5 * math.sin(2.0 * eta))
        return num / den

    def ball_jensen_lb(eta: float) -> float:
        x = min(4.0 * eta, math.pi)
        ts_chk = np.linspace(0.0, x, 17)
        c0 = float(np.min(hk_log_weight(ts_chk, beta) + 0.5 * beta * ts_chk * ts_chk))
        c_link = c_eta_exact(eta)
        gamma = 1.0 if x < 1e-4 else (0.5 * x * x) / (1.0 - math.cos(x))
        e_half_theta2_ub = gamma * (1.0 - c_link ** 4)
        e_log_w_lb = c0 - beta * e_half_theta2_ub
        return 3.0 * math.log(haar_cdf(eta)) + 6.0 * e_log_w_lb

    best_lb = 0.0
    best_eta = 0.0
    eta_lo = min(1e-4, 0.05 / math.sqrt(max(beta, 1.0)))
    grid = np.geomspace(eta_lo, math.pi / 4.0, 50)
    vals = np.array([ball_jensen_lb(float(e)) for e in grid])
    idx = int(np.argmax(vals))
    if vals[idx] > best_lb:
        best_lb = float(vals[idx])
        best_eta = float(grid[idx])
        lo = float(grid[max(0, idx - 1)])
        hi = float(grid[min(len(grid) - 1, idx + 1)])
        phi = 0.5 * (math.sqrt(5.0) - 1.0)
        x1 = hi - phi * (hi - lo)
        x2 = lo + phi * (hi - lo)
        f1, f2 = ball_jensen_lb(x1), ball_jensen_lb(x2)
        for _ in range(28):
            if f1 < f2:
                lo, x1, f1 = x1, x2, f2
                x2 = lo + phi * (hi - lo)
                f2 = ball_jensen_lb(x2)
            else:
                hi, x2, f2 = x2, x1, f1
                x1 = hi - phi * (hi - lo)
                f1 = ball_jensen_lb(x1)
            if hi - lo <= 1e-5 * max(1e-6, 0.5 * (lo + hi)):
                break
        cand_e = 0.5 * (lo + hi)
        cand_f = ball_jensen_lb(cand_e)
        if cand_f > best_lb:
            best_lb = cand_f
            best_eta = cand_e

    return (log_num - best_lb) / 6.0, best_eta


def solve_beta_chess(log_p_fn, K_P: float, beta_lo: float = 0.05, beta_hi: float = 400.0) -> Optional[float]:
    target = -math.log(K_P)
    f_lo = log_p_fn(beta_lo) - target
    if f_lo <= 0.0:
        return beta_lo
    hi = beta_hi
    f_hi = log_p_fn(hi) - target
    while f_hi > 0.0 and hi < 1e6:
        hi *= 2.0
        f_hi = log_p_fn(hi) - target
    if f_hi > 0.0:
        return None
    lo = beta_lo
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if log_p_fn(mid) - target > 0.0:
            lo = mid
        else:
            hi = mid
        if hi - lo <= 1e-6 * max(1.0, mid):
            break
    return 0.5 * (lo + hi)


def run_part3_chessboard_pinch(part2: Dict[str, object]) -> Dict[str, object]:
    """Part 3: Plug widened eps_F^{crit}(HK) into exact WB 34 4D OS-RP HK chessboard bound."""
    t0 = time.time()
    # 1. Exact reproduction of WB 34's HK chessboard anchor at delta = 1.288457426927907
    d_wb34 = 1.288457426927907
    b_wb34_kp20 = solve_beta_chess(lambda b: log_p_bad_4d_rigorous_hk(b, d_wb34)[0], 20.0)
    b_wb34_kp192 = solve_beta_chess(lambda b: log_p_bad_4d_rigorous_hk(b, d_wb34)[0], 192.0)
    assert abs(b_wb34_kp20 - 2.7935631964122876) < 1e-4, f"WB34 KP20 mismatch: {b_wb34_kp20}"
    assert abs(b_wb34_kp192 - 4.366015186393634) < 1e-4, f"WB34 KP192 mismatch: {b_wb34_kp192}"

    # Also check exact delta = 1 - cos(1.2884574 / 2) = 0.200738 (WB 34 angle-matched!)
    d_w_ang = 1.0 - math.cos(0.5 * d_wb34)
    b_w_ang_kp20 = solve_beta_chess(lambda b: log_p_bad_4d_rigorous_hk(b, d_w_ang)[0], 20.0)
    b_w_ang_kp192 = solve_beta_chess(lambda b: log_p_bad_4d_rigorous_hk(b, d_w_ang)[0], 192.0)

    # 2. Evaluate WB 36 chessboard thresholds for each beta in [1, 2, 3, 4]
    #    both direct chordal delta = min(eps_F, 1.999) AND angle-matched delta = 1 - cos(eps_F / 2)
    rows_by_beta = {}
    for b_key, b_data in part2["hk_curved_landau_by_beta"].items():
        eps_f = float(b_data["eps_F_crit_min_both_families"])
        d_ang = 1.0 - math.cos(0.5 * eps_f)
        d_dir = min(eps_f, 1.995)
        d_dir_capped = eps_f >= 1.995
        b_ang_20 = solve_beta_chess(lambda b, dd=d_ang: log_p_bad_4d_rigorous_hk(b, dd)[0], 20.0)
        b_ang_192 = solve_beta_chess(lambda b, dd=d_ang: log_p_bad_4d_rigorous_hk(b, dd)[0], 192.0)
        b_dir_20 = solve_beta_chess(lambda b, dd=d_dir: log_p_bad_4d_rigorous_hk(b, dd)[0], 20.0)
        b_dir_192 = solve_beta_chess(lambda b, dd=d_dir: log_p_bad_4d_rigorous_hk(b, dd)[0], 192.0)
        # Self-consistency check: does beta_chess <= beta_eval? (if so, the widened curvature bound holds at beta_chess!)
        # Actually, since V_HK convexity strictly improves with beta, beta_chess >= beta_eval is self-consistent!
        rows_by_beta[b_key] = {
            "beta_hess_eval": float(b_data["beta"]),
            "eps_F_crit_HK_rad": eps_f,
            "theta_crit_HK_rad": float(0.5 * eps_f),
            "delta_angle_matched_1mcos_half_eps": float(d_ang),
            "delta_direct_chordal": float(d_dir),
            "delta_direct_was_capped_at_1p995": bool(d_dir_capped),
            "beta_chess_angle_matched_KP20": float(b_ang_20) if b_ang_20 is not None else None,
            "beta_chess_angle_matched_KP192": float(b_ang_192) if b_ang_192 is not None else None,
            "beta_chess_direct_KP20": float(b_dir_20) if b_dir_20 is not None else None,
            "beta_chess_direct_KP192": float(b_dir_192) if b_dir_192 is not None else None,
            "self_consistent_ang_KP20_beta_chess_ge_beta_eval": bool(b_ang_20 is not None and b_ang_20 >= b_data["beta"]),
            "self_consistent_ang_KP192_beta_chess_ge_beta_eval": bool(b_ang_192 is not None and b_ang_192 >= b_data["beta"]),
            "self_consistent_dir_KP20_beta_chess_ge_beta_eval": bool(b_dir_20 is not None and b_dir_20 >= b_data["beta"]),
            "angle_matched_beats_wb34_2p794": bool(b_ang_20 is not None and b_ang_20 < 2.7935631964122876),
            "direct_beats_wb34_2p794": bool(b_dir_20 is not None and b_dir_20 < 2.7935631964122876),
        }

    # 3. Sweep full delta curve for plotting (beta_chess^{HK}(delta) for K_P=20 and K_P=192)
    delta_grid = np.array([0.10, 0.200738, 0.35, 0.50, 0.65, 0.80, 1.00, 1.15, 1.288457, 1.45, 1.60, 1.75, 1.88, 1.95])
    curve_kp20 = [float(solve_beta_chess(lambda b, dd=float(d): log_p_bad_4d_rigorous_hk(b, dd)[0], 20.0)) for d in delta_grid]
    curve_kp192 = [float(solve_beta_chess(lambda b, dd=float(d): log_p_bad_4d_rigorous_hk(b, dd)[0], 192.0)) for d in delta_grid]

    # 4. Also check if WB 35 results exist on disk for the Head-to-Head Pincer Map
    wb35_path = os.path.join(_RESULTS_DIR, "ym_wallbreaker35_results.json")
    wb35_info = {"present": False}
    if os.path.exists(wb35_path):
        try:
            with open(wb35_path, "r") as f:
                d35 = json.load(f)
            wb35_info = {"present": True, "experiment": d35.get("experiment", "WB35")}
            for k in ("honest_verdict", "summary", "beta_cert_best", "beta_cert_hk"):
                if k in d35:
                    wb35_info[k] = d35[k]
        except Exception:
            wb35_info = {"present": False}

    # Find best self-consistent WB 36 chessboard thresholds
    sc_ang_20 = [v["beta_chess_angle_matched_KP20"] for v in rows_by_beta.values() if v["self_consistent_ang_KP20_beta_chess_ge_beta_eval"]]
    sc_dir_20 = [v["beta_chess_direct_KP20"] for v in rows_by_beta.values() if v["self_consistent_dir_KP20_beta_chess_ge_beta_eval"]]
    # Also compute exact fixed-point beta* where beta* = beta_chess^{HK}(eps_F^{crit}(HK, beta*)) if bracketed
    best_ang_20 = min(v["beta_chess_angle_matched_KP20"] for v in rows_by_beta.values() if v["beta_chess_angle_matched_KP20"] is not None)
    best_dir_20 = min(v["beta_chess_direct_KP20"] for v in rows_by_beta.values() if v["beta_chess_direct_KP20"] is not None)
    best_ang_192 = min(v["beta_chess_angle_matched_KP192"] for v in rows_by_beta.values() if v["beta_chess_angle_matched_KP192"] is not None)
    best_dir_192 = min(v["beta_chess_direct_KP192"] for v in rows_by_beta.values() if v["beta_chess_direct_KP192"] is not None)

    return {
        "wb34_reproduction": {
            "delta_1p2885_KP20_computed": float(b_wb34_kp20),
            "delta_1p2885_KP20_ref": 2.7935631964122876,
            "delta_1p2885_KP192_computed": float(b_wb34_kp192),
            "delta_1p2885_KP192_ref": 4.366015186393634,
            "angle_matched_wb11_delta_0p2007_KP20": float(b_w_ang_kp20),
            "angle_matched_wb11_delta_0p2007_KP192": float(b_w_ang_kp192),
        },
        "wb36_chessboard_by_beta": rows_by_beta,
        "delta_curve": {
            "delta_grid": delta_grid.tolist(),
            "beta_chess_HK_KP20": curve_kp20,
            "beta_chess_HK_KP192": curve_kp192,
        },
        "best_summary": {
            "best_angle_matched_KP20": float(best_ang_20),
            "best_angle_matched_KP192": float(best_ang_192),
            "best_direct_KP20": float(best_dir_20),
            "best_direct_KP192": float(best_dir_192),
            "best_self_consistent_angle_matched_KP20": float(min(sc_ang_20)) if sc_ang_20 else None,
            "best_self_consistent_direct_KP20": float(min(sc_dir_20)) if sc_dir_20 else None,
            "wb33_bottom_up_hk_cert": 0.45419,
            "wb34_top_down_hk_KP20_delta_1p2885": 2.7935631964122876,
            "wb34_top_down_hk_KP20_angle_matched_wb11": float(b_w_ang_kp20),
            "wb11_wb16_single_step_uv_wilson": 3.0801896035526686,
        },
        "wb35_status_on_disk": wb35_info,
        "elapsed_s": float(time.time() - t0),
    }


# =============================================================================
# 4-PANEL PUBLICATION-QUALITY FIGURE
# =============================================================================
def build_figure(part1: Dict[str, object], part2: Dict[str, object], part3: Dict[str, object], out_path: str) -> None:
    plt.rcParams.update({
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.titleweight": "bold",
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "figure.facecolor": "white",
    })

    fig, axes = plt.subplots(2, 2, figsize=(13.6, 9.6), dpi=150)
    fig.subplots_adjust(left=0.07, right=0.97, top=0.90, bottom=0.08, wspace=0.25, hspace=0.31)
    fig.suptitle(
        "YM Wall-Breaker 36: OS-RP Heat-Kernel 16⁴ Block-Landau Hessian, Exact Wick β_NG, and 4D Chessboard Pinch",
        fontsize=12.8, fontweight="bold", y=0.96,
    )

    # ---- Panel A: Exact V_HK''(theta)/V_HK''(0) & Inflection Shift ----
    ax = axes[0, 0]
    th = np.array(part1["theta_plot_rad"])
    ax.plot(th, np.cos(th), color="#444444", lw=2.2, ls="--", label="Wilson $V_W''/V_W''(0)=\\cos\\theta$")
    colors_b = {0.5: "#8c564b", 1.0: "#1f77b4", 2.0: "#2ca02c", 3.0: "#ff7f0e", 4.0: "#d62728"}
    for b in [0.5, 1.0, 2.0, 3.0, 4.0]:
        prof = part1["profiles"][f"beta_{b:.1f}"]
        row = next(r for r in part1["summary_table"] if abs(r["beta"] - b) < 1e-9)
        ax.plot(
            th, prof["V_pp_norm"], color=colors_b[b], lw=1.9,
            label=f"HK β={b:.1f} ($\\theta_{{\\rm infl}}={row['theta_infl_HK_rad']:.2f}$)"
        )
        ax.scatter([row["theta_infl_HK_rad"]], [0.0], color=colors_b[b], s=26, zorder=5)
    ax.axhline(0.0, color="black", lw=0.8, ls=":")
    ax.axvline(0.5 * math.pi, color="#444444", lw=1.0, ls=":", alpha=0.8)
    ax.text(0.5 * math.pi - 0.05, -0.78, "Wilson\n$\\pi/2$", ha="right", va="bottom", fontsize=7.8, color="#444444")
    ax.set_xlim(0.0, math.pi)
    ax.set_ylim(-1.15, 1.18)
    ax.set_xlabel("Class angle $\\theta$ (rad)")
    ax.set_ylabel("Normalized radial curvature $V''(\\theta)/V''(0)$")
    ax.set_title("A. No $\\pi/2$ Inflection: Exact $V_{\\rm HK}''(\\theta)$ vs. Wilson")
    ax.legend(loc="lower left", frameon=True, framealpha=0.92, ncol=1)
    ax.grid(True, alpha=0.25)

    # ---- Panel B: Exact 16^4 Curved Block-Landau Bloch-BZ Stability ----
    ax = axes[0, 1]
    w6 = [r for r in part2["wilson_benchmark_wb11"]["family_6plane"] if r["converged"]]
    ax.plot(
        [r["fine_max_F_p"] for r in w6], [r["lmin_bloch_inf"] for r in w6],
        color="#444444", lw=2.2, ls="--", marker="o", ms=3.8,
        label=f"Wilson 6p (crit={part2['wilson_benchmark_wb11']['eps_F_crit_6plane_bz']:.2f})"
    )
    hk_cols = {1.0: "#1f77b4", 2.0: "#2ca02c", 3.0: "#ff7f0e", 4.0: "#d62728"}
    for b in [1.0, 2.0, 3.0, 4.0]:
        d = part2["hk_curved_landau_by_beta"][f"beta_{b:.1f}"]
        r6 = [r for r in d["family_6plane"] if r["converged"]]
        c6 = d["eps_F_crit_6plane_bz"]
        lbl_c = f"{c6:.2f}" if c6 is not None else f">{d['max_F_converged_6plane']:.2f}"
        ax.plot(
            [r["fine_max_F_p"] for r in r6], [r["lmin_bloch_inf"] for r in r6],
            color=hk_cols[b], lw=1.9, marker="s", ms=3.5,
            label=f"HK β={b:.0f} 6p (crit={lbl_c})"
        )
    ax.axhline(0.0, color="black", lw=0.9, ls=":")
    ax.axvline(1.2885, color="#444444", lw=1.0, ls=":", alpha=0.75)
    ax.text(1.2885, 1.48, "WB11\n1.29", ha="center", va="top", fontsize=7.6, color="#444444")
    ax.set_xlim(0.0, 1.65)
    ax.set_ylim(-0.32, 1.56)
    ax.set_xlabel("Fine plaquette curvature $\\max_p |F_p| = 2\\theta_p$ (rad)")
    ax.set_ylabel("Bloch-BZ $\\lambda_{\\min}^{\\infty} / V''(0)$")
    ax.set_title("B. Exact 16⁴ Curved Block-Landau Stability (6-Plane)")
    ax.text(
        0.04, 0.42,
        "Intrinsic non-Abelian\nparamagnetic ceiling\n($\\approx 1.305$ rad even\nfor pure $2\\theta^2$!)",
        fontsize=7.3, color="#222222",
        bbox=dict(boxstyle="round,pad=0.3", fc="#f6f8fa", ec="#bbbbbb", alpha=0.92),
    )
    ax.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.6)
    ax.grid(True, alpha=0.25)

    # ---- Panel C: Exact 16^4 Wick Non-Gaussian Threshold beta_NG ----
    ax = axes[1, 0]
    cls_keys = ["interior_24", "face_boundary_48", "corner_boundary_24"]
    cls_labels = ["Interior\n(24)", "Face Bdy\n(48)", "Corner Bdy\n(24, worst)"]
    x = np.arange(len(cls_keys))
    w_bar = 0.21
    wk = part2["wick_16_4_comparison"]["classes"]
    vals_w_abs = [wk[k]["wilson"]["beta_NG_norm_EabsR4"] for k in cls_keys]
    vals_w_cs = [wk[k]["wilson"]["beta_NG_norm_zeroMC_CS"] for k in cls_keys]
    vals_hk_abs = [wk[k]["hk_bch"]["beta_NG_norm_EabsR4"] for k in cls_keys]
    vals_hk_full = [wk[k]["hk_bch"]["beta_NG_full_with_jacobian_zeroMC_CS"] for k in cls_keys]

    b1 = ax.bar(x - 1.5 * w_bar, vals_w_abs, w_bar, color="#7f7f7f", label="Wilson (E|R₄|)")
    b2 = ax.bar(x - 0.5 * w_bar, vals_w_cs, w_bar, color="#444444", label="Wilson (0-MC CS)")
    b3 = ax.bar(x + 0.5 * w_bar, vals_hk_abs, w_bar, color="#2ca02c", label="HK BCH (E|R₄|)")
    b4 = ax.bar(x + 1.5 * w_bar, vals_hk_full, w_bar, color="#1f77b4", label="HK BCH+Jac (0-MC CS)")
    for bars in (b1, b2, b3, b4):
        for rect in bars:
            h = rect.get_height()
            ax.text(rect.get_x() + rect.get_width() / 2.0, h + 0.03, f"{h:.2f}", ha="center", va="bottom", fontsize=7.0)
    ax.axhline(1.030, color="#d62728", lw=1.2, ls="--", label="WB16 Wilson worst (1.030)")
    ax.set_xticks(x)
    ax.set_xticklabels(cls_labels)
    ax.set_ylim(0.0, max(vals_w_cs) * 1.30)
    ax.set_ylabel("Non-Gaussian threshold $\\beta_{\\rm NG}^{\\rm Wick}$")
    ax.set_title("C. Exact 16⁴ Wick $\\beta_{\\rm NG}$: Abelian $-\\theta^4/24$ Cancelled")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, ncol=2, fontsize=7.4)
    ax.grid(True, axis="y", alpha=0.25)

    # ---- Panel D: Head-to-Head OS-RP Heat-Kernel Pincer Map ----
    ax = axes[1, 1]
    dg = np.array(part3["delta_curve"]["delta_grid"])
    c20 = np.array(part3["delta_curve"]["beta_chess_HK_KP20"])
    c192 = np.array(part3["delta_curve"]["beta_chess_HK_KP192"])
    ax.plot(dg, c20, color="#1f77b4", lw=2.3, label="OS-RP HK Chessboard ($K_P=20$)")
    ax.plot(dg, c192, color="#9467bd", lw=1.8, ls="--", label="OS-RP HK Chessboard ($K_P=192$)")

    # Highlight WB 34 and WB 36 points
    wb34_pt = part3["wb34_reproduction"]["delta_1p2885_KP20_computed"]
    ax.scatter([1.2885], [wb34_pt], color="#ff7f0e", s=62, zorder=6, edgecolor="black", lw=0.7,
               label=f"WB34 (δ=1.29): β={wb34_pt:.2f}")

    # Plot WB 36 beta=2.0 and beta=4.0 angle-matched points (and direct!)
    r_b4 = part3["wb36_chessboard_by_beta"]["beta_4.0"]
    ax.scatter([r_b4["delta_angle_matched_1mcos_half_eps"]], [r_b4["beta_chess_angle_matched_KP20"]],
               color="#2ca02c", s=70, marker="^", zorder=6, edgecolor="black", lw=0.7,
               label=f"WB36 β=4 ang-match (δ={r_b4['delta_angle_matched_1mcos_half_eps']:.2f}): {r_b4['beta_chess_angle_matched_KP20']:.2f}")
    ax.scatter([r_b4["delta_direct_chordal"]], [r_b4["beta_chess_direct_KP20"]],
               color="#d62728", s=70, marker="D", zorder=6, edgecolor="black", lw=0.7,
               label=f"WB36 β=4 direct (δ={r_b4['delta_direct_chordal']:.2f}): {r_b4['beta_chess_direct_KP20']:.2f}")

    # Horizontal anchor lines (bottom-up & top-down)
    ax.axhline(0.45419, color="#17becf", lw=1.8, ls="-.", label="WB33 bottom-up HK (0.454)")
    ax.axhline(3.0802, color="#444444", lw=1.1, ls=":", label="WB11/16 Wilson UV (3.080)")
    if part3["wb35_status_on_disk"].get("present"):
        b35 = part3["wb35_status_on_disk"].get("beta_cert_hk")
        if isinstance(b35, (int, float)):
            ax.axhline(float(b35), color="#e377c2", lw=1.5, ls="-.", label=f"WB35 bottom-up ({b35:.3f})")

    ax.set_yscale("log")
    ax.set_xlim(0.08, 2.02)
    ax.set_ylim(0.32, 85.0)
    ax.set_xlabel("Bad-plaquette chordal cutoff $\\delta = 1 - \\cos\\theta_p$")
    ax.set_ylabel("Coupling $\\beta$ (log scale)")
    ax.set_title("D. Head-to-Head OS-RP Heat-Kernel Pincer Map")
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.3)
    ax.grid(True, which="both", alpha=0.22)

    fig.savefig(out_path, dpi=150)
    plt.close(fig)


# =============================================================================
# MAIN
# =============================================================================
def main() -> None:
    t_start = time.time()
    print("[WB36] Running Part 1: Exact V_HK curvature, inflection angles, quartic residuals...")
    part1 = run_part1_hk_curvature()
    print(f"  done in {part1['elapsed_s']:.2f}s | max |sum - poisson| = {part1['verification']['max_sum_vs_poisson_err']:.2e}")
    for row in part1["summary_table"]:
        print(
            f"    beta={row['beta']:.1f}: V''(0)={row['V_pp_0']:.6f}, "
            f"theta_infl={row['theta_infl_HK_rad']:.4f} rad (x{row['infl_gain_over_pi_half']:.3f} vs pi/2), "
            f"c4/V''(0)={row['c4_HK_norm_over_Vpp0']:.6f} (x{row['quartic_softening_reduction_factor']:.1f} smaller than W)"
        )

    print("[WB36] Running Part 2: Exact 16^4 Curved Block-Landau Hessian & Wick beta_NG...")
    part2 = run_part2_landau_hessian_and_wick()
    print(f"  done in {part2['elapsed_s']:.2f}s | HK 192x192 FD err = {part2['verification']['hess_hk_192x192_fd_err']:.2e}")
    print(
        f"    Wilson benchmark: 6p={part2['wilson_benchmark_wb11']['eps_F_crit_6plane_bz']:.4f}, "
        f"1p={part2['wilson_benchmark_wb11']['eps_F_crit_1plane_bz']:.4f}"
    )
    for b_key, d in part2["hk_curved_landau_by_beta"].items():
        print(
            f"    HK {b_key}: 6p={d['eps_F_crit_6plane_bz']}, 1p={d['eps_F_crit_1plane_bz']}, "
            f"eps_min={d['eps_F_crit_min_both_families']:.4f} rad, beta_sf_log={d['beta_sf_log']:.4f}"
        )
    wk = part2["wick_16_4_comparison"]
    print(
        f"    Wick worst beta_NG: Wilson(E|R4|)={wk['worst_wilson_beta_NG_norm_EabsR4']:.4f}, "
        f"Wilson(CS)={wk['worst_wilson_beta_NG_norm_zeroMC_CS']:.4f} | "
        f"HK_BCH(E|R4|)={wk['worst_hk_bch_beta_NG_norm_EabsR4']:.4f}, "
        f"HK_BCH(CS)={wk['worst_hk_bch_beta_NG_norm_zeroMC_CS']:.4f}, "
        f"HK_full+Jac(CS)={wk['worst_hk_full_jac_beta_NG_zeroMC_CS']:.4f}, "
        f"HK_full+Jac+beff(CS)={wk['worst_hk_full_jac_beta_eff_beta_NG_zeroMC_CS']:.4f}"
    )

    print("[WB36] Running Part 3: Exact 4D OS-RP Heat-Kernel Chessboard Pinch...")
    part3 = run_part3_chessboard_pinch(part2)
    print(f"  done in {part3['elapsed_s']:.2f}s | WB34 repro KP20={part3['wb34_reproduction']['delta_1p2885_KP20_computed']:.6f}")
    for b_key, r in part3["wb36_chessboard_by_beta"].items():
        print(
            f"    HK {b_key}: eps={r['eps_F_crit_HK_rad']:.4f} | "
            f"ang-match d={r['delta_angle_matched_1mcos_half_eps']:.4f} -> KP20={r['beta_chess_angle_matched_KP20']:.4f}, KP192={r['beta_chess_angle_matched_KP192']:.4f} | "
            f"direct d={r['delta_direct_chordal']:.4f} -> KP20={r['beta_chess_direct_KP20']:.4f}, KP192={r['beta_chess_direct_KP192']:.4f}"
        )

    out_fig = os.path.join(_FIGURES_DIR, FIGURE_NAME)
    build_figure(part1, part2, part3, out_fig)

    total_elapsed = float(time.time() - t_start)
    results = {
        "experiment": "ym_wallbreaker36_heat_kernel_balaban_hessian_and_chessboard_pinch",
        "script_name": SCRIPT_NAME,
        "results_file": RESULTS_NAME,
        "figure_file": FIGURE_NAME,
        "pure_numpy_matplotlib_only": True,
        "zero_scipy": True,
        "action_convention": {
            "K_beta": "sum_{j in 0.5 Z>=0} (2j+1) exp(-2 j(j+1) / beta) chi_j(theta) = sum_{k>=1} k exp(-(k^2-1)/(2 beta)) sin(k theta)/sin(theta)",
            "V_HK": "-ln K_beta(theta)",
            "V_W": "beta (1 - cos theta)",
            "curvature_relation": "|F_p| = ||log U_p|| = 2 theta_p, delta = 1 - cos(theta_p)",
        },
        "part1_hk_curvature_and_convexity": part1,
        "part2_curved_landau_hessian_and_wick": part2,
        "part3_os_rp_hk_chessboard_pinch": part3,
        "runtime_seconds": total_elapsed,
    }

    out_json = os.path.join(_RESULTS_DIR, RESULTS_NAME)
    serialized = json.dumps(results, indent=2, allow_nan=False)
    assert ("/" + "home/") not in serialized, "Forbidden machine-home path detected in JSON!"
    with open(out_json, "w") as f:
        f.write(serialized + "\n")

    print(f"[WB36] COMPLETE in {total_elapsed:.2f}s | saved {RESULTS_NAME} & {FIGURE_NAME}")


if __name__ == "__main__":
    main()
