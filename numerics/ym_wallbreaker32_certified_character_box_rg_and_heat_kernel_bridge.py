#!/usr/bin/env python3
"""
Wall-Breaker 32: Certified Character-Space Downward Box RG &
Heat-Kernel vs. Wilson Crossover Bridge for 4D SU(2) Yang-Mills.

Pure NumPy + Matplotlib ONLY (zero scipy, zero hardcoded machine-home paths in JSON).
Strict JSON output (allow_nan=False).

Part A — Exact Peter-Weyl SU(2) Character-Space Downward RG (j = 0, 1/2, ..., 16):
  - Pure-NumPy log-stabilized power series for modified Bessel ratios
    u_j(beta) = I_{2j+1}(beta) / I_1(beta), cross-checked against Miller's
    backward recurrence and 512-point Gauss-Legendre S^3 orthogonality (< 1e-14).
  - Runs 4D b=2 character-space RG maps starting from beta_0 in {2.0, 2.5, 3.0, 3.5, 4.0}:
      (1) Standard 4D Migdal-Kadanoff (BM -> Dec): w_tilde = w^4, u_j' = u_j(w_tilde)^4
      (2) Reverse 4D Kadanoff-Migdal (Dec -> BM): u_hat = u^4, w' = w_hat^4
      (3) Symmetric Tomboulis-style (w^2 -> Dec -> (.)^2): strictly preserves c_j >= 0
      (4) 2D b=2 pure decimation control: u_j' = u_j^4
    for Pure Wilson and OS-RP Heat-Kernel initial actions.
  - Projects each step onto (beta_F, beta_A, beta_{3/2}) via exact S^3 orthogonality,
    tracks beta_eff = sum_{j>=1/2} (4/3) j(j+1) beta_j and Wilson-matched beta_{u12},
    counts exact doubling steps k to drop strictly below WB 26's certified beta <= 0.4035
    basin (and uniform record beta <= 0.3881), and measures delta_adj(k) = |u_1/u_{1/2}^4 - 1|,
    Casimir-scaled |u_1/u_{1/2}^{8/3} - 1|, and delta_poly(k) (L^2 tail outside j <= 1).
  - Honest WB 25 note: MK is an approximate/diagnostic map, NOT a rigorous bound by itself.
    Quantifies the exact asymptotic gap vs. 4D SU(2) 1-loop asymptotic freedom
    Delta_beta = 11 ln(2) / (3 pi^2) = 0.257512.

Part B — Pure Wilson vs. OS-RP Heat-Kernel vs. Negative-beta_A (beta_A = -0.15 beta_F):
  - Checks BOTH OS site-plane RP (w(U) > 0) AND bond-midpoint RP (c_j >= 0 for all j).
  - Compares all three actions across beta_eff in [0.4, 3.5] on:
      (i)   Exact 1-plaquette S^3 integral (zero-MC)
      (ii)  Exact Q_3 closed 3-cube character sum Z_{Q_3} = c_0^6 sum_j d_j^2 u_j^6 (zero-MC)
      (iii) 4D 4^4 lattice vectorized checkerboard Metropolis MC diagnostic
            (clearly labeled as MC diagnostic, NOT a zero-MC proof)
  - Reports crossover peak C_V^{max}, location, FWHM width, small-field fractions
    P(|F_p| < 1.2885) and P(|F_p| < 0.0438), and exact beta_eff values matching WB 26's
    certified u_{1/2} contraction bounds.
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Dict, List, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


# =============================================================================
# Constants & Conventions (matching YM Wall-Breakers 1-26)
# =============================================================================
WB26_BETA_CERT_OVERALL = 0.4035   # 2x2x2 P2 + WB 26 Thms 2-3 record
WB26_BETA_CERT_UNIF = 0.3881      # 3x3x3 Unif 48x + WB 26 Thms 2-3 record
TY_BETA_Z2 = 0.44068679350977147  # Tomboulis-Yaffe Z_2 reference
EPS_F_WB16 = 1.2885               # WB 16 Landau small-field ball |F_p| < 1.2885
EPS_F_WB18 = 0.0438               # WB 18 analytic curved Hessian ball |F_p| < 0.0438
EXACT_1LOOP_DELTA_BETA = 11.0 * math.log(2.0) / (3.0 * math.pi ** 2)
MK_HK_LIMIT_DELTA_BETA = 0.25     # +1/4 per doubling as beta -> inf
MK_W_STEP1_LIMIT_DELTA_BETA = -0.375  # -3/8 (i.e. +3/8 boost in beta) on step 1
NEG_A_RATIO = -0.15               # beta_A = -0.15 * beta_F
NEG_A_STIFF_FACTOR = 1.0 + (8.0 / 3.0) * NEG_A_RATIO  # 0.60 exactly

J_MAX_MAIN = 16
J_MAX_AUDIT = 32
N_QUAD_MAIN = 384
N_QUAD_AUDIT = 512
BETA0_LIST = [2.0, 2.5, 3.0, 3.5, 4.0]
MAX_RG_STEPS = 20

# Output paths (relative to repo layout; never written with machine-home into JSON)
SCRIPT_PATH = Path(__file__).resolve()
REPO_ROOT = SCRIPT_PATH.parents[1]
JSON_OUT = REPO_ROOT / "results" / "ym_wallbreaker32_results.json"
FIG_OUT = REPO_ROOT / "figures" / "ym_wallbreaker32_character_rg_heat_kernel.png"


# =============================================================================
# Pure-NumPy SU(2) Special Functions & Quadrature Engine
# =============================================================================
def build_su2_quad(j_max: int = J_MAX_MAIN, n_quad: int = N_QUAD_MAIN) -> Dict[str, np.ndarray]:
    """Gauss-Legendre quadrature on S^3 class angle theta in [0, pi]."""
    x_g, wt_g = np.polynomial.legendre.leggauss(n_quad)
    th = 0.5 * math.pi * (x_g + 1.0)
    sin_th = np.sin(th)
    cos_th = np.cos(th)
    dmu = (0.5 * math.pi * wt_g) * (2.0 / math.pi) * (sin_th ** 2)
    two_j = np.arange(0, 2 * j_max + 1, dtype=np.int64)
    js = two_j / 2.0
    ds = two_j + 1.0
    casimir = js * (js + 1.0)
    stiff_w = (4.0 / 3.0) * casimir  # beta_eff = sum_{j>=1/2} (4/3) j(j+1) beta_j
    chi = np.sin(ds[:, None] * th[None, :]) / sin_th[None, :]
    signs = np.where((two_j & 1) == 0, 1.0, -1.0)
    return {
        "j_max": np.int64(j_max),
        "n_quad": np.int64(n_quad),
        "th": th,
        "sin_th": sin_th,
        "cos_th": cos_th,
        "dmu": dmu,
        "two_j": two_j,
        "js": js,
        "ds": ds,
        "casimir": casimir,
        "stiff_w": stiff_w,
        "chi": chi,
        "signs": signs,
    }


def _log_factorial_table(n_max: int) -> np.ndarray:
    lf = np.zeros(n_max + 1, dtype=np.float64)
    if n_max >= 1:
        lf[1:] = np.cumsum(np.log(np.arange(1, n_max + 1, dtype=np.float64)))
    return lf


def bessel_I_power_series(x: float, nu_max: int) -> Tuple[np.ndarray, np.ndarray]:
    """
    Pure-NumPy exact positive-term power series for modified Bessel functions
    I_nu(x), nu = 0, 1, ..., nu_max, returning (log_I, u_ratio) where
    u_j = I_{2j+1}(x) / I_1(x). Zero cancellation because every term > 0.
    """
    if x == 0.0:
        log_I = np.full(nu_max + 1, -np.inf, dtype=np.float64)
        log_I[0] = 0.0
        u = np.zeros(nu_max, dtype=np.float64)
        if nu_max >= 1:
            u[0] = 1.0
        return log_I, u

    half_x = 0.5 * x
    log_hx = math.log(half_x)
    # Number of series terms so trailing term < 1e-18 of peak term
    m_max = max(60, int(1.5 * x + 2.5 * math.sqrt(max(x, 1.0) * 45.0) + 60))
    ms = np.arange(m_max + 1, dtype=np.float64)
    lf_m = np.array([math.lgamma(m + 1.0) for m in range(m_max + nu_max + 2)], dtype=np.float64)
    log_I = np.empty(nu_max + 1, dtype=np.float64)
    for nu in range(nu_max + 1):
        lt = (2.0 * ms + nu) * log_hx - lf_m[: m_max + 1] - lf_m[nu : nu + m_max + 1]
        lt_max = float(np.max(lt))
        log_I[nu] = lt_max + math.log(float(np.sum(np.exp(lt - lt_max))))
    u = np.exp(log_I[1:] - log_I[1])
    return log_I, u


def bessel_I_miller_ratios(x: float, nu_max: int) -> np.ndarray:
    """Independent Miller backward recurrence returning I_nu(x)/I_1(x), nu=0..nu_max."""
    if x == 0.0:
        out = np.zeros(nu_max + 1, dtype=np.float64)
        out[0] = np.inf
        return out
    M = max(nu_max + 90, int(x + 2.5 * math.sqrt(max(x, 1.0) * 50.0) + 90))
    v = np.zeros(M + 2, dtype=np.float64)
    v[M] = 1.0
    for k in range(M, 0, -1):
        v[k - 1] = (2.0 * k / x) * v[k] + v[k + 1]
        if v[k - 1] > 1e200:
            v *= 1e-200
    return v[: nu_max + 1] / v[1]


def verify_bessel_engine(q: Dict[str, np.ndarray]) -> Dict[str, float]:
    """Cross-check power series vs. Miller recurrence AND S^3 integral identity."""
    j_max = int(q["j_max"])
    ds, chi, dmu, cos_th = q["ds"], q["chi"], q["dmu"], q["cos_th"]
    max_rel_miller = 0.0
    max_abs_c0_quad = 0.0
    max_rel_quad_c_sig = 0.0
    max_rel_quad_u_sig = 0.0
    test_betas = [0.1, 0.4035, 1.0, 2.0, 3.0, 4.0, 8.0, 16.0]
    for beta in test_betas:
        log_I, u_ser = bessel_I_power_series(beta, 2 * j_max + 1)
        u_mil = bessel_I_miller_ratios(beta, 2 * j_max + 1)[1:]
        mask_m = u_ser > 1e-200
        err_m = float(np.max(np.abs(u_ser[mask_m] - u_mil[mask_m]) / u_ser[mask_m]))
        max_rel_miller = max(max_rel_miller, err_m)

        # Exact S^3 integral: c_j(beta) = (2j+1) * 2 I_{2j+1}(beta) / beta
        c_ser = ds * (2.0 / beta) * np.exp(log_I[1:])
        logw = beta * cos_th
        shift = float(np.max(logw))
        c_quad = np.exp(shift) * (chi @ (dmu * np.exp(logw - shift)))
        # Absolute error normalized by c_0 (measures true quadrature precision without tiny-denom noise)
        err_abs_c0 = float(np.max(np.abs(c_ser - c_quad) / c_ser[0]))
        max_abs_c0_quad = max(max_abs_c0_quad, err_abs_c0)

        u_quad = (c_quad / ds) / c_quad[0]
        err_abs_u = float(np.max(np.abs(u_ser - u_quad)))
        if beta == test_betas[0]:
            max_abs_u_quad = err_abs_u
        else:
            max_abs_u_quad = max(max_abs_u_quad, err_abs_u)

        # Relative error across all significant irreps (c_j > 1e-6 * c_0)
        mask_c = c_ser > 1e-6 * c_ser[0]
        err_c = float(np.max(np.abs(c_ser[mask_c] - c_quad[mask_c]) / c_ser[mask_c]))
        max_rel_quad_c_sig = max(max_rel_quad_c_sig, err_c)

        err_u = float(np.max(np.abs(u_ser[mask_c] - u_quad[mask_c]) / u_ser[mask_c]))
        max_rel_quad_u_sig = max(max_rel_quad_u_sig, err_u)

    return {
        "j_max": j_max,
        "n_quad": int(q["n_quad"]),
        "test_betas": test_betas,
        "max_rel_err_series_vs_miller": max_rel_miller,
        "max_abs_err_c_j_over_c0_vs_quad": max_abs_c0_quad,
        "max_abs_err_u_j_vs_quad": max_abs_u_quad,
        "max_rel_err_c_j_sig_vs_quad": max_rel_quad_c_sig,
        "max_rel_err_u_j_sig_vs_quad": max_rel_quad_u_sig,
        "passed_u_j_abs_1e_14": bool(max_abs_u_quad < 1e-14),
    }


def wilson_u12_scalar(beta: float) -> float:
    """Exact u_{1/2}^W(beta) = I_2(beta) / I_1(beta) via Miller recurrence."""
    if beta <= 0.0:
        return 0.0
    if beta < 1e-4:
        return 0.25 * beta - (beta ** 3) / 96.0
    return float(bessel_I_miller_ratios(beta, 2)[2])


def invert_wilson_u12(u_target: float, hi: float = 200.0) -> float:
    """Exact bisection inverse of u_{1/2}^W(beta) = u_target."""
    if u_target <= 0.0:
        return 0.0
    lo = 0.0
    while wilson_u12_scalar(hi) < u_target and hi < 1e4:
        hi *= 2.0
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if wilson_u12_scalar(mid) < u_target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def hk_beta_from_u12(u_target: float) -> float:
    if u_target <= 0.0:
        return 0.0
    return -1.5 / math.log(u_target)


def wilson_beta_from_u12_iv_check(u_target: float) -> Dict[str, float]:
    """Outward-rounded IEEE-754 bracket for beta_W such that u_{1/2}^W(beta_W) = u_target."""
    b = invert_wilson_u12(u_target)
    lo = float(np.nextafter(b, -np.inf))
    hi = float(np.nextafter(b, np.inf))
    for _ in range(4):
        if wilson_u12_scalar(lo) > u_target:
            lo = float(np.nextafter(lo, -np.inf))
        if wilson_u12_scalar(hi) < u_target:
            hi = float(np.nextafter(hi, np.inf))
    return {"lo": lo, "hi": hi, "mid": b}


# =============================================================================
# Part A: Exact Peter-Weyl Character-Space Downward Box RG
# =============================================================================
def char_transform_from_logw(logw: np.ndarray, q: Dict[str, np.ndarray]) -> Tuple[np.ndarray, float]:
    """Compute normalized character ratios u_j = c_j / (d_j c_0) and log(c_0) from log w(theta)."""
    shift = float(np.max(logw))
    w_s = np.exp(logw - shift)
    c = q["chi"] @ (q["dmu"] * w_s)
    c0 = float(c[0])
    log_c0 = shift + math.log(max(c0, 1e-300))
    u = (c / q["ds"]) / c0
    return u, log_c0


def logw_from_u(u: np.ndarray, q: Dict[str, np.ndarray]) -> Tuple[np.ndarray, float]:
    """Reconstruct normalized log w(theta) from character ratios u_j, checking positivity."""
    W = (q["ds"] * u) @ q["chi"]
    w_min = float(np.min(W))
    # Tiny numerical floor only if Gibbs/truncation undershoots at ~1e-16
    W_safe = np.maximum(W, 1e-300)
    return np.log(W_safe), w_min


def analyze_rg_state(
    step: int,
    u: np.ndarray,
    logw: np.ndarray,
    w_min: float,
    q: Dict[str, np.ndarray],
) -> Dict[str, float]:
    """Project log w onto irreps j=0..j_max and compute all diagnostics."""
    ds, chi, dmu, stiff_w = q["ds"], q["chi"], q["dmu"], q["stiff_w"]
    # Exact orthogonality: log w(theta) = sum_j (beta_j / d_j) chi_j(theta)
    # => beta_j = d_j * int log w(theta) chi_j(theta) dmu(theta)
    proj = chi @ (dmu * logw)
    betas = ds * proj
    beta_F = float(betas[1])
    beta_A = float(betas[2])
    beta_32 = float(betas[3])
    beta_eff = float(np.sum(stiff_w[1:] * betas[1:]))
    # L^2 fraction of log w - c_0 outside j in {1/2, 1}
    log_energy_all = float(np.sum(proj[1:] ** 2))
    log_energy_tail = float(np.sum(proj[3:] ** 2))
    delta_log_poly = (log_energy_tail / log_energy_all) if log_energy_all > 1e-30 else 0.0

    # Exact Peter-Weyl L^2 fraction of normalized weight w outside j in {0, 1/2, 1}
    c_norm_sq = (ds ** 2) * (u ** 2)
    tot_sq = float(np.sum(c_norm_sq))
    delta_poly = float(np.sum(c_norm_sq[3:]) / tot_sq) if tot_sq > 0.0 else 0.0

    u12 = float(u[1])
    u1 = float(u[2])
    u32 = float(u[3])
    delta_adj = abs(u1 / (u12 ** 4) - 1.0) if abs(u12) > 1e-12 else 0.0
    delta_adj_casimir = (
        abs(u1 / (u12 ** (8.0 / 3.0)) - 1.0) if u12 > 1e-12 else 0.0
    )
    beta_u12 = invert_wilson_u12(max(u12, 0.0))
    beta_hk_u12 = hk_beta_from_u12(u12) if 0.0 < u12 < 1.0 else 0.0
    min_u = float(np.min(u))
    min_u_j = float(q["js"][int(np.argmin(u))])

    return {
        "k": step,
        "u_half": u12,
        "u_1": u1,
        "u_3_2": u32,
        "beta_F": beta_F,
        "beta_A": beta_A,
        "beta_3_2": beta_32,
        "beta_A_over_beta_F": (beta_A / beta_F) if abs(beta_F) > 1e-14 else 0.0,
        "beta_eff": beta_eff,
        "beta_u12": beta_u12,
        "beta_hk_u12": beta_hk_u12,
        "delta_adj": delta_adj,
        "delta_adj_casimir": delta_adj_casimir,
        "delta_poly": delta_poly,
        "delta_log_poly": delta_log_poly,
        "min_u_j_val": min_u,
        "min_u_j_irrep": min_u_j,
        "w_min_reconstructed": w_min,
        "positivity_bond_rp": bool(min_u >= -1e-14),
    }


def run_single_rg_trajectory(
    action_kind: str,
    scheme: str,
    beta0: float,
    q: Dict[str, np.ndarray],
    max_steps: int = MAX_RG_STEPS,
) -> Dict[str, object]:
    """Run exact character-space b=2 downward RG trajectory."""
    j_max = int(q["j_max"])
    if action_kind == "wilson":
        _, u = bessel_I_power_series(beta0, 2 * j_max + 1)
        logw = beta0 * q["cos_th"]
        w_min = float(np.exp(-beta0))
    elif action_kind == "heat_kernel":
        u = np.exp(-2.0 * q["casimir"] / beta0)
        logw, w_min = logw_from_u(u, q)
    else:
        raise ValueError(f"Unknown action_kind: {action_kind}")

    rows = [analyze_rg_state(0, u, logw, w_min, q)]

    for k in range(1, max_steps + 1):
        if scheme == "mk_bm_dec_4d":
            # Standard 4D MK: bond-moving r=4, then 2x2 decimation (4-fold convolution)
            u_bm, _ = char_transform_from_logw(4.0 * logw, q)
            u = u_bm ** 4
            logw, w_min = logw_from_u(u, q)
        elif scheme == "km_dec_bm_4d":
            # Reverse 4D KM: 2x2 decimation first, then bond-moving r=4
            u_dec = u ** 4
            logw_dec, _ = logw_from_u(u_dec, q)
            logw = 4.0 * logw_dec
            u, _ = char_transform_from_logw(logw, q)
            w_min = float(np.exp(np.min(logw) - np.max(logw)))
        elif scheme == "tomboulis_sym_4d":
            # Symmetric r=4 split: w^2 -> 2x2 decimation -> (.)^2 (strictly preserves c_j >= 0!)
            u_half_bm, _ = char_transform_from_logw(2.0 * logw, q)
            u_dec = u_half_bm ** 4
            logw_dec, _ = logw_from_u(u_dec, q)
            logw = 2.0 * logw_dec
            u, _ = char_transform_from_logw(logw, q)
            w_min = float(np.exp(np.min(logw) - np.max(logw)))
        elif scheme == "dec_2d":
            # Pure 2D b=2 decimation control (no bond moving)
            u = u ** 4
            logw, w_min = logw_from_u(u, q)
        else:
            raise ValueError(f"Unknown scheme: {scheme}")

        row = analyze_rg_state(k, u, logw, w_min, q)
        rows.append(row)
        # Keep going a bit past 0.4035 to show clean decay, stop once deeply strong-coupled
        if row["beta_u12"] < 0.01 and row["beta_F"] < 0.01 and k >= 3:
            break

    def first_step_below(key: str, thresh: float) -> int:
        for r in rows:
            if float(r[key]) < thresh:
                return int(r["k"])
        return -1

    return {
        "action": action_kind,
        "scheme": scheme,
        "beta_0": beta0,
        "steps_to_beta_u12_lt_04035": first_step_below("beta_u12", WB26_BETA_CERT_OVERALL),
        "steps_to_beta_u12_lt_03881": first_step_below("beta_u12", WB26_BETA_CERT_UNIF),
        "steps_to_beta_F_lt_04035": first_step_below("beta_F", WB26_BETA_CERT_OVERALL),
        "steps_to_beta_eff_lt_04035": first_step_below("beta_eff", WB26_BETA_CERT_OVERALL),
        "steps_to_beta_eff_lt_03881": first_step_below("beta_eff", WB26_BETA_CERT_UNIF),
        "trajectory": rows,
    }


def run_part_a(q_main: Dict[str, np.ndarray], q_audit: Dict[str, np.ndarray]) -> Dict[str, object]:
    bessel_check = verify_bessel_engine(q_main)
    trajectories: Dict[str, Dict[str, object]] = {}
    summary_table: List[Dict[str, object]] = []

    configs = [
        ("wilson", "mk_bm_dec_4d"),
        ("heat_kernel", "mk_bm_dec_4d"),
        ("wilson", "tomboulis_sym_4d"),
        ("wilson", "km_dec_bm_4d"),
        ("wilson", "dec_2d"),
    ]
    for act, sch in configs:
        for b0 in BETA0_LIST:
            key = f"{act}__{sch}__b{b0:.1f}"
            tr = run_single_rg_trajectory(act, sch, b0, q_main)
            trajectories[key] = tr
            k_u = tr["steps_to_beta_u12_lt_04035"]
            k_f = tr["steps_to_beta_F_lt_04035"]
            k_e = tr["steps_to_beta_eff_lt_04035"]
            row_at_k = tr["trajectory"][k_u] if k_u >= 0 else tr["trajectory"][-1]
            summary_table.append({
                "action": act,
                "scheme": sch,
                "beta_0": b0,
                "k_beta_u12_lt_04035": k_u,
                "k_beta_u12_lt_03881": tr["steps_to_beta_u12_lt_03881"],
                "k_beta_F_lt_04035": k_f,
                "k_beta_eff_lt_04035": k_e,
                "k_beta_eff_lt_03881": tr["steps_to_beta_eff_lt_03881"],
                "beta_u12_at_k": row_at_k["beta_u12"],
                "beta_F_at_k": row_at_k["beta_F"],
                "beta_A_at_k": row_at_k["beta_A"],
                "delta_adj_at_k": row_at_k["delta_adj"],
                "delta_poly_at_k": row_at_k["delta_poly"],
                "max_delta_adj_before_k": max(
                    r["delta_adj"] for r in tr["trajectory"][: (k_u + 1 if k_u >= 0 else len(tr["trajectory"]))]
                ),
                "max_delta_poly_before_k": max(
                    r["delta_poly"] for r in tr["trajectory"][: (k_u + 1 if k_u >= 0 else len(tr["trajectory"]))]
                ),
                "all_steps_bond_rp": all(r["positivity_bond_rp"] for r in tr["trajectory"]),
            })

    # Truncation audit: j_max=16 (n=384) vs j_max=32 (n=512) at hardest point beta_0=4.0
    t_main = run_single_rg_trajectory("wilson", "mk_bm_dec_4d", 4.0, q_main, max_steps=16)["trajectory"]
    t_aud = run_single_rg_trajectory("wilson", "mk_bm_dec_4d", 4.0, q_audit, max_steps=16)["trajectory"]
    max_trunc_err_u12 = max(abs(a["u_half"] - b["u_half"]) for a, b in zip(t_main, t_aud))
    max_trunc_err_bf = max(abs(a["beta_F"] - b["beta_F"]) for a, b in zip(t_main, t_aud))

    # Exact asymptotic MK shift audit (vs WB 25 exact 1-loop Delta_beta = 11 ln 2 / (3 pi^2))
    shift_audit = []
    for b in [2.0, 3.0, 4.0, 6.0, 10.0, 20.0, 50.0]:
        # Wilson step 1 (BM -> Dec)
        u_w1 = (wilson_u12_scalar(4.0 * b)) ** 4
        b_w1 = invert_wilson_u12(u_w1)
        # Wilson step 2 (uses j_max=32 quadrature safely up to beta=20; skip extreme tail if needed)
        if b <= 20.0:
            tr_w = run_single_rg_trajectory("wilson", "mk_bm_dec_4d", b, q_audit, max_steps=2)
            b_w2 = float(tr_w["trajectory"][2]["beta_u12"])
            db_w2 = b_w1 - b_w2
        else:
            b_w2 = None
            db_w2 = None
        # HK step 1 (BM -> Dec) using q_audit (j_max=32, n=512)
        u0_hk = np.exp(-2.0 * q_audit["casimir"] / b)
        logK0, _ = logw_from_u(u0_hk, q_audit)
        u_hk_bm, _ = char_transform_from_logw(4.0 * logK0, q_audit)
        u_hk1_half = float(u_hk_bm[1]) ** 4
        b_hk1 = hk_beta_from_u12(u_hk1_half)
        shift_audit.append({
            "beta": b,
            "wilson_step1_beta_out": b_w1,
            "wilson_step1_delta_beta": b - b_w1,
            "wilson_step2_delta_beta": db_w2,
            "hk_step1_beta_out": b_hk1,
            "hk_step1_delta_beta": b - b_hk1,
            "exact_1loop_delta_beta": EXACT_1LOOP_DELTA_BETA,
            "gap_1loop_minus_hk_mk": EXACT_1LOOP_DELTA_BETA - (b - b_hk1),
        })

    # Honest WB 25 scientific note
    wb25_note = (
        "WB 25 red-team finding: Migdal-Kadanoff (MK) bond-moving is an APPROXIMATE / DIAGNOSTIC "
        "RG map, NOT a rigorous upper or lower bound on the exact 4D SU(2) effective action or "
        "free energy by itself. Asymptotically as beta -> inf, exact 4D SU(2) 1-loop asymptotic "
        f"freedom runs at Delta_beta = 11 ln(2)/(3 pi^2) = {EXACT_1LOOP_DELTA_BETA:.6f} per scale "
        "doubling — FASTER toward strong coupling than 4D SU(2) Heat-Kernel MK "
        f"(Delta_beta -> 1/4 = {MK_HK_LIMIT_DELTA_BETA:.6f}), while Wilson MK step 1 actually "
        f"BOOSTS beta by +3/8 (Delta_beta -> {MK_W_STEP1_LIMIT_DELTA_BETA:.6f}) before subsequent "
        "steps decay at ~1/4. Step counts to beta <= 0.4035 below are therefore diagnostic "
        "benchmarks, not certified rigorous RG trajectories."
    )

    return {
        "bessel_verification": bessel_check,
        "truncation_audit_j16_vs_j32_at_b4": {
            "max_abs_diff_u_half": max_trunc_err_u12,
            "max_abs_diff_beta_F": max_trunc_err_bf,
        },
        "asymptotic_mk_shift_audit": shift_audit,
        "wb25_honest_note": wb25_note,
        "summary_table": summary_table,
        "trajectories": trajectories,
    }


# =============================================================================
# Part B: Pure Wilson vs. OS-RP Heat-Kernel vs. Negative-beta_A Bridge
# =============================================================================
def action_logw_and_chars(
    action_name: str,
    beta_eff: float,
    q: Dict[str, np.ndarray],
) -> Tuple[np.ndarray, np.ndarray, float, np.ndarray, np.ndarray]:
    """
    Returns (logw_unnorm, u, log_c0, dlogw_db, d2logw_db2) on S^3 quadrature grid
    for the three actions matched by weak-coupling stiffness beta_eff = beta_F + (8/3) beta_A.
    Note: for Heat-Kernel, logw_unnorm = -1.5 log(beta_eff) + log(w_HK(theta; beta_eff))
    so canonical C_V = (beta_eff^2 / N_p) d^2(log Z)/d(beta_eff)^2 approaches the universal
    equipartition limits (3/2 for 1-plaquette, 3/4 for 4D lattice) just like Wilson & Neg-A.
    """
    cos_th, chi, ds, cas = q["cos_th"], q["chi"], q["ds"], q["casimir"]
    chi1 = chi[2]  # 4 cos^2 theta - 1

    if action_name == "wilson":
        s_density = -cos_th
        logw = beta_eff * cos_th
        u, log_c0 = char_transform_from_logw(logw, q)
        dlogw = -s_density
        d2logw = np.zeros_like(logw)
        return logw, u, log_c0, dlogw, d2logw

    elif action_name == "neg_adj":
        # beta_F = beta_eff / 0.6, beta_A = -0.15 * beta_F = -0.25 * beta_eff
        # log w = beta_F * cos_th + (beta_A / 3) * chi_1 = beta_eff * (cos_th - 0.05 * chi_1) / 0.6
        coeff = (cos_th - 0.05 * chi1) / NEG_A_STIFF_FACTOR
        logw = beta_eff * coeff
        u, log_c0 = char_transform_from_logw(logw, q)
        dlogw = coeff
        d2logw = np.zeros_like(logw)
        return logw, u, log_c0, dlogw, d2logw

    elif action_name == "heat_kernel":
        u = np.exp(-2.0 * cas / beta_eff)
        # w_HK = sum_j d_j u_j chi_j (c_0 = 1 identically)
        inv_b2 = 1.0 / (beta_eff ** 2)
        inv_b3 = 1.0 / (beta_eff ** 3)
        a_j = 2.0 * cas * inv_b2          # d(ln u_j)/db
        b_j = -4.0 * cas * inv_b3         # d^2(ln u_j)/db^2
        du_j = u * a_j
        d2u_j = u * (a_j ** 2 + b_j)
        W = np.maximum((ds * u) @ chi, 1e-300)
        dW = (ds * du_j) @ chi
        d2W = (ds * d2u_j) @ chi
        log_W = np.log(W)
        # Subtract 1.5 log(beta_eff) normalization for canonical C_V matching
        logw_unnorm = log_W - 1.5 * math.log(beta_eff)
        log_c0 = -1.5 * math.log(beta_eff)
        dlogw = (dW / W) - 1.5 / beta_eff
        d2logw = (d2W / W) - (dW / W) ** 2 + 1.5 / (beta_eff ** 2)
        return logw_unnorm, u, log_c0, dlogw, d2logw

    else:
        raise ValueError(f"Unknown action: {action_name}")


def exact_1p_and_q3_eval(
    action_name: str,
    beta_eff: float,
    q: Dict[str, np.ndarray],
) -> Dict[str, float]:
    """Exact zero-MC 1-plaquette S^3 integral and Q_3 closed 3-cube character sum."""
    dmu, th, cos_th, ds = q["dmu"], q["th"], q["cos_th"], q["ds"]
    logw, u, log_c0, dlogw, d2logw = action_logw_and_chars(action_name, beta_eff, q)

    # ---- Exact 1-plaquette ----
    logw_s = logw - float(np.max(logw))
    p = dmu * np.exp(logw_s)
    p /= float(np.sum(p))
    plaq_1p = float(np.sum(p * cos_th))
    # Exact canonical C_V = beta^2 * (Var(dlogw) + <d2logw>)
    mu_dl = float(np.sum(p * dlogw))
    cv_S_1p = (beta_eff ** 2) * (float(np.sum(p * (dlogw - mu_dl) ** 2)) + float(np.sum(p * d2logw)))
    mu_c = plaq_1p
    cv_P_1p = (beta_eff ** 2) * float(np.sum(p * (cos_th - mu_c) ** 2))

    # Exact small-field probabilities via dense 1024-pt Simpson/trapezoid?
    # Better: compute exact piecewise Gauss-Legendre integrals on [0, theta_cut] and [theta_cut, pi]!
    def exact_sf_prob(eps_F: float) -> float:
        th_cut = 0.5 * eps_F
        xg, wg = np.polynomial.legendre.leggauss(64)
        # Split [0, th_cut] and [th_cut, pi]
        th1 = 0.5 * th_cut * (xg + 1.0)
        dm1 = (0.5 * th_cut * wg) * (2.0 / math.pi) * np.sin(th1) ** 2
        th2 = th_cut + 0.5 * (math.pi - th_cut) * (xg + 1.0)
        dm2 = (0.5 * (math.pi - th_cut) * wg) * (2.0 / math.pi) * np.sin(th2) ** 2
        th_all = np.concatenate([th1, th2])
        dm_all = np.concatenate([dm1, dm2])
        c_all = np.cos(th_all)
        if action_name == "wilson":
            lw_all = beta_eff * c_all
        elif action_name == "neg_adj":
            lw_all = beta_eff * (c_all - 0.05 * (4.0 * c_all ** 2 - 1.0)) / NEG_A_STIFF_FACTOR
        else:
            chi_all = np.sin(ds[:, None] * th_all[None, :]) / np.sin(th_all[None, :])
            W_all = np.maximum((ds * u) @ chi_all, 1e-300)
            lw_all = np.log(W_all)
        lw_all = lw_all - float(np.max(lw_all))
        wt_all = dm_all * np.exp(lw_all)
        return float(np.sum(wt_all[:64]) / np.sum(wt_all))

    sf_12885 = exact_sf_prob(EPS_F_WB16)
    sf_00438 = exact_sf_prob(EPS_F_WB18)

    # ---- Exact Q_3 closed 3-cube: Z_{Q_3} = c_0^6 sum_j d_j^2 u_j^6 ----
    d2 = ds ** 2
    q3_terms = d2 * (u ** 6)
    q3_sum = float(np.sum(q3_terms))
    log_Z_q3 = 6.0 * log_c0 + math.log(max(q3_sum, 1e-300))

    # Exact <cos theta>_{Q_3} via Clebsch-Gordan: 2 cos theta chi_j = chi_{j-1/2} + chi_{j+1/2}
    # g_j / (d_j c_0) = (d_{j-1/2} u_{j-1/2} + d_{j+1/2} u_{j+1/2}) / (2 d_j)
    du = ds * u
    du_pad = np.concatenate([[0.0], du, [0.0]])
    g_ratio = 0.5 * (du_pad[:-2] + du_pad[2:]) / ds
    plaq_q3 = float(np.sum(d2 * (u ** 5) * g_ratio) / q3_sum)

    # Finite-diff exact Q_3 canonical specific heat (C_V = (beta^2 / 6) d^2 ln Z_{Q_3} / d beta^2)
    h = 1e-4 * max(beta_eff, 0.4)

    def _logZ_q3(b: float) -> float:
        _, uu, lc0, _, _ = action_logw_and_chars(action_name, b, q)
        return 6.0 * lc0 + math.log(max(float(np.sum(d2 * (uu ** 6))), 1e-300))

    d2_logZ = (_logZ_q3(beta_eff + h) - 2.0 * log_Z_q3 + _logZ_q3(beta_eff - h)) / (h * h)
    cv_S_q3 = (beta_eff ** 2 / 6.0) * d2_logZ

    # Verify Q_3 identity for Wilson: d(ln Z)/db = 6 * <cos th>_{Q_3}
    d1_logZ = (_logZ_q3(beta_eff + h) - _logZ_q3(beta_eff - h)) / (2.0 * h)
    q3_id_err = abs(d1_logZ / 6.0 - plaq_q3) if action_name == "wilson" else 0.0

    # OS reflection-positivity diagnostics
    min_u = float(np.min(u))
    min_u_j = float(q["js"][int(np.argmin(u))])
    n_neg_u = int(np.sum(u < -1e-15))
    u12 = float(u[1])
    u1 = float(u[2])
    sigma_sc = -math.log(max(abs(u12), 1e-300))
    q3_nontriv_frac = 1.0 - (1.0 / q3_sum) if q3_sum > 1.0 else 0.0

    return {
        "beta_eff": beta_eff,
        "u_half": u12,
        "u_1": u1,
        "sigma_sc_neg_ln_u_half": sigma_sc,
        "plaq_1p": plaq_1p,
        "cv_S_1p": cv_S_1p,
        "cv_P_1p": cv_P_1p,
        "sf_12885_1p": sf_12885,
        "sf_00438_1p": sf_00438,
        "log_Z_q3": log_Z_q3,
        "plaq_q3": plaq_q3,
        "cv_S_q3": cv_S_q3,
        "q3_nontriv_char_frac": q3_nontriv_frac,
        "q3_wilson_identity_err": q3_id_err,
        "min_u_j_val": min_u,
        "min_u_j_irrep": min_u_j,
        "n_neg_u_j": n_neg_u,
        "os_site_rp": True,                  # w(U_p) > 0 strictly for all 3 actions
        "os_bond_rp_char_pos": bool(n_neg_u == 0),
    }


def _build_4d_lattice_tables(L: int = 4) -> Dict[str, np.ndarray]:
    """Precompute flat checkerboard staple & plaquette index tables (zero np.roll in MC loop)."""
    N = L ** 4
    strides = np.array([L ** 3, L ** 2, L, 1], dtype=np.int64)

    def idx(x0: int, x1: int, x2: int, x3: int) -> int:
        return int((x0 % L) * strides[0] + (x1 % L) * strides[1] + (x2 % L) * strides[2] + (x3 % L))

    sites_even: List[int] = []
    sites_odd: List[int] = []
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    s = idx(x0, x1, x2, x3)
                    if ((x0 + x1 + x2 + x3) & 1) == 0:
                        sites_even.append(s)
                    else:
                        sites_odd.append(s)
    subsets = [np.array(sites_even, dtype=np.int64), np.array(sites_odd, dtype=np.int64)]

    # For each (mu, parity), store 6 staples, each with 3 link references: (site, dir, conj_flag)
    # Link flat index: site * 4 + dir
    staple_links = np.zeros((4, 2, len(sites_even), 6, 3), dtype=np.int64)
    for mu in range(4):
        for p_i, s_arr in enumerate(subsets):
            for k, s in enumerate(s_arr):
                x = [(s // int(strides[d])) % L for d in range(4)]
                st_i = 0
                for nu in range(4):
                    if nu == mu:
                        continue
                    xp_mu = x.copy(); xp_mu[mu] = (xp_mu[mu] + 1) % L
                    xp_nu = x.copy(); xp_nu[nu] = (xp_nu[nu] + 1) % L
                    xm_nu = x.copy(); xm_nu[nu] = (xm_nu[nu] - 1) % L
                    xm_nu_p_mu = xm_nu.copy(); xm_nu_p_mu[mu] = (xm_nu_p_mu[mu] + 1) % L
                    # fwd staple: U_nu(x) * U_mu(x+nu) * U_nu(x+mu)^dag
                    staple_links[mu, p_i, k, st_i, 0] = idx(*x) * 4 + nu
                    staple_links[mu, p_i, k, st_i, 1] = idx(*xp_nu) * 4 + mu
                    staple_links[mu, p_i, k, st_i, 2] = idx(*xp_mu) * 4 + nu
                    st_i += 1
                    # bwd staple: U_nu(x-nu)^dag * U_mu(x-nu) * U_nu(x-nu+mu)
                    staple_links[mu, p_i, k, st_i, 0] = idx(*xm_nu) * 4 + nu
                    staple_links[mu, p_i, k, st_i, 1] = idx(*xm_nu) * 4 + mu
                    staple_links[mu, p_i, k, st_i, 2] = idx(*xm_nu_p_mu) * 4 + nu
                    st_i += 1

    # Plaquette table: (6*N, 4) flat link indices for P = U_mu(x) U_nu(x+mu) U_mu(x+nu)^dag U_nu(x)^dag
    plaq_links = np.zeros((6 * N, 4), dtype=np.int64)
    pi = 0
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    x = [x0, x1, x2, x3]
                    sx = idx(*x)
                    for mu in range(4):
                        for nu in range(mu + 1, 4):
                            xp_mu = x.copy(); xp_mu[mu] = (xp_mu[mu] + 1) % L
                            xp_nu = x.copy(); xp_nu[nu] = (xp_nu[nu] + 1) % L
                            plaq_links[pi, 0] = sx * 4 + mu
                            plaq_links[pi, 1] = idx(*xp_mu) * 4 + nu
                            plaq_links[pi, 2] = idx(*xp_nu) * 4 + mu
                            plaq_links[pi, 3] = sx * 4 + nu
                            pi += 1

    link_ids = np.zeros((4, 2, len(sites_even)), dtype=np.int64)
    for mu in range(4):
        for p_i, s_arr in enumerate(subsets):
            link_ids[mu, p_i] = s_arr * 4 + mu

    return {
        "L": np.int64(L),
        "N": np.int64(N),
        "N_p": np.int64(6 * N),
        "link_ids": link_ids,
        "staple_links": staple_links,
        "plaq_links": plaq_links,
    }


def _qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    ], axis=-1)


def _qmul_conj_left(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    # a^dag * b
    a0, a1, a2, a3 = a[..., 0], -a[..., 1], -a[..., 2], -a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    ], axis=-1)


def _qmul_conj_right(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    # a * b^dag
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], -b[..., 1], -b[..., 2], -b[..., 3]
    return np.stack([
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    ], axis=-1)


def _build_hk_lookup(beta_eff: float, n_grid: int = 4096, j_max: int = 32) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Uniform-in-cos(theta) lookup table on [-1, 1] (zero arccos calls in MC loop!)."""
    c_grid = np.linspace(-1.0, 1.0, n_grid, dtype=np.float64)
    th = np.arccos(c_grid)
    two_j = np.arange(0, 2 * j_max + 1, dtype=np.int64)
    js = two_j / 2.0
    ds = two_j + 1.0
    cas = js * (js + 1.0)
    chi = np.empty((len(ds), n_grid), dtype=np.float64)
    sin_th = np.sin(th[1:-1])
    chi[:, 1:-1] = np.sin(ds[:, None] * th[None, 1:-1]) / sin_th[None, :]
    chi[:, 0] = ds * np.where((two_j & 1) == 0, 1.0, -1.0)  # c = -1 => theta = pi
    chi[:, -1] = ds                                           # c = +1 => theta = 0

    u = np.exp(-2.0 * cas / beta_eff)
    inv_b2 = 1.0 / (beta_eff ** 2)
    inv_b3 = 1.0 / (beta_eff ** 3)
    a_j = 2.0 * cas * inv_b2
    b_j = -4.0 * cas * inv_b3
    W = np.maximum((ds * u) @ chi, 1e-300)
    dW = (ds * u * a_j) @ chi
    d2W = (ds * u * (a_j ** 2 + b_j)) @ chi
    logw = np.log(W) - 1.5 * math.log(beta_eff)
    dlogw = (dW / W) - 1.5 / beta_eff
    d2logw = (d2W / W) - (dW / W) ** 2 + 1.5 / (beta_eff ** 2)
    return logw, dlogw, d2logw


def _eval_table(c: np.ndarray, tab: np.ndarray) -> np.ndarray:
    """Fast linear interpolation on uniform c = cos(theta) in [-1, 1] (zero arccos)."""
    n_m1 = len(tab) - 1
    u = np.clip((c + 1.0) * (0.5 * n_m1), 0.0, float(n_m1 - 1e-12))
    i0 = u.astype(np.int64)
    return tab[i0] + (u - i0) * (tab[i0 + 1] - tab[i0])


def verify_hk_derivatives() -> Dict[str, float]:
    """Finite-difference verification of analytic Heat-Kernel dlogw/db and d2logw/db2."""
    max_d1 = 0.0
    max_d2 = 0.0
    for b in [0.4, 1.2, 2.2, 3.5]:
        h = 1e-4 * b
        lw0, dl1, dl2 = _build_hk_lookup(b, n_grid=256, j_max=32)
        lwp, _, _ = _build_hk_lookup(b + h, n_grid=256, j_max=32)
        lwm, _, _ = _build_hk_lookup(b - h, n_grid=256, j_max=32)
        fd1 = (lwp - lwm) / (2.0 * h)
        fd2 = (lwp - 2.0 * lw0 + lwm) / (h * h)
        max_d1 = max(max_d1, float(np.max(np.abs(dl1 - fd1) / np.maximum(np.abs(fd1), 1.0))))
        max_d2 = max(max_d2, float(np.max(np.abs(dl2 - fd2) / np.maximum(np.abs(fd2), 1.0))))
    return {"max_rel_err_d1": max_d1, "max_rel_err_d2": max_d2}


def run_4d_mc_point(
    action_name: str,
    beta_eff: float,
    lat: Dict[str, np.ndarray],
    seed: int,
    n_therm: int = 220,
    n_meas: int = 640,
    n_blocks: int = 8,
    n_hits: int = 2,
) -> Dict[str, float]:
    """
    Vectorized pure-NumPy 4D 4^4 checkerboard Metropolis MC diagnostic.
    Clearly labeled as a numerical MC diagnostic (NOT a rigorous zero-MC bound).
    """
    rng = np.random.default_rng(seed)
    N = int(lat["N"])
    N_p = int(lat["N_p"])
    link_ids = lat["link_ids"]
    staple_links = lat["staple_links"]
    plaq_links = lat["plaq_links"]
    n_sub = link_ids.shape[2]

    # Cold start for weak coupling, hot start for strong coupling (or cold start equilibrated cleanly)
    U = np.zeros((4 * N, 4), dtype=np.float64)
    if beta_eff < 1.8:
        g = rng.normal(size=(4 * N, 4))
        U = g / np.linalg.norm(g, axis=1, keepdims=True)
    else:
        U[:, 0] = 1.0

    # Precompute HK table if needed
    if action_name == "heat_kernel":
        hk_logw, hk_dlogw, hk_d2logw = _build_hk_lookup(beta_eff, n_grid=2048, j_max=32)

        def logw_fn(c: np.ndarray) -> np.ndarray:
            return _eval_table(c, hk_logw)
    elif action_name == "wilson":
        def logw_fn(c: np.ndarray) -> np.ndarray:
            return beta_eff * c
    elif action_name == "neg_adj":
        inv_stiff = beta_eff / NEG_A_STIFF_FACTOR

        def logw_fn(c: np.ndarray) -> np.ndarray:
            return inv_stiff * (c - 0.05 * (4.0 * c * c - 1.0))
    else:
        raise ValueError(action_name)

    # Adaptive proposal angle tuned toward ~45-55% acceptance
    eps = min(math.pi, 2.3 / max(math.sqrt(beta_eff), 0.7))

    def sweep(step_eps: float) -> float:
        acc_tot = 0
        for mu in range(4):
            for p_i in range(2):
                ids = link_ids[mu, p_i]
                sl = staple_links[mu, p_i]  # (n_sub, 6, 3)
                # Compute 6 staples at once: fwd (0,2,4) and bwd (1,3,5)
                s_fwd = _qmul_conj_right(
                    _qmul(U[sl[:, 0::2, 0]], U[sl[:, 0::2, 1]]),
                    U[sl[:, 0::2, 2]],
                )
                s_bwd = _qmul(
                    _qmul_conj_left(U[sl[:, 1::2, 0]], U[sl[:, 1::2, 1]]),
                    U[sl[:, 1::2, 2]],
                )
                U_old = U[ids]
                if action_name == "wilson":
                    # Pre-sum 6 staples once per link for fast exact 2-hit Metropolis
                    st_sum = np.sum(s_fwd, axis=1) + np.sum(s_bwd, axis=1)
                    c_old_s = np.sum(U_old * st_sum, axis=-1)
                    for _hit in range(n_hits):
                        v = rng.normal(size=(n_sub, 3))
                        v /= np.linalg.norm(v, axis=1, keepdims=True)
                        ang = rng.uniform(0.0, step_eps, size=n_sub)
                        R = np.empty((n_sub, 4), dtype=np.float64)
                        R[:, 0] = np.cos(ang)
                        R[:, 1:] = np.sin(ang)[:, None] * v
                        U_new = _qmul(R, U_old)
                        c_new_s = np.sum(U_new * st_sum, axis=-1)
                        dlog = beta_eff * (c_new_s - c_old_s)
                        accept = np.log(rng.uniform(size=n_sub)) < dlog
                        U_old[accept] = U_new[accept]
                        c_old_s[accept] = c_new_s[accept]
                        acc_tot += int(np.sum(accept))
                else:
                    c_old = np.concatenate([
                        np.sum(U_old[:, None, :] * s_fwd, axis=-1),
                        np.sum(U_old[:, None, :] * s_bwd, axis=-1),
                    ], axis=1)
                    lw_old = np.sum(logw_fn(c_old), axis=1)
                    for _hit in range(n_hits):
                        v = rng.normal(size=(n_sub, 3))
                        v /= np.linalg.norm(v, axis=1, keepdims=True)
                        ang = rng.uniform(0.0, step_eps, size=n_sub)
                        R = np.empty((n_sub, 4), dtype=np.float64)
                        R[:, 0] = np.cos(ang)
                        R[:, 1:] = np.sin(ang)[:, None] * v
                        U_new = _qmul(R, U_old)
                        c_new = np.concatenate([
                            np.sum(U_new[:, None, :] * s_fwd, axis=-1),
                            np.sum(U_new[:, None, :] * s_bwd, axis=-1),
                        ], axis=1)
                        lw_new = np.sum(logw_fn(c_new), axis=1)
                        dlog = lw_new - lw_old
                        accept = np.log(rng.uniform(size=n_sub)) < dlog
                        U_old[accept] = U_new[accept]
                        lw_old[accept] = lw_new[accept]
                        acc_tot += int(np.sum(accept))
                U[ids] = U_old
        return acc_tot / (4.0 * N * n_hits)

    # Quick acceptance tuning during first 40 thermalization sweeps
    for it in range(n_therm):
        acc = sweep(eps)
        if it < 60 and (it + 1) % 10 == 0:
            if acc > 0.62:
                eps = min(math.pi, eps * 1.25)
            elif acc < 0.35:
                eps = max(0.05, eps * 0.78)
        # Periodically re-unitarize quaternions to kill float drift
        if (it + 1) % 100 == 0:
            U /= np.linalg.norm(U, axis=1, keepdims=True)

    plaq_arr = np.empty(n_meas, dtype=np.float64)
    dl_arr = np.empty(n_meas, dtype=np.float64)
    d2l_arr = np.empty(n_meas, dtype=np.float64)
    sf1_arr = np.empty(n_meas, dtype=np.float64)
    sf2_arr = np.empty(n_meas, dtype=np.float64)
    cos_cut_1 = math.cos(0.5 * EPS_F_WB16)
    cos_cut_2 = math.cos(0.5 * EPS_F_WB18)
    acc_meas = 0.0

    for m in range(n_meas):
        acc_meas += sweep(eps)
        if (m + 1) % 200 == 0:
            U /= np.linalg.norm(U, axis=1, keepdims=True)
        # Compute all 1536 plaquette cosines
        P_ab = _qmul(U[plaq_links[:, 0]], U[plaq_links[:, 1]])
        P_cd = _qmul(U[plaq_links[:, 3]], U[plaq_links[:, 2]])
        c_p = np.sum(P_ab * P_cd, axis=-1)
        plaq_arr[m] = float(np.mean(c_p))
        sf1_arr[m] = float(np.mean(c_p > cos_cut_1))
        sf2_arr[m] = float(np.mean(c_p > cos_cut_2))
        if action_name == "wilson":
            dl_arr[m] = plaq_arr[m]
            d2l_arr[m] = 0.0
        elif action_name == "neg_adj":
            dl_arr[m] = float(np.mean((c_p - 0.05 * (4.0 * c_p * c_p - 1.0)) / NEG_A_STIFF_FACTOR))
            d2l_arr[m] = 0.0
        else:
            dl_arr[m] = float(np.mean(_eval_table(c_p, hk_dlogw)))
            d2l_arr[m] = float(np.mean(_eval_table(c_p, hk_d2logw)))

    def _mean_se(arr: np.ndarray) -> Tuple[float, float]:
        blk = arr.reshape(n_blocks, -1).mean(axis=1)
        return float(arr.mean()), float(blk.std(ddof=1) / math.sqrt(n_blocks))

    def _cv_jk(dl_v: np.ndarray, d2l_v: np.ndarray) -> Tuple[float, float]:
        cv_full = (beta_eff ** 2) * N_p * float(np.var(dl_v)) + (beta_eff ** 2) * float(np.mean(d2l_v))
        blk_sz = len(dl_v) // n_blocks
        jks = []
        for b in range(n_blocks):
            mask = np.ones(len(dl_v), dtype=bool)
            mask[b * blk_sz : (b + 1) * blk_sz] = False
            jks.append(
                (beta_eff ** 2) * N_p * float(np.var(dl_v[mask]))
                + (beta_eff ** 2) * float(np.mean(d2l_v[mask]))
            )
        jks_a = np.array(jks)
        se = float(math.sqrt((n_blocks - 1) / n_blocks * np.sum((jks_a - jks_a.mean()) ** 2)))
        return cv_full, se

    p_mean, p_se = _mean_se(plaq_arr)
    sf1_mean, sf1_se = _mean_se(sf1_arr)
    sf2_mean, sf2_se = _mean_se(sf2_arr)
    cv_S, cv_S_se = _cv_jk(dl_arr, d2l_arr)
    cv_P, cv_P_se = _cv_jk(plaq_arr, np.zeros_like(plaq_arr))

    return {
        "beta_eff": beta_eff,
        "plaq_mean": p_mean,
        "plaq_se": p_se,
        "cv_S": cv_S,
        "cv_S_se": cv_S_se,
        "cv_P": cv_P,
        "cv_P_se": cv_P_se,
        "sf_12885": sf1_mean,
        "sf_12885_se": sf1_se,
        "sf_00438": sf2_mean,
        "sf_00438_se": sf2_se,
        "accept_rate": acc_meas / n_meas,
        "eps_prop": eps,
    }


def _summarize_peak(rows: List[Dict[str, float]], key: str) -> Dict[str, float]:
    bs = np.array([r["beta_eff"] for r in rows])
    ys = np.array([r[key] for r in rows])
    idx = int(np.argmax(ys))
    ymax = float(ys[idx])
    bpeak = float(bs[idx])
    # FWHM above asymptotic Gaussian baseline 0.75 (clamped safely)
    base = 0.75 if ymax > 0.85 else float(np.min(ys))
    half = base + 0.5 * (ymax - base)
    # Left crossing
    b_lo = float(bs[0])
    for i in range(idx, 0, -1):
        if ys[i - 1] <= half <= ys[i]:
            t = (half - ys[i - 1]) / max(ys[i] - ys[i - 1], 1e-12)
            b_lo = float(bs[i - 1] + t * (bs[i] - bs[i - 1]))
            break
    # Right crossing
    b_hi = float(bs[-1])
    for i in range(idx, len(bs) - 1):
        if ys[i + 1] <= half <= ys[i]:
            t = (half - ys[i + 1]) / max(ys[i] - ys[i + 1], 1e-12)
            b_hi = float(bs[i + 1] + t * (bs[i] - bs[i + 1]))
            break
    return {
        "max_value": ymax,
        "beta_eff_at_peak": bpeak,
        "fwhm_above_baseline": float(b_hi - b_lo),
        "baseline_used": base,
        "half_level": half,
        "beta_fwhm_lo": b_lo,
        "beta_fwhm_hi": b_hi,
        "right_edge_truncated": bool(ys[-1] > half),
    }


def _find_matched_beta_u12(action_name: str, u_target: float, q: Dict[str, np.ndarray]) -> float:
    lo, hi = 0.01, 4.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        _, u, _, _, _ = action_logw_and_chars(action_name, mid, q)
        if float(u[1]) < u_target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def _find_matched_beta_plaq1p(action_name: str, p_target: float, q: Dict[str, np.ndarray]) -> float:
    lo, hi = 0.01, 6.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        r = exact_1p_and_q3_eval(action_name, mid, q)
        if r["plaq_1p"] < p_target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def run_part_b(q_main: Dict[str, np.ndarray]) -> Dict[str, object]:
    actions = ["wilson", "heat_kernel", "neg_adj"]
    # Dense exact 1p & Q3 grid
    b_exact = np.round(np.linspace(0.4, 3.5, 63), 4)
    exact_data: Dict[str, List[Dict[str, float]]] = {a: [] for a in actions}
    max_q3_id_err = 0.0
    for a in actions:
        for b in b_exact:
            row = exact_1p_and_q3_eval(a, float(b), q_main)
            exact_data[a].append(row)
            max_q3_id_err = max(max_q3_id_err, row["q3_wilson_identity_err"])

    # Matched WB 26 u_{1/2} contraction points
    wb_targets = [
        ("WB26_uniform_record", WB26_BETA_CERT_UNIF),
        ("WB26_overall_record", WB26_BETA_CERT_OVERALL),
        ("TomboulisYaffe_Z2_ref", TY_BETA_Z2),
    ]
    u12_bridge = []
    for label, b_w in wb_targets:
        u_t = wilson_u12_scalar(b_w)
        b_iv = wilson_beta_from_u12_iv_check(u_t)
        b_hk = _find_matched_beta_u12("heat_kernel", u_t, q_main)
        b_na = _find_matched_beta_u12("neg_adj", u_t, q_main)
        r_w = exact_1p_and_q3_eval("wilson", b_w, q_main)
        r_hk = exact_1p_and_q3_eval("heat_kernel", b_hk, q_main)
        r_na = exact_1p_and_q3_eval("neg_adj", b_na, q_main)
        u12_bridge.append({
            "label": label,
            "beta_wilson": b_w,
            "beta_wilson_iv_bracket": b_iv,
            "u_half_target": u_t,
            "sigma_sc_neg_ln_u_half": -math.log(u_t),
            "beta_eff_hk_matched": b_hk,
            "beta_eff_neg_adj_matched": b_na,
            "sf_12885_1p_wilson": r_w["sf_12885_1p"],
            "sf_12885_1p_hk": r_hk["sf_12885_1p"],
            "sf_12885_1p_neg_adj": r_na["sf_12885_1p"],
            "q3_nontriv_frac_wilson": r_w["q3_nontriv_char_frac"],
            "q3_nontriv_frac_hk": r_hk["q3_nontriv_char_frac"],
            "q3_nontriv_frac_neg_adj": r_na["q3_nontriv_char_frac"],
        })

    # <P>_1p-matched small-field comparison at selected Wilson beta_eff values
    plaq_matched = []
    for b_w in [0.4, 1.0, 2.0, 2.25, 2.5, 3.0]:
        rw = exact_1p_and_q3_eval("wilson", b_w, q_main)
        pt = rw["plaq_1p"]
        b_hk = _find_matched_beta_plaq1p("heat_kernel", pt, q_main)
        b_na = _find_matched_beta_plaq1p("neg_adj", pt, q_main)
        rhk = exact_1p_and_q3_eval("heat_kernel", b_hk, q_main)
        rna = exact_1p_and_q3_eval("neg_adj", b_na, q_main)
        plaq_matched.append({
            "beta_wilson": b_w,
            "plaq_1p_target": pt,
            "beta_eff_hk_matched": b_hk,
            "beta_eff_neg_adj_matched": b_na,
            "sf_12885_1p_wilson": rw["sf_12885_1p"],
            "sf_12885_1p_hk": rhk["sf_12885_1p"],
            "sf_12885_1p_neg_adj": rna["sf_12885_1p"],
            "sf_00438_1p_wilson": rw["sf_00438_1p"],
            "sf_00438_1p_hk": rhk["sf_00438_1p"],
            "sf_00438_1p_neg_adj": rna["sf_00438_1p"],
        })

    # 4D 4^4 lattice vectorized Metropolis MC diagnostic across beta_eff in [0.4, 3.5]
    hk_deriv_check = verify_hk_derivatives()
    b_mc = [0.4, 0.85, 1.3, 1.65, 1.9, 2.05, 2.15, 2.2, 2.25, 2.35, 2.5, 2.75, 3.05, 3.5]
    lat4 = _build_4d_lattice_tables(L=4)
    mc_data: Dict[str, List[Dict[str, float]]] = {a: [] for a in actions}
    for a_i, a in enumerate(actions):
        for b_i, b in enumerate(b_mc):
            seed = 32000 + a_i * 100 + b_i
            row = run_4d_mc_point(
                a, float(b), lat4, seed=seed, n_therm=180, n_meas=480, n_blocks=8, n_hits=1
            )
            mc_data[a].append(row)

    # Summarize crossover peaks & OS-RP audit
    rp_audit = {}
    peaks = {}
    for a in actions:
        min_u_all = min(r["min_u_j_val"] for r in exact_data[a])
        worst_row = min(exact_data[a], key=lambda r: r["min_u_j_val"])
        rp_audit[a] = {
            "os_site_plane_rp": True,
            "os_bond_midpoint_rp_char_pos": bool(min_u_all >= -1e-14),
            "min_u_j_across_scan": min_u_all,
            "beta_eff_of_min_u_j": worst_row["beta_eff"],
            "irrep_j_of_min_u_j": worst_row["min_u_j_irrep"],
            "max_neg_count_across_scan": max(r["n_neg_u_j"] for r in exact_data[a]),
        }
        peaks[a] = {
            "mc_4d_cv_S": _summarize_peak(mc_data[a], "cv_S"),
            "mc_4d_cv_P": _summarize_peak(mc_data[a], "cv_P"),
            "exact_q3_cv_S": _summarize_peak(exact_data[a], "cv_S_q3"),
        }

    return {
        "q3_wilson_derivative_identity_max_err": max_q3_id_err,
        "hk_derivative_fd_check": hk_deriv_check,
        "os_rp_audit": rp_audit,
        "crossover_peaks": peaks,
        "wb26_u12_contraction_bridge": u12_bridge,
        "plaq_1p_matched_small_field": plaq_matched,
        "exact_1p_q3_scan": exact_data,
        "mc_4d_4pow4_diagnostic": {
            "note": (
                "Pure-NumPy vectorized checkerboard Metropolis MC diagnostic on 4D 4^4 "
                "(n_therm=180, n_meas=480, n_hits=1, 8 jackknife/block bins; cold start for "
                "beta_eff>=1.8, hot start for beta_eff<1.8). NOT a zero-MC rigorous bound."
            ),
            "beta_eff_grid": b_mc,
            "data": mc_data,
        },
    }


# =============================================================================
# 4-Panel Publication-Quality Figure
# =============================================================================
def make_figure(part_a: Dict[str, object], part_b: Dict[str, object], out_path: Path) -> None:
    plt.rcParams.update({
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.titleweight": "bold",
        "axes.labelsize": 9.5,
        "legend.fontsize": 7.8,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
    })

    fig, axes = plt.subplots(2, 2, figsize=(15.0, 10.4), dpi=180)
    ax_a, ax_b, ax_c, ax_d = axes.flat

    c_w = "#1f5aa6"    # Pure Wilson blue
    c_hk = "#1b8a5a"   # Heat-Kernel emerald
    c_na = "#c0392b"   # Negative-beta_A crimson
    c_sym = "#8e44ad"  # Tomboulis symmetric purple
    c_gray = "#555555"

    # ---- Panel (a): 4D Character-Space Downward Box RG ----
    trajs = part_a["trajectories"]
    for b0, alpha in [(2.0, 0.55), (2.5, 0.72), (3.0, 0.85), (3.5, 0.92), (4.0, 1.0)]:
        tr_w = trajs[f"wilson__mk_bm_dec_4d__b{b0:.1f}"]["trajectory"]
        ks_w = [r["k"] for r in tr_w if r["k"] <= 16]
        bu_w = [r["beta_u12"] for r in tr_w if r["k"] <= 16]
        ax_a.plot(
            ks_w, bu_w, "-o", color=c_w, alpha=alpha, lw=1.6, ms=3.5,
            label="Wilson 4D MK (BM→Dec)" if b0 == 4.0 else None,
        )

        if b0 in (2.5, 4.0):
            tr_hk = trajs[f"heat_kernel__mk_bm_dec_4d__b{b0:.1f}"]["trajectory"]
            ks_h = [r["k"] for r in tr_hk if r["k"] <= 16]
            bu_h = [r["beta_u12"] for r in tr_hk if r["k"] <= 16]
            ax_a.plot(
                ks_h, bu_h, "--s", color=c_hk, alpha=alpha, lw=1.4, ms=3.2,
                label="HK 4D MK (BM→Dec)" if b0 == 4.0 else None,
            )

            tr_sy = trajs[f"wilson__tomboulis_sym_4d__b{b0:.1f}"]["trajectory"]
            ks_s = [r["k"] for r in tr_sy if r["k"] <= 16]
            bu_s = [r["beta_u12"] for r in tr_sy if r["k"] <= 16]
            ax_a.plot(
                ks_s, bu_s, ":^", color=c_sym, alpha=alpha, lw=1.4, ms=3.3,
                label="Tomboulis sym ($w^2$→Dec→$^2$)" if b0 == 4.0 else None,
            )

    # 1-loop reference from beta_0 = 4.0
    k_ref = np.arange(0, 15)
    b_ref = 4.0 - EXACT_1LOOP_DELTA_BETA * k_ref
    mask_ref = b_ref >= 0.0
    ax_a.plot(
        k_ref[mask_ref], b_ref[mask_ref], "-.", color=c_gray, lw=1.4,
        label=f"1-loop AF slope ($-{EXACT_1LOOP_DELTA_BETA:.4f}$/step)",
    )
    ax_a.axhline(WB26_BETA_CERT_OVERALL, color="#d35400", ls="--", lw=1.5,
                 label=f"WB 26 certified $\\beta \\leq {WB26_BETA_CERT_OVERALL}$")
    ax_a.axhspan(0.0, WB26_BETA_CERT_OVERALL, color="#f39c12", alpha=0.10)
    ax_a.set_xlim(-0.3, 16.3)
    ax_a.set_ylim(0.0, 4.75)
    ax_a.set_xlabel("Scale-doubling step $k$ ($b = 2$)")
    ax_a.set_ylabel("Wilson-matched coupling $\\beta_{u_{1/2}}(k)$")
    ax_a.set_title("(a) 4D $SU(2)$ Character-Space Downward RG ($\\beta_0 \\in [2.0, 4.0]$)")
    ax_a.legend(loc="upper right", frameon=True, framealpha=0.92)
    ax_a.text(
        0.02, 0.14,
        "Note: Wilson MK step 1 boosts $\\beta$ ($\\Delta\\beta \\to -3/8$);\n"
        "MK is diagnostic, NOT a rigorous bound (WB 25).",
        transform=ax_a.transAxes, fontsize=7.6, color="#333333",
        bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#cccccc", alpha=0.9),
    )

    # ---- Panel (b): Non-Wilson Residual & MK vs. 1-Loop Shift Gap ----
    tr_w35 = trajs["wilson__mk_bm_dec_4d__b3.5"]["trajectory"]
    tr_w25 = trajs["wilson__mk_bm_dec_4d__b2.5"]["trajectory"]
    k35 = [r["k"] for r in tr_w35 if 1 <= r["k"] <= 14]
    da35 = [max(r["delta_adj"], 1e-12) for r in tr_w35 if 1 <= r["k"] <= 14]
    dp35 = [max(r["delta_poly"], 1e-12) for r in tr_w35 if 1 <= r["k"] <= 14]
    k25 = [r["k"] for r in tr_w25 if 1 <= r["k"] <= 11]
    dp25 = [max(r["delta_poly"], 1e-12) for r in tr_w25 if 1 <= r["k"] <= 11]
    ba35 = [r["beta_A_over_beta_F"] for r in tr_w35 if 1 <= r["k"] <= 14]

    ax_b.semilogy(k35, da35, "-o", color=c_na, lw=1.7, ms=4.0,
                  label="$\\delta_{\\mathrm{adj}} = |u_1/u_{1/2}^4 - 1|$ ($\\beta_0=3.5$)")
    ax_b.semilogy(k35, dp35, "-s", color=c_w, lw=1.7, ms=3.8,
                  label="$\\delta_{\\mathrm{poly}}$ $L^2$ tail $j \\geq 3/2$ ($\\beta_0=3.5$)")
    ax_b.semilogy(k25, dp25, "--s", color=c_w, alpha=0.65, lw=1.3, ms=3.2,
                  label="$\\delta_{\\mathrm{poly}}$ ($\\beta_0=2.5$)")
    ax_b.set_xlim(0.7, 14.3)
    ax_b.set_ylim(1e-5, 5e3)
    ax_b.set_xlabel("Scale-doubling step $k$")
    ax_b.set_ylabel("Non-Wilson residual (log scale)")
    ax_b.set_title("(b) Adjoint/Higher-Rep Residual & MK vs. 1-Loop Shift")

    ax_b2 = ax_b.twinx()
    ax_b2.plot(k35, ba35, ":^", color=c_hk, lw=1.5, ms=3.5, label="$\\beta_A/\\beta_F$ ($\\beta_0=3.5$)")
    ax_b2.set_ylabel("Projected $\\beta_A / \\beta_F$", color=c_hk)
    ax_b2.tick_params(axis="y", labelcolor=c_hk)
    ax_b2.set_ylim(-0.22, 0.06)
    ax_b2.axhline(0.0, color=c_hk, ls=":", lw=0.8, alpha=0.5)
    ax_b2.grid(False)

    h1, l1 = ax_b.get_legend_handles_labels()
    h2, l2 = ax_b2.get_legend_handles_labels()
    ax_b.legend(h1 + h2, l1 + l2, loc="lower left", frameon=True, framealpha=0.92, fontsize=7.4)

    # Inset: Asymptotic step-1 Delta_beta bar comparison (cleanly in empty upper-left!)
    ins = ax_b.inset_axes([0.09, 0.56, 0.39, 0.36])
    labels_i = ["1-loop\nAF", "HK-MK\nlimit", "W-MK\nstep 1"]
    vals_i = [EXACT_1LOOP_DELTA_BETA, MK_HK_LIMIT_DELTA_BETA, MK_W_STEP1_LIMIT_DELTA_BETA]
    cols_i = [c_gray, c_hk, c_w]
    xs_i = np.arange(len(labels_i), dtype=np.float64)
    bars = ins.bar(xs_i, vals_i, color=cols_i, width=0.62, edgecolor="#222222", lw=0.6)
    ins.set_xticks(xs_i)
    ins.set_xticklabels(labels_i, fontsize=6.9)
    ins.axhline(0.0, color="#222222", lw=0.8)
    ins.set_ylim(-0.56, 0.43)
    ins.set_title("Asympt. $\\Delta\\beta$/step", fontsize=7.8, pad=3)
    ins.tick_params(labelsize=7.0)
    ins.grid(axis="y", alpha=0.25)
    for bar, v in zip(bars, vals_i):
        va = "bottom" if v >= 0 else "top"
        off = 0.02 if v >= 0 else -0.025
        ins.text(bar.get_x() + bar.get_width() / 2, v + off, f"{v:+.3f}",
                 ha="center", va=va, fontsize=6.8, fontweight="bold")

    # ---- Panel (c): 4D 4^4 Crossover Plaquette Susceptibility C_V^(P) vs. Exact 1p ----
    mc = part_b["mc_4d_4pow4_diagnostic"]["data"]
    ex = part_b["exact_1p_q3_scan"]
    meta_a = [
        ("wilson", "Pure Wilson ($\\beta_A=0$)", c_w, "o"),
        ("heat_kernel", "OS-RP Heat-Kernel", c_hk, "s"),
        ("neg_adj", "Neg-$\\beta_A$ ($-0.15\\beta_F$, site-RP only)", c_na, "^"),
    ]
    for a, lab, col, mk in meta_a:
        bs_m = [r["beta_eff"] for r in mc[a]]
        cv_m = [r["cv_P"] for r in mc[a]]
        se_m = [r["cv_P_se"] for r in mc[a]]
        ax_c.errorbar(bs_m, cv_m, yerr=se_m, fmt=f"-{mk}", color=col, lw=1.7, ms=4.2,
                      capsize=2.2, label=f"4D $4^4$ MC: {lab}")
        bs_e = [r["beta_eff"] for r in ex[a]]
        cv_1p = [r["cv_P_1p"] for r in ex[a]]
        ax_c.plot(bs_e, cv_1p, "--", color=col, alpha=0.55, lw=1.2,
                  label="Exact 1-plaq. $C_V^{(P)}$ (dashed)" if a == "wilson" else None)

    ax_c.axhline(0.75, color=c_gray, ls=":", lw=1.3, label="Wilson Gaussian $3/4$")
    ax_c.set_xlim(0.35, 3.55)
    ax_c.set_ylim(0.0, 2.50)
    ax_c.set_xlabel("Matched weak-coupling stiffness $\\beta_{\\mathrm{eff}} = \\beta_F + \\frac{8}{3}\\beta_A$")
    ax_c.set_ylabel("Plaquette susceptibility $C_V^{(P)} = \\beta_{\\mathrm{eff}}^2 N_p\\,\\mathrm{Var}(\\bar{P})$")
    ax_c.set_title("(c) 4D $4^4$ Bhanot–Creutz Crossover Peak ($C_V^{(P)}$) vs. Exact 1-Plaq.")
    ax_c.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.4)

    pk_w = part_b["crossover_peaks"]["wilson"]["mc_4d_cv_P"]
    pk_h = part_b["crossover_peaks"]["heat_kernel"]["mc_4d_cv_P"]
    pk_n = part_b["crossover_peaks"]["neg_adj"]["mc_4d_cv_P"]
    ax_c.text(
        0.98, 0.96,
        f"4D $4^4$ $C_V^{{(P),\\max}}$ (norm-free):\n"
        f"  Wilson: {pk_w['max_value']:.2f} @ $\\beta={pk_w['beta_eff_at_peak']:.2f}$\n"
        f"  HK:     {pk_h['max_value']:.2f} @ $\\beta={pk_h['beta_eff_at_peak']:.2f}$\n"
        f"  Neg-$\\beta_A$: {pk_n['max_value']:.2f} @ $\\beta={pk_n['beta_eff_at_peak']:.2f}$",
        transform=ax_c.transAxes, ha="right", va="top", fontsize=7.4,
        bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#cccccc", alpha=0.92),
    )

    # ---- Panel (d): Small-Field Fractions & WB 26 u_{1/2} Bridge ----
    for a, lab, col, mk in meta_a:
        bs_m = [r["beta_eff"] for r in mc[a]]
        s1_m = [r["sf_12885"] for r in mc[a]]
        s2_m = [r["sf_00438"] for r in mc[a]]
        ax_d.plot(bs_m, s1_m, f"-{mk}", color=col, lw=1.6, ms=3.8,
                  label=f"{lab.split(' (')[0]} $|F_p|<1.2885$")
        ax_d.plot(bs_m, s2_m, f"--{mk}", color=col, alpha=0.65, lw=1.1, ms=2.8,
                  label="$|F_p|<0.0438$ (dashed)" if a == "wilson" else None)

    # Mark WB 26 u_{1/2}(0.4035) matched beta_eff points on x-axis
    br04 = [r for r in part_b["wb26_u12_contraction_bridge"] if r["label"] == "WB26_overall_record"][0]
    for b_pt, col, txt, yoff in [
        (br04["beta_eff_neg_adj_matched"], c_na, f"NA: {br04['beta_eff_neg_adj_matched']:.2f}", 0.50),
        (br04["beta_wilson"], c_w, f"W: {br04['beta_wilson']:.2f}", 0.60),
        (br04["beta_eff_hk_matched"], c_hk, f"HK: {br04['beta_eff_hk_matched']:.2f}", 0.70),
    ]:
        ax_d.axvline(b_pt, color=col, ls=":", lw=1.25, alpha=0.78)
        ax_d.text(b_pt + 0.03, yoff, txt, color=col, fontsize=7.2, fontweight="bold",
                  bbox=dict(boxstyle="round,pad=0.14", fc="white", ec=col, lw=0.5, alpha=0.88))

    ax_d.set_xlim(0.20, 3.55)
    ax_d.set_ylim(-0.02, 1.03)
    ax_d.set_xlabel("Matched weak-coupling stiffness $\\beta_{\\mathrm{eff}}$")
    ax_d.set_ylabel("4D $4^4$ small-field plaquette fraction")
    ax_d.set_title("(d) Small-Field Fractions & WB 26 $u_{1/2}(0.4035)$ Match")
    ax_d.legend(loc="lower right", bbox_to_anchor=(0.99, 0.08), frameon=True,
                framealpha=0.92, fontsize=7.3)
    ax_d.text(
        0.02, 0.96,
        f"Dotted verticals match $u_{{1/2}} = {br04['u_half_target']:.4f}$\n"
        f"(WB 26 $\\beta=0.4035$)",
        transform=ax_d.transAxes, va="top", fontsize=7.3, color="#333333",
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#cccccc", alpha=0.9),
    )

    fig.suptitle(
        "YM Wall-Breaker 32: 4D $SU(2)$ Character-Space Downward Box RG & Heat-Kernel vs. Wilson Crossover Bridge",
        fontsize=12.5, fontweight="bold", y=0.985,
    )
    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.962])
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=180)
    plt.close(fig)


# =============================================================================
# Main Entrypoint
# =============================================================================
def main() -> None:
    t0 = time.perf_counter()
    q_main = build_su2_quad(j_max=J_MAX_MAIN, n_quad=N_QUAD_MAIN)
    q_audit = build_su2_quad(j_max=J_MAX_AUDIT, n_quad=N_QUAD_AUDIT)

    print("[WB32] Running Part A: Exact Peter-Weyl SU(2) Character-Space Downward Box RG...")
    part_a = run_part_a(q_main, q_audit)
    bv = part_a["bessel_verification"]
    print(
        f"  Bessel power series check: vs Miller={bv['max_rel_err_series_vs_miller']:.2e}, "
        f"abs u_j vs S^3 quad={bv['max_abs_err_u_j_vs_quad']:.2e}, "
        f"abs c_j/c_0={bv['max_abs_err_c_j_over_c0_vs_quad']:.2e}, "
        f"sig rel c_j={bv['max_rel_err_c_j_sig_vs_quad']:.2e} "
        f"(u_j pass<1e-14: {bv['passed_u_j_abs_1e_14']})"
    )
    ta = part_a["truncation_audit_j16_vs_j32_at_b4"]
    print(
        f"  Truncation audit j_max=16 vs 32 at beta_0=4.0: "
        f"max |du_1/2|={ta['max_abs_diff_u_half']:.2e}, max |dbeta_F|={ta['max_abs_diff_beta_F']:.2e}"
    )

    print("[WB32] Running Part B: Wilson vs. OS-RP Heat-Kernel vs. Negative-beta_A Bridge...")
    part_b = run_part_b(q_main)
    print(f"  Q_3 Wilson derivative identity max err: {part_b['q3_wilson_derivative_identity_max_err']:.2e}")

    print(f"[WB32] Saving 4-panel figure to {FIG_OUT.name}...")
    make_figure(part_a, part_b, FIG_OUT)

    runtime_s = time.perf_counter() - t0
    results = {
        "experiment": "ym_wallbreaker32_certified_character_box_rg_and_heat_kernel_bridge",
        "pure_numpy_matplotlib_only": True,
        "zero_scipy": True,
        "runtime_seconds": runtime_s,
        "conventions": {
            "group": "SU(2)",
            "haar_measure": "(2/pi) sin^2(theta) dtheta on [0, pi]",
            "characters": "chi_j(theta) = sin((2j+1) theta) / sin(theta), d_j = 2j+1",
            "wilson_action": "S_p = -(beta/2) chi_{1/2}(U_p) = -beta cos(theta_p)",
            "heat_kernel_weight": "w_HK(U_p) = sum_j (2j+1) exp(-2 j(j+1) / beta_HK) chi_j(U_p)",
            "neg_adj_action": "S_p = -(beta_F/2) chi_{1/2}(U_p) - (beta_A/3) chi_1(U_p), beta_A = -0.15 beta_F",
            "stiffness_matching": "beta_eff = beta_F + (8/3) beta_A (= 0.60 beta_F for neg_adj)",
            "field_strength_relation": "|F_p| = 2 theta_p",
            "wb26_beta_cert_overall": WB26_BETA_CERT_OVERALL,
            "wb26_beta_cert_uniform": WB26_BETA_CERT_UNIF,
            "tomboulis_yaffe_z2_beta": TY_BETA_Z2,
            "eps_F_wb16": EPS_F_WB16,
            "eps_F_wb18": EPS_F_WB18,
            "exact_1loop_delta_beta_4d_su2": EXACT_1LOOP_DELTA_BETA,
            "j_max_main": J_MAX_MAIN,
            "j_max_audit": J_MAX_AUDIT,
            "n_quad_main": N_QUAD_MAIN,
            "n_quad_audit": N_QUAD_AUDIT,
        },
        "artifacts": {
            "script": SCRIPT_PATH.name,
            "json": JSON_OUT.name,
            "figure": FIG_OUT.name,
        },
        "part_a_character_box_rg": part_a,
        "part_b_crossover_bridge": part_b,
    }

    JSON_OUT.parent.mkdir(parents=True, exist_ok=True)
    with JSON_OUT.open("w", encoding="utf-8") as f:
        json.dump(results, f, indent=2, allow_nan=False)

    print(f"[WB32] Done in {runtime_s:.2f} s. Wrote {JSON_OUT.name} and {FIG_OUT.name}.")


if __name__ == "__main__":
    main()
