#!/usr/bin/env python3
"""
YM Wall-Breaker 1: EGZ l^1-Concave Linkwise Reflection Coupling & Multiscale
Wilson-Flow / 2^4-Blocked Coarse Langevin on 4D SU(2) vs. 4D U(1).

Attacks Probe 1's O(L^4) global-L^2 Eberle barrier obstruction using:
  1. Exact linkwise reflection-maximal coupling on 4D SU(2) (S^3(sqrt(2)),
     Ric_can = +1.0) paired with exact Majorize-Minimize l^1-concave monotone
     gauge alignment (minimizing sum_l f(r_l) without shattering coalesced links),
     measured in BOTH the broken L^2 RMS metric R_2 AND the true EGZ l^1-concave
     metric rho_f(U, Ut) = (1 / N_l) sum_l f(r_l), f(r) = 1 - exp(-c r), f'' < 0,
     plus exact coalesced link fraction p_coal(tau) = (1/N_l) #{l : r_l < 0.05}.
     Explicitly compares Probe 1's naive linkwise reflection, L^2-aligned linkwise
     reflection, global Eberle reflection, true l^1-aligned EGZ, and sticky-sync EGZ.
  2. Direct volume-independence stress test (L = 3 vs. L = 4) across
     beta in {0.5, 1.0, 1.5, 2.0, 2.3, 2.6} with exact per-link Dobrushin-EGZ
     Ito drift decomposition into:
       (i)   Single-link Ricci + concave Ito term: 4 f''(r_l) + f'(r_l) b_{l,Ric} < 0
       (ii)  Self-action restoring drift:          f'(r_l) b_{l,self}
       (iii) 18-neighbor cross-link interaction:   f'(r_l) b_{l,cross} + coalesced kicks
     identifying the EXACT critical beta_crit^Dob and beta_crit^EGZ where
     uniform-in-volume l^1 contraction breaks.
  3. Multiscale 4D Luscher Wilson gradient flow (exact RK3 Lie-group integrator)
     at beta = 2.3, 2.6 for t_flow in {0.0, 0.05, 0.15, 0.30, 0.50}, measuring:
       (a) Impact on small-perturbation chaotic Lyapunov exponent lambda_max and
           Savvidy negative plaquette Hessian eigenvalue lambda_min (plus bare
           UV noise reheat test);
       (b) Effective coarse-grained Dobrushin-EGZ contraction on flowed fields
           and on gauge-covariant 2^4-blocked coarse links (with exact
           Schwinger-Dyson effective coupling beta_eff^SD).
  4. Mandatory 4D compact U(1) litmus test (Ric = 0, L = 3 vs. L = 4,
     beta in {0.4, 0.8, 1.3, 1.8}) using the identical l^1-aligned EGZ coupling,
     verifying it DOES NOT falsely produce a volume-independent mass gap in the
     massless Coulomb phase (beta = 1.3, 1.8).

Pure numpy + matplotlib only (zero scipy), zero hardcoded home paths, strict JSON.
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT_DIR = Path(__file__).resolve().parent
SQRT2 = math.sqrt(2.0)
INV_SQRT2 = 1.0 / SQRT2

# EGZ concave metric f(r) = 1 - exp(-C_EGZ * r)
C_EGZ = 0.8
EPS_SYNC_PURE = 1e-4
EPS_SYNC_STICKY = 0.60
EPS_COAL = 0.05


# =============================================================================
# 1. EXACT SU(2) ~= S^3(sqrt(2)) QUATERNION ALGEBRA & 4D LATTICE GEOMETRY
# =============================================================================

def q_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Vectorized quaternion product a * b for SU(2) matrices U(q) = q0 I + i q.sigma."""
    out = np.empty_like(a)
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    out[..., 0] = a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3
    out[..., 1] = a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2
    out[..., 2] = a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1
    out[..., 3] = a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0
    return out


def q_mul_dag_b(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Vectorized quaternion product a * b^dag."""
    out = np.empty_like(a)
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    out[..., 0] = a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3
    out[..., 1] = -a0 * b1 + a1 * b0 - a2 * b3 + a3 * b2
    out[..., 2] = -a0 * b2 + a1 * b3 + a2 * b0 - a3 * b1
    out[..., 3] = -a0 * b3 - a1 * b2 + a2 * b1 + a3 * b0
    return out


def q_mul_dag_a(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Vectorized quaternion product a^dag * b."""
    out = np.empty_like(a)
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    out[..., 0] = a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3
    out[..., 1] = a0 * b1 - a1 * b0 - a2 * b3 + a3 * b2
    out[..., 2] = a0 * b2 + a1 * b3 - a2 * b0 - a3 * b1
    out[..., 3] = a0 * b3 - a1 * b2 + a2 * b1 - a3 * b0
    return out


def q_mul_dag_ab(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Vectorized quaternion product a^dag * b^dag."""
    out = np.empty_like(a)
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    out[..., 0] = a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3
    out[..., 1] = -a0 * b1 - a1 * b0 + a2 * b3 - a3 * b2
    out[..., 2] = -a0 * b2 - a1 * b3 - a2 * b0 + a3 * b1
    out[..., 3] = -a0 * b3 + a1 * b2 - a2 * b1 - a3 * b0
    return out


def q_dag(a: np.ndarray) -> np.ndarray:
    """Quaternion conjugate (SU(2) inverse)."""
    out = a.copy()
    out[..., 1:] = -out[..., 1:]
    return out


def q_exp_can(v: np.ndarray) -> np.ndarray:
    """
    Exact Lie/Riemannian exponential map from canonical orthonormal su(2) basis
    E_a = (i / sqrt(2)) sigma_a (<X, Y>_can = -tr(XY), Ric_can = +1.0) to S^3.
    """
    norm = np.linalg.norm(v, axis=-1, keepdims=True)
    half_ang = norm * INV_SQRT2
    c = np.cos(half_ang)
    s_over_n = np.where(
        norm > 1e-10,
        np.sin(half_ang) / np.maximum(norm, 1e-30),
        INV_SQRT2 * (1.0 - (half_ang * half_ang) / 6.0),
    )
    out = np.empty(v.shape[:-1] + (4,), dtype=np.float64)
    out[..., 0:1] = c
    out[..., 1:] = s_over_n * v
    return out


def build_lattice_tables(L: int) -> Dict[str, object]:
    """Precompute neighbor tables and conflict-free site coloring for 4D L^4 torus."""
    V = L ** 4
    fwd = np.empty((4, V), dtype=np.int64)
    bwd = np.empty((4, V), dtype=np.int64)
    n_colors = 2 if (L % 2 == 0) else 3
    colors = np.empty(V, dtype=np.int64)
    for t in range(L):
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    s = ((t * L + x) * L + y) * L + z
                    colors[s] = (t + x + y + z) % n_colors
                    coords = [t, x, y, z]
                    for mu in range(4):
                        cf = coords.copy()
                        cf[mu] = (cf[mu] + 1) % L
                        cb = coords.copy()
                        cb[mu] = (cb[mu] - 1) % L
                        fwd[mu, s] = ((cf[0] * L + cf[1]) * L + cf[2]) * L + cf[3]
                        bwd[mu, s] = ((cb[0] * L + cb[1]) * L + cb[2]) * L + cb[3]
    color_idx = [np.where(colors == c)[0] for c in range(n_colors)]
    return {
        "L": L,
        "V": V,
        "N_links": 4 * V,
        "N_plaqs": 6 * V,
        "fwd": fwd,
        "bwd": bwd,
        "color_idx": color_idx,
    }


def su2_plaq_lmin_exact_scalar(c: float, beta: float) -> float:
    """Exact single-plaquette 12x12 Riemannian Hessian min eigenvalue at P_p = c."""
    s = math.sqrt(max(0.0, 1.0 - c * c))
    J4 = np.ones((4, 4), dtype=np.complex128)
    A4 = np.triu(np.ones((4, 4), dtype=np.complex128), 1) - np.tril(
        np.ones((4, 4), dtype=np.complex128), -1
    )
    B = c * J4 + 1j * s * A4
    e0 = min(float(np.linalg.eigvalsh(B)[0]), min(0.0, 4.0 * c))
    return 0.5 * beta * e0


# =============================================================================
# 2. 4D SU(2) STAPLES, GRADIENTS, ALIGNMENT (L^2 & l^1-CONCAVE) & EGZ COUPLING
# =============================================================================

def su2_staples_and_grad(
    U: np.ndarray, beta: float, fwd: np.ndarray, bwd: np.ndarray
) -> Tuple[np.ndarray, np.ndarray]:
    """Return (W_all, grad_all) where (nabla_l S)_a = (beta/sqrt(2)) (W_l U_l)_a."""
    W_all = np.zeros_like(U)
    for mu in range(4):
        W = np.zeros_like(U[..., mu, :, :])
        fmu = fwd[mu]
        for nu in range(4):
            if nu == mu:
                continue
            fnu = fwd[nu]
            bnu = bwd[nu]
            bnu_fmu = bwd[nu, fmu]
            t1 = q_mul_dag_b(U[..., nu, fmu, :], U[..., mu, fnu, :])
            W += q_mul_dag_b(t1, U[..., nu, :, :])
            t2 = q_mul_dag_ab(U[..., nu, bnu_fmu, :], U[..., mu, bnu, :])
            W += q_mul(t2, U[..., nu, bnu, :])
        W_all[..., mu, :, :] = W
    M_prod = q_mul(W_all, U)
    grad = (beta * INV_SQRT2) * M_prod[..., 1:]
    return W_all, grad


def su2_plaquettes(U: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """Return all 6*V plaquettes P_p = (1/2) tr(U_p) with shape (..., 6*V)."""
    ps = []
    for mu in range(4):
        fmu = fwd[mu]
        for nu in range(mu + 1, 4):
            fnu = fwd[nu]
            p_mat = q_mul(
                q_mul(U[..., mu, :, :], U[..., nu, fmu, :]),
                q_mul_dag_ab(U[..., mu, fnu, :], U[..., nu, :, :]),
            )
            ps.append(p_mat[..., 0])
    return np.concatenate(ps, axis=-1)


def su2_schwinger_dyson_beta_eff(U: np.ndarray, fwd: np.ndarray, bwd: np.ndarray) -> float:
    """
    Exact Schwinger-Dyson estimator for the effective Wilson coupling beta_eff:
      beta_SD = 3 * E[X_l] / E[|W_l|^2 - X_l^2],   X_l = (1/2) tr(W_l U_l).
    """
    W_all, _ = su2_staples_and_grad(U, 1.0, fwd, bwd)
    WU = q_mul(W_all, U)
    X = WU[..., 0]
    Y = np.sum(WU[..., 1:] ** 2, axis=-1)
    denom = float(np.mean(Y))
    if denom <= 1e-12:
        return 0.0
    return float(3.0 * np.mean(X) / denom)


def su2_metro_thermalize(
    U: np.ndarray,
    beta: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    n_sweeps: int = 16,
    n_hits: int = 3,
) -> None:
    """Vectorized multi-color multi-hit Metropolis thermalization for SU(2)."""
    fwd, bwd, color_idx = tbl["fwd"], tbl["bwd"], tbl["color_idx"]
    eps = min(2.4, max(0.35, 1.8 / math.sqrt(max(beta, 0.3))))
    for _ in range(n_sweeps):
        for mu in range(4):
            for sites in color_idx:
                W = np.zeros_like(U[:, mu, sites, :])
                fmu = fwd[mu, sites]
                for nu in range(4):
                    if nu == mu:
                        continue
                    fnu = fwd[nu, sites]
                    bnu = bwd[nu, sites]
                    bnu_fmu = bwd[nu, fmu]
                    t1 = q_mul_dag_b(U[:, nu, fmu, :], U[:, mu, fnu, :])
                    W += q_mul_dag_b(t1, U[:, nu, sites, :])
                    t2 = q_mul_dag_ab(U[:, nu, bnu_fmu, :], U[:, mu, bnu, :])
                    W += q_mul(t2, U[:, nu, bnu, :])
                u = U[:, mu, sites, :]
                wb = q_dag(W)
                old_dot = np.sum(u * wb, axis=-1)
                for _ in range(n_hits):
                    vec = rng.standard_normal(u.shape[:-1] + (3,))
                    vec /= np.maximum(np.linalg.norm(vec, axis=-1, keepdims=True), 1e-15)
                    ang = rng.uniform(0.0, eps, size=u.shape[:-1] + (1,))
                    R = np.concatenate([np.cos(ang), np.sin(ang) * vec], axis=-1)
                    up = q_mul(R, u)
                    up /= np.linalg.norm(up, axis=-1, keepdims=True)
                    new_dot = np.sum(up * wb, axis=-1)
                    dS = -beta * (new_dot - old_dot)
                    acc = (dS <= 0.0) | (rng.random(dS.shape) < np.exp(-np.maximum(dS, 0.0)))
                    u = np.where(acc[..., None], up, u)
                    old_dot = np.where(acc, new_dot, old_dot)
                U[:, mu, sites, :] = u


def su2_gauge_align_l2(
    U: np.ndarray, Ut: np.ndarray, tbl: Dict[str, object], n_sweeps: int = 3
) -> np.ndarray:
    """Standard L^2 Landau/DeTurck relative gauge alignment maximizing sum cos(theta_l)."""
    bwd, color_idx = tbl["bwd"], tbl["color_idx"]
    U_al = U.copy()
    id_q = np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64)
    for _ in range(n_sweeps):
        for sites in color_idx:
            K = np.zeros(U_al.shape[:-3] + (len(sites), 4), dtype=np.float64)
            for mu in range(4):
                K += q_mul_dag_b(U_al[..., mu, sites, :], Ut[..., mu, sites, :])
                bs = bwd[mu, sites]
                K += q_mul_dag_a(U_al[..., mu, bs, :], Ut[..., mu, bs, :])
            g = q_dag(K)
            gn = np.linalg.norm(g, axis=-1, keepdims=True)
            g = np.where(gn > 1e-12, g / np.maximum(gn, 1e-30), id_q)
            gd = q_dag(g)
            for mu in range(4):
                U_al[..., mu, sites, :] = q_mul(g, U_al[..., mu, sites, :])
                bs = bwd[mu, sites]
                U_al[..., mu, bs, :] = q_mul(U_al[..., mu, bs, :], gd)
    U_al /= np.linalg.norm(U_al, axis=-1, keepdims=True)
    return U_al


def su2_gauge_align_l1_egz(
    U: np.ndarray,
    Ut: np.ndarray,
    tbl: Dict[str, object],
    n_sweeps: int = 3,
    c_egz: float = C_EGZ,
    eps_reg: float = 0.025,
) -> np.ndarray:
    """
    Exact Majorize-Minimize l^1-concave gauge alignment minimizing the EGZ metric
      Phi_f[g] = sum_l f(r_l(g . U, Ut)),   f(r) = 1 - exp(-c r).
    Weights each link by w_l = f'(r_l) / max(sin(theta_l), eps_reg) and accepts
    each site update g_x strictly iff local sum_{l in partial x} f(r_l) decreases.
    Preserves coalesced links (r_l ~ 0) AND exact gauge-orbit marginals!
    """
    bwd, color_idx = tbl["bwd"], tbl["color_idx"]
    U_al = U.copy()
    id_q = np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64)
    for _ in range(n_sweeps):
        for sites in color_idx:
            K = np.zeros(U_al.shape[:-3] + (len(sites), 4), dtype=np.float64)
            f_old = np.zeros(U_al.shape[:-3] + (len(sites),), dtype=np.float64)
            for mu in range(4):
                u_o = U_al[..., mu, sites, :]
                ut_o = Ut[..., mu, sites, :]
                c_o = np.clip(np.sum(u_o * ut_o, axis=-1), -1.0, 1.0)
                th_o = np.arccos(c_o)
                r_o = SQRT2 * th_o
                f_old += 1.0 - np.exp(-c_egz * r_o)
                w_o = (c_egz * np.exp(-c_egz * r_o)) / np.maximum(np.sin(th_o), eps_reg)
                K += w_o[..., None] * q_mul_dag_b(u_o, ut_o)

                bs = bwd[mu, sites]
                u_i = U_al[..., mu, bs, :]
                ut_i = Ut[..., mu, bs, :]
                c_i = np.clip(np.sum(u_i * ut_i, axis=-1), -1.0, 1.0)
                th_i = np.arccos(c_i)
                r_i = SQRT2 * th_i
                f_old += 1.0 - np.exp(-c_egz * r_i)
                w_i = (c_egz * np.exp(-c_egz * r_i)) / np.maximum(np.sin(th_i), eps_reg)
                K += w_i[..., None] * q_mul_dag_a(u_i, ut_i)

            g = q_dag(K)
            gn = np.linalg.norm(g, axis=-1, keepdims=True)
            g = np.where(gn > 1e-12, g / np.maximum(gn, 1e-30), id_q)
            gd = q_dag(g)

            f_new = np.zeros_like(f_old)
            for mu in range(4):
                u_o_n = q_mul(g, U_al[..., mu, sites, :])
                c_o_n = np.clip(np.sum(u_o_n * Ut[..., mu, sites, :], axis=-1), -1.0, 1.0)
                f_new += 1.0 - np.exp(-c_egz * SQRT2 * np.arccos(c_o_n))
                bs = bwd[mu, sites]
                u_i_n = q_mul(U_al[..., mu, bs, :], gd)
                c_i_n = np.clip(np.sum(u_i_n * Ut[..., mu, bs, :], axis=-1), -1.0, 1.0)
                f_new += 1.0 - np.exp(-c_egz * SQRT2 * np.arccos(c_i_n))

            accept = f_new < f_old
            g_use = np.where(accept[..., None], g, id_q)
            gd_use = q_dag(g_use)
            for mu in range(4):
                U_al[..., mu, sites, :] = q_mul(g_use, U_al[..., mu, sites, :])
                bs = bwd[mu, sites]
                U_al[..., mu, bs, :] = q_mul(U_al[..., mu, bs, :], gd_use)
    U_al /= np.linalg.norm(U_al, axis=-1, keepdims=True)
    return U_al


def egz_f(r: np.ndarray, c_egz: float = C_EGZ) -> np.ndarray:
    """Strictly concave EGZ link metric f(r) = 1 - exp(-c r), f''(r) = -c^2 exp(-c r) < 0."""
    return 1.0 - np.exp(-c_egz * r)


def su2_metrics_per_pair(
    U: np.ndarray, Ut: np.ndarray, fwd: np.ndarray, c_egz: float = C_EGZ
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Return per-pair (rho_f, R_2, p_coal, D_plaq) arrays of shape (M,)."""
    c = np.clip(np.sum(U * Ut, axis=-1), -1.0, 1.0)
    r = SQRT2 * np.arccos(c)
    rho_f = np.mean(egz_f(r, c_egz), axis=(-2, -1))
    r2_rms = np.sqrt(np.mean(r * r, axis=(-2, -1)))
    p_coal = np.mean(r < EPS_COAL, axis=(-2, -1))
    p1 = su2_plaquettes(U, fwd)
    p2 = su2_plaquettes(Ut, fwd)
    d_plaq = np.sqrt(np.mean((p1 - p2) ** 2, axis=-1))
    return rho_f, r2_rms, p_coal, d_plaq


def su2_egz_drift_balance(
    U: np.ndarray,
    Ut: np.ndarray,
    W1: np.ndarray,
    W2: np.ndarray,
    g1: np.ndarray,
    g2: np.ndarray,
    beta: float,
    c_egz: float = C_EGZ,
    eps_sync: float = EPS_SYNC_PURE,
) -> Dict[str, float]:
    """
    Exact per-link EGZ Dobrushin-Eberle Ito drift balance decomposition of
      -(d/dtau) E[rho_f] / E[rho_f]
    into:
      (i)   Single-link Ricci + concave Ito: -(4 f''(r_l) I_{r_l >= eps_sync} + f'(r_l) b_{l,Ric})
      (ii)  Self-action restoring drift:     -f'(r_l) b_{l,self}
      (iii) 18-neighbor cross-link drift:    +f'(r_l) b_{l,cross}  (signed & Dobrushin |.|)
            plus uncoalescing neighbor kicks +f'(0) |g1 - g2| on coalesced links (r_l <= 1e-3).
    """
    scale = beta * INV_SQRT2
    g1_mix = scale * q_mul(W2, U)[..., 1:]
    g2_mix = scale * q_mul(W1, Ut)[..., 1:]

    c = np.clip(np.sum(U * Ut, axis=-1, keepdims=True), -1.0, 1.0)
    theta = np.arccos(c)
    r = SQRT2 * theta
    sin_th = np.sqrt(np.maximum(1.0 - c * c, 0.0))

    u1 = np.where(sin_th > 1e-10, (Ut - c * U) / np.maximum(sin_th, 1e-30), 0.0)
    u2 = np.where(sin_th > 1e-10, (c * Ut - U) / np.maximum(sin_th, 1e-30), 0.0)
    e1 = q_mul_dag_a(U, u1)[..., 1:]
    e2 = q_mul_dag_a(Ut, u2)[..., 1:]

    b_ric = -2.0 * SQRT2 * np.tan(0.5 * np.minimum(theta, math.pi - 1e-6))
    b_self = 0.5 * (
        np.sum(g1 * e1 - g2_mix * e2, axis=-1, keepdims=True)
        + np.sum(g1_mix * e1 - g2 * e2, axis=-1, keepdims=True)
    )
    b_cross = 0.5 * (
        np.sum((g1 - g1_mix) * e1, axis=-1, keepdims=True)
        + np.sum((g2_mix - g2) * e2, axis=-1, keepdims=True)
    )
    kick_norm = np.linalg.norm(g1 - g2, axis=-1, keepdims=True)

    active = r > 1e-3
    refl_on = r >= max(eps_sync, 1e-3)
    f_val = egz_f(r, c_egz)
    fp = c_egz * np.exp(-c_egz * r)
    fpp = -(c_egz * c_egz) * np.exp(-c_egz * r)

    denom = max(float(np.mean(f_val)), 1e-12)

    term_ito = np.where(refl_on, -4.0 * fpp, 0.0)
    term_ric = np.where(active, -fp * b_ric, 0.0)
    term_self_act = np.where(active, -fp * b_self, 0.0)
    term_cross_signed = np.where(active, fp * b_cross, c_egz * kick_norm)
    term_cross_dob = np.where(active, fp * np.abs(b_cross), c_egz * kick_norm)

    k_ito = float(np.mean(term_ito) / denom)
    k_ric = float(np.mean(term_ric) / denom)
    k_ric_ito = k_ric + k_ito
    k_self_act = float(np.mean(term_self_act) / denom)
    k_self_tot = k_ric_ito + k_self_act
    k_cross_signed = float(np.mean(term_cross_signed) / denom)
    k_cross_dob = float(np.mean(term_cross_dob) / denom)
    k_coal_kick = float(np.mean(np.where(active, 0.0, c_egz * kick_norm)) / denom)

    return {
        "rho_f_mean": denom,
        "active_frac": float(np.mean(active)),
        "kappa_ito_concave": k_ito,
        "kappa_ric": k_ric,
        "kappa_ric_plus_ito": k_ric_ito,
        "kappa_self_act": k_self_act,
        "kappa_self_total": k_self_tot,
        "kappa_cross_signed": k_cross_signed,
        "kappa_cross_dob_emp": k_cross_dob,
        "kappa_coal_kick": k_coal_kick,
        "kappa_net_signed": k_self_tot - k_cross_signed,
        "dobrushin_margin": k_self_tot - k_cross_dob,
    }


def su2_radial_kappa_from_grads(
    U: np.ndarray, Ut: np.ndarray, g1: np.ndarray, g2: np.ndarray
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Instantaneous L^2 radial curvature decomposition (exact match to Probe 1)."""
    c = np.clip(np.sum(U * Ut, axis=-1, keepdims=True), -1.0, 1.0)
    theta = np.arccos(c)
    r = SQRT2 * theta
    sin_th = np.sqrt(np.maximum(1.0 - c * c, 0.0))
    u1 = np.where(sin_th > 1e-10, (Ut - c * U) / np.maximum(sin_th, 1e-30), 0.0)
    u2 = np.where(sin_th > 1e-10, (c * Ut - U) / np.maximum(sin_th, 1e-30), 0.0)
    e1 = q_mul_dag_a(U, u1)[..., 1:]
    e2 = q_mul_dag_a(Ut, u2)[..., 1:]
    b_act = np.sum(g1 * e1 - g2 * e2, axis=-1, keepdims=True)
    b_ric = -2.0 * SQRT2 * np.tan(0.5 * np.minimum(theta, math.pi - 1e-6))
    r2_sum = np.sum(r * r, axis=(-3, -2, -1))
    denom = np.maximum(r2_sum, 1e-12)
    k_ric = -np.sum(r * b_ric, axis=(-3, -2, -1)) / denom
    k_act = -np.sum(r * b_act, axis=(-3, -2, -1)) / denom
    d_rms = np.sqrt(np.mean(r * r, axis=(-3, -2, -1)))
    return d_rms, k_ric, k_act, k_ric + k_act


def su2_coupled_step(
    U: np.ndarray,
    Ut: np.ndarray,
    beta: float,
    dt: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    mode: str = "egz_linkwise",
    eps_sync: float = EPS_SYNC_PURE,
    return_state: bool = False,
) -> Tuple[np.ndarray, ...]:
    """One exact Riemannian Langevin step for coupled SU(2) pairs on SU(2)^{N_l}."""
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    sig = math.sqrt(2.0 * dt)
    M = U.shape[0]
    W_both, g_both = su2_staples_and_grad(np.concatenate([U, Ut], axis=0), beta, fwd, bwd)
    W1, W2 = W_both[:M], W_both[M:]
    g1, g2 = g_both[:M], g_both[M:]

    U1 = q_mul(U, q_exp_can(-dt * g1))
    U1 /= np.linalg.norm(U1, axis=-1, keepdims=True)
    U2 = q_mul(Ut, q_exp_can(-dt * g2))
    U2 /= np.linalg.norm(U2, axis=-1, keepdims=True)

    xi1 = rng.standard_normal(g1.shape)
    zeros = np.zeros(xi1.shape[:-1] + (1,), dtype=np.float64)
    w1 = q_mul(U1, np.concatenate([zeros, xi1], axis=-1))

    c = np.clip(np.sum(U1 * U2, axis=-1, keepdims=True), -1.0, 1.0)
    w1_dot_U2 = np.sum(w1 * U2, axis=-1, keepdims=True)
    w2_sync = np.where(
        1.0 + c > 1e-10,
        w1 - (w1_dot_U2 / np.maximum(1.0 + c, 1e-12)) * (U1 + U2),
        w1,
    )

    if mode == "sync":
        w2 = w2_sync
    elif mode in ("egz_linkwise", "egz_sticky"):
        theta = np.arccos(c)
        r = SQRT2 * theta
        sin_th = np.sqrt(np.maximum(1.0 - c * c, 0.0))
        u1 = np.where(sin_th > 1e-10, (U2 - c * U1) / np.maximum(sin_th, 1e-30), 0.0)
        u2 = np.where(sin_th > 1e-10, (c * U2 - U1) / np.maximum(sin_th, 1e-30), 0.0)
        X = np.sum(w1 * u1, axis=-1, keepdims=True)
        z = r / sig
        log_p = z * X - 0.5 * z * z
        W_unif = rng.random(X.shape)
        couple = (log_p >= 0.0) | (np.log(np.maximum(W_unif, 1e-300)) <= log_p)
        delta_X = np.where(couple, -z, -2.0 * X)
        w2 = np.where(r >= eps_sync, w2_sync + delta_X * u2, w2_sync)
    elif mode == "eberle_global":
        theta = np.arccos(c)
        r = SQRT2 * theta
        sin_th = np.sqrt(np.maximum(1.0 - c * c, 0.0))
        u1 = np.where(sin_th > 1e-10, (U2 - c * U1) / np.maximum(sin_th, 1e-30), 0.0)
        u2 = np.where(sin_th > 1e-10, (c * U2 - U1) / np.maximum(sin_th, 1e-30), 0.0)
        R = np.sqrt(np.sum(r * r, axis=(-3, -2, -1), keepdims=True))
        inv_R = 1.0 / np.maximum(R, 1e-12)
        E1 = (r * inv_R) * u1
        E2 = (r * inv_R) * u2
        X = np.sum(w1 * E1, axis=(-3, -2, -1), keepdims=True)
        z = R / sig
        log_p = z * X - 0.5 * z * z
        W_unif = rng.random(X.shape)
        couple = (log_p >= 0.0) | (np.log(np.maximum(W_unif, 1e-300)) <= log_p)
        delta_X = np.where(couple, -z, -2.0 * X)
        w2 = np.where(R > 1e-10, w2_sync + delta_X * E2, w2_sync)
    elif mode == "linkwise_naive":
        diff = U2 - U1
        d2 = np.sum(diff * diff, axis=-1, keepdims=True)
        w1_dot_d = np.sum(w1 * diff, axis=-1, keepdims=True)
        w2_refl = w1 - (2.0 * w1_dot_d / np.maximum(d2, 1e-24)) * diff
        w2 = np.where(d2 > 1e-12, w2_refl, w2_sync)
    else:
        raise ValueError(f"Unknown SU(2) coupling mode: {mode}")

    xi2 = q_mul_dag_a(U2, w2)[..., 1:]
    U_new = q_mul(U1, q_exp_can(sig * xi1))
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    Ut_new = q_mul(U2, q_exp_can(sig * xi2))
    Ut_new /= np.linalg.norm(Ut_new, axis=-1, keepdims=True)
    if return_state:
        return U_new, Ut_new, W1, W2, g1, g2
    return U_new, Ut_new


# =============================================================================
# 3. 4D COMPACT U(1) GAPLESS LITMUS TEST (Ric = 0) WITH IDENTICAL l^1-EGZ
# =============================================================================

def u1_staples_and_grad(
    th: np.ndarray, beta: float, fwd: np.ndarray, bwd: np.ndarray
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return (Wc, Ws, grad) for compact U(1) Wilson action beta * sum (1 - cos theta_p)."""
    Wc = np.zeros_like(th)
    Ws = np.zeros_like(th)
    for mu in range(4):
        wc = np.zeros_like(th[..., mu, :])
        ws = np.zeros_like(th[..., mu, :])
        fmu = fwd[mu]
        for nu in range(4):
            if nu == mu:
                continue
            fnu = fwd[nu]
            bnu = bwd[nu]
            bnu_fmu = bwd[nu, fmu]
            pf = th[..., nu, fmu] - th[..., mu, fnu] - th[..., nu, :]
            pb = -th[..., nu, bnu_fmu] - th[..., mu, bnu] + th[..., nu, bnu]
            wc += np.cos(pf) + np.cos(pb)
            ws += np.sin(pf) + np.sin(pb)
        Wc[..., mu, :] = wc
        Ws[..., mu, :] = ws
    grad = beta * (Wc * np.sin(th) + Ws * np.cos(th))
    return Wc, Ws, grad


def u1_plaquettes(th: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """Return all 6*V U(1) plaquettes cos(theta_p)."""
    ps = []
    for mu in range(4):
        fmu = fwd[mu]
        for nu in range(mu + 1, 4):
            fnu = fwd[nu]
            tp = th[..., mu, :] + th[..., nu, fmu] - th[..., mu, fnu] - th[..., nu, :]
            ps.append(np.cos(tp))
    return np.concatenate(ps, axis=-1)


def u1_metro_thermalize(
    th: np.ndarray,
    beta: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    n_sweeps: int = 18,
    n_hits: int = 3,
) -> None:
    """Vectorized multi-color multi-hit Metropolis thermalization for U(1)."""
    fwd, bwd, color_idx = tbl["fwd"], tbl["bwd"], tbl["color_idx"]
    eps = min(2.8, max(0.35, 1.5 / math.sqrt(max(beta, 0.3))))
    for _ in range(n_sweeps):
        for mu in range(4):
            for sites in color_idx:
                Wc = np.zeros_like(th[:, mu, sites])
                Ws = np.zeros_like(th[:, mu, sites])
                fmu = fwd[mu, sites]
                for nu in range(4):
                    if nu == mu:
                        continue
                    fnu = fwd[nu, sites]
                    bnu = bwd[nu, sites]
                    bnu_fmu = bwd[nu, fmu]
                    pf = th[:, nu, fmu] - th[:, mu, fnu] - th[:, nu, sites]
                    pb = -th[:, nu, bnu_fmu] - th[:, mu, bnu] + th[:, nu, bnu]
                    Wc += np.cos(pf) + np.cos(pb)
                    Ws += np.sin(pf) + np.sin(pb)
                ts = th[:, mu, sites]
                old_c = Wc * np.cos(ts) - Ws * np.sin(ts)
                for _ in range(n_hits):
                    tp = ts + rng.uniform(-eps, eps, size=ts.shape)
                    new_c = Wc * np.cos(tp) - Ws * np.sin(tp)
                    dS = -beta * (new_c - old_c)
                    acc = (dS <= 0.0) | (rng.random(dS.shape) < np.exp(-np.maximum(dS, 0.0)))
                    ts = np.where(acc, tp, ts)
                    old_c = np.where(acc, new_c, old_c)
                th[:, mu, sites] = (ts + math.pi) % (2.0 * math.pi) - math.pi


def u1_gauge_align_l2(
    th: np.ndarray, tht: np.ndarray, tbl: Dict[str, object], n_sweeps: int = 3
) -> np.ndarray:
    """Standard L^2 Landau relative gauge alignment on U(1)."""
    bwd, color_idx = tbl["bwd"], tbl["color_idx"]
    th_al = th.copy()
    for _ in range(n_sweeps):
        for sites in color_idx:
            C = np.zeros(th_al.shape[:-2] + (len(sites),), dtype=np.float64)
            S = np.zeros_like(C)
            for mu in range(4):
                d_out = th_al[..., mu, sites] - tht[..., mu, sites]
                C += np.cos(d_out)
                S += np.sin(d_out)
                bs = bwd[mu, sites]
                d_in = th_al[..., mu, bs] - tht[..., mu, bs]
                C += np.cos(d_in)
                S -= np.sin(d_in)
            a = np.arctan2(-S, C)
            for mu in range(4):
                th_al[..., mu, sites] += a
                bs = bwd[mu, sites]
                th_al[..., mu, bs] -= a
    return (th_al + math.pi) % (2.0 * math.pi) - math.pi


def u1_gauge_align_l1_egz(
    th: np.ndarray,
    tht: np.ndarray,
    tbl: Dict[str, object],
    n_sweeps: int = 3,
    c_egz: float = C_EGZ,
    eps_reg: float = 0.025,
) -> np.ndarray:
    """Exact Majorize-Minimize l^1-concave gauge alignment on compact U(1)."""
    bwd, color_idx = tbl["bwd"], tbl["color_idx"]
    th_al = th.copy()
    for _ in range(n_sweeps):
        for sites in color_idx:
            C = np.zeros(th_al.shape[:-2] + (len(sites),), dtype=np.float64)
            S = np.zeros_like(C)
            f_old = np.zeros_like(C)
            for mu in range(4):
                d_o = (th_al[..., mu, sites] - tht[..., mu, sites] + math.pi) % (2.0 * math.pi) - math.pi
                r_o = np.abs(d_o)
                f_old += 1.0 - np.exp(-c_egz * r_o)
                w_o = (c_egz * np.exp(-c_egz * r_o)) / np.maximum(np.sin(np.minimum(r_o, math.pi - 1e-4)), eps_reg)
                C += w_o * np.cos(d_o)
                S += w_o * np.sin(d_o)

                bs = bwd[mu, sites]
                d_i = (th_al[..., mu, bs] - tht[..., mu, bs] + math.pi) % (2.0 * math.pi) - math.pi
                r_i = np.abs(d_i)
                f_old += 1.0 - np.exp(-c_egz * r_i)
                w_i = (c_egz * np.exp(-c_egz * r_i)) / np.maximum(np.sin(np.minimum(r_i, math.pi - 1e-4)), eps_reg)
                C += w_i * np.cos(d_i)
                S -= w_i * np.sin(d_i)

            a = np.arctan2(-S, C)
            f_new = np.zeros_like(f_old)
            for mu in range(4):
                d_on = (th_al[..., mu, sites] + a - tht[..., mu, sites] + math.pi) % (2.0 * math.pi) - math.pi
                f_new += 1.0 - np.exp(-c_egz * np.abs(d_on))
                bs = bwd[mu, sites]
                d_in = (th_al[..., mu, bs] - a - tht[..., mu, bs] + math.pi) % (2.0 * math.pi) - math.pi
                f_new += 1.0 - np.exp(-c_egz * np.abs(d_in))

            a_use = np.where(f_new < f_old, a, 0.0)
            for mu in range(4):
                th_al[..., mu, sites] += a_use
                bs = bwd[mu, sites]
                th_al[..., mu, bs] -= a_use
    return (th_al + math.pi) % (2.0 * math.pi) - math.pi


def u1_metrics_per_pair(
    th: np.ndarray, tht: np.ndarray, fwd: np.ndarray, c_egz: float = C_EGZ
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Return per-pair (rho_f, R_2, p_coal, D_plaq) on U(1)."""
    r = np.abs((tht - th + math.pi) % (2.0 * math.pi) - math.pi)
    rho_f = np.mean(egz_f(r, c_egz), axis=(-2, -1))
    r2_rms = np.sqrt(np.mean(r * r, axis=(-2, -1)))
    p_coal = np.mean(r < EPS_COAL, axis=(-2, -1))
    p1 = u1_plaquettes(th, fwd)
    p2 = u1_plaquettes(tht, fwd)
    d_plaq = np.sqrt(np.mean((p1 - p2) ** 2, axis=-1))
    return rho_f, r2_rms, p_coal, d_plaq


def u1_egz_drift_balance(
    th: np.ndarray,
    tht: np.ndarray,
    Wc1: np.ndarray,
    Ws1: np.ndarray,
    Wc2: np.ndarray,
    Ws2: np.ndarray,
    g1: np.ndarray,
    g2: np.ndarray,
    beta: float,
    c_egz: float = C_EGZ,
) -> Dict[str, float]:
    """Exact per-link EGZ Dobrushin-Eberle drift balance on 4D compact U(1) (Ric = 0)."""
    g1_mix = beta * (Wc2 * np.sin(th) + Ws2 * np.cos(th))
    g2_mix = beta * (Wc1 * np.sin(tht) + Ws1 * np.cos(tht))
    diff = (tht - th + math.pi) % (2.0 * math.pi) - math.pi
    r = np.abs(diff)
    e = np.where(diff >= 0.0, 1.0, -1.0)
    b_self = 0.5 * ((g1 - g2_mix) + (g1_mix - g2)) * e
    b_cross = 0.5 * ((g1 - g1_mix) + (g2_mix - g2)) * e
    kick_norm = np.abs(g1 - g2)

    active = r > 1e-3
    f_val = egz_f(r, c_egz)
    fp = c_egz * np.exp(-c_egz * r)
    fpp = -(c_egz * c_egz) * np.exp(-c_egz * r)
    denom = max(float(np.mean(f_val)), 1e-12)

    k_ito = float(np.mean(np.where(active, -4.0 * fpp, 0.0)) / denom)
    k_self_act = float(np.mean(np.where(active, -fp * b_self, 0.0)) / denom)
    k_self_tot = k_ito + k_self_act
    k_cross_signed = float(np.mean(np.where(active, fp * b_cross, c_egz * kick_norm)) / denom)
    k_cross_dob = float(np.mean(np.where(active, fp * np.abs(b_cross), c_egz * kick_norm)) / denom)
    return {
        "kappa_ric": 0.0,
        "kappa_ito_concave": k_ito,
        "kappa_self_act": k_self_act,
        "kappa_self_total": k_self_tot,
        "kappa_cross_signed": k_cross_signed,
        "kappa_cross_dob_emp": k_cross_dob,
        "kappa_net_signed": k_self_tot - k_cross_signed,
        "dobrushin_margin": k_self_tot - k_cross_dob,
    }


def u1_coupled_step(
    th: np.ndarray,
    tht: np.ndarray,
    beta: float,
    dt: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    mode: str = "egz_linkwise",
    eps_sync: float = EPS_SYNC_PURE,
    return_state: bool = False,
) -> Tuple[np.ndarray, ...]:
    """One Riemannian Langevin step for coupled compact U(1) pairs on (S^1)^{N_l}."""
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    sig = math.sqrt(2.0 * dt)
    M = th.shape[0]
    Wc_b, Ws_b, g_b = u1_staples_and_grad(np.concatenate([th, tht], axis=0), beta, fwd, bwd)
    Wc1, Wc2 = Wc_b[:M], Wc_b[M:]
    Ws1, Ws2 = Ws_b[:M], Ws_b[M:]
    g1, g2 = g_b[:M], g_b[M:]

    t1 = (th - dt * g1 + math.pi) % (2.0 * math.pi) - math.pi
    t2 = (tht - dt * g2 + math.pi) % (2.0 * math.pi) - math.pi
    xi1 = rng.standard_normal(g1.shape)

    if mode == "sync":
        xi2 = xi1
    elif mode in ("egz_linkwise", "egz_sticky"):
        diff = (t2 - t1 + math.pi) % (2.0 * math.pi) - math.pi
        r = np.abs(diff)
        e = np.where(diff >= 0.0, 1.0, -1.0)
        X = xi1 * e
        z = r / sig
        log_p = z * X - 0.5 * z * z
        W_unif = rng.random(X.shape)
        couple = (log_p >= 0.0) | (np.log(np.maximum(W_unif, 1e-300)) <= log_p)
        delta_X = np.where(couple, -z, -2.0 * X)
        xi2 = np.where(r >= eps_sync, xi1 + delta_X * e, xi1)
    else:
        raise ValueError(f"Unknown U(1) coupling mode: {mode}")

    th_new = (t1 + sig * xi1 + math.pi) % (2.0 * math.pi) - math.pi
    tht_new = (t2 + sig * xi2 + math.pi) % (2.0 * math.pi) - math.pi
    if return_state:
        return th_new, tht_new, Wc1, Ws1, Wc2, Ws2, g1, g2
    return th_new, tht_new


# =============================================================================
# 4. EXPONENTIAL DECAY FITTING & COUPLED ENSEMBLE RUNNERS
# =============================================================================

def fit_decay_rate(
    ts: np.ndarray, vals_per_pair: np.ndarray, t_min: float
) -> Tuple[float, float]:
    """Fit log(E[D(tau)]) ~ a - kappa * tau for tau >= t_min with jackknife SE."""
    mask = ts >= t_min - 1e-12
    t_sub = ts[mask]
    sub = vals_per_pair[mask]
    mean_curve = np.mean(sub, axis=1)
    above = mean_curve > 5e-4
    if np.sum(above) >= 3:
        t_sub = t_sub[above]
        sub = sub[above]
        mean_curve = mean_curve[above]
    M = sub.shape[1]
    kappa_full = -float(np.polyfit(t_sub, np.log(np.maximum(mean_curve, 1e-12)), 1)[0])
    if M <= 1:
        return kappa_full, 0.0
    jk = np.empty(M, dtype=np.float64)
    for m in range(M):
        leave_out = np.delete(sub, m, axis=1).mean(axis=1)
        jk[m] = -float(np.polyfit(t_sub, np.log(np.maximum(leave_out, 1e-12)), 1)[0])
    jk_err = float(math.sqrt((M - 1.0) / M * float(np.sum((jk - np.mean(jk)) ** 2))))
    return kappa_full, jk_err


def run_su2_ensemble(
    U0: np.ndarray,
    Ut0: np.ndarray,
    beta: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    mode: str = "egz_linkwise",
    align_mode: str = "l1_egz",
    eps_sync: float = EPS_SYNC_PURE,
    dt: float = 0.01,
    n_steps: int = 150,
    align_every: int = 10,
    align_sweeps: int = 3,
    meas_every: int = 10,
    collect_drift: bool = False,
) -> Dict[str, object]:
    """Run coupled 4D SU(2) ensemble tracking rho_f, R_2, p_coal, D_plaq, and drift balance."""
    fwd = tbl["fwd"]
    U = U0.copy()
    Ut = Ut0.copy()
    ts: List[float] = [0.0]
    rho_hist: List[np.ndarray] = []
    r2_hist: List[np.ndarray] = []
    coal_hist: List[np.ndarray] = []
    plq_hist: List[np.ndarray] = []
    drift_samples: List[Dict[str, float]] = []
    emp_step_rates: List[float] = []

    rho0, r20, pc0, dp0 = su2_metrics_per_pair(U, Ut, fwd)
    rho_hist.append(rho0)
    r2_hist.append(r20)
    coal_hist.append(pc0)
    plq_hist.append(dp0)

    for step in range(1, n_steps + 1):
        want_drift = collect_drift and (step >= 30) and (step % 10 == 5)
        if want_drift:
            rho_before = float(np.mean(egz_f(SQRT2 * np.arccos(np.clip(np.sum(U * Ut, axis=-1), -1.0, 1.0)))))
            U_next, Ut_next, W1, W2, g1, g2 = su2_coupled_step(
                U, Ut, beta, dt, tbl, rng, mode=mode, eps_sync=eps_sync, return_state=True
            )
            if rho_before > 1e-3:
                bal = su2_egz_drift_balance(U, Ut, W1, W2, g1, g2, beta, eps_sync=eps_sync)
                rho_after = float(np.mean(egz_f(SQRT2 * np.arccos(np.clip(np.sum(U_next * Ut_next, axis=-1), -1.0, 1.0)))))
                emp_rate = -(rho_after - rho_before) / (dt * rho_before)
                drift_samples.append(bal)
                emp_step_rates.append(emp_rate)
            U, Ut = U_next, Ut_next
        else:
            U, Ut = su2_coupled_step(
                U, Ut, beta, dt, tbl, rng, mode=mode, eps_sync=eps_sync, return_state=False
            )

        if align_every > 0 and step % align_every == 0:
            if align_mode == "l1_egz":
                U = su2_gauge_align_l1_egz(U, Ut, tbl, n_sweeps=align_sweeps)
            elif align_mode == "l2":
                U = su2_gauge_align_l2(U, Ut, tbl, n_sweeps=align_sweeps)
            elif align_mode == "none":
                pass
            else:
                raise ValueError(f"Unknown align_mode: {align_mode}")

        if step % meas_every == 0:
            ts.append(step * dt)
            rh, r2, pc, dp = su2_metrics_per_pair(U, Ut, fwd)
            rho_hist.append(rh)
            r2_hist.append(r2)
            coal_hist.append(pc)
            plq_hist.append(dp)

    ts_arr = np.array(ts, dtype=np.float64)
    rho_arr = np.array(rho_hist, dtype=np.float64)
    r2_arr = np.array(r2_hist, dtype=np.float64)
    coal_arr = np.array(coal_hist, dtype=np.float64)
    plq_arr = np.array(plq_hist, dtype=np.float64)

    k_rho_full, k_rho_full_e = fit_decay_rate(ts_arr, rho_arr, t_min=0.0)
    k_rho_late, k_rho_late_e = fit_decay_rate(ts_arr, rho_arr, t_min=0.4)
    k_r2_late, k_r2_late_e = fit_decay_rate(ts_arr, r2_arr, t_min=0.4)
    k_plq_full, k_plq_full_e = fit_decay_rate(ts_arr, plq_arr, t_min=0.0)
    k_plq_late, k_plq_late_e = fit_decay_rate(ts_arr, plq_arr, t_min=0.4)

    out: Dict[str, object] = {
        "tau": [float(x) for x in ts_arr],
        "rho_f_mean": [float(x) for x in np.mean(rho_arr, axis=1)],
        "rho_f_err": [float(x) for x in np.std(rho_arr, axis=1, ddof=1) / math.sqrt(rho_arr.shape[1])],
        "R2_mean": [float(x) for x in np.mean(r2_arr, axis=1)],
        "p_coal_mean": [float(x) for x in np.mean(coal_arr, axis=1)],
        "D_plaq_mean": [float(x) for x in np.mean(plq_arr, axis=1)],
        "D_plaq_err": [float(x) for x in np.std(plq_arr, axis=1, ddof=1) / math.sqrt(plq_arr.shape[1])],
        "kappa_rho_full": k_rho_full,
        "kappa_rho_full_err": k_rho_full_e,
        "kappa_rho_late": k_rho_late,
        "kappa_rho_late_err": k_rho_late_e,
        "kappa_R2_late": k_r2_late,
        "kappa_R2_late_err": k_r2_late_e,
        "kappa_plaq_full": k_plq_full,
        "kappa_plaq_full_err": k_plq_full_e,
        "kappa_plaq_late": k_plq_late,
        "kappa_plaq_late_err": k_plq_late_e,
        "rho_f_init": float(np.mean(rho_arr[0])),
        "rho_f_final": float(np.mean(rho_arr[-1])),
        "R2_init": float(np.mean(r2_arr[0])),
        "R2_final": float(np.mean(r2_arr[-1])),
        "p_coal_init": float(np.mean(coal_arr[0])),
        "p_coal_final": float(np.mean(coal_arr[-1])),
        "D_plaq_init": float(np.mean(plq_arr[0])),
        "D_plaq_final": float(np.mean(plq_arr[-1])),
        "final_mean_plaq": float(0.5 * (np.mean(su2_plaquettes(U, fwd)) + np.mean(su2_plaquettes(Ut, fwd)))),
    }

    if collect_drift and drift_samples:
        keys = list(drift_samples[0].keys())
        avg_bal = {k: float(np.mean([d[k] for d in drift_samples])) for k in keys}
        avg_bal["emp_step_kappa_mean"] = float(np.mean(emp_step_rates))
        avg_bal["n_samples"] = len(drift_samples)
        out["drift_balance"] = avg_bal
    return out


def run_u1_ensemble(
    th0: np.ndarray,
    tht0: np.ndarray,
    beta: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    mode: str = "egz_linkwise",
    align_mode: str = "l1_egz",
    eps_sync: float = EPS_SYNC_PURE,
    dt: float = 0.01,
    n_steps: int = 150,
    align_every: int = 10,
    align_sweeps: int = 3,
    meas_every: int = 10,
    collect_drift: bool = False,
) -> Dict[str, object]:
    """Run coupled 4D compact U(1) ensemble tracking rho_f, R_2, p_coal, D_plaq."""
    fwd = tbl["fwd"]
    th = th0.copy()
    tht = tht0.copy()
    ts: List[float] = [0.0]
    rho_hist: List[np.ndarray] = []
    r2_hist: List[np.ndarray] = []
    coal_hist: List[np.ndarray] = []
    plq_hist: List[np.ndarray] = []
    drift_samples: List[Dict[str, float]] = []

    rh0, r20, pc0, dp0 = u1_metrics_per_pair(th, tht, fwd)
    rho_hist.append(rh0)
    r2_hist.append(r20)
    coal_hist.append(pc0)
    plq_hist.append(dp0)

    for step in range(1, n_steps + 1):
        want_drift = collect_drift and (step >= 30) and (step % 10 == 5)
        if want_drift:
            th_n, tht_n, Wc1, Ws1, Wc2, Ws2, g1, g2 = u1_coupled_step(
                th, tht, beta, dt, tbl, rng, mode=mode, eps_sync=eps_sync, return_state=True
            )
            drift_samples.append(u1_egz_drift_balance(th, tht, Wc1, Ws1, Wc2, Ws2, g1, g2, beta))
            th, tht = th_n, tht_n
        else:
            th, tht = u1_coupled_step(
                th, tht, beta, dt, tbl, rng, mode=mode, eps_sync=eps_sync, return_state=False
            )

        if align_every > 0 and step % align_every == 0:
            if align_mode == "l1_egz":
                th = u1_gauge_align_l1_egz(th, tht, tbl, n_sweeps=align_sweeps)
            elif align_mode == "l2":
                th = u1_gauge_align_l2(th, tht, tbl, n_sweeps=align_sweeps)

        if step % meas_every == 0:
            ts.append(step * dt)
            rh, r2, pc, dp = u1_metrics_per_pair(th, tht, fwd)
            rho_hist.append(rh)
            r2_hist.append(r2)
            coal_hist.append(pc)
            plq_hist.append(dp)

    ts_arr = np.array(ts, dtype=np.float64)
    rho_arr = np.array(rho_hist, dtype=np.float64)
    r2_arr = np.array(r2_hist, dtype=np.float64)
    coal_arr = np.array(coal_hist, dtype=np.float64)
    plq_arr = np.array(plq_hist, dtype=np.float64)

    k_rho_late, k_rho_late_e = fit_decay_rate(ts_arr, rho_arr, t_min=0.4)
    k_plq_late, k_plq_late_e = fit_decay_rate(ts_arr, plq_arr, t_min=0.4)
    k_r2_late, k_r2_late_e = fit_decay_rate(ts_arr, r2_arr, t_min=0.4)

    out: Dict[str, object] = {
        "tau": [float(x) for x in ts_arr],
        "rho_f_mean": [float(x) for x in np.mean(rho_arr, axis=1)],
        "R2_mean": [float(x) for x in np.mean(r2_arr, axis=1)],
        "p_coal_mean": [float(x) for x in np.mean(coal_arr, axis=1)],
        "D_plaq_mean": [float(x) for x in np.mean(plq_arr, axis=1)],
        "kappa_rho_late": k_rho_late,
        "kappa_rho_late_err": k_rho_late_e,
        "kappa_R2_late": k_r2_late,
        "kappa_R2_late_err": k_r2_late_e,
        "kappa_plaq_late": k_plq_late,
        "kappa_plaq_late_err": k_plq_late_e,
        "rho_f_init": float(np.mean(rho_arr[0])),
        "rho_f_final": float(np.mean(rho_arr[-1])),
        "p_coal_final": float(np.mean(coal_arr[-1])),
        "D_plaq_init": float(np.mean(plq_arr[0])),
        "D_plaq_final": float(np.mean(plq_arr[-1])),
        "final_mean_plaq": float(0.5 * (np.mean(u1_plaquettes(th, fwd)) + np.mean(u1_plaquettes(tht, fwd)))),
    }
    if collect_drift and drift_samples:
        keys = list(drift_samples[0].keys())
        out["drift_balance"] = {k: float(np.mean([d[k] for d in drift_samples])) for k in keys}
    return out


# =============================================================================
# 5. EXACT 4D LUSCHER WILSON GRADIENT FLOW (RK3) & 2^4 BLOCK COARSE-GRAINING
# =============================================================================

def su2_wilson_flow_rhs(V: np.ndarray, fwd: np.ndarray, bwd: np.ndarray) -> np.ndarray:
    """Exact Luscher Wilson gradient flow RHS: Z_l(V) = -(2/beta) nabla_l S_W[V]."""
    _, grad_unit = su2_staples_and_grad(V, 2.0, fwd, bwd)
    return -grad_unit


def su2_wilson_flow_rk3_step(
    V: np.ndarray, eps: float, fwd: np.ndarray, bwd: np.ndarray
) -> np.ndarray:
    """Exact 3-stage Lie-group RK3 integrator (Luscher 2010, Eq. C.1)."""
    Z0 = eps * su2_wilson_flow_rhs(V, fwd, bwd)
    W1 = q_mul(V, q_exp_can(0.25 * Z0))
    W1 /= np.linalg.norm(W1, axis=-1, keepdims=True)

    Z1 = eps * su2_wilson_flow_rhs(W1, fwd, bwd)
    W2 = q_mul(W1, q_exp_can((8.0 / 9.0) * Z1 - (17.0 / 36.0) * Z0))
    W2 /= np.linalg.norm(W2, axis=-1, keepdims=True)

    Z2 = eps * su2_wilson_flow_rhs(W2, fwd, bwd)
    V_next = q_mul(W2, q_exp_can(0.75 * Z2 - (8.0 / 9.0) * Z1 + (17.0 / 36.0) * Z0))
    V_next /= np.linalg.norm(V_next, axis=-1, keepdims=True)
    return V_next


def su2_block_2to4(
    V: np.ndarray, tbl4: Dict[str, object], alpha_blk: float = 0.5
) -> np.ndarray:
    """Exact gauge-covariant 2^4 RG blocking from L=4 (V=256) to L_c=2 (V_c=16)."""
    fwd, bwd = tbl4["fwd"], tbl4["bwd"]
    L, Lc = 4, 2
    coarse_sites = np.empty(Lc ** 4, dtype=np.int64)
    idx = 0
    for t in range(Lc):
        for x in range(Lc):
            for y in range(Lc):
                for z in range(Lc):
                    coarse_sites[idx] = (((2 * t) * L + (2 * x)) * L + (2 * y)) * L + (2 * z)
                    idx += 1

    M = V.shape[0]
    Uc = np.empty((M, 4, Lc ** 4, 4), dtype=np.float64)
    for mu in range(4):
        s0 = coarse_sites
        s1 = fwd[mu, s0]
        s2 = fwd[mu, s1]
        B = q_mul(V[:, mu, s0, :], V[:, mu, s1, :])
        for nu in range(4):
            if nu == mu:
                continue
            s0_p = fwd[nu, s0]
            s1_p = fwd[nu, s1]
            p_plus = q_mul(
                q_mul(V[:, nu, s0, :], V[:, mu, s0_p, :]),
                q_mul_dag_b(V[:, mu, s1_p, :], V[:, nu, s2, :]),
            )
            s0_m = bwd[nu, s0]
            s1_m = bwd[nu, s1]
            s2_m = bwd[nu, s2]
            p_minus = q_mul(
                q_mul_dag_a(V[:, nu, s0_m, :], V[:, mu, s0_m, :]),
                q_mul(V[:, mu, s1_m, :], V[:, nu, s2_m, :]),
            )
            B = B + alpha_blk * (p_plus + p_minus)
        bn = np.linalg.norm(B, axis=-1, keepdims=True)
        Uc[:, mu, :, :] = np.where(bn > 1e-12, B / np.maximum(bn, 1e-30), np.array([1.0, 0.0, 0.0, 0.0]))
    return Uc


def run_wilson_flow_multiscale_experiment(
    beta: float,
    U_indep: np.ndarray,
    Ut_indep: np.ndarray,
    tbl4: Dict[str, object],
    tbl2: Dict[str, object],
    rng: np.random.Generator,
    dt_lang: float = 0.01,
) -> Dict[str, object]:
    """
    Experiment 3: Exact 4D Luscher Wilson gradient flow + 2^4 coarse blocking at
    beta in {2.3, 2.6} for t_flow in {0.0, 0.05, 0.15, 0.30, 0.50}.
    """
    fwd4, bwd4 = tbl4["fwd"], tbl4["bwd"]
    fwd2, bwd2 = tbl2["fwd"], tbl2["bwd"]
    V4 = int(tbl4["V"])
    M = U_indep.shape[0]
    flow_times = [0.0, 0.05, 0.15, 0.30, 0.50]
    eps_flow = 0.01

    # Prepare small-perturbation chaotic slow-manifold pairs at t_flow = 0
    # (exact Probe 1 protocol: amp = 0.06, relaxed 110 steps onto chaotic slow manifold)
    U_base = U_indep.copy()
    Ut_pert = q_mul(U_base, q_exp_can(0.06 * rng.standard_normal((M, 4, V4, 3))))
    Ut_pert /= np.linalg.norm(Ut_pert, axis=-1, keepdims=True)
    U_pert = su2_gauge_align_l2(U_base, Ut_pert, tbl4, n_sweeps=10)
    for step in range(110):
        U_pert, Ut_pert = su2_coupled_step(U_pert, Ut_pert, beta, dt_lang, tbl4, rng, mode="sync")
        if (step + 1) % 6 == 0:
            U_pert = su2_gauge_align_l2(U_pert, Ut_pert, tbl4, n_sweeps=2)

    V_a = U_indep.copy()
    V_b = Ut_indep.copy()
    Vp_a = U_pert.copy()
    Vp_b = Ut_pert.copy()

    _, d0_pert_rms, _, d0_pert_plq = su2_metrics_per_pair(Vp_a, Vp_b, fwd4)
    d0_pert_rms_m = float(np.mean(d0_pert_rms))
    d0_pert_plq_m = float(np.mean(d0_pert_plq))

    records: List[Dict[str, object]] = []
    cur_t = 0.0

    for t_target in flow_times:
        n_flow_steps = int(round((t_target - cur_t) / eps_flow))
        for _ in range(n_flow_steps):
            stacked = np.concatenate([V_a, V_b, Vp_a, Vp_b], axis=0)
            stacked = su2_wilson_flow_rk3_step(stacked, eps_flow, fwd4, bwd4)
            V_a, V_b, Vp_a, Vp_b = stacked[:M], stacked[M:2*M], stacked[2*M:3*M], stacked[3*M:]
        cur_t = t_target

        V_a_al = su2_gauge_align_l2(V_a, V_b, tbl4, n_sweeps=6)
        Vp_a_al = su2_gauge_align_l2(Vp_a, Vp_b, tbl4, n_sweeps=4) if t_target > 0 else Vp_a.copy()

        # (1) Savvidy Hessian & pointwise BE on flowed background V_a
        plaqs = su2_plaquettes(V_a_al, fwd4)
        p_mean = float(np.mean(plaqs))
        p_min_per_cfg = np.min(plaqs, axis=-1)
        p_min = float(np.mean(p_min_per_cfg))
        lmin_savvidy = float(np.mean([su2_plaq_lmin_exact_scalar(float(cm), beta) for cm in p_min_per_cfg]))
        be_pointwise = 1.0 + lmin_savvidy
        beta_sd_fine = su2_schwinger_dyson_beta_eff(V_a_al, fwd4, bwd4)

        # (2) Small-perturbation chaotic Lyapunov exponent on flowed pair
        _, g_p_both = su2_staples_and_grad(np.concatenate([Vp_a_al, Vp_b], axis=0), beta, fwd4, bwd4)
        dp_rms, kp_ric, kp_act, kp_tot = su2_radial_kappa_from_grads(Vp_a_al, Vp_b, g_p_both[:M], g_p_both[M:])
        _, _, _, dp_plq = su2_metrics_per_pair(Vp_a_al, Vp_b, fwd4)
        lambda_max_inst = float(-np.mean(kp_tot))

        # Honest bare UV noise reheat test (30 steps of bare Langevin from flowed pair)
        Vr1, Vr2 = Vp_a_al.copy(), Vp_b.copy()
        for s_r in range(30):
            Vr1, Vr2 = su2_coupled_step(Vr1, Vr2, beta, dt_lang, tbl4, rng, mode="sync")
            if (s_r + 1) % 6 == 0:
                Vr1 = su2_gauge_align_l2(Vr1, Vr2, tbl4, n_sweeps=2)
        _, gr_both = su2_staples_and_grad(np.concatenate([Vr1, Vr2], axis=0), beta, fwd4, bwd4)
        _, _, _, kr_tot = su2_radial_kappa_from_grads(Vr1, Vr2, gr_both[:M], gr_both[M:])
        lambda_after_bare_uv_reheat = float(-np.mean(kr_tot))

        # (3) Flowed fine-field EGZ drift balance on independent flowed pairs
        W_f_both, g_f_both = su2_staples_and_grad(np.concatenate([V_a_al, V_b], axis=0), beta, fwd4, bwd4)
        flow_drift_bare_beta = su2_egz_drift_balance(
            V_a_al, V_b, W_f_both[:M], W_f_both[M:], g_f_both[:M], g_f_both[M:], beta
        )

        # (4) 2^4-blocked coarse links U^{(2)} on L_c = 2: exact beta_eff^SD & l^1-EGZ!
        Uc_a = su2_block_2to4(V_a, tbl4, alpha_blk=0.5)
        Uc_b = su2_block_2to4(V_b, tbl4, alpha_blk=0.5)
        Uc_a_al = su2_gauge_align_l2(Uc_a, Uc_b, tbl2, n_sweeps=10)
        plaqs_c = su2_plaquettes(Uc_a_al, fwd2)
        p_coarse_mean = float(np.mean(plaqs_c))
        p_coarse_min = float(np.mean(np.min(plaqs_c, axis=-1)))
        beta_eff_coarse = su2_schwinger_dyson_beta_eff(np.concatenate([Uc_a_al, Uc_b], axis=0), fwd2, bwd2)
        beta_sim = max(0.05, min(beta_eff_coarse, 6.0))
        lmin_coarse = float(np.mean([su2_plaq_lmin_exact_scalar(float(cm), beta_sim) for cm in np.min(plaqs_c, axis=-1)]))
        res_coarse = run_su2_ensemble(
            Uc_a_al, Uc_b, beta_sim, tbl2, rng,
            mode="egz_linkwise", align_mode="l1_egz", eps_sync=EPS_SYNC_PURE,
            dt=dt_lang, n_steps=120, align_every=10, align_sweeps=3,
            meas_every=10, collect_drift=True,
        )

        records.append({
            "t_flow": float(t_target),
            "r_smear_lat": float(math.sqrt(8.0 * t_target)),
            "fine_plaq_mean": p_mean,
            "fine_plaq_min": p_min,
            "savvidy_lmin_fine": lmin_savvidy,
            "pointwise_BE_fine": be_pointwise,
            "beta_SD_fine": beta_sd_fine,
            "pert_d_rms_ratio": float(np.mean(dp_rms) / max(d0_pert_rms_m, 1e-12)),
            "pert_d_plaq_ratio": float(np.mean(dp_plq) / max(d0_pert_plq_m, 1e-12)),
            "pert_kappa_Ric": float(np.mean(kp_ric)),
            "pert_kappa_act": float(np.mean(kp_act)),
            "lambda_max_inst": lambda_max_inst,
            "lambda_max_after_bare_uv_reheat": lambda_after_bare_uv_reheat,
            "flowed_fine_egz_balance_at_bare_beta": flow_drift_bare_beta,
            "coarse_2to4_plaq_mean": p_coarse_mean,
            "coarse_2to4_plaq_min": p_coarse_min,
            "coarse_2to4_beta_eff_SD": beta_eff_coarse,
            "coarse_2to4_savvidy_lmin": lmin_coarse,
            "coarse_2to4_BE_pointwise": 1.0 + lmin_coarse,
            "coarse_2to4_kappa_rho_late": res_coarse["kappa_rho_late"],
            "coarse_2to4_kappa_rho_late_err": res_coarse["kappa_rho_late_err"],
            "coarse_2to4_kappa_plaq_late": res_coarse["kappa_plaq_late"],
            "coarse_2to4_p_coal_final": res_coarse["p_coal_final"],
            "coarse_2to4_drift_balance": res_coarse.get("drift_balance", {}),
        })

    return {
        "beta": float(beta),
        "M_pairs": M,
        "pert_t0_d_rms": d0_pert_rms_m,
        "pert_t0_d_plaq": d0_pert_plq_m,
        "flow_records": records,
    }


# =============================================================================
# 6. UTILITY: ZERO CROSSING & 4-PANEL PUBLICATION FIGURE
# =============================================================================

def find_zero_crossing(xs: List[float], ys: List[float]) -> Optional[float]:
    """Linear interpolation of first crossing from positive (>0) to non-positive (<=0)."""
    for i in range(len(xs) - 1):
        if ys[i] > 0.0 and ys[i + 1] <= 0.0:
            return float(xs[i] + (0.0 - ys[i]) * (xs[i + 1] - xs[i]) / (ys[i + 1] - ys[i]))
    return None


def make_four_panel_figure(results: Dict[str, object], out_path: Path) -> None:
    """Create crisp 4-panel publication PNG summarizing Wall-Breaker 1."""
    plt.rcParams.update({
        "font.size": 9.2,
        "axes.titlesize": 10.2,
        "axes.labelsize": 9.2,
        "legend.fontsize": 7.2,
        "xtick.labelsize": 8.3,
        "ytick.labelsize": 8.3,
    })

    fig, axes = plt.subplots(2, 2, figsize=(14.2, 9.8), dpi=160)
    fig.suptitle(
        "YM Wall-Breaker 1: EGZ l¹-Concave Linkwise Coupling & Multiscale Wilson-Flow Coarse-Graining",
        fontsize=12.6,
        fontweight="bold",
        y=0.98,
    )

    # -------------------------------------------------------------------------
    # Panel (a): Probe 1 Failure vs. True l^1-Aligned EGZ Concave Metric (L=4)
    # -------------------------------------------------------------------------
    ax = axes[0, 0]
    exp1 = results["exp1_probe1_vs_egz_L4"]
    b05 = exp1["beta_0.5"]
    b10 = exp1["beta_1.0"]
    b23 = exp1["beta_2.3"]

    tau = b05["egz_linkwise_l1al"]["tau"]
    pc05 = int(round(100.0 * b05["egz_linkwise_l1al"]["p_coal_final"]))
    pc10 = int(round(100.0 * b10["egz_linkwise_l1al"]["p_coal_final"]))
    ax.plot(tau, b05["egz_linkwise_l1al"]["rho_f_mean"], color="#1b9e77", ls="-", lw=2.3,
            label=rf"$\beta=0.5$ EGZ $\ell^1$-al ($\rho_f$, $p_{{\mathrm{{coal}}}}\to {pc05}\%$)")
    ax.plot(tau, b05["egz_linkwise_l1al"]["R2_mean"], color="#1b9e77", ls="-.", lw=1.4, alpha=0.8,
            label=r"$\beta=0.5$ EGZ $\ell^1$-al ($R_2$)")
    ax.plot(tau, b10["linkwise_naive"]["R2_mean"], color="#d95f02", ls=":", lw=1.7,
            label=r"$\beta=1.0$ Probe 1 naive ($R_2$ stalls)")
    ax.plot(tau, b10["egz_linkwise_l2al"]["rho_f_mean"], color="#d95f02", ls="--", lw=1.5,
            label=r"$\beta=1.0$ EGZ+$L^2$-al (shatters $p_{\mathrm{coal}}$)")
    ax.plot(tau, b10["egz_linkwise_l1al"]["rho_f_mean"], color="#d95f02", ls="-", lw=2.2,
            label=rf"$\beta=1.0$ EGZ $\ell^1$-al ($\rho_f$, $p_{{\mathrm{{coal}}}}\to {pc10}\%$)")
    ax.plot(tau, b23["eberle_global"]["rho_f_mean"], color="#7570b3", ls="--", lw=1.6,
            label=r"$\beta=2.3$ Global Eberle ($\rho_f$, $O(L^4)$ barrier)")
    ax.plot(tau, b23["egz_linkwise_l1al"]["rho_f_mean"], color="#e7298a", ls="-", lw=2.2,
            label=r"$\beta=2.3$ EGZ $\ell^1$-al ($\rho_f$, stalls)")
    ax.plot(tau, b23["egz_sticky_l2al"]["rho_f_mean"], color="#980043", ls="-.", lw=1.7,
            label=r"$\beta=2.3$ Sticky-EGZ ($\epsilon_{\mathrm{sync}}=0.6$)")

    ax.set_yscale("log")
    ax.set_ylim(0.085, 2.05)
    ax.set_xlabel(r"Langevin time $\tau$")
    ax.set_ylabel(r"Metric $\rho_f(\tau)$ or $R_2(\tau)$")
    ax.set_title(r"(a) Probe 1 Ablation vs. True $\ell^1$-Aligned EGZ ($L=4$)")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(loc="lower left", ncol=2, fontsize=6.6, frameon=True, framealpha=0.92)

    # Inset: exact coalesced link fraction p_coal(tau)
    ins_a = ax.inset_axes([0.56, 0.57, 0.41, 0.38])
    su2_L4_map = {r["beta"]: r for r in results["exp2_su2_volume_scan"]["L4"]}
    for bv, col in [(0.5, "#1b9e77"), (1.0, "#d95f02"), (1.5, "#7570b3"), (2.0, "#e7298a"), (2.3, "#666666")]:
        rec = su2_L4_map[bv]
        ins_a.plot(rec["egz"]["tau"], rec["egz"]["p_coal_mean"], color=col, lw=1.6, label=f"β={bv}")
    ins_a.plot(tau, b10["egz_linkwise_l2al"]["p_coal_mean"], color="#d95f02", ls=":", lw=1.2, label="β=1 L2-al")
    ins_a.set_title(r"Coalesced links $p_{\mathrm{coal}}(\tau)$", fontsize=7.5)
    ins_a.set_xlabel(r"$\tau$", fontsize=6.9)
    ins_a.set_ylim(-0.03, 0.85)
    ins_a.tick_params(labelsize=6.6)
    ins_a.grid(True, alpha=0.25)
    ins_a.legend(loc="upper left", ncol=2, fontsize=5.8, frameon=True, framealpha=0.90)

    # -------------------------------------------------------------------------
    # Panel (b): Volume Scaling L=3 vs L=4 (SU(2) vs Gapless U(1))
    # -------------------------------------------------------------------------
    ax = axes[0, 1]
    su2_L3 = results["exp2_su2_volume_scan"]["L3"]
    su2_L4 = results["exp2_su2_volume_scan"]["L4"]
    u1_L3 = results["exp4_u1_litmus"]["L3"]
    u1_L4 = results["exp4_u1_litmus"]["L4"]

    b_su2 = [r["beta"] for r in su2_L4]
    k_rho_L3 = [r["egz"]["kappa_rho_late"] for r in su2_L3]
    k_rho_L3_e = [r["egz"]["kappa_rho_late_err"] for r in su2_L3]
    k_rho_L4 = [r["egz"]["kappa_rho_late"] for r in su2_L4]
    k_rho_L4_e = [r["egz"]["kappa_rho_late_err"] for r in su2_L4]
    k_plq_L3 = [r["egz"]["kappa_plaq_late"] for r in su2_L3]
    k_plq_L4 = [r["egz"]["kappa_plaq_late"] for r in su2_L4]

    b_u1 = [r["beta"] for r in u1_L4]
    ku_rho_L3 = [r["egz"]["kappa_rho_late"] for r in u1_L3]
    ku_rho_L4 = [r["egz"]["kappa_rho_late"] for r in u1_L4]
    ku_plq_L3 = [r["egz"]["kappa_plaq_late"] for r in u1_L3]
    ku_plq_L4 = [r["egz"]["kappa_plaq_late"] for r in u1_L4]

    bcrit_dob = results["exp2_su2_volume_scan"]["beta_crit_dobrushin_L4"]
    bcrit_emp = results["exp2_su2_volume_scan"]["beta_crit_emp_rho_L4"]
    if bcrit_dob is not None:
        ax.axvspan(0.35, bcrit_dob, color="#d9f0d3", alpha=0.40,
                   label=rf"Strict Dobrushin–EGZ $>0$ ($\beta<{bcrit_dob:.2f}$)")
    if bcrit_emp is not None:
        ax.axvline(bcrit_emp, color="#7570b3", ls="-.", lw=1.4,
                   label=rf"SU(2) $\kappa_{{\mathrm{{EGZ}}}}(\rho_f)=0$ ($\beta\approx{bcrit_emp:.2f}$)")
    ax.axvline(1.01, color="#377eb8", ls=":", lw=1.4, label=r"U(1) Coulomb $\beta_c=1.01$")

    ax.errorbar(b_su2, k_rho_L4, yerr=k_rho_L4_e, fmt="o-", color="#7570b3", lw=2.1, capsize=3,
                label=r"SU(2) $L=4$ $\kappa_{\mathrm{EGZ}}(\rho_f)$")
    ax.errorbar(b_su2, k_rho_L3, yerr=k_rho_L3_e, fmt="o--", mfc="white", color="#7570b3", lw=1.5, capsize=3,
                label=r"SU(2) $L=3$ $\kappa_{\mathrm{EGZ}}(\rho_f)$")
    ax.plot(b_su2, k_plq_L4, "s-", color="#1b9e77", lw=1.6, label=r"SU(2) $L=4$ $\kappa_{\mathrm{EGZ}}(D_{\mathrm{plaq}})$")
    ax.plot(b_su2, k_plq_L3, "s--", mfc="white", color="#1b9e77", lw=1.2, label=r"SU(2) $L=3$ $\kappa_{\mathrm{EGZ}}(D_{\mathrm{plaq}})$")

    ax.plot(b_u1, ku_rho_L4, "D-", color="#377eb8", lw=1.7, label=r"U(1) $L=4$ $\kappa_{\mathrm{EGZ}}(\rho_f)$")
    ax.plot(b_u1, ku_rho_L3, "D--", mfc="white", color="#377eb8", lw=1.2, label=r"U(1) $L=3$ $\kappa_{\mathrm{EGZ}}(\rho_f)$")
    ax.plot(b_u1, ku_plq_L4, "^-", color="#08519c", lw=1.3, alpha=0.85, label=r"U(1) $L=4$ $\kappa_{\mathrm{EGZ}}(D_{\mathrm{plaq}})$")
    ax.plot(b_u1, ku_plq_L3, "^--", mfc="white", color="#08519c", lw=1.1, alpha=0.85, label=r"U(1) $L=3$ $\kappa_{\mathrm{EGZ}}(D_{\mathrm{plaq}})$")

    ax.axhline(0.0, color="black", lw=0.9)
    ax.set_xlim(0.35, 2.72)
    y_min_b = min(min(k_rho_L4), min(k_rho_L3), min(ku_rho_L4), -0.25) - 0.08
    y_max_b = max(max(k_rho_L4), max(k_rho_L3), max(ku_rho_L3), 0.55) * 1.18
    ax.set_ylim(y_min_b, y_max_b)
    ax.set_xlabel(r"Inverse coupling $\beta$")
    ax.set_ylabel(r"Late-time EGZ contraction rate $\kappa$ ($\tau \geq 0.4$)")
    ax.set_title("(b) Volume Scaling ($L=3$ vs. $L=4$): 4D SU(2) vs. Gapless U(1)")
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper right", ncol=2, fontsize=6.4, frameon=True, framealpha=0.92)

    # -------------------------------------------------------------------------
    # Panel (c): Exact Per-Link EGZ Dobrushin-Eberle Drift Balance (L=3 & L=4)
    # -------------------------------------------------------------------------
    ax = axes[1, 0]
    db4 = [r["egz"]["drift_balance"] for r in su2_L4]
    db3 = [r["egz"]["drift_balance"] for r in su2_L3]

    k_ric_ito_4 = [d["kappa_ric_plus_ito"] for d in db4]
    k_self_4 = [d["kappa_self_total"] for d in db4]
    k_cross_dob_4 = [d["kappa_cross_dob_emp"] for d in db4]
    k_coal_kick_4 = [d["kappa_coal_kick"] for d in db4]
    margin_dob_4 = [d["dobrushin_margin"] for d in db4]
    margin_dob_3 = [d["dobrushin_margin"] for d in db3]
    net_sig_4 = [d["kappa_net_signed"] for d in db4]

    ax.plot(b_su2, k_ric_ito_4, "^:", color="#1b9e77", lw=1.6,
            label=r"(i) Single-link Ricci + concave Itô $\kappa_{\mathrm{Ric+It\hat{o}}}$")
    ax.plot(b_su2, k_self_4, "o-", color="#2166ac", lw=2.0,
            label=r"(i)+(ii) Total self-contraction $\kappa_{\mathrm{self}}$ ($L=4$)")
    ax.plot(b_su2, k_cross_dob_4, "s-", color="#b2182b", lw=2.0,
            label=r"(iii) 18-neighbor Dobrushin $\kappa_{\mathrm{cross}}^{\mathrm{Dob}}$")
    ax.plot(b_su2, k_coal_kick_4, "x--", color="#e66101", lw=1.4,
            label=r"Coalesced-link uncoalescing kick $f'(0)|g_1-g_2|$")
    ax.plot(b_su2, margin_dob_4, "D-", color="#000000", lw=2.2,
            label=r"Strict margin $\kappa_{\mathrm{self}} - \kappa_{\mathrm{cross}}^{\mathrm{Dob}}$ ($L=4$)")
    ax.plot(b_su2, margin_dob_3, "D--", mfc="white", color="#000000", lw=1.3,
            label=r"Strict margin ($L=3$, volume-indep.)")
    ax.plot(b_su2, net_sig_4, "P-.", color="#7570b3", lw=1.6,
            label=r"Net signed Itô rate $\kappa_{\mathrm{self}} - \kappa_{\mathrm{cross}}^{\mathrm{signed}}$")

    ax.axhline(0.0, color="black", lw=1.0)
    if bcrit_dob is not None:
        ax.axvline(bcrit_dob, color="#b2182b", ls=":", lw=1.6)
        ax.annotate(
            rf"$\beta_{{\mathrm{{crit}}}}^{{\mathrm{{Dob}}}} \approx {bcrit_dob:.2f}$",
            xy=(bcrit_dob, 0.0),
            xytext=(bcrit_dob + 0.16, 1.35),
            arrowprops=dict(arrowstyle="->", color="#b2182b", lw=1.2),
            fontsize=8.3, fontweight="bold", color="#b2182b",
            bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#b2182b", alpha=0.90),
        )
    ax.axhspan(-4.0, 0.0, color="#fddbc7", alpha=0.22)
    y_lo_c = min(min(margin_dob_4) - 0.35, -0.8)
    y_hi_c = max(max(k_self_4), max(k_cross_dob_4)) * 1.15
    ax.set_ylim(y_lo_c, y_hi_c)
    ax.set_xlim(0.42, 2.70)
    ax.set_xlabel(r"Inverse coupling $\beta$")
    ax.set_ylabel(r"Exact per-link EGZ Itô drift rate")
    ax.set_title("(c) Exact Per-Link EGZ Dobrushin–Eberle Drift Balance (4D SU(2))")
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", fontsize=6.7, frameon=True, framealpha=0.92)

    # -------------------------------------------------------------------------
    # Panel (d): Multiscale Wilson Flow & 2^4-Blocked Coarse EGZ (beta=2.3, 2.6)
    # -------------------------------------------------------------------------
    ax = axes[1, 1]
    wf23 = results["exp3_wilson_flow_multiscale"]["beta_2.3"]["flow_records"]
    wf26 = results["exp3_wilson_flow_multiscale"]["beta_2.6"]["flow_records"]
    t_fl = [r["t_flow"] for r in wf23]

    lmax23 = [r["lambda_max_inst"] for r in wf23]
    lmax26 = [r["lambda_max_inst"] for r in wf26]
    reheat23 = [r["lambda_max_after_bare_uv_reheat"] for r in wf23]
    be23 = [r["pointwise_BE_fine"] for r in wf23]
    be26 = [r["pointwise_BE_fine"] for r in wf26]
    beff23 = [r["coarse_2to4_beta_eff_SD"] for r in wf23]
    beff26 = [r["coarse_2to4_beta_eff_SD"] for r in wf26]

    ax.plot(t_fl, lmax23, "o-", color="#b2182b", lw=2.2,
            label=r"$\beta=2.3$: $\lambda_{\max}^{\mathrm{inst}}(t_{\mathrm{flow}})$ (crushed $<0$!)")
    ax.plot(t_fl, lmax26, "o--", mfc="white", color="#b2182b", lw=1.6,
            label=r"$\beta=2.6$: $\lambda_{\max}^{\mathrm{inst}}(t_{\mathrm{flow}})$")
    ax.plot(t_fl, reheat23, "^:", color="#e66101", lw=1.5,
            label=r"$\beta=2.3$: $\lambda_{\max}$ after bare UV noise reheat")
    ax.plot(t_fl, be23, "s-", color="#2166ac", lw=1.9,
            label=r"$\beta=2.3$: Pointwise BE $1+\lambda_{\min}^{\mathrm{Savvidy}}$")
    ax.plot(t_fl, be26, "s--", mfc="white", color="#2166ac", lw=1.4,
            label=r"$\beta=2.6$: Pointwise BE $1+\lambda_{\min}^{\mathrm{Savvidy}}$")

    ax.axhline(0.0, color="black", lw=1.0)
    ax.set_xlim(-0.015, 0.52)
    y_lo_d = min(min(be23), min(be26), min(lmax23), min(lmax26)) - 0.45
    y_hi_d = max(max(reheat23), max(lmax23), 1.0) + 0.55
    ax.set_ylim(y_lo_d, y_hi_d)
    ax.set_xlabel(r"Luscher Wilson flow time $t_{\mathrm{flow}}$ ($r_{\mathrm{smear}} = \sqrt{8t}$)")
    ax.set_ylabel(r"Lyapunov exponent $\lambda_{\max}$ / Pointwise BE")
    ax.set_title(r"(d) Multiscale Wilson Flow & $2^4$-Blocked RG ($\beta=2.3, 2.6$)")
    ax.grid(True, alpha=0.25)
    ax.legend(loc="lower right", fontsize=6.7, frameon=True, framealpha=0.92)

    # Inset: 2^4-blocked beta_eff(t_flow) placed cleanly in empty left-mid white space
    ins_d = ax.inset_axes([0.07, 0.27, 0.42, 0.34])
    ins_d.plot(t_fl, beff23, "o-", color="#7570b3", lw=1.8, ms=4, label=r"$\beta=2.3 \to \beta_{\mathrm{eff}}(t)$")
    ins_d.plot(t_fl, beff26, "s-", color="#e7298a", lw=1.8, ms=4, label=r"$\beta=2.6 \to \beta_{\mathrm{eff}}(t)$")
    if bcrit_dob is not None:
        ins_d.axhline(bcrit_dob, color="#b2182b", ls=":", lw=1.2, label=rf"$\beta_{{\mathrm{{crit}}}}^{{\mathrm{{Dob}}}}={bcrit_dob:.2f}$")
    if bcrit_emp is not None:
        ins_d.axhline(bcrit_emp, color="#1b9e77", ls="-.", lw=1.2, label=rf"$\beta_{{\mathrm{{crit}}}}^{{\mathrm{{EGZ}}}}={bcrit_emp:.2f}$")
    ins_d.set_title(rf"$2^4$-block $\beta_{{\mathrm{{eff}}}}^{{\mathrm{{SD}}}}$ ($t=0$: $2.3\to {beff23[0]:.2f}$)", fontsize=7.3)
    ins_d.set_xlabel(r"$t_{\mathrm{flow}}$", fontsize=6.9)
    ins_d.tick_params(labelsize=6.6)
    ins_d.grid(True, alpha=0.25)
    ins_d.legend(loc="upper left", fontsize=5.8, frameon=True, framealpha=0.90)

    fig.tight_layout(rect=(0.0, 0.01, 1.0, 0.955))
    fig.savefig(out_path)
    plt.close(fig)


# =============================================================================
# 7. MAIN DRIVER
# =============================================================================

def main() -> None:
    t_start = time.perf_counter()
    rng = np.random.default_rng(20261225)

    tbl4 = build_lattice_tables(4)
    tbl3 = build_lattice_tables(3)
    tbl2 = build_lattice_tables(2)
    dt = 0.01
    n_steps = 150  # T = 1.50 Langevin time

    # -------------------------------------------------------------------------
    # Experiments 1 & 2: 4D SU(2) Volume-Scaling Stress Test (L=3 vs L=4)
    # across beta in {0.5, 1.0, 1.5, 2.0, 2.3, 2.6} + Probe 1 / sticky comparisons
    # -------------------------------------------------------------------------
    betas_su2 = [0.5, 1.0, 1.5, 2.0, 2.3, 2.6]
    su2_L4_list: List[Dict[str, object]] = []
    su2_L3_list: List[Dict[str, object]] = []
    exp1_comp: Dict[str, object] = {}
    sticky_vol: Dict[str, Dict[str, object]] = {}
    wf_seed_configs: Dict[float, Tuple[np.ndarray, np.ndarray]] = {}

    for beta in betas_su2:
        # L = 4 run (M = 5 pairs)
        M4 = 5
        V4 = int(tbl4["V"])
        U_both4 = rng.standard_normal((2 * M4, 4, V4, 4))
        U_both4 /= np.linalg.norm(U_both4, axis=-1, keepdims=True)
        su2_metro_thermalize(U_both4, beta, tbl4, rng, n_sweeps=16, n_hits=3)
        U0_4, Ut0_4 = U_both4[:M4], U_both4[M4:]
        metro_plaq_4 = float(np.mean(su2_plaquettes(U0_4, tbl4["fwd"])))
        U0_4_al = su2_gauge_align_l2(U0_4, Ut0_4, tbl4, n_sweeps=12)

        if abs(beta - 2.3) < 1e-9 or abs(beta - 2.6) < 1e-9:
            wf_seed_configs[float(beta)] = (U0_4[:4].copy(), Ut0_4[:4].copy())

        res_egz_4 = run_su2_ensemble(
            U0_4_al, Ut0_4, beta, tbl4, rng,
            mode="egz_linkwise", align_mode="l1_egz", eps_sync=EPS_SYNC_PURE,
            dt=dt, n_steps=n_steps, align_every=10, collect_drift=True,
        )
        su2_L4_list.append({
            "beta": float(beta),
            "L": 4,
            "N_links": int(tbl4["N_links"]),
            "M_pairs": M4,
            "metropolis_plaq_mean": metro_plaq_4,
            "egz": res_egz_4,
        })

        # Experiment 1 direct comparisons on L=4 at beta = 0.5, 1.0, 2.3
        if abs(beta - 0.5) < 1e-9:
            exp1_comp["beta_0.5"] = {
                "beta": 0.5,
                "egz_linkwise_l1al": res_egz_4,
            }
        if abs(beta - 1.0) < 1e-9 or abs(beta - 2.3) < 1e-9:
            res_glob = run_su2_ensemble(
                U0_4_al[:4], Ut0_4[:4], beta, tbl4, rng,
                mode="eberle_global", align_mode="l2", dt=dt, n_steps=n_steps, align_every=10,
            )
            res_naive = run_su2_ensemble(
                U0_4_al[:4], Ut0_4[:4], beta, tbl4, rng,
                mode="linkwise_naive", align_mode="l2", dt=dt, n_steps=n_steps, align_every=10,
            )
            res_l2al = run_su2_ensemble(
                U0_4_al[:4], Ut0_4[:4], beta, tbl4, rng,
                mode="egz_linkwise", align_mode="l2", eps_sync=EPS_SYNC_PURE,
                dt=dt, n_steps=n_steps, align_every=10,
            )
            res_sticky_4 = run_su2_ensemble(
                U0_4_al[:4], Ut0_4[:4], beta, tbl4, rng,
                mode="egz_sticky", align_mode="l2", eps_sync=EPS_SYNC_STICKY,
                dt=dt, n_steps=n_steps, align_every=10,
            )
            exp1_comp[f"beta_{beta:.1f}"] = {
                "beta": float(beta),
                "egz_linkwise_l1al": res_egz_4,
                "egz_linkwise_l2al": res_l2al,
                "egz_sticky_l2al": res_sticky_4,
                "eberle_global": res_glob,
                "linkwise_naive": res_naive,
            }
            sticky_vol[f"beta_{beta:.1f}"] = {"L4": res_sticky_4}

        # L = 3 run (M = 6 pairs)
        M3 = 6
        V3 = int(tbl3["V"])
        U_both3 = rng.standard_normal((2 * M3, 4, V3, 4))
        U_both3 /= np.linalg.norm(U_both3, axis=-1, keepdims=True)
        su2_metro_thermalize(U_both3, beta, tbl3, rng, n_sweeps=16, n_hits=3)
        U0_3, Ut0_3 = U_both3[:M3], U_both3[M3:]
        metro_plaq_3 = float(np.mean(su2_plaquettes(U0_3, tbl3["fwd"])))
        U0_3_al = su2_gauge_align_l2(U0_3, Ut0_3, tbl3, n_sweeps=12)

        res_egz_3 = run_su2_ensemble(
            U0_3_al, Ut0_3, beta, tbl3, rng,
            mode="egz_linkwise", align_mode="l1_egz", eps_sync=EPS_SYNC_PURE,
            dt=dt, n_steps=n_steps, align_every=10, collect_drift=True,
        )
        su2_L3_list.append({
            "beta": float(beta),
            "L": 3,
            "N_links": int(tbl3["N_links"]),
            "M_pairs": M3,
            "metropolis_plaq_mean": metro_plaq_3,
            "egz": res_egz_3,
        })

        if abs(beta - 1.0) < 1e-9 or abs(beta - 2.3) < 1e-9:
            res_sticky_3 = run_su2_ensemble(
                U0_3_al[:5], Ut0_3[:5], beta, tbl3, rng,
                mode="egz_sticky", align_mode="l2", eps_sync=EPS_SYNC_STICKY,
                dt=dt, n_steps=n_steps, align_every=10,
            )
            sticky_vol[f"beta_{beta:.1f}"]["L3"] = res_sticky_3

    # Compute exact critical beta_crit^EGZ crossings
    margins_dob_L4 = [r["egz"]["drift_balance"]["dobrushin_margin"] for r in su2_L4_list]
    margins_dob_L3 = [r["egz"]["drift_balance"]["dobrushin_margin"] for r in su2_L3_list]
    net_sig_L4 = [r["egz"]["drift_balance"]["kappa_net_signed"] for r in su2_L4_list]
    emp_rho_L4 = [r["egz"]["kappa_rho_late"] for r in su2_L4_list]
    emp_rho_L3 = [r["egz"]["kappa_rho_late"] for r in su2_L3_list]

    bcrit_dob_L4 = find_zero_crossing(betas_su2, margins_dob_L4)
    bcrit_dob_L3 = find_zero_crossing(betas_su2, margins_dob_L3)
    bcrit_signed_L4 = find_zero_crossing(betas_su2, net_sig_L4)
    bcrit_emp_L4 = find_zero_crossing(betas_su2, emp_rho_L4)
    bcrit_emp_L3 = find_zero_crossing(betas_su2, emp_rho_L3)

    # -------------------------------------------------------------------------
    # Experiment 3: Multiscale Wilson-Flow & 2^4-Blocked Coarse EGZ (beta=2.3, 2.6)
    # -------------------------------------------------------------------------
    exp3_wf: Dict[str, object] = {}
    for beta in [2.3, 2.6]:
        Ua, Ub = wf_seed_configs[beta]
        exp3_wf[f"beta_{beta:.1f}"] = run_wilson_flow_multiscale_experiment(
            beta, Ua, Ub, tbl4, tbl2, rng, dt_lang=dt
        )

    # -------------------------------------------------------------------------
    # Experiment 4: 4D Compact U(1) Litmus Test (L=3 vs L=4, beta=0.4,0.8,1.3,1.8)
    # -------------------------------------------------------------------------
    betas_u1 = [0.4, 0.8, 1.3, 1.8]
    u1_L4_list: List[Dict[str, object]] = []
    u1_L3_list: List[Dict[str, object]] = []
    for beta in betas_u1:
        M4u = 5
        V4 = int(tbl4["V"])
        th_both4 = rng.uniform(-math.pi, math.pi, size=(2 * M4u, 4, V4))
        u1_metro_thermalize(th_both4, beta, tbl4, rng, n_sweeps=18, n_hits=3)
        th0_4, tht0_4 = th_both4[:M4u], th_both4[M4u:]
        th0_4_al = u1_gauge_align_l2(th0_4, tht0_4, tbl4, n_sweeps=12)
        res_u1_4 = run_u1_ensemble(
            th0_4_al, tht0_4, beta, tbl4, rng,
            mode="egz_linkwise", align_mode="l1_egz", eps_sync=EPS_SYNC_PURE,
            dt=dt, n_steps=n_steps, align_every=10, collect_drift=True,
        )
        u1_L4_list.append({
            "beta": float(beta),
            "L": 4,
            "N_links": int(tbl4["N_links"]),
            "egz": res_u1_4,
        })

        M3u = 6
        V3 = int(tbl3["V"])
        th_both3 = rng.uniform(-math.pi, math.pi, size=(2 * M3u, 4, V3))
        u1_metro_thermalize(th_both3, beta, tbl3, rng, n_sweeps=18, n_hits=3)
        th0_3, tht0_3 = th_both3[:M3u], th_both3[M3u:]
        th0_3_al = u1_gauge_align_l2(th0_3, tht0_3, tbl3, n_sweeps=12)
        res_u1_3 = run_u1_ensemble(
            th0_3_al, tht0_3, beta, tbl3, rng,
            mode="egz_linkwise", align_mode="l1_egz", eps_sync=EPS_SYNC_PURE,
            dt=dt, n_steps=n_steps, align_every=10, collect_drift=True,
        )
        u1_L3_list.append({
            "beta": float(beta),
            "L": 3,
            "N_links": int(tbl3["N_links"]),
            "egz": res_u1_3,
        })

    sim_elapsed = time.perf_counter() - t_start

    results: Dict[str, object] = {
        "metadata": {
            "script": Path(__file__).name,
            "sim_runtime_seconds": float(sim_elapsed),
            "dt": dt,
            "n_steps": n_steps,
            "T_langevin": float(dt * n_steps),
            "egz_metric": f"rho_f = (1/N_l) sum_l (1 - exp(-{C_EGZ} * r_l))",
            "C_EGZ": C_EGZ,
            "EPS_SYNC_PURE": EPS_SYNC_PURE,
            "EPS_SYNC_STICKY": EPS_SYNC_STICKY,
            "EPS_COAL": EPS_COAL,
            "SU2_metric": "canonical <X,Y>=-tr(XY), isometric to S^3(sqrt(2)), Ric_can=+1.0",
            "U1_metric": "standard S^1(1), Ric=0.0",
        },
        "exp1_probe1_vs_egz_L4": exp1_comp,
        "exp2_su2_volume_scan": {
            "betas": betas_su2,
            "L3": su2_L3_list,
            "L4": su2_L4_list,
            "sticky_sync_volume_check": sticky_vol,
            "beta_crit_dobrushin_L3": bcrit_dob_L3,
            "beta_crit_dobrushin_L4": bcrit_dob_L4,
            "beta_crit_signed_L4": bcrit_signed_L4,
            "beta_crit_emp_rho_L3": bcrit_emp_L3,
            "beta_crit_emp_rho_L4": bcrit_emp_L4,
        },
        "exp3_wilson_flow_multiscale": exp3_wf,
        "exp4_u1_litmus": {
            "betas": betas_u1,
            "L3": u1_L3_list,
            "L4": u1_L4_list,
        },
    }

    png_path = OUT_DIR / "ym_wallbreaker1_egz_multiscale.png"
    json_path = OUT_DIR / "ym_wallbreaker1_results.json"

    make_four_panel_figure(results, png_path)
    total_time = time.perf_counter() - t_start
    results["metadata"]["total_runtime_seconds"] = float(total_time)

    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2, allow_nan=False)

    # -------------------------------------------------------------------------
    # Print Brutally Honest Quantitative Summary
    # -------------------------------------------------------------------------
    print(f"YM Wall-Breaker 1 completed in {total_time:.2f}s (sim: {sim_elapsed:.2f}s)")

    print("\n=== EXP 1: Probe 1 Naive Linkwise vs. L2-al vs. Global Eberle vs. True l1-EGZ (L=4) ===")
    for bkey in ("beta_1.0", "beta_2.3"):
        d = exp1_comp[bkey]
        print(f"  [{bkey}]")
        for mname in ("linkwise_naive", "egz_linkwise_l2al", "eberle_global", "egz_linkwise_l1al", "egz_sticky_l2al"):
            r = d[mname]
            print(
                f"    {mname:18s} | rho_f: {r['rho_f_init']:.3f}->{r['rho_f_final']:.4f} "
                f"(k_rho={r['kappa_rho_late']:+.3f}+/-{r['kappa_rho_late_err']:.3f}) | "
                f"R2: {r['R2_init']:.3f}->{r['R2_final']:.4f} (k_R2={r['kappa_R2_late']:+.3f}) | "
                f"p_coal={r['p_coal_final']:.3f} | k_plaq={r['kappa_plaq_late']:+.3f}"
            )

    print("\n=== EXP 2: 4D SU(2) Volume Scaling L=3 vs L=4 & Exact Dobrushin-EGZ Balance ===")
    for r3, r4 in zip(su2_L3_list, su2_L4_list):
        e3, e4 = r3["egz"], r4["egz"]
        b4 = e4["drift_balance"]
        b3 = e3["drift_balance"]
        print(
            f"  beta={r4['beta']:3.1f} | "
            f"L=3: k_rho={e3['kappa_rho_late']:+.3f}+/-{e3['kappa_rho_late_err']:.3f}, k_plq={e3['kappa_plaq_late']:+.3f}, p_coal={e3['p_coal_final']:.3f} | "
            f"L=4: k_rho={e4['kappa_rho_late']:+.3f}+/-{e4['kappa_rho_late_err']:.3f}, k_plq={e4['kappa_plaq_late']:+.3f}, p_coal={e4['p_coal_final']:.3f}"
        )
        print(
            f"           | Drift(L=4): Ric+Ito={b4['kappa_ric_plus_ito']:+.2f}, self_act={b4['kappa_self_act']:+.2f}, "
            f"self_tot={b4['kappa_self_total']:+.2f}, cross_Dob={b4['kappa_cross_dob_emp']:+.2f} "
            f"(coal_kick={b4['kappa_coal_kick']:+.2f}), cross_sig={b4['kappa_cross_signed']:+.2f} | "
            f"Dob_m(L4/L3)={b4['dobrushin_margin']:+.2f}/{b3['dobrushin_margin']:+.2f} | "
            f"net_Ito={b4['kappa_net_signed']:+.2f} (emp={b4['emp_step_kappa_mean']:+.2f})"
        )
    print(f"  => Exact beta_crit (strict Dobrushin-EGZ margin = 0): L=3: {bcrit_dob_L3}, L=4: {bcrit_dob_L4}")
    print(f"  => Exact beta_crit (signed net Ito = 0, L=4): {bcrit_signed_L4}")
    print(f"  => Exact beta_crit (empirical k_rho = 0): L=3: {bcrit_emp_L3}, L=4: {bcrit_emp_L4}")
    print("  Sticky-Sync EGZ (eps_sync=0.60, L2-al) volume check:")
    for bkey in ("beta_1.0", "beta_2.3"):
        s3 = sticky_vol[bkey]["L3"]
        s4 = sticky_vol[bkey]["L4"]
        print(
            f"    {bkey} | L=3: k_rho={s3['kappa_rho_late']:+.3f}+/-{s3['kappa_rho_late_err']:.3f}, k_plq={s3['kappa_plaq_late']:+.3f} | "
            f"L=4: k_rho={s4['kappa_rho_late']:+.3f}+/-{s4['kappa_rho_late_err']:.3f}, k_plq={s4['kappa_plaq_late']:+.3f}"
        )

    print("\n=== EXP 3: Multiscale Wilson Flow & 2^4-Blocked Coarse EGZ (L=4 -> L_c=2) ===")
    for bkey in ("beta_2.3", "beta_2.6"):
        wf = exp3_wf[bkey]
        print(f"  [{bkey}] (t=0 pert d_rms={wf['pert_t0_d_rms']:.4f}, d_plaq={wf['pert_t0_d_plaq']:.4f})")
        for rec in wf["flow_records"]:
            cb = rec["coarse_2to4_drift_balance"]
            print(
                f"    t={rec['t_flow']:4.2f} (r_sm={rec['r_smear_lat']:.2f}) | "
                f"<P>={rec['fine_plaq_mean']:.3f} Pmin={rec['fine_plaq_min']:+.3f} BE_p={rec['pointwise_BE_fine']:+5.2f} | "
                f"lmax_inst={rec['lambda_max_inst']:+.3f} (reheat={rec['lambda_max_after_bare_uv_reheat']:+.3f}) "
                f"d_rat={rec['pert_d_rms_ratio']:.3f} | "
                f"2^4-blk: <Pc>={rec['coarse_2to4_plaq_mean']:.3f} b_eff={rec['coarse_2to4_beta_eff_SD']:.2f} "
                f"k_EGZ={rec['coarse_2to4_kappa_rho_late']:+.3f} p_coal={rec['coarse_2to4_p_coal_final']:.3f} "
                f"Dob_m={cb.get('dobrushin_margin', 0.0):+.2f}"
            )

    print("\n=== EXP 4: 4D Compact U(1) Litmus Test (Ric=0, L=3 vs L=4) ===")
    for r3, r4 in zip(u1_L3_list, u1_L4_list):
        e3, e4 = r3["egz"], r4["egz"]
        d4 = e4["drift_balance"]
        d3 = e3["drift_balance"]
        print(
            f"  beta={r4['beta']:3.1f} | "
            f"L=3: k_rho={e3['kappa_rho_late']:+.3f}+/-{e3['kappa_rho_late_err']:.3f}, k_plq={e3['kappa_plaq_late']:+.3f}, p_coal={e3['p_coal_final']:.3f} | "
            f"L=4: k_rho={e4['kappa_rho_late']:+.3f}+/-{e4['kappa_rho_late_err']:.3f}, k_plq={e4['kappa_plaq_late']:+.3f}, p_coal={e4['p_coal_final']:.3f} | "
            f"Dob_m(L4/L3)={d4['dobrushin_margin']:+.2f}/{d3['dobrushin_margin']:+.2f}"
        )

    print(f"\nSaved: {json_path.name}, {png_path.name}")


if __name__ == "__main__":
    main()
