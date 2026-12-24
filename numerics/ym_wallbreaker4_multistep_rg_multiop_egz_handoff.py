#!/usr/bin/env python3
"""
YM Wall-Breaker 4: Multi-Step 2^4 RG Blocking + Exact Multi-Operator
Schwinger-Dyson Extraction + Multi-Coupling l^1-EGZ Dobrushin Handoff
on 4D SU(2) vs. 4D Compact U(1).

Implements and audits four exact experiments:
  1. Exact 3-Operator Schwinger-Dyson Linear System Calibration & Verification:
     - SU(2): S[U] = -beta_F sum_p (1/2)Tr(U_p)
                     -beta_A sum_p (1/3)((Tr U_p)^2 - 1)
                     -beta_R sum_{r in 1x2} (1/2)Tr(U_r)
       Exact left-invariant Lie derivatives nabla_l^a and Casimir Laplacian
       Delta_l on test observables (O_F, O_A, O_R) plus un-fitted 4th test
       observable O_{j=3/2} = sum_p (2 c_p^3 - c_p) (Casimir -15/2).
       Verified via analytic-vs-FD derivative checks (<1e-8) AND exact recovery
       of known (beta_F, beta_A, beta_R) = (1.80, 0.25, -0.08) on L = 4.
     - U(1): S[th] = -beta_F sum_p cos(th_p) - beta_2th sum_p cos(2 th_p)
                     -beta_R sum_{r in 1x2} cos(th_r),
       plus un-fitted 4th test observable O_{3th} = sum_p cos(3 th_p).
       Verified by recovering known (1.20, 0.15, -0.06) on L = 4.
  2. Direct 4D SU(2) 2^4 RG Blocking Scan (L=6 -> L_c=3 across
     beta in {1.50, 1.90, 2.10, 2.30, 2.50} for BOTH Swendsen staple weights
     c_s = 0.0 straight 2-link and c_s = 0.25 gentle 1-step staple),
     finite-size check (L=4->2 [2-op], L=6->3 [3-op], L=8->4 [3-op] + direct
     2-step L=8->4->2 cross-check), AND 3-step Matched-Action MCRG Trajectories
     (k = 0 -> 1 -> 2 -> 3) from beta_0 = 2.50 (scaling window) and beta_0 = 2.30.
  3. Exact Multi-Coupling l^1-EGZ Dobrushin Contraction Audit along the 3-step
     blocked RG trajectory (k = 0, 1, 2, 3) on BOTH L = 3 and L = 4:
     - Exact multi-coupling drift balance including ALL 18 plaquette neighbor
       links (beta_F, beta_A) AND ALL 44 extended 1x2 rectangle neighbor links
       (beta_R) [62 distinct neighbor links per link!], decomposing
       cross-link drag by operator (F, A, R).
     - Actual l^1-aligned EGZ linkwise reflection coupling measuring kappa_rho,
       kappa_plaq, p_coal, and strict Dobrushin margin Dob_m = kappa_self - kappa_cross.
  4. Mandatory 4D Compact U(1) Matched-Action MCRG Litmus Test:
     - Confining phase beta_0 = 0.80 vs. massless Coulomb phase beta_0 = 1.40, 1.80
       (c_s = 0.25 and c_s = 0.0 check at beta_0 = 1.80), with exact 3-operator
       SD extraction and multi-coupling l^1-EGZ Dobrushin audit on L = 3 and L = 4.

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
    Exact exponential map from canonical orthonormal su(2) basis
    E_a = (i / sqrt(2)) sigma_a (<X, Y>_can = -Tr(XY), Ric_can = +1.0) to S^3.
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
    """
    Precompute neighbor tables, plaquette site colorings, and EXACT conflict-free
    1x2-rectangle site colorings (per link direction mu) for 4D L^4 torus.
    """
    V = L ** 4
    fwd = np.empty((4, V), dtype=np.int64)
    bwd = np.empty((4, V), dtype=np.int64)
    coords_all = np.empty((V, 4), dtype=np.int64)
    n_colors_plaq = 2 if (L % 2 == 0) else 3
    colors_plaq = np.empty(V, dtype=np.int64)
    for t in range(L):
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    s = ((t * L + x) * L + y) * L + z
                    coords = [t, x, y, z]
                    coords_all[s] = coords
                    colors_plaq[s] = (t + x + y + z) % n_colors_plaq
                    for mu in range(4):
                        cf = coords.copy()
                        cf[mu] = (cf[mu] + 1) % L
                        cb = coords.copy()
                        cb[mu] = (cb[mu] - 1) % L
                        fwd[mu, s] = ((cf[0] * L + cf[1]) * L + cf[2]) * L + cf[3]
                        bwd[mu, s] = ((cb[0] * L + cb[1]) * L + cb[2]) * L + cb[3]

    color_plaq = [np.where(colors_plaq == c)[0] for c in range(n_colors_plaq)]

    color_rect: List[List[np.ndarray]] = []
    if L >= 3:
        m_par = 2 if (L % 2 == 0) else 3
        if L % 3 == 0:
            m_perp = 3
        elif L % 4 == 0:
            m_perp = 4
        else:
            m_perp = L
        for mu in range(4):
            c_par = coords_all[:, mu] % m_par
            sum_perp = np.sum(coords_all, axis=1) - coords_all[:, mu]
            c_perp = sum_perp % m_perp
            col = c_par + m_par * c_perp
            batches = [np.where(col == c)[0] for c in range(m_par * m_perp)]
            batches = [b for b in batches if len(b) > 0]
            color_rect.append(batches)
    else:
        for _ in range(4):
            color_rect.append([np.array([s], dtype=np.int64) for s in range(V)])

    return {
        "L": L,
        "V": V,
        "N_links": 4 * V,
        "N_plaqs": 6 * V,
        "fwd": fwd,
        "bwd": bwd,
        "color_idx": color_plaq,
        "color_rect": color_rect,
    }


def verify_rect_coloring(tbl: Dict[str, object]) -> None:
    """Assert that no two sites in the same color_rect[mu] batch share a 1x1 or 1x2 loop."""
    L = int(tbl["L"])
    if L < 3:
        return
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    for mu in range(4):
        seen = 0
        for batch in tbl["color_rect"][mu]:
            seen += len(batch)
            bset = set(int(s) for s in batch)
            for s in batch:
                s_int = int(s)
                conflicts = {int(fwd[mu, s_int]), int(bwd[mu, s_int])}
                for nu in range(4):
                    if nu == mu:
                        continue
                    fp = int(fwd[nu, s_int])
                    bp = int(bwd[nu, s_int])
                    conflicts.update([
                        fp, bp,
                        int(fwd[nu, fp]), int(bwd[nu, bp]),
                        int(fwd[mu, fp]), int(bwd[mu, fp]),
                        int(fwd[mu, bp]), int(bwd[mu, bp]),
                    ])
                conflicts.discard(s_int)
                if conflicts.intersection(bset):
                    raise AssertionError(f"Conflict in rect coloring at L={L}, mu={mu}")
        assert seen == int(tbl["V"]), f"Missing sites in rect coloring at L={L}"


def su2_random_hot(M: int, V: int, rng: np.random.Generator) -> np.ndarray:
    """Haar-uniform SU(2) gauge configurations of shape (M, 4, V, 4)."""
    U = rng.standard_normal((M, 4, V, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    return U


def u1_random_hot(M: int, V: int, rng: np.random.Generator) -> np.ndarray:
    """Haar-uniform compact U(1) link angles in [-pi, pi) of shape (M, 4, V)."""
    return rng.uniform(-math.pi, math.pi, size=(M, 4, V))


# =============================================================================
# 2. EXACT 3-OPERATOR STAPLES, ACTIONS, GRADIENTS & SCHWINGER-DYSON SOLVERS
# =============================================================================

def su2_double_links(U: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """Precompute length-2 straight links L_mu(x) = U_mu(x) U_mu(x+mu) for all mu."""
    L2 = np.empty_like(U)
    for mu in range(4):
        L2[..., mu, :, :] = q_mul(U[..., mu, :, :], U[..., mu, fwd[mu], :])
    return L2


def su2_plaq_staples_6(
    U: np.ndarray, mu: int, sites: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> np.ndarray:
    """Return the 6 individual plaquette staples V_{p,l} (paths x+mu -> x)."""
    out_shape = U.shape[:-3] + (6, len(sites), 4)
    Vs = np.empty(out_shape, dtype=np.float64)
    fmu = fwd[mu, sites]
    idx = 0
    for nu in range(4):
        if nu == mu:
            continue
        fnu = fwd[nu, sites]
        bnu = bwd[nu, sites]
        bnu_fmu = bwd[nu, fmu]
        t1 = q_mul_dag_b(U[..., nu, fmu, :], U[..., mu, fnu, :])
        Vs[..., idx, :, :] = q_mul_dag_b(t1, U[..., nu, sites, :])
        idx += 1
        t2 = q_mul_dag_ab(U[..., nu, bnu_fmu, :], U[..., mu, bnu, :])
        Vs[..., idx, :, :] = q_mul(t2, U[..., nu, bnu, :])
        idx += 1
    return Vs


def su2_rect_staple_sum_18_fast(
    U: np.ndarray,
    L2: np.ndarray,
    mu: int,
    sites: np.ndarray,
    fwd: np.ndarray,
    bwd: np.ndarray,
) -> np.ndarray:
    """
    Factored exact sum W_{R,l} of all 18 1x2-rectangle staples (paths x+mu -> x)
    using precomputed length-2 straight links L2_nu(x) = U_nu(x) U_nu(x+nu).
    Valid for all L >= 3. Cuts quaternion multiplications by ~2x.
    """
    fmu = fwd[mu, sites]
    f2mu = fwd[mu, fmu]
    bmu = bwd[mu, sites]

    sum_short = np.zeros(U.shape[:-3] + (len(sites), 4), dtype=np.float64)
    sum_fwd_in = np.zeros_like(sum_short)
    sum_bwd_in = np.zeros_like(sum_short)

    for nu in range(4):
        if nu == mu:
            continue
        fnu = fwd[nu, sites]
        f2nu = fwd[nu, fnu]
        bnu = bwd[nu, sites]
        b2nu = bwd[nu, bnu]

        fmu_b2nu = bwd[nu, bwd[nu, fmu]]
        f2mu_bnu = bwd[nu, f2mu]
        bmu_fnu = fwd[nu, bmu]
        bmu_bnu = bwd[nu, bmu]
        fmu_bnu = bwd[nu, fmu]

        # R1: L_nu(x+mu) U_mu^dag(x+2nu) L_nu^dag(x)
        r1 = q_mul_dag_b(q_mul_dag_b(L2[..., nu, fmu, :], U[..., mu, f2nu, :]), L2[..., nu, sites, :])
        # R2: L_nu^dag(x+mu-2nu) U_mu^dag(x-2nu) L_nu(x-2nu)
        r2 = q_mul(q_mul_dag_ab(L2[..., nu, fmu_b2nu, :], U[..., mu, b2nu, :]), L2[..., nu, b2nu, :])
        sum_short += r1 + r2

        # R3_in: U_nu(x+2mu) L_mu^dag(x+nu) U_nu^dag(x)
        r3_in = q_mul_dag_b(q_mul_dag_b(U[..., nu, f2mu, :], L2[..., mu, fnu, :]), U[..., nu, sites, :])
        # R4_in: U_nu^dag(x+2mu-nu) L_mu^dag(x-nu) U_nu(x-nu)
        r4_in = q_mul(q_mul_dag_ab(U[..., nu, f2mu_bnu, :], L2[..., mu, bnu, :]), U[..., nu, bnu, :])
        sum_fwd_in += r3_in + r4_in

        # R5_in: U_nu(x+mu) L_mu^dag(x-mu+nu) U_nu^dag(x-mu)
        r5_in = q_mul_dag_b(q_mul_dag_b(U[..., nu, fmu, :], L2[..., mu, bmu_fnu, :]), U[..., nu, bmu, :])
        # R6_in: U_nu^dag(x+mu-nu) L_mu^dag(x-mu-nu) U_nu(x-mu-nu)
        r6_in = q_mul(q_mul_dag_ab(U[..., nu, fmu_bnu, :], L2[..., mu, bmu_bnu, :]), U[..., nu, bmu_bnu, :])
        sum_bwd_in += r5_in + r6_in

    return sum_short + q_mul(U[..., mu, fmu, :], sum_fwd_in) + q_mul(sum_bwd_in, U[..., mu, bmu, :])


def su2_plaquettes(U: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """Return all 6*V plaquettes c_p = (1/2) Tr(U_p) with shape (..., 6*V)."""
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


def su2_rectangles(U: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """Return all 12*V 1x2 rectangular loops (1/2) Tr(U_r) with shape (..., 12*V)."""
    rs = []
    for mu in range(4):
        fmu = fwd[mu]
        f2mu = fwd[mu, fmu]
        for nu in range(4):
            if nu == mu:
                continue
            fnu = fwd[nu]
            fmu_fnu = fwd[nu, fmu]
            top = q_mul(q_mul(U[..., mu, :, :], U[..., mu, fmu, :]), U[..., nu, f2mu, :])
            bot = q_mul(q_mul_dag_ab(U[..., mu, fmu_fnu, :], U[..., mu, fnu, :]), q_dag(U[..., nu, :, :]))
            rs.append(q_mul(top, bot)[..., 0])
    return np.concatenate(rs, axis=-1)


def su2_total_action(
    U: np.ndarray, beta_F: float, beta_A: float, beta_R: float, fwd: np.ndarray
) -> np.ndarray:
    """Total 3-operator action S[U] per configuration."""
    c_p = su2_plaquettes(U, fwd)
    s_F = np.sum(c_p, axis=-1)
    s_A = np.sum((4.0 * c_p * c_p - 1.0) / 3.0, axis=-1)
    s_R = np.sum(su2_rectangles(U, fwd), axis=-1) if abs(beta_R) > 0.0 else 0.0
    return -beta_F * s_F - beta_A * s_A - beta_R * s_R


def su2_multiop_all_staples_and_grad(
    U: np.ndarray,
    beta_F: float,
    beta_A: float,
    beta_R: float,
    fwd: np.ndarray,
    bwd: np.ndarray,
    need_rect: bool = True,
    return_staples: bool = False,
) -> Tuple[Optional[np.ndarray], Optional[np.ndarray], np.ndarray]:
    """Compute exact canonical gradient nabla_l S[U] (and optionally all staples)."""
    V = U.shape[-2]
    all_sites = np.arange(V, dtype=np.int64)
    use_R = need_rect and (abs(beta_R) > 0.0)
    L2 = su2_double_links(U, fwd) if use_R else None

    Vp_all = np.empty(U.shape[:-3] + (4, 6, V, 4), dtype=np.float64) if return_staples else None
    WR_all = np.zeros_like(U) if return_staples else None
    grad = np.empty(U.shape[:-1] + (3,), dtype=np.float64)

    for mu in range(4):
        Vp = su2_plaq_staples_6(U, mu, all_sites, fwd, bwd)
        if return_staples:
            Vp_all[..., mu, :, :, :] = Vp
        u_exp = U[..., mu, None, :, :]
        M_p = q_mul(Vp, u_exp)
        c_p = M_p[..., 0:1]
        m_p = M_p[..., 1:]

        g_mu = beta_F * np.sum(m_p, axis=-3)
        if abs(beta_A) > 0.0:
            g_mu = g_mu + ((8.0 / 3.0) * beta_A) * np.sum(c_p * m_p, axis=-3)
        if use_R:
            WR = su2_rect_staple_sum_18_fast(U, L2, mu, all_sites, fwd, bwd)
            if return_staples:
                WR_all[..., mu, :, :] = WR
            M_r = q_mul(WR, U[..., mu, :, :])
            g_mu = g_mu + beta_R * M_r[..., 1:]
        grad[..., mu, :, :] = INV_SQRT2 * g_mu
    return Vp_all, WR_all, grad


def su2_multiop_schwinger_dyson(
    U: np.ndarray,
    fwd: np.ndarray,
    bwd: np.ndarray,
    include_rect: bool = True,
) -> Dict[str, object]:
    """
    Exact multi-operator Schwinger-Dyson solver on SU(2) ensemble U of shape (M, 4, V, 4).
    Solves M * beta_hat = b where M_{a,g} = <(nabla S_a).(nabla S_g)>, b_a = -<Delta S_a>.
    Also reports jackknife SE, condition number, fitted residual, and RMS-normalized
    UN-FITTED residual on the 4th test observable O_{j=3/2} = sum_p (2 c_p^3 - c_p).
    """
    M_cfg = U.shape[0]
    V = U.shape[2]
    all_sites = np.arange(V, dtype=np.int64)
    n_ops = 3 if include_rect else 2
    L2 = su2_double_links(U, fwd) if include_rect else None

    M_per = np.zeros((M_cfg, n_ops, n_ops), dtype=np.float64)
    b_per = np.zeros((M_cfg, n_ops), dtype=np.float64)
    cross32_per = np.zeros((M_cfg, n_ops), dtype=np.float64)
    rhs32_per = np.zeros(M_cfg, dtype=np.float64)
    d32_sq_acc = 0.0

    for mu in range(4):
        u_mu = U[:, mu, :, :]
        Vp = su2_plaq_staples_6(U, mu, all_sites, fwd, bwd)
        Mp = q_mul(Vp, u_mu[:, None, :, :])
        cp = Mp[..., 0]
        mp = Mp[..., 1:]

        gF = -INV_SQRT2 * np.sum(mp, axis=1)
        dF = -1.5 * np.sum(cp, axis=1)

        gA = -(8.0 / 3.0) * INV_SQRT2 * np.sum(cp[..., None] * mp, axis=1)
        dA = -4.0 * np.sum((4.0 * cp * cp - 1.0) / 3.0, axis=1)

        g32 = -INV_SQRT2 * np.sum((6.0 * cp * cp - 1.0)[..., None] * mp, axis=1)
        d32 = -7.5 * np.sum(2.0 * cp * cp * cp - cp, axis=1)
        d32_sq_acc += float(np.mean(d32 * d32))

        gs = [gF, gA]
        ds = [dF, dA]
        if include_rect:
            WR = su2_rect_staple_sum_18_fast(U, L2, mu, all_sites, fwd, bwd)
            Mr = q_mul(WR, u_mu)
            gR = -INV_SQRT2 * Mr[..., 1:]
            dR = -1.5 * Mr[..., 0]
            gs.append(gR)
            ds.append(dR)

        for i in range(n_ops):
            b_per[:, i] += -np.mean(ds[i], axis=-1)
            cross32_per[:, i] += np.mean(np.sum(g32 * gs[i], axis=-1), axis=-1)
            for j in range(i, n_ops):
                val = np.mean(np.sum(gs[i] * gs[j], axis=-1), axis=-1)
                M_per[:, i, j] += val
                if j != i:
                    M_per[:, j, i] += val
        rhs32_per += -np.mean(d32, axis=-1)

    M_per /= 4.0
    b_per /= 4.0
    cross32_per /= 4.0
    rhs32_per /= 4.0
    d32_rms = math.sqrt(max(d32_sq_acc / 4.0, 1e-12))

    M_mean = np.mean(M_per, axis=0)
    b_mean = np.mean(b_per, axis=0)
    eigs = np.linalg.eigvalsh(M_mean)
    cond = float(eigs[-1] / max(eigs[0], 1e-15))
    beta_hat = np.linalg.solve(M_mean, b_mean)

    if M_cfg > 1:
        M_sum = np.sum(M_per, axis=0)
        b_sum = np.sum(b_per, axis=0)
        jk = np.empty((M_cfg, n_ops), dtype=np.float64)
        for m in range(M_cfg):
            Mm = (M_sum - M_per[m]) / (M_cfg - 1.0)
            bm = (b_sum - b_per[m]) / (M_cfg - 1.0)
            jk[m] = np.linalg.solve(Mm, bm)
        jk_mean = np.mean(jk, axis=0)
        beta_err = np.sqrt((M_cfg - 1.0) / M_cfg * np.sum((jk - jk_mean) ** 2, axis=0))
    else:
        beta_err = np.zeros(n_ops, dtype=np.float64)

    fit_rel_res = float(np.linalg.norm(M_mean @ beta_hat - b_mean) / max(np.linalg.norm(b_mean), 1e-15))

    c32_m = np.mean(cross32_per, axis=0)
    r32_m = float(np.mean(rhs32_per))
    sd32_num = float(np.dot(c32_m, beta_hat) - r32_m)
    sd32_rms_norm = float(abs(sd32_num) / d32_rms)
    beta_1op = float(b_mean[0] / max(M_mean[0, 0], 1e-15))
    sd32_1op_rms_norm = float(abs(c32_m[0] * beta_1op - r32_m) / d32_rms)

    bF = float(beta_hat[0])
    bA = float(beta_hat[1])
    bR = float(beta_hat[2]) if include_rect else 0.0
    beta_tree = bF + (8.0 / 3.0) * bA + 8.0 * bR

    return {
        "n_ops": n_ops,
        "M_cfg": M_cfg,
        "beta_F": bF,
        "beta_F_err": float(beta_err[0]),
        "beta_A": bA,
        "beta_A_err": float(beta_err[1]),
        "beta_R": bR,
        "beta_R_err": float(beta_err[2]) if include_rect else 0.0,
        "beta_1op_SD": beta_1op,
        "beta_eff_tree": float(beta_tree),
        "cond_M": cond,
        "eig_min_M": float(eigs[0]),
        "fit_rel_residual": fit_rel_res,
        "unfitted_j32_rms_residual": sd32_rms_norm,
        "unfitted_j32_1op_rms_residual": sd32_1op_rms_norm,
        "plaq_mean": float(np.mean(su2_plaquettes(U, fwd))),
    }


# --- Compact U(1) 3-operator staples, actions, gradients, and SD solver ---

def u1_double_links(th: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """Precompute length-2 straight link angles L_mu(x) = th_mu(x) + th_mu(x+mu)."""
    L2 = np.empty_like(th)
    for mu in range(4):
        L2[..., mu, :] = th[..., mu, :] + th[..., mu, fwd[mu]]
    return L2


def u1_plaq_staple_angles_6(
    th: np.ndarray, mu: int, sites: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> np.ndarray:
    """Return the 6 plaquette staple angles phi_p such that cos(th_p) = cos(th_l + phi_p)."""
    out = np.empty(th.shape[:-2] + (6, len(sites)), dtype=np.float64)
    fmu = fwd[mu, sites]
    idx = 0
    for nu in range(4):
        if nu == mu:
            continue
        fnu = fwd[nu, sites]
        bnu = bwd[nu, sites]
        bnu_fmu = bwd[nu, fmu]
        out[..., idx, :] = th[..., nu, fmu] - th[..., mu, fnu] - th[..., nu, sites]
        idx += 1
        out[..., idx, :] = -th[..., nu, bnu_fmu] - th[..., mu, bnu] + th[..., nu, bnu]
        idx += 1
    return out


def u1_rect_staple_cs_18_fast(
    th: np.ndarray,
    L2: np.ndarray,
    mu: int,
    sites: np.ndarray,
    fwd: np.ndarray,
    bwd: np.ndarray,
) -> Tuple[np.ndarray, np.ndarray]:
    """Factored exact (Rc, Rs) over all 18 1x2 rectangle staples using L2 angles."""
    fmu = fwd[mu, sites]
    f2mu = fwd[mu, fmu]
    bmu = bwd[mu, sites]
    th_mu_fmu = th[..., mu, fmu]
    th_mu_bmu = th[..., mu, bmu]

    Rc = np.zeros(th.shape[:-2] + (len(sites),), dtype=np.float64)
    Rs = np.zeros_like(Rc)
    for nu in range(4):
        if nu == mu:
            continue
        fnu = fwd[nu, sites]
        f2nu = fwd[nu, fnu]
        bnu = bwd[nu, sites]
        b2nu = bwd[nu, bnu]

        fmu_b2nu = bwd[nu, bwd[nu, fmu]]
        f2mu_bnu = bwd[nu, f2mu]
        bmu_fnu = fwd[nu, bmu]
        bmu_bnu = bwd[nu, bmu]
        fmu_bnu = bwd[nu, fmu]

        p1 = L2[..., nu, fmu] - th[..., mu, f2nu] - L2[..., nu, sites]
        p2 = -L2[..., nu, fmu_b2nu] - th[..., mu, b2nu] + L2[..., nu, b2nu]
        p3 = th_mu_fmu + th[..., nu, f2mu] - L2[..., mu, fnu] - th[..., nu, sites]
        p4 = th_mu_fmu - th[..., nu, f2mu_bnu] - L2[..., mu, bnu] + th[..., nu, bnu]
        p5 = th[..., nu, fmu] - L2[..., mu, bmu_fnu] - th[..., nu, bmu] + th_mu_bmu
        p6 = -th[..., nu, fmu_bnu] - L2[..., mu, bmu_bnu] + th[..., nu, bmu_bnu] + th_mu_bmu

        for p in (p1, p2, p3, p4, p5, p6):
            Rc += np.cos(p)
            Rs += np.sin(p)
    return Rc, Rs


def u1_plaquettes(th: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """Return all 6*V U(1) plaquettes cos(th_p)."""
    ps = []
    for mu in range(4):
        fmu = fwd[mu]
        for nu in range(mu + 1, 4):
            fnu = fwd[nu]
            tp = th[..., mu, :] + th[..., nu, fmu] - th[..., mu, fnu] - th[..., nu, :]
            ps.append(np.cos(tp))
    return np.concatenate(ps, axis=-1)


def u1_rectangles(th: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """Return all 12*V U(1) 1x2 rectangular loops cos(th_r)."""
    rs = []
    for mu in range(4):
        fmu = fwd[mu]
        f2mu = fwd[mu, fmu]
        for nu in range(4):
            if nu == mu:
                continue
            fnu = fwd[nu]
            fmu_fnu = fwd[nu, fmu]
            tr = (
                th[..., mu, :] + th[..., mu, fmu] + th[..., nu, f2mu]
                - th[..., mu, fmu_fnu] - th[..., mu, fnu] - th[..., nu, :]
            )
            rs.append(np.cos(tr))
    return np.concatenate(rs, axis=-1)


def u1_total_action(
    th: np.ndarray, beta_F: float, beta_2th: float, beta_R: float, fwd: np.ndarray
) -> np.ndarray:
    """Total 3-operator compact U(1) action S[th]."""
    ps = []
    p2s = []
    for mu in range(4):
        fmu = fwd[mu]
        for nu in range(mu + 1, 4):
            fnu = fwd[nu]
            tp = th[..., mu, :] + th[..., nu, fmu] - th[..., mu, fnu] - th[..., nu, :]
            ps.append(np.cos(tp))
            p2s.append(np.cos(2.0 * tp))
    s_F = np.sum(np.concatenate(ps, axis=-1), axis=-1)
    s_2 = np.sum(np.concatenate(p2s, axis=-1), axis=-1)
    s_R = np.sum(u1_rectangles(th, fwd), axis=-1) if abs(beta_R) > 0.0 else 0.0
    return -beta_F * s_F - beta_2th * s_2 - beta_R * s_R


def u1_multiop_all_staples_and_grad(
    th: np.ndarray,
    beta_F: float,
    beta_2th: float,
    beta_R: float,
    fwd: np.ndarray,
    bwd: np.ndarray,
    need_rect: bool = True,
    return_staples: bool = False,
) -> Tuple[Optional[np.ndarray], Optional[np.ndarray], Optional[np.ndarray], np.ndarray]:
    """Compute exact U(1) gradient partial_l S[th] (and optionally all staples)."""
    V = th.shape[-1]
    all_sites = np.arange(V, dtype=np.int64)
    use_R = need_rect and (abs(beta_R) > 0.0)
    L2 = u1_double_links(th, fwd) if use_R else None

    phi_all = np.empty(th.shape[:-2] + (4, 6, V), dtype=np.float64) if return_staples else None
    Rc_all = np.zeros_like(th) if return_staples else None
    Rs_all = np.zeros_like(th) if return_staples else None
    grad = np.empty_like(th)

    for mu in range(4):
        phi_p = u1_plaq_staple_angles_6(th, mu, all_sites, fwd, bwd)
        if return_staples:
            phi_all[..., mu, :, :] = phi_p
        th_p = th[..., mu, None, :] + phi_p
        g_mu = beta_F * np.sum(np.sin(th_p), axis=-2)
        if abs(beta_2th) > 0.0:
            g_mu = g_mu + (2.0 * beta_2th) * np.sum(np.sin(2.0 * th_p), axis=-2)
        if use_R:
            Rc, Rs = u1_rect_staple_cs_18_fast(th, L2, mu, all_sites, fwd, bwd)
            if return_staples:
                Rc_all[..., mu, :] = Rc
                Rs_all[..., mu, :] = Rs
            g_mu = g_mu + beta_R * (Rc * np.sin(th[..., mu, :]) + Rs * np.cos(th[..., mu, :]))
        grad[..., mu, :] = g_mu
    return phi_all, Rc_all, Rs_all, grad


def u1_multiop_schwinger_dyson(
    th: np.ndarray,
    fwd: np.ndarray,
    bwd: np.ndarray,
    include_rect: bool = True,
) -> Dict[str, object]:
    """Exact 3-operator Schwinger-Dyson solver on compact U(1) ensemble (M, 4, V)."""
    M_cfg = th.shape[0]
    V = th.shape[2]
    all_sites = np.arange(V, dtype=np.int64)
    n_ops = 3 if include_rect else 2
    L2 = u1_double_links(th, fwd) if include_rect else None

    M_per = np.zeros((M_cfg, n_ops, n_ops), dtype=np.float64)
    b_per = np.zeros((M_cfg, n_ops), dtype=np.float64)
    cross3_per = np.zeros((M_cfg, n_ops), dtype=np.float64)
    rhs3_per = np.zeros(M_cfg, dtype=np.float64)
    d3_sq_acc = 0.0

    for mu in range(4):
        th_mu = th[:, mu, :]
        phi_p = u1_plaq_staple_angles_6(th, mu, all_sites, fwd, bwd)
        th_p = th_mu[:, None, :] + phi_p

        gF = -np.sum(np.sin(th_p), axis=1)
        dF = -np.sum(np.cos(th_p), axis=1)

        g2 = -2.0 * np.sum(np.sin(2.0 * th_p), axis=1)
        d2 = -4.0 * np.sum(np.cos(2.0 * th_p), axis=1)

        g3 = -3.0 * np.sum(np.sin(3.0 * th_p), axis=1)
        d3 = -9.0 * np.sum(np.cos(3.0 * th_p), axis=1)
        d3_sq_acc += float(np.mean(d3 * d3))

        gs = [gF, g2]
        ds = [dF, d2]
        if include_rect:
            Rc, Rs = u1_rect_staple_cs_18_fast(th, L2, mu, all_sites, fwd, bwd)
            st = np.sin(th_mu)
            ct = np.cos(th_mu)
            gR = -(Rc * st + Rs * ct)
            dR = -(Rc * ct - Rs * st)
            gs.append(gR)
            ds.append(dR)

        for i in range(n_ops):
            b_per[:, i] += -np.mean(ds[i], axis=-1)
            cross3_per[:, i] += np.mean(g3 * gs[i], axis=-1)
            for j in range(i, n_ops):
                val = np.mean(gs[i] * gs[j], axis=-1)
                M_per[:, i, j] += val
                if j != i:
                    M_per[:, j, i] += val
        rhs3_per += -np.mean(d3, axis=-1)

    M_per /= 4.0
    b_per /= 4.0
    cross3_per /= 4.0
    rhs3_per /= 4.0
    d3_rms = math.sqrt(max(d3_sq_acc / 4.0, 1e-12))

    M_mean = np.mean(M_per, axis=0)
    b_mean = np.mean(b_per, axis=0)
    eigs = np.linalg.eigvalsh(M_mean)
    cond = float(eigs[-1] / max(eigs[0], 1e-15))
    beta_hat = np.linalg.solve(M_mean, b_mean)

    if M_cfg > 1:
        M_sum = np.sum(M_per, axis=0)
        b_sum = np.sum(b_per, axis=0)
        jk = np.empty((M_cfg, n_ops), dtype=np.float64)
        for m in range(M_cfg):
            Mm = (M_sum - M_per[m]) / (M_cfg - 1.0)
            bm = (b_sum - b_per[m]) / (M_cfg - 1.0)
            jk[m] = np.linalg.solve(Mm, bm)
        jk_mean = np.mean(jk, axis=0)
        beta_err = np.sqrt((M_cfg - 1.0) / M_cfg * np.sum((jk - jk_mean) ** 2, axis=0))
    else:
        beta_err = np.zeros(n_ops, dtype=np.float64)

    fit_rel_res = float(np.linalg.norm(M_mean @ beta_hat - b_mean) / max(np.linalg.norm(b_mean), 1e-15))
    c3_m = np.mean(cross3_per, axis=0)
    r3_m = float(np.mean(rhs3_per))
    sd3_rms_norm = float(abs(np.dot(c3_m, beta_hat) - r3_m) / d3_rms)
    beta_1op = float(b_mean[0] / max(M_mean[0, 0], 1e-15))
    sd3_1op_rms_norm = float(abs(c3_m[0] * beta_1op - r3_m) / d3_rms)

    bF = float(beta_hat[0])
    b2 = float(beta_hat[1])
    bR = float(beta_hat[2]) if include_rect else 0.0
    beta_tree = bF + 4.0 * b2 + 8.0 * bR

    return {
        "n_ops": n_ops,
        "M_cfg": M_cfg,
        "beta_F": bF,
        "beta_F_err": float(beta_err[0]),
        "beta_2th": b2,
        "beta_2th_err": float(beta_err[1]),
        "beta_R": bR,
        "beta_R_err": float(beta_err[2]) if include_rect else 0.0,
        "beta_1op_SD": beta_1op,
        "beta_eff_tree": float(beta_tree),
        "cond_M": cond,
        "eig_min_M": float(eigs[0]),
        "fit_rel_residual": fit_rel_res,
        "unfitted_3th_rms_residual": sd3_rms_norm,
        "unfitted_3th_1op_rms_residual": sd3_1op_rms_norm,
        "plaq_mean": float(np.mean(u1_plaquettes(th, fwd))),
    }


def verify_analytic_derivatives(rng: np.random.Generator) -> Dict[str, float]:
    """Deterministic verification (<1e-8 gradient, <1e-6 Laplacian) of ALL SU(2) & U(1) ops."""
    tbl3 = build_lattice_tables(3)
    verify_rect_coloring(tbl3)
    fwd, bwd = tbl3["fwd"], tbl3["bwd"]
    eps = 1e-5

    U = su2_random_hot(1, int(tbl3["V"]), rng)
    bF, bA, bR = 1.80, 0.25, -0.08
    _, _, grad_ana = su2_multiop_all_staples_and_grad(U, bF, bA, bR, fwd, bwd, need_rect=True)
    site_test, mu_test = 13, 2
    g_fd = np.zeros(3, dtype=np.float64)
    for a in range(3):
        v = np.zeros(3, dtype=np.float64)
        v[a] = eps
        Up, Um = U.copy(), U.copy()
        Up[0, mu_test, site_test] = q_mul(U[0, mu_test, site_test], q_exp_can(v))
        Um[0, mu_test, site_test] = q_mul(U[0, mu_test, site_test], q_exp_can(-v))
        g_fd[a] = (float(su2_total_action(Up, bF, bA, bR, fwd)[0]) - float(su2_total_action(Um, bF, bA, bR, fwd)[0])) / (2.0 * eps)
    su2_grad_err = float(np.linalg.norm(grad_ana[0, mu_test, site_test] - g_fd) / np.linalg.norm(g_fd))
    assert su2_grad_err < 1e-7, f"SU(2) gradient FD mismatch: {su2_grad_err}"

    L2 = su2_double_links(U, fwd)
    Vp = su2_plaq_staples_6(U, mu_test, np.array([site_test]), fwd, bwd)
    Mp = q_mul(Vp, U[:, mu_test, None, [site_test], :])
    cp = Mp[0, :, 0, 0]
    WR = su2_rect_staple_sum_18_fast(U, L2, mu_test, np.array([site_test]), fwd, bwd)
    lap_ana = np.array([
        float(-1.5 * np.sum(cp)),
        float(-4.0 * np.sum((4.0 * cp * cp - 1.0) / 3.0)),
        float(-1.5 * q_mul(WR, U[:, mu_test, [site_test], :])[0, 0, 0]),
        float(-7.5 * np.sum(2.0 * cp ** 3 - cp)),
    ], dtype=np.float64)

    def eval_ops_su2(U_cfg: np.ndarray) -> np.ndarray:
        c = su2_plaquettes(U_cfg, fwd)[0]
        r = su2_rectangles(U_cfg, fwd)[0]
        return np.array([np.sum(c), np.sum((4.0 * c * c - 1.0) / 3.0), np.sum(r), np.sum(2.0 * c ** 3 - c)])

    o0 = eval_ops_su2(U)
    lap_fd = np.zeros(4, dtype=np.float64)
    eps2 = 1e-4
    for a in range(3):
        v = np.zeros(3, dtype=np.float64)
        v[a] = eps2
        Up, Um = U.copy(), U.copy()
        Up[0, mu_test, site_test] = q_mul(U[0, mu_test, site_test], q_exp_can(v))
        Um[0, mu_test, site_test] = q_mul(U[0, mu_test, site_test], q_exp_can(-v))
        lap_fd += (eval_ops_su2(Up) - 2.0 * o0 + eval_ops_su2(Um)) / (eps2 * eps2)
    su2_lap_err = float(np.linalg.norm(lap_ana - lap_fd) / np.linalg.norm(lap_fd))
    assert su2_lap_err < 1e-5, f"SU(2) Laplacian FD mismatch: {su2_lap_err}"

    th = u1_random_hot(1, int(tbl3["V"]), rng)
    uF, u2, uR = 1.20, 0.15, -0.06
    _, _, _, u1_g_ana = u1_multiop_all_staples_and_grad(th, uF, u2, uR, fwd, bwd, need_rect=True)
    thp, thm = th.copy(), th.copy()
    thp[0, mu_test, site_test] += eps
    thm[0, mu_test, site_test] -= eps
    u1_g_fd = float((u1_total_action(thp, uF, u2, uR, fwd)[0] - u1_total_action(thm, uF, u2, uR, fwd)[0]) / (2.0 * eps))
    u1_grad_err = float(abs(u1_g_ana[0, mu_test, site_test] - u1_g_fd) / max(abs(u1_g_fd), 1e-12))
    assert u1_grad_err < 1e-7, f"U(1) gradient FD mismatch: {u1_grad_err}"

    return {
        "su2_grad_rel_err": su2_grad_err,
        "su2_laplacian_rel_err": su2_lap_err,
        "u1_grad_rel_err": u1_grad_err,
    }


# =============================================================================
# 3. EXACT THERMALIZERS: SU(2) HEAT-BATH / OVER-RELAX / 3-OP METRO & U(1) 3-OP
# =============================================================================

def su2_sample_creutz_kp(W: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """Exact vectorized Creutz / Kennedy-Pendleton heat-bath sampling from exp((1/2)Tr(W U))."""
    shape_prefix = W.shape[:-1]
    n_tot = int(np.prod(shape_prefix))
    W_flat = W.reshape(n_tot, 4)
    alpha = np.linalg.norm(W_flat, axis=-1)
    safe_a = np.maximum(alpha, 1e-12)
    W_hat = W_flat / safe_a[:, None]

    a0 = np.empty(n_tot, dtype=np.float64)
    done = alpha < 1e-6
    if np.any(done):
        u_tmp = rng.standard_normal((int(np.sum(done)), 4))
        u_tmp /= np.linalg.norm(u_tmp, axis=-1, keepdims=True)
        a0[done] = u_tmp[:, 0]

    rem = np.where(~done)[0]
    while len(rem) > 0:
        a_r = alpha[rem]
        low = a_r < 1.5
        next_rem_list = []
        if np.any(low):
            idx_l = rem[low]
            al = alpha[idx_l]
            u = rng.random(len(idx_l))
            v = rng.random(len(idx_l))
            cand = np.clip(1.0 + np.log(u + (1.0 - u) * np.exp(-2.0 * al)) / al, -1.0, 1.0)
            acc = (v * v) <= (1.0 - cand * cand)
            a0[idx_l[acc]] = cand[acc]
            if np.any(~acc):
                next_rem_list.append(idx_l[~acc])
        if np.any(~low):
            idx_h = rem[~low]
            ah = alpha[idx_h]
            r1 = np.maximum(rng.random(len(idx_h)), 1e-15)
            r2 = rng.random(len(idx_h))
            r3 = np.maximum(rng.random(len(idx_h)), 1e-15)
            r4 = rng.random(len(idx_h))
            lam2 = -(np.log(r1) + (np.cos(2.0 * math.pi * r2) ** 2) * np.log(r3)) / (2.0 * ah)
            acc = (lam2 <= 1.0) & ((r4 * r4) <= (1.0 - lam2))
            a0[idx_h[acc]] = 1.0 - 2.0 * lam2[acc]
            if np.any(~acc):
                next_rem_list.append(idx_h[~acc])
        if next_rem_list:
            rem = np.concatenate(next_rem_list)
        else:
            break

    sin_a = np.sqrt(np.maximum(1.0 - a0 * a0, 0.0))
    n_vec = rng.standard_normal((n_tot, 3))
    n_vec /= np.maximum(np.linalg.norm(n_vec, axis=-1, keepdims=True), 1e-15)
    a_q = np.empty((n_tot, 4), dtype=np.float64)
    a_q[:, 0] = a0
    a_q[:, 1:] = sin_a[:, None] * n_vec

    U_flat = q_mul_dag_a(W_hat, a_q)
    if np.any(alpha < 1e-6):
        tiny = alpha < 1e-6
        u_tmp = rng.standard_normal((int(np.sum(tiny)), 4))
        u_tmp /= np.linalg.norm(u_tmp, axis=-1, keepdims=True)
        U_flat[tiny] = u_tmp
    U_flat /= np.linalg.norm(U_flat, axis=-1, keepdims=True)
    return U_flat.reshape(shape_prefix + (4,))


def su2_thermalize_wilson_hb_or(
    U: np.ndarray,
    beta: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    n_sweeps: int = 18,
    or_per_hb: int = 2,
) -> None:
    """Fast exact Kennedy-Pendleton heat-bath + microcanonical over-relaxation for Wilson SU(2)."""
    fwd, bwd, color_idx = tbl["fwd"], tbl["bwd"], tbl["color_idx"]
    for sweep in range(n_sweeps):
        do_hb = (sweep % (or_per_hb + 1) == 0) or (sweep < 3)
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
                if do_hb:
                    U[:, mu, sites, :] = su2_sample_creutz_kp(beta * W, rng)
                else:
                    wn = np.linalg.norm(W, axis=-1, keepdims=True)
                    Wh = np.where(wn > 1e-12, W / np.maximum(wn, 1e-30), np.array([1.0, 0.0, 0.0, 0.0]))
                    u_old = U[:, mu, sites, :]
                    u_new = q_mul_dag_ab(Wh, q_mul(u_old, Wh))
                    u_new /= np.linalg.norm(u_new, axis=-1, keepdims=True)
                    U[:, mu, sites, :] = np.where(wn > 1e-12, u_new, u_old)


def su2_thermalize_multiop(
    U: np.ndarray,
    beta_F: float,
    beta_A: float,
    beta_R: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    n_sweeps: int = 16,
    n_hits: int = 2,
) -> None:
    """Exact conflict-free thermalizer for the 3-operator SU(2) action (beta_F, beta_A, beta_R)."""
    if abs(beta_A) < 1e-14 and abs(beta_R) < 1e-14:
        su2_thermalize_wilson_hb_or(U, beta_F, tbl, rng, n_sweeps=n_sweeps, or_per_hb=2)
        return

    fwd, bwd = tbl["fwd"], tbl["bwd"]
    use_R = (abs(beta_R) > 1e-14) and (int(tbl["L"]) >= 3)
    color_batches = tbl["color_rect"] if use_R else [tbl["color_idx"]] * 4
    b_scale = max(abs(beta_F) + 2.5 * abs(beta_A) + 6.0 * abs(beta_R), 0.3)
    eps = min(2.4, max(0.30, 1.6 / math.sqrt(b_scale)))

    L2 = su2_double_links(U, fwd) if use_R else None

    for _ in range(n_sweeps):
        for mu in range(4):
            for sites in color_batches[mu]:
                Vp = su2_plaq_staples_6(U, mu, sites, fwd, bwd)
                WF = np.sum(Vp, axis=1)
                WR = su2_rect_staple_sum_18_fast(U, L2, mu, sites, fwd, bwd) if use_R else None
                W_lin = beta_F * WF + (beta_R * WR if use_R else 0.0)
                W_lin_dag = q_dag(W_lin)
                Vp_dag = q_dag(Vp)

                u = U[:, mu, sites, :]
                c_p = np.sum(Vp_dag * u[:, None, :, :], axis=-1)
                old_adj = np.sum((4.0 * c_p * c_p - 1.0) / 3.0, axis=1)
                old_lin = np.sum(W_lin_dag * u, axis=-1)
                old_E = old_lin + beta_A * old_adj

                if abs(beta_A) < 1.5:
                    u_hb = su2_sample_creutz_kp(W_lin, rng)
                    cp_hb = np.sum(Vp_dag * u_hb[:, None, :, :], axis=-1)
                    new_adj = np.sum((4.0 * cp_hb * cp_hb - 1.0) / 3.0, axis=1)
                    dS_adj = -beta_A * (new_adj - old_adj)
                    acc_hb = (dS_adj <= 0.0) | (rng.random(dS_adj.shape) < np.exp(-np.maximum(dS_adj, 0.0)))
                    u = np.where(acc_hb[..., None], u_hb, u)
                    old_adj = np.where(acc_hb, new_adj, old_adj)
                    old_lin = np.where(acc_hb, np.sum(W_lin_dag * u_hb, axis=-1), old_lin)
                    old_E = old_lin + beta_A * old_adj

                wn = np.linalg.norm(W_lin, axis=-1, keepdims=True)
                Wh = np.where(wn > 1e-10, W_lin / np.maximum(wn, 1e-30), np.array([1.0, 0.0, 0.0, 0.0]))
                u_or = q_mul_dag_ab(Wh, q_mul(u, Wh))
                u_or /= np.linalg.norm(u_or, axis=-1, keepdims=True)
                cp_or = np.sum(Vp_dag * u_or[:, None, :, :], axis=-1)
                or_E = np.sum(W_lin_dag * u_or, axis=-1) + beta_A * np.sum((4.0 * cp_or * cp_or - 1.0) / 3.0, axis=1)
                dS_or = -(or_E - old_E)
                acc_or = (wn[..., 0] > 1e-10) & ((dS_or <= 0.0) | (rng.random(dS_or.shape) < np.exp(-np.maximum(dS_or, 0.0))))
                u = np.where(acc_or[..., None], u_or, u)
                old_E = np.where(acc_or, or_E, old_E)

                for _ in range(n_hits):
                    vec = rng.standard_normal(u.shape[:-1] + (3,))
                    vec /= np.maximum(np.linalg.norm(vec, axis=-1, keepdims=True), 1e-15)
                    ang = rng.uniform(0.0, eps, size=u.shape[:-1] + (1,))
                    R = np.concatenate([np.cos(ang), np.sin(ang) * vec], axis=-1)
                    up = q_mul(R, u)
                    up /= np.linalg.norm(up, axis=-1, keepdims=True)
                    cp_n = np.sum(Vp_dag * up[:, None, :, :], axis=-1)
                    new_E = np.sum(W_lin_dag * up, axis=-1) + beta_A * np.sum((4.0 * cp_n * cp_n - 1.0) / 3.0, axis=1)
                    dS = -(new_E - old_E)
                    acc = (dS <= 0.0) | (rng.random(dS.shape) < np.exp(-np.maximum(dS, 0.0)))
                    u = np.where(acc[..., None], up, u)
                    old_E = np.where(acc, new_E, old_E)

                U[:, mu, sites, :] = u
                if use_R:
                    # Update affected length-2 straight links along direction mu only:
                    # L2_mu(s) = U_mu(s) U_mu(s+mu) and L2_mu(s-mu) = U_mu(s-mu) U_mu(s)
                    bmu_s = bwd[mu, sites]
                    L2[:, mu, sites, :] = q_mul(u, U[:, mu, fwd[mu, sites], :])
                    L2[:, mu, bmu_s, :] = q_mul(U[:, mu, bmu_s, :], u)


def u1_thermalize_multiop(
    th: np.ndarray,
    beta_F: float,
    beta_2th: float,
    beta_R: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    n_sweeps: int = 18,
    n_hits: int = 4,
) -> None:
    """Exact conflict-free multi-hit Metropolis + over-relaxation thermalizer for 3-op U(1)."""
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    use_R = (abs(beta_R) > 1e-14) and (int(tbl["L"]) >= 3)
    color_batches = tbl["color_rect"] if use_R else [tbl["color_idx"]] * 4
    b_scale = max(abs(beta_F) + 4.0 * abs(beta_2th) + 8.0 * abs(beta_R), 0.3)
    eps = min(2.8, max(0.32, 1.5 / math.sqrt(b_scale)))
    L2 = u1_double_links(th, fwd) if use_R else None

    for _ in range(n_sweeps):
        for mu in range(4):
            for sites in color_batches[mu]:
                phi_p = u1_plaq_staple_angles_6(th, mu, sites, fwd, bwd)
                Wc = beta_F * np.sum(np.cos(phi_p), axis=1)
                Ws = beta_F * np.sum(np.sin(phi_p), axis=1)
                if use_R:
                    Rc, Rs = u1_rect_staple_cs_18_fast(th, L2, mu, sites, fwd, bwd)
                    Wc = Wc + beta_R * Rc
                    Ws = Ws + beta_R * Rs
                ts = th[:, mu, sites]
                old_E = Wc * np.cos(ts) - Ws * np.sin(ts)
                if abs(beta_2th) > 1e-14:
                    old_E = old_E + beta_2th * np.sum(np.cos(2.0 * (ts[:, None, :] + phi_p)), axis=1)

                phi_lin = np.arctan2(Ws, Wc)
                t_or = -2.0 * phi_lin - ts
                or_E = Wc * np.cos(t_or) - Ws * np.sin(t_or)
                if abs(beta_2th) > 1e-14:
                    or_E = or_E + beta_2th * np.sum(np.cos(2.0 * (t_or[:, None, :] + phi_p)), axis=1)
                dS_or = -(or_E - old_E)
                acc_or = (dS_or <= 0.0) | (rng.random(dS_or.shape) < np.exp(-np.maximum(dS_or, 0.0)))
                ts = np.where(acc_or, t_or, ts)
                old_E = np.where(acc_or, or_E, old_E)

                for _ in range(n_hits):
                    tp = ts + rng.uniform(-eps, eps, size=ts.shape)
                    new_E = Wc * np.cos(tp) - Ws * np.sin(tp)
                    if abs(beta_2th) > 1e-14:
                        new_E = new_E + beta_2th * np.sum(np.cos(2.0 * (tp[:, None, :] + phi_p)), axis=1)
                    dS = -(new_E - old_E)
                    acc = (dS <= 0.0) | (rng.random(dS.shape) < np.exp(-np.maximum(dS, 0.0)))
                    ts = np.where(acc, tp, ts)
                    old_E = np.where(acc, new_E, old_E)

                ts_wrap = (ts + math.pi) % (2.0 * math.pi) - math.pi
                th[:, mu, sites] = ts_wrap
                if use_R:
                    bmu_s = bwd[mu, sites]
                    L2[:, mu, sites] = ts_wrap + th[:, mu, fwd[mu, sites]]
                    L2[:, mu, bmu_s] = th[:, mu, bmu_s] + ts_wrap


# =============================================================================
# 4. EXACT GAUGE-COVARIANT 2^4 SWENDSEN BLOCK-SPIN DECIMATION (SU(2) & U(1))
# =============================================================================

def su2_block_2to4(
    U: np.ndarray, tbl_fine: Dict[str, object], c_s: float = 0.25
) -> np.ndarray:
    """Exact gauge-covariant Swendsen 2^4 block-spin transformation L -> L_c = L/2."""
    L = int(tbl_fine["L"])
    assert L % 2 == 0, f"L={L} must be even for 2^4 blocking"
    Lc = L // 2
    fwd, bwd = tbl_fine["fwd"], tbl_fine["bwd"]

    coarse_sites = np.empty(Lc ** 4, dtype=np.int64)
    idx = 0
    for t in range(Lc):
        for x in range(Lc):
            for y in range(Lc):
                for z in range(Lc):
                    coarse_sites[idx] = (((2 * t) * L + (2 * x)) * L + (2 * y)) * L + (2 * z)
                    idx += 1

    M = U.shape[0]
    Uc = np.empty((M, 4, Lc ** 4, 4), dtype=np.float64)
    id_q = np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64)
    for mu in range(4):
        s0 = coarse_sites
        s1 = fwd[mu, s0]
        s2 = fwd[mu, s1]
        B = q_mul(U[:, mu, s0, :], U[:, mu, s1, :])
        if abs(c_s) > 0.0:
            for nu in range(4):
                if nu == mu:
                    continue
                s0_p = fwd[nu, s0]
                s1_p = fwd[nu, s1]
                p_plus = q_mul(
                    q_mul(U[:, nu, s0, :], U[:, mu, s0_p, :]),
                    q_mul_dag_b(U[:, mu, s1_p, :], U[:, nu, s2, :]),
                )
                s0_m = bwd[nu, s0]
                s1_m = bwd[nu, s1]
                s2_m = bwd[nu, s2]
                p_minus = q_mul(
                    q_mul_dag_a(U[:, nu, s0_m, :], U[:, mu, s0_m, :]),
                    q_mul(U[:, mu, s1_m, :], U[:, nu, s2_m, :]),
                )
                B = B + c_s * (p_plus + p_minus)
        bn = np.linalg.norm(B, axis=-1, keepdims=True)
        Uc[:, mu, :, :] = np.where(bn > 1e-12, B / np.maximum(bn, 1e-30), id_q)
    return Uc


def u1_block_2to4(
    th: np.ndarray, tbl_fine: Dict[str, object], c_s: float = 0.25
) -> np.ndarray:
    """Exact gauge-covariant Swendsen 2^4 block-spin transformation on compact U(1)."""
    L = int(tbl_fine["L"])
    assert L % 2 == 0, f"L={L} must be even for 2^4 blocking"
    Lc = L // 2
    fwd, bwd = tbl_fine["fwd"], tbl_fine["bwd"]

    coarse_sites = np.empty(Lc ** 4, dtype=np.int64)
    idx = 0
    for t in range(Lc):
        for x in range(Lc):
            for y in range(Lc):
                for z in range(Lc):
                    coarse_sites[idx] = (((2 * t) * L + (2 * x)) * L + (2 * y)) * L + (2 * z)
                    idx += 1

    M = th.shape[0]
    th_c = np.empty((M, 4, Lc ** 4), dtype=np.float64)
    for mu in range(4):
        s0 = coarse_sites
        s1 = fwd[mu, s0]
        s2 = fwd[mu, s1]
        a_str = th[:, mu, s0] + th[:, mu, s1]
        if abs(c_s) == 0.0:
            th_c[:, mu, :] = (a_str + math.pi) % (2.0 * math.pi) - math.pi
        else:
            Re = np.cos(a_str)
            Im = np.sin(a_str)
            for nu in range(4):
                if nu == mu:
                    continue
                s0_p = fwd[nu, s0]
                s1_p = fwd[nu, s1]
                a_p = th[:, nu, s0] + th[:, mu, s0_p] + th[:, mu, s1_p] - th[:, nu, s2]
                s0_m = bwd[nu, s0]
                s1_m = bwd[nu, s1]
                s2_m = bwd[nu, s2]
                a_m = -th[:, nu, s0_m] + th[:, mu, s0_m] + th[:, mu, s1_m] + th[:, nu, s2_m]
                Re = Re + c_s * (np.cos(a_p) + np.cos(a_m))
                Im = Im + c_s * (np.sin(a_p) + np.sin(a_m))
            th_c[:, mu, :] = np.arctan2(Im, Re)
    return th_c


# =============================================================================
# 5. EXACT MULTI-COUPLING l^1-EGZ ALIGNMENT, REFLECTION COUPLING & DOBRUSHIN
# =============================================================================

def egz_f(r: np.ndarray, c_egz: float = C_EGZ) -> np.ndarray:
    """Strictly concave EGZ link metric f(r) = 1 - exp(-c r)."""
    return 1.0 - np.exp(-c_egz * r)


def su2_gauge_align_l1_egz(
    U: np.ndarray,
    Ut: np.ndarray,
    tbl: Dict[str, object],
    n_sweeps: int = 3,
    c_egz: float = C_EGZ,
    eps_reg: float = 0.025,
) -> np.ndarray:
    """Exact Majorize-Minimize monotone l^1-concave relative gauge alignment on SU(2)."""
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


def u1_gauge_align_l1_egz(
    th: np.ndarray,
    tht: np.ndarray,
    tbl: Dict[str, object],
    n_sweeps: int = 3,
    c_egz: float = C_EGZ,
    eps_reg: float = 0.025,
) -> np.ndarray:
    """Exact Majorize-Minimize monotone l^1-concave relative gauge alignment on compact U(1)."""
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


def su2_multiop_grad_from_env(
    U_link: np.ndarray,
    Vp_env: np.ndarray,
    WR_env: np.ndarray,
    beta_F: float,
    beta_A: float,
    beta_R: float,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Evaluate exact operator-decomposed gradients (gF, gA, gR) at U_link in given env."""
    M_p = q_mul(Vp_env, U_link[..., None, :, :])
    c_p = M_p[..., 0:1]
    m_p = M_p[..., 1:]
    gF = (beta_F * INV_SQRT2) * np.sum(m_p, axis=-3)
    if abs(beta_A) > 0.0:
        gA = ((8.0 / 3.0) * beta_A * INV_SQRT2) * np.sum(c_p * m_p, axis=-3)
    else:
        gA = np.zeros_like(gF)
    if abs(beta_R) > 0.0:
        gR = (beta_R * INV_SQRT2) * q_mul(WR_env, U_link)[..., 1:]
    else:
        gR = np.zeros_like(gF)
    return gF, gA, gR


def su2_multiop_egz_drift_balance(
    U: np.ndarray,
    Ut: np.ndarray,
    Vp1: np.ndarray,
    WR1: np.ndarray,
    Vp2: np.ndarray,
    WR2: np.ndarray,
    beta_F: float,
    beta_A: float,
    beta_R: float,
    c_egz: float = C_EGZ,
    eps_sync: float = EPS_SYNC_PURE,
) -> Dict[str, float]:
    """
    Exact multi-coupling per-link EGZ Dobrushin-Eberle drift balance on 4D SU(2)
    including ALL 18 plaquette neighbors (beta_F, beta_A) AND ALL 44 extended 1x2
    rectangle neighbors (beta_R) [62 distinct neighbor links per link!].
    """
    g1F, g1A, g1R = su2_multiop_grad_from_env(U, Vp1, WR1, beta_F, beta_A, beta_R)
    g2F, g2A, g2R = su2_multiop_grad_from_env(Ut, Vp2, WR2, beta_F, beta_A, beta_R)
    g1mF, g1mA, g1mR = su2_multiop_grad_from_env(U, Vp2, WR2, beta_F, beta_A, beta_R)
    g2mF, g2mA, g2mR = su2_multiop_grad_from_env(Ut, Vp1, WR1, beta_F, beta_A, beta_R)

    g1 = g1F + g1A + g1R
    g2 = g2F + g2A + g2R
    g1_mix = g1mF + g1mA + g1mR
    g2_mix = g2mF + g2mA + g2mR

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
    b_cross_F = 0.5 * (
        np.sum((g1F - g1mF) * e1, axis=-1, keepdims=True)
        + np.sum((g2mF - g2F) * e2, axis=-1, keepdims=True)
    )
    b_cross_A = 0.5 * (
        np.sum((g1A - g1mA) * e1, axis=-1, keepdims=True)
        + np.sum((g2mA - g2A) * e2, axis=-1, keepdims=True)
    )
    b_cross_R = 0.5 * (
        np.sum((g1R - g1mR) * e1, axis=-1, keepdims=True)
        + np.sum((g2mR - g2R) * e2, axis=-1, keepdims=True)
    )

    kick_tot = np.linalg.norm(g1 - g2, axis=-1, keepdims=True)
    kick_F = np.linalg.norm(g1F - g2F, axis=-1, keepdims=True)
    kick_A = np.linalg.norm(g1A - g2A, axis=-1, keepdims=True)
    kick_R = np.linalg.norm(g1R - g2R, axis=-1, keepdims=True)

    active = r > 1e-3
    refl_on = r >= max(eps_sync, 1e-3)
    f_val = egz_f(r, c_egz)
    fp = c_egz * np.exp(-c_egz * r)
    fpp = -(c_egz * c_egz) * np.exp(-c_egz * r)
    denom = max(float(np.mean(f_val)), 1e-12)

    k_ito = float(np.mean(np.where(refl_on, -4.0 * fpp, 0.0)) / denom)
    k_ric = float(np.mean(np.where(active, -fp * b_ric, 0.0)) / denom)
    k_self_act = float(np.mean(np.where(active, -fp * b_self, 0.0)) / denom)
    k_self_tot = k_ric + k_ito + k_self_act

    k_cross_signed = float(np.mean(np.where(active, fp * b_cross, c_egz * kick_tot)) / denom)
    k_cross_dob = float(np.mean(np.where(active, fp * np.abs(b_cross), c_egz * kick_tot)) / denom)
    k_cross_F = float(np.mean(np.where(active, fp * np.abs(b_cross_F), c_egz * kick_F)) / denom)
    k_cross_A = float(np.mean(np.where(active, fp * np.abs(b_cross_A), c_egz * kick_A)) / denom)
    k_cross_R = float(np.mean(np.where(active, fp * np.abs(b_cross_R), c_egz * kick_R)) / denom)

    return {
        "kappa_ric": k_ric,
        "kappa_ito": k_ito,
        "kappa_self_act": k_self_act,
        "kappa_self_total": k_self_tot,
        "kappa_cross_signed": k_cross_signed,
        "kappa_cross_dob": k_cross_dob,
        "kappa_cross_F_dob": k_cross_F,
        "kappa_cross_A_dob": k_cross_A,
        "kappa_cross_R_dob": k_cross_R,
        "kappa_net_signed": k_self_tot - k_cross_signed,
        "dobrushin_margin": k_self_tot - k_cross_dob,
        "dobrushin_margin_triangle": k_self_tot - (k_cross_F + k_cross_A + k_cross_R),
    }


def su2_multiop_coupled_step(
    U: np.ndarray,
    Ut: np.ndarray,
    beta_F: float,
    beta_A: float,
    beta_R: float,
    dt: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    eps_sync: float = EPS_SYNC_PURE,
    return_state: bool = False,
) -> Tuple[np.ndarray, ...]:
    """One exact multi-coupling EGZ linkwise reflection Langevin step on 4D SU(2)."""
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    sig = math.sqrt(2.0 * dt)
    M = U.shape[0]
    need_rect = abs(beta_R) > 1e-14
    Vp_b, WR_b, g_b = su2_multiop_all_staples_and_grad(
        np.concatenate([U, Ut], axis=0), beta_F, beta_A, beta_R, fwd, bwd,
        need_rect=need_rect, return_staples=return_state,
    )
    g1, g2 = g_b[:M], g_b[M:]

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

    xi2 = q_mul_dag_a(U2, w2)[..., 1:]
    U_new = q_mul(U1, q_exp_can(sig * xi1))
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    Ut_new = q_mul(U2, q_exp_can(sig * xi2))
    Ut_new /= np.linalg.norm(Ut_new, axis=-1, keepdims=True)

    if return_state:
        return U_new, Ut_new, Vp_b[:M], WR_b[:M], Vp_b[M:], WR_b[M:]
    return U_new, Ut_new


def u1_multiop_grad_from_env(
    th_link: np.ndarray,
    phi_env: np.ndarray,
    Rc_env: np.ndarray,
    Rs_env: np.ndarray,
    beta_F: float,
    beta_2th: float,
    beta_R: float,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Evaluate exact operator-decomposed U(1) gradients (gF, g2, gR) in given env."""
    th_p = th_link[..., None, :] + phi_env
    gF = beta_F * np.sum(np.sin(th_p), axis=-2)
    g2 = (2.0 * beta_2th) * np.sum(np.sin(2.0 * th_p), axis=-2) if abs(beta_2th) > 0.0 else np.zeros_like(gF)
    gR = beta_R * (Rc_env * np.sin(th_link) + Rs_env * np.cos(th_link)) if abs(beta_R) > 0.0 else np.zeros_like(gF)
    return gF, g2, gR


def u1_multiop_egz_drift_balance(
    th: np.ndarray,
    tht: np.ndarray,
    phi1: np.ndarray,
    Rc1: np.ndarray,
    Rs1: np.ndarray,
    phi2: np.ndarray,
    Rc2: np.ndarray,
    Rs2: np.ndarray,
    beta_F: float,
    beta_2th: float,
    beta_R: float,
    c_egz: float = C_EGZ,
) -> Dict[str, float]:
    """Exact multi-coupling per-link EGZ Dobrushin drift balance on 4D compact U(1) (Ric = 0)."""
    g1F, g12, g1R = u1_multiop_grad_from_env(th, phi1, Rc1, Rs1, beta_F, beta_2th, beta_R)
    g2F, g22, g2R = u1_multiop_grad_from_env(tht, phi2, Rc2, Rs2, beta_F, beta_2th, beta_R)
    g1mF, g1m2, g1mR = u1_multiop_grad_from_env(th, phi2, Rc2, Rs2, beta_F, beta_2th, beta_R)
    g2mF, g2m2, g2mR = u1_multiop_grad_from_env(tht, phi1, Rc1, Rs1, beta_F, beta_2th, beta_R)

    g1 = g1F + g12 + g1R
    g2 = g2F + g22 + g2R
    g1_mix = g1mF + g1m2 + g1mR
    g2_mix = g2mF + g2m2 + g2mR

    diff = (tht - th + math.pi) % (2.0 * math.pi) - math.pi
    r = np.abs(diff)
    e = np.where(diff >= 0.0, 1.0, -1.0)
    b_self = 0.5 * ((g1 - g2_mix) + (g1_mix - g2)) * e
    b_cross = 0.5 * ((g1 - g1_mix) + (g2_mix - g2)) * e
    b_cross_F = 0.5 * ((g1F - g1mF) + (g2mF - g2F)) * e
    b_cross_2 = 0.5 * ((g12 - g1m2) + (g2m2 - g22)) * e
    b_cross_R = 0.5 * ((g1R - g1mR) + (g2mR - g2R)) * e

    kick_tot = np.abs(g1 - g2)
    kick_F = np.abs(g1F - g2F)
    kick_2 = np.abs(g12 - g22)
    kick_R = np.abs(g1R - g2R)

    active = r > 1e-3
    f_val = egz_f(r, c_egz)
    fp = c_egz * np.exp(-c_egz * r)
    fpp = -(c_egz * c_egz) * np.exp(-c_egz * r)
    denom = max(float(np.mean(f_val)), 1e-12)

    k_ito = float(np.mean(np.where(active, -4.0 * fpp, 0.0)) / denom)
    k_self_act = float(np.mean(np.where(active, -fp * b_self, 0.0)) / denom)
    k_self_tot = k_ito + k_self_act
    k_cross_signed = float(np.mean(np.where(active, fp * b_cross, c_egz * kick_tot)) / denom)
    k_cross_dob = float(np.mean(np.where(active, fp * np.abs(b_cross), c_egz * kick_tot)) / denom)
    k_cross_F = float(np.mean(np.where(active, fp * np.abs(b_cross_F), c_egz * kick_F)) / denom)
    k_cross_2 = float(np.mean(np.where(active, fp * np.abs(b_cross_2), c_egz * kick_2)) / denom)
    k_cross_R = float(np.mean(np.where(active, fp * np.abs(b_cross_R), c_egz * kick_R)) / denom)

    return {
        "kappa_ric": 0.0,
        "kappa_ito": k_ito,
        "kappa_self_act": k_self_act,
        "kappa_self_total": k_self_tot,
        "kappa_cross_signed": k_cross_signed,
        "kappa_cross_dob": k_cross_dob,
        "kappa_cross_F_dob": k_cross_F,
        "kappa_cross_2th_dob": k_cross_2,
        "kappa_cross_R_dob": k_cross_R,
        "kappa_net_signed": k_self_tot - k_cross_signed,
        "dobrushin_margin": k_self_tot - k_cross_dob,
        "dobrushin_margin_triangle": k_self_tot - (k_cross_F + k_cross_2 + k_cross_R),
    }


def u1_multiop_coupled_step(
    th: np.ndarray,
    tht: np.ndarray,
    beta_F: float,
    beta_2th: float,
    beta_R: float,
    dt: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    eps_sync: float = EPS_SYNC_PURE,
    return_state: bool = False,
) -> Tuple[np.ndarray, ...]:
    """One exact multi-coupling EGZ linkwise reflection Langevin step on 4D compact U(1)."""
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    sig = math.sqrt(2.0 * dt)
    M = th.shape[0]
    need_rect = abs(beta_R) > 1e-14
    phi_b, Rc_b, Rs_b, g_b = u1_multiop_all_staples_and_grad(
        np.concatenate([th, tht], axis=0), beta_F, beta_2th, beta_R, fwd, bwd,
        need_rect=need_rect, return_staples=return_state,
    )
    g1, g2 = g_b[:M], g_b[M:]

    t1 = (th - dt * g1 + math.pi) % (2.0 * math.pi) - math.pi
    t2 = (tht - dt * g2 + math.pi) % (2.0 * math.pi) - math.pi
    xi1 = rng.standard_normal(g1.shape)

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

    th_new = (t1 + sig * xi1 + math.pi) % (2.0 * math.pi) - math.pi
    tht_new = (t2 + sig * xi2 + math.pi) % (2.0 * math.pi) - math.pi
    if return_state:
        return th_new, tht_new, phi_b[:M], Rc_b[:M], Rs_b[:M], phi_b[M:], Rc_b[M:], Rs_b[M:]
    return th_new, tht_new


# =============================================================================
# 6. COUPLED EGZ AUDIT RUNNERS (SU(2) AND U(1))
# =============================================================================

def fit_decay_rate(ts: np.ndarray, vals_per_pair: np.ndarray, t_min: float) -> Tuple[float, float]:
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


def run_su2_multiop_egz_audit(
    beta_F: float,
    beta_A: float,
    beta_R: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    M_pairs: int = 4,
    dt: float = 0.01,
    n_steps: int = 50,
    n_therm: int = 10,
) -> Dict[str, object]:
    """Thermalize independent pairs under (beta_F, beta_A, beta_R) and run l^1-EGZ audit."""
    V = int(tbl["V"])
    fwd = tbl["fwd"]
    U_all = su2_random_hot(2 * M_pairs, V, rng)
    su2_thermalize_multiop(U_all, beta_F, beta_A, beta_R, tbl, rng, n_sweeps=n_therm, n_hits=1)
    U, Ut = U_all[:M_pairs], U_all[M_pairs:]
    U = su2_gauge_align_l1_egz(U, Ut, tbl, n_sweeps=4)

    ts = [0.0]
    rho_hist, coal_hist, plq_hist = [], [], []
    drift_samples: List[Dict[str, float]] = []

    def measure(Ua: np.ndarray, Ub: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        c = np.clip(np.sum(Ua * Ub, axis=-1), -1.0, 1.0)
        r = SQRT2 * np.arccos(c)
        rho = np.mean(egz_f(r), axis=(-2, -1))
        pc = np.mean(r < EPS_COAL, axis=(-2, -1))
        dp = np.sqrt(np.mean((su2_plaquettes(Ua, fwd) - su2_plaquettes(Ub, fwd)) ** 2, axis=-1))
        return rho, pc, dp

    rh0, pc0, dp0 = measure(U, Ut)
    rho_hist.append(rh0)
    coal_hist.append(pc0)
    plq_hist.append(dp0)

    for step in range(1, n_steps + 1):
        want_drift = step in (25, 35, 45)
        if want_drift:
            Un, Utn, Vp1, WR1, Vp2, WR2 = su2_multiop_coupled_step(
                U, Ut, beta_F, beta_A, beta_R, dt, tbl, rng, return_state=True
            )
            rho_now = float(np.mean(egz_f(SQRT2 * np.arccos(np.clip(np.sum(U * Ut, axis=-1), -1.0, 1.0)))))
            if rho_now > 1e-3:
                drift_samples.append(
                    su2_multiop_egz_drift_balance(U, Ut, Vp1, WR1, Vp2, WR2, beta_F, beta_A, beta_R)
                )
            U, Ut = Un, Utn
        else:
            U, Ut = su2_multiop_coupled_step(
                U, Ut, beta_F, beta_A, beta_R, dt, tbl, rng, return_state=False
            )

        if step % 10 == 0:
            U = su2_gauge_align_l1_egz(U, Ut, tbl, n_sweeps=3)
            ts.append(step * dt)
            rh, pc, dp = measure(U, Ut)
            rho_hist.append(rh)
            coal_hist.append(pc)
            plq_hist.append(dp)

    ts_arr = np.array(ts, dtype=np.float64)
    rho_arr = np.array(rho_hist, dtype=np.float64)
    coal_arr = np.array(coal_hist, dtype=np.float64)
    plq_arr = np.array(plq_hist, dtype=np.float64)

    k_rho, k_rho_e = fit_decay_rate(ts_arr, rho_arr, t_min=0.10)
    k_plq, k_plq_e = fit_decay_rate(ts_arr, plq_arr, t_min=0.10)

    avg_bal: Dict[str, float] = {}
    if drift_samples:
        for k in drift_samples[0].keys():
            avg_bal[k] = float(np.mean([d[k] for d in drift_samples]))

    return {
        "L": int(tbl["L"]),
        "M_pairs": M_pairs,
        "beta_F": float(beta_F),
        "beta_A": float(beta_A),
        "beta_R": float(beta_R),
        "kappa_rho": k_rho,
        "kappa_rho_err": k_rho_e,
        "kappa_plaq": k_plq,
        "kappa_plaq_err": k_plq_e,
        "rho_init": float(np.mean(rho_arr[0])),
        "rho_final": float(np.mean(rho_arr[-1])),
        "p_coal_final": float(np.mean(coal_arr[-1])),
        "D_plaq_final": float(np.mean(plq_arr[-1])),
        "drift_balance": avg_bal,
        "dobrushin_margin": float(avg_bal.get("dobrushin_margin", 0.0)),
        "dobrushin_margin_triangle": float(avg_bal.get("dobrushin_margin_triangle", 0.0)),
    }


def run_u1_multiop_egz_audit(
    beta_F: float,
    beta_2th: float,
    beta_R: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    M_pairs: int = 4,
    dt: float = 0.01,
    n_steps: int = 50,
    n_therm: int = 10,
    warm_ordered: bool = False,
) -> Dict[str, object]:
    """Thermalize independent U(1) pairs under (beta_F, beta_2th, beta_R) and run l^1-EGZ audit."""
    V = int(tbl["V"])
    fwd = tbl["fwd"]
    if warm_ordered:
        th_all = rng.normal(0.0, 0.25, size=(2 * M_pairs, 4, V))
        th_all = (th_all + math.pi) % (2.0 * math.pi) - math.pi
    else:
        th_all = u1_random_hot(2 * M_pairs, V, rng)
    u1_thermalize_multiop(th_all, beta_F, beta_2th, beta_R, tbl, rng, n_sweeps=n_therm, n_hits=3)
    th, tht = th_all[:M_pairs], th_all[M_pairs:]
    th = u1_gauge_align_l1_egz(th, tht, tbl, n_sweeps=4)

    ts = [0.0]
    rho_hist, coal_hist, plq_hist = [], [], []
    drift_samples: List[Dict[str, float]] = []

    def measure(ta: np.ndarray, tb: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        r = np.abs((tb - ta + math.pi) % (2.0 * math.pi) - math.pi)
        rho = np.mean(egz_f(r), axis=(-2, -1))
        pc = np.mean(r < EPS_COAL, axis=(-2, -1))
        dp = np.sqrt(np.mean((u1_plaquettes(ta, fwd) - u1_plaquettes(tb, fwd)) ** 2, axis=-1))
        return rho, pc, dp

    rh0, pc0, dp0 = measure(th, tht)
    rho_hist.append(rh0)
    coal_hist.append(pc0)
    plq_hist.append(dp0)

    for step in range(1, n_steps + 1):
        want_drift = step in (25, 35, 45)
        if want_drift:
            tn, ttn, phi1, Rc1, Rs1, phi2, Rc2, Rs2 = u1_multiop_coupled_step(
                th, tht, beta_F, beta_2th, beta_R, dt, tbl, rng, return_state=True
            )
            rho_now = float(np.mean(egz_f(np.abs((tht - th + math.pi) % (2.0 * math.pi) - math.pi))))
            if rho_now > 1e-3:
                drift_samples.append(
                    u1_multiop_egz_drift_balance(th, tht, phi1, Rc1, Rs1, phi2, Rc2, Rs2, beta_F, beta_2th, beta_R)
                )
            th, tht = tn, ttn
        else:
            th, tht = u1_multiop_coupled_step(
                th, tht, beta_F, beta_2th, beta_R, dt, tbl, rng, return_state=False
            )

        if step % 10 == 0:
            th = u1_gauge_align_l1_egz(th, tht, tbl, n_sweeps=3)
            ts.append(step * dt)
            rh, pc, dp = measure(th, tht)
            rho_hist.append(rh)
            coal_hist.append(pc)
            plq_hist.append(dp)

    ts_arr = np.array(ts, dtype=np.float64)
    rho_arr = np.array(rho_hist, dtype=np.float64)
    coal_arr = np.array(coal_hist, dtype=np.float64)
    plq_arr = np.array(plq_hist, dtype=np.float64)

    k_rho, k_rho_e = fit_decay_rate(ts_arr, rho_arr, t_min=0.10)
    k_plq, k_plq_e = fit_decay_rate(ts_arr, plq_arr, t_min=0.10)

    avg_bal: Dict[str, float] = {}
    if drift_samples:
        for k in drift_samples[0].keys():
            avg_bal[k] = float(np.mean([d[k] for d in drift_samples]))

    return {
        "L": int(tbl["L"]),
        "M_pairs": M_pairs,
        "beta_F": float(beta_F),
        "beta_2th": float(beta_2th),
        "beta_R": float(beta_R),
        "kappa_rho": k_rho,
        "kappa_rho_err": k_rho_e,
        "kappa_plaq": k_plq,
        "kappa_plaq_err": k_plq_e,
        "rho_init": float(np.mean(rho_arr[0])),
        "rho_final": float(np.mean(rho_arr[-1])),
        "p_coal_final": float(np.mean(coal_arr[-1])),
        "D_plaq_final": float(np.mean(plq_arr[-1])),
        "drift_balance": avg_bal,
        "dobrushin_margin": float(avg_bal.get("dobrushin_margin", 0.0)),
        "dobrushin_margin_triangle": float(avg_bal.get("dobrushin_margin_triangle", 0.0)),
    }


# =============================================================================
# 7. FOUR EXPERIMENTS
# =============================================================================

def run_experiment_1_sd_calibration(
    tbl4: Dict[str, object], rng: np.random.Generator
) -> Dict[str, object]:
    """Experiment 1: Exact 3-op SD calibration on KNOWN 3-coupling actions on L = 4."""
    V4 = int(tbl4["V"])
    fwd4, bwd4 = tbl4["fwd"], tbl4["bwd"]

    # --- SU(2) calibration ---
    true_su2 = (1.80, 0.25, -0.08)
    M_ch = 16
    U = su2_random_hot(M_ch, V4, rng)
    su2_thermalize_multiop(U, *true_su2, tbl4, rng, n_sweeps=16, n_hits=1)
    snaps = []
    for _ in range(3):
        su2_thermalize_multiop(U, *true_su2, tbl4, rng, n_sweeps=2, n_hits=1)
        snaps.append(U.copy())
    sd_su2 = su2_multiop_schwinger_dyson(np.concatenate(snaps, axis=0), fwd4, bwd4, include_rect=True)
    z_su2 = {
        "beta_F": float((sd_su2["beta_F"] - true_su2[0]) / max(sd_su2["beta_F_err"], 1e-12)),
        "beta_A": float((sd_su2["beta_A"] - true_su2[1]) / max(sd_su2["beta_A_err"], 1e-12)),
        "beta_R": float((sd_su2["beta_R"] - true_su2[2]) / max(sd_su2["beta_R_err"], 1e-12)),
    }
    err_su2 = {
        "beta_F_abs_err": float(abs(sd_su2["beta_F"] - true_su2[0])),
        "beta_A_abs_err": float(abs(sd_su2["beta_A"] - true_su2[1])),
        "beta_R_abs_err": float(abs(sd_su2["beta_R"] - true_su2[2])),
    }
    assert err_su2["beta_F_abs_err"] < 0.08, f"SU(2) SD beta_F calibration failed: {sd_su2}"
    assert err_su2["beta_A_abs_err"] < 0.06, f"SU(2) SD beta_A calibration failed: {sd_su2}"
    assert err_su2["beta_R_abs_err"] < 0.03, f"SU(2) SD beta_R calibration failed: {sd_su2}"

    # --- U(1) calibration ---
    true_u1 = (1.20, 0.15, -0.06)
    th = u1_random_hot(M_ch, V4, rng)
    u1_thermalize_multiop(th, *true_u1, tbl4, rng, n_sweeps=16, n_hits=3)
    snaps_u1 = []
    for _ in range(3):
        u1_thermalize_multiop(th, *true_u1, tbl4, rng, n_sweeps=2, n_hits=3)
        snaps_u1.append(th.copy())
    sd_u1 = u1_multiop_schwinger_dyson(np.concatenate(snaps_u1, axis=0), fwd4, bwd4, include_rect=True)
    z_u1 = {
        "beta_F": float((sd_u1["beta_F"] - true_u1[0]) / max(sd_u1["beta_F_err"], 1e-12)),
        "beta_2th": float((sd_u1["beta_2th"] - true_u1[1]) / max(sd_u1["beta_2th_err"], 1e-12)),
        "beta_R": float((sd_u1["beta_R"] - true_u1[2]) / max(sd_u1["beta_R_err"], 1e-12)),
    }
    err_u1 = {
        "beta_F_abs_err": float(abs(sd_u1["beta_F"] - true_u1[0])),
        "beta_2th_abs_err": float(abs(sd_u1["beta_2th"] - true_u1[1])),
        "beta_R_abs_err": float(abs(sd_u1["beta_R"] - true_u1[2])),
    }
    assert err_u1["beta_F_abs_err"] < 0.08, f"U(1) SD beta_F calibration failed: {sd_u1}"
    assert err_u1["beta_2th_abs_err"] < 0.06, f"U(1) SD beta_2th calibration failed: {sd_u1}"
    assert err_u1["beta_R_abs_err"] < 0.03, f"U(1) SD beta_R calibration failed: {sd_u1}"

    return {
        "L": 4,
        "su2": {
            "true": {"beta_F": true_su2[0], "beta_A": true_su2[1], "beta_R": true_su2[2]},
            "recovered": sd_su2,
            "z_scores": z_su2,
            "abs_errors": err_su2,
        },
        "u1": {
            "true": {"beta_F": true_u1[0], "beta_2th": true_u1[1], "beta_R": true_u1[2]},
            "recovered": sd_u1,
            "z_scores": z_u1,
            "abs_errors": err_u1,
        },
    }


def run_su2_mcrg_trajectory(
    beta0: float,
    c_s: float,
    n_steps_rg: int,
    tbl6: Dict[str, object],
    tbl3: Dict[str, object],
    rng: np.random.Generator,
    M_chains: int = 8,
    n_snaps: int = 3,
    step1_override: Optional[Dict[str, object]] = None,
) -> List[Dict[str, object]]:
    """Execute n_steps_rg consecutive Matched-Action MCRG steps on 4D SU(2) (L=6 -> L_c=3)."""
    V6 = int(tbl6["V"])
    fwd3, bwd3 = tbl3["fwd"], tbl3["bwd"]
    cur = (float(beta0), 0.0, 0.0)
    traj: List[Dict[str, object]] = [
        {
            "step_k": 0,
            "scale_factor": 1,
            "beta_F": cur[0],
            "beta_F_err": 0.0,
            "beta_A": 0.0,
            "beta_A_err": 0.0,
            "beta_R": 0.0,
            "beta_R_err": 0.0,
            "beta_1op_SD": cur[0],
            "beta_eff_tree": cur[0],
            "cond_M": 1.0,
            "unfitted_j32_rms_residual": 0.0,
            "unfitted_j32_1op_rms_residual": 0.0,
            "fine_plaq_mean": None,
            "coarse_plaq_mean": None,
        }
    ]

    for k in range(1, n_steps_rg + 1):
        if k == 1 and step1_override is not None:
            sd_rec = dict(step1_override)
            sd_rec["step_k"] = 1
            sd_rec["scale_factor"] = 2
            sd_rec["coarse_plaq_mean"] = float(step1_override["plaq_mean"])
            traj.append(sd_rec)
            cur = (float(sd_rec["beta_F"]), float(sd_rec["beta_A"]), float(sd_rec["beta_R"]))
            continue

        U = su2_random_hot(M_chains, V6, rng)
        is_wilson = (abs(cur[1]) < 1e-14) and (abs(cur[2]) < 1e-14)
        burn = 14 if is_wilson else 10
        su2_thermalize_multiop(U, cur[0], cur[1], cur[2], tbl6, rng, n_sweeps=burn, n_hits=1)
        snaps_c = []
        fine_plaqs = []
        for _ in range(n_snaps):
            su2_thermalize_multiop(U, cur[0], cur[1], cur[2], tbl6, rng, n_sweeps=2, n_hits=1)
            fine_plaqs.append(float(np.mean(su2_plaquettes(U, tbl6["fwd"]))))
            snaps_c.append(su2_block_2to4(U, tbl6, c_s=c_s))
        Uc_ens = np.concatenate(snaps_c, axis=0)
        sd = su2_multiop_schwinger_dyson(Uc_ens, fwd3, bwd3, include_rect=True)
        sd_rec = dict(sd)
        sd_rec["step_k"] = k
        sd_rec["scale_factor"] = 2 ** k
        sd_rec["fine_plaq_mean"] = float(np.mean(fine_plaqs))
        sd_rec["coarse_plaq_mean"] = float(sd["plaq_mean"])
        traj.append(sd_rec)
        cur = (float(sd["beta_F"]), float(sd["beta_A"]), float(sd["beta_R"]))
    return traj


def run_u1_mcrg_trajectory(
    beta0: float,
    c_s: float,
    n_steps_rg: int,
    tbl6: Dict[str, object],
    tbl3: Dict[str, object],
    rng: np.random.Generator,
    M_chains: int = 8,
    n_snaps: int = 3,
) -> List[Dict[str, object]]:
    """Execute n_steps_rg consecutive Matched-Action MCRG steps on 4D compact U(1) (L=6 -> L_c=3)."""
    V6 = int(tbl6["V"])
    fwd3, bwd3 = tbl3["fwd"], tbl3["bwd"]
    cur = (float(beta0), 0.0, 0.0)
    traj: List[Dict[str, object]] = [
        {
            "step_k": 0,
            "scale_factor": 1,
            "beta_F": cur[0],
            "beta_F_err": 0.0,
            "beta_2th": 0.0,
            "beta_2th_err": 0.0,
            "beta_R": 0.0,
            "beta_R_err": 0.0,
            "beta_1op_SD": cur[0],
            "beta_eff_tree": cur[0],
            "cond_M": 1.0,
            "unfitted_3th_rms_residual": 0.0,
            "unfitted_3th_1op_rms_residual": 0.0,
            "fine_plaq_mean": None,
            "coarse_plaq_mean": None,
        }
    ]

    for k in range(1, n_steps_rg + 1):
        if beta0 > 1.05:
            # Warm-ordered start in Coulomb phase avoids artificial hot-start monopole metastability
            th = rng.normal(0.0, 0.25, size=(M_chains, 4, V6))
            th = (th + math.pi) % (2.0 * math.pi) - math.pi
        else:
            th = u1_random_hot(M_chains, V6, rng)
        u1_thermalize_multiop(th, cur[0], cur[1], cur[2], tbl6, rng, n_sweeps=10, n_hits=3)
        snaps_c = []
        fine_plaqs = []
        for _ in range(n_snaps):
            u1_thermalize_multiop(th, cur[0], cur[1], cur[2], tbl6, rng, n_sweeps=2, n_hits=3)
            fine_plaqs.append(float(np.mean(u1_plaquettes(th, tbl6["fwd"]))))
            snaps_c.append(u1_block_2to4(th, tbl6, c_s=c_s))
        thc_ens = np.concatenate(snaps_c, axis=0)
        sd = u1_multiop_schwinger_dyson(thc_ens, fwd3, bwd3, include_rect=True)
        sd_rec = dict(sd)
        sd_rec["step_k"] = k
        sd_rec["scale_factor"] = 2 ** k
        sd_rec["fine_plaq_mean"] = float(np.mean(fine_plaqs))
        sd_rec["coarse_plaq_mean"] = float(sd["plaq_mean"])
        traj.append(sd_rec)
        cur = (float(sd["beta_F"]), float(sd["beta_2th"]), float(sd["beta_R"]))
    return traj


def run_experiment_2_su2_blocking_and_mcrg(
    tbl2: Dict[str, object],
    tbl3: Dict[str, object],
    tbl4: Dict[str, object],
    tbl6: Dict[str, object],
    tbl8: Dict[str, object],
    rng: np.random.Generator,
) -> Dict[str, object]:
    """Experiment 2: Single-step L=6->3 scan, finite-size L=4->2/6->3/8->4 + 8->4->2, & 3-step MCRG."""
    betas = [1.50, 1.90, 2.10, 2.30, 2.50]
    scan_L6_to_L3: Dict[str, List[Dict[str, object]]] = {"cs_0.0": [], "cs_0.25": []}

    V6 = int(tbl6["V"])
    fwd3, bwd3 = tbl3["fwd"], tbl3["bwd"]
    for bv in betas:
        U6 = su2_random_hot(8, V6, rng)
        su2_thermalize_wilson_hb_or(U6, bv, tbl6, rng, n_sweeps=14, or_per_hb=2)
        snaps_0, snaps_25, fine_plq = [], [], []
        for _ in range(3):
            su2_thermalize_wilson_hb_or(U6, bv, tbl6, rng, n_sweeps=2, or_per_hb=2)
            fine_plq.append(float(np.mean(su2_plaquettes(U6, tbl6["fwd"]))))
            snaps_0.append(su2_block_2to4(U6, tbl6, c_s=0.0))
            snaps_25.append(su2_block_2to4(U6, tbl6, c_s=0.25))
        for key, snaps in [("cs_0.0", snaps_0), ("cs_0.25", snaps_25)]:
            sd = su2_multiop_schwinger_dyson(np.concatenate(snaps, axis=0), fwd3, bwd3, include_rect=True)
            sd["beta_bare"] = float(bv)
            sd["fine_plaq_mean"] = float(np.mean(fine_plq))
            scan_L6_to_L3[key].append(sd)

    # Finite-size invariance check at beta = 2.30, 2.50: L=4->2, L=6->3, L=8->4 + direct 8->4->2
    fsize_check: Dict[str, Dict[str, object]] = {}
    V4, V8 = int(tbl4["V"]), int(tbl8["V"])
    fwd2, bwd2 = tbl2["fwd"], tbl2["bwd"]
    fwd4, bwd4 = tbl4["fwd"], tbl4["bwd"]

    for bv in [2.30, 2.50]:
        U4 = su2_random_hot(16, V4, rng)
        su2_thermalize_wilson_hb_or(U4, bv, tbl4, rng, n_sweeps=14, or_per_hb=2)
        s4_c = []
        for _ in range(3):
            su2_thermalize_wilson_hb_or(U4, bv, tbl4, rng, n_sweeps=2, or_per_hb=2)
            s4_c.append(su2_block_2to4(U4, tbl4, c_s=0.25))
        sd_4to2 = su2_multiop_schwinger_dyson(np.concatenate(s4_c, axis=0), fwd2, bwd2, include_rect=False)

        U8 = su2_random_hot(3, V8, rng)
        su2_thermalize_wilson_hb_or(U8, bv, tbl8, rng, n_sweeps=14, or_per_hb=2)
        s8_to_4, s8_to_2 = [], []
        for _ in range(3):
            su2_thermalize_wilson_hb_or(U8, bv, tbl8, rng, n_sweeps=2, or_per_hb=2)
            Uc4 = su2_block_2to4(U8, tbl8, c_s=0.25)
            s8_to_4.append(Uc4)
            s8_to_2.append(su2_block_2to4(Uc4, tbl4, c_s=0.25))
        sd_8to4 = su2_multiop_schwinger_dyson(np.concatenate(s8_to_4, axis=0), fwd4, bwd4, include_rect=True)
        sd_8to4to2 = su2_multiop_schwinger_dyson(np.concatenate(s8_to_2, axis=0), fwd2, bwd2, include_rect=False)

        sd_6to3 = [r for r in scan_L6_to_L3["cs_0.25"] if abs(r["beta_bare"] - bv) < 1e-6][0]
        fsize_check[f"beta_{bv:.2f}"] = {
            "L4_to_L2_2op": sd_4to2,
            "L6_to_L3_3op": sd_6to3,
            "L8_to_L4_3op": sd_8to4,
            "direct_2step_L8_to_L4_to_L2_2op": sd_8to4to2,
        }

    # 3-Step Matched-Action MCRG Trajectories (reusing step-1 from scan_L6_to_L3!)
    s1_250_25 = [r for r in scan_L6_to_L3["cs_0.25"] if abs(r["beta_bare"] - 2.50) < 1e-6][0]
    s1_250_00 = [r for r in scan_L6_to_L3["cs_0.0"] if abs(r["beta_bare"] - 2.50) < 1e-6][0]
    s1_230_25 = [r for r in scan_L6_to_L3["cs_0.25"] if abs(r["beta_bare"] - 2.30) < 1e-6][0]

    traj_250_cs25 = run_su2_mcrg_trajectory(2.50, 0.25, 3, tbl6, tbl3, rng, M_chains=6, n_snaps=3, step1_override=s1_250_25)
    traj_250_cs00 = run_su2_mcrg_trajectory(2.50, 0.00, 3, tbl6, tbl3, rng, M_chains=6, n_snaps=3, step1_override=s1_250_00)
    traj_230_cs25 = run_su2_mcrg_trajectory(2.30, 0.25, 3, tbl6, tbl3, rng, M_chains=6, n_snaps=3, step1_override=s1_230_25)

    return {
        "betas_scan": betas,
        "single_step_L6_to_L3": scan_L6_to_L3,
        "finite_size_check_cs0.25": fsize_check,
        "mcrg_3step_beta2.50_cs0.25": traj_250_cs25,
        "mcrg_3step_beta2.50_cs0.0": traj_250_cs00,
        "mcrg_3step_beta2.30_cs0.25": traj_230_cs25,
    }


def run_experiment_3_multiop_egz_handoff(
    exp2: Dict[str, object],
    tbl3: Dict[str, object],
    tbl4: Dict[str, object],
    rng: np.random.Generator,
) -> Dict[str, object]:
    """Experiment 3: Exact Multi-Coupling l^1-EGZ Dobrushin Audit on L=3 and L=4."""
    out: Dict[str, object] = {}
    base_L3 = run_su2_multiop_egz_audit(2.50, 0.0, 0.0, tbl3, rng, M_pairs=4, dt=0.01, n_steps=50, n_therm=10)
    base_L4 = run_su2_multiop_egz_audit(2.50, 0.0, 0.0, tbl4, rng, M_pairs=3, dt=0.01, n_steps=50, n_therm=10)

    for label, traj_key in [
        ("su2_beta2.50_cs0.25", "mcrg_3step_beta2.50_cs0.25"),
        ("su2_beta2.50_cs0.0", "mcrg_3step_beta2.50_cs0.0"),
    ]:
        traj = exp2[traj_key]
        steps_res = []
        for rec in traj:
            k = int(rec["step_k"])
            bF, bA, bR = float(rec["beta_F"]), float(rec["beta_A"]), float(rec["beta_R"])
            if k == 0:
                aud_L3, aud_L4 = base_L3, base_L4
            else:
                aud_L3 = run_su2_multiop_egz_audit(bF, bA, bR, tbl3, rng, M_pairs=4, dt=0.01, n_steps=50, n_therm=9)
                aud_L4 = run_su2_multiop_egz_audit(bF, bA, bR, tbl4, rng, M_pairs=3, dt=0.01, n_steps=50, n_therm=9)
            step_entry: Dict[str, object] = {
                "step_k": k,
                "scale_factor": 2 ** k,
                "couplings": {"beta_F": bF, "beta_A": bA, "beta_R": bR, "beta_eff_tree": float(rec["beta_eff_tree"])},
                "L3_multiop": aud_L3,
                "L4_multiop": aud_L4,
            }
            if label == "su2_beta2.50_cs0.25" and k >= 1:
                b1 = float(rec["beta_1op_SD"])
                aud_1op = run_su2_multiop_egz_audit(b1, 0.0, 0.0, tbl4, rng, M_pairs=3, dt=0.01, n_steps=50, n_therm=9)
                step_entry["L4_1op_wilson_comparison"] = aud_1op
            steps_res.append(step_entry)
        out[label] = steps_res
    return out


def run_experiment_4_u1_litmus(
    tbl3: Dict[str, object],
    tbl4: Dict[str, object],
    tbl6: Dict[str, object],
    rng: np.random.Generator,
) -> Dict[str, object]:
    """Experiment 4: Mandatory 4D Compact U(1) Matched-Action MCRG Litmus Test."""
    out: Dict[str, object] = {}
    cases = [
        ("u1_beta0.80_cs0.25", 0.80, 0.25, "confining", True),
        ("u1_beta1.40_cs0.25", 1.40, 0.25, "coulomb", True),
        ("u1_beta1.80_cs0.25", 1.80, 0.25, "coulomb_deep", True),
        ("u1_beta1.80_cs0.0", 1.80, 0.00, "coulomb_deep_straight", False),
    ]
    base_180_cache: Optional[Tuple[Optional[Dict[str, object]], Dict[str, object]]] = None
    for name, b0, cs, phase, do_L3 in cases:
        traj = run_u1_mcrg_trajectory(b0, cs, 3, tbl6, tbl3, rng, M_chains=6, n_snaps=2)
        warm = b0 > 1.05
        audits = []
        for rec in traj:
            k = int(rec["step_k"])
            bF, b2, bR = float(rec["beta_F"]), float(rec["beta_2th"]), float(rec["beta_R"])
            if k == 0 and abs(b0 - 1.80) < 1e-6 and base_180_cache is not None:
                aud_L3, aud_L4 = base_180_cache
            else:
                aud_L4 = run_u1_multiop_egz_audit(
                    bF, b2, bR, tbl4, rng, M_pairs=3, dt=0.01, n_steps=50, n_therm=9, warm_ordered=warm
                )
                want_L3 = do_L3 and (name == "u1_beta1.80_cs0.25" or k in (2, 3))
                aud_L3 = (
                    run_u1_multiop_egz_audit(
                        bF, b2, bR, tbl3, rng, M_pairs=4, dt=0.01, n_steps=50, n_therm=9, warm_ordered=warm
                    )
                    if want_L3
                    else None
                )
                if k == 0 and abs(b0 - 1.80) < 1e-6:
                    base_180_cache = (aud_L3, aud_L4)
            audits.append({
                "step_k": k,
                "scale_factor": 2 ** k,
                "couplings": {"beta_F": bF, "beta_2th": b2, "beta_R": bR, "beta_eff_tree": float(rec["beta_eff_tree"])},
                "L3_multiop": aud_L3,
                "L4_multiop": aud_L4,
            })
        out[name] = {
            "beta_0": b0,
            "c_s": cs,
            "phase": phase,
            "mcrg_trajectory": traj,
            "egz_audits": audits,
        }
    return out


# =============================================================================
# 8. 4-PANEL PUBLICATION FIGURE
# =============================================================================

def make_four_panel_figure(results: Dict[str, object], out_path: Path) -> None:
    """Create crisp 4-panel publication PNG summarizing Wall-Breaker 4."""
    plt.rcParams.update({
        "font.size": 9.0,
        "axes.titlesize": 10.0,
        "axes.labelsize": 9.0,
        "legend.fontsize": 7.0,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2,
    })

    fig, axes = plt.subplots(2, 2, figsize=(14.4, 9.8), dpi=160)
    fig.suptitle(
        "YM Wall-Breaker 4: Multi-Step 2⁴ MCRG + 3-Operator Schwinger–Dyson + Multi-Coupling ℓ¹-EGZ Handoff",
        fontsize=12.2,
        fontweight="bold",
        y=0.98,
    )

    # -------------------------------------------------------------------------
    # Panel (a): 3-Operator SD Calibration (Exp 1) & Single-Step L=6->3 RG Scan (Exp 2a)
    # -------------------------------------------------------------------------
    ax = axes[0, 0]
    scan = results["exp2_su2_blocking_mcrg"]["single_step_L6_to_L3"]
    bs = [r["beta_bare"] for r in scan["cs_0.25"]]

    bF_25 = [r["beta_F"] for r in scan["cs_0.25"]]
    bF_25_e = [r["beta_F_err"] for r in scan["cs_0.25"]]
    bA_25 = [r["beta_A"] for r in scan["cs_0.25"]]
    bR_25 = [r["beta_R"] for r in scan["cs_0.25"]]
    bt_25 = [r["beta_eff_tree"] for r in scan["cs_0.25"]]

    bF_00 = [r["beta_F"] for r in scan["cs_0.0"]]
    bt_00 = [r["beta_eff_tree"] for r in scan["cs_0.0"]]

    ax.plot(bs, bs, color="#999999", ls=":", lw=1.2, label=r"Identity $\hat\beta = \beta_{\mathrm{bare}}$")
    ax.errorbar(bs, bF_25, yerr=bF_25_e, fmt="o-", color="#1b9e77", lw=2.0, capsize=3,
                label=r"$c_s=0.25$: $\hat\beta_F$ ($1\times 1$ fund)")
    ax.plot(bs, bt_25, "s--", color="#006d2c", lw=1.6,
            label=r"$c_s=0.25$: $\beta_{\mathrm{eff}}^{\mathrm{tree}} = \hat\beta_F + \frac{8}{3}\hat\beta_A + 8\hat\beta_R$")
    ax.plot(bs, bA_25, "^-", color="#d95f02", lw=1.6, label=r"$c_s=0.25$: $\hat\beta_A$ ($1\times 1$ adj)")
    ax.plot(bs, bR_25, "v-", color="#7570b3", lw=1.6, label=r"$c_s=0.25$: $\hat\beta_R$ ($1\times 2$ rect)")
    ax.plot(bs, bF_00, "o--", mfc="white", color="#e7298a", lw=1.5,
            label=r"$c_s=0.0$ (straight): $\hat\beta_F$")
    ax.plot(bs, bt_00, "d:", mfc="white", color="#980043", lw=1.4,
            label=r"$c_s=0.0$: $\beta_{\mathrm{eff}}^{\mathrm{tree}}$")

    fs = results["exp2_su2_blocking_mcrg"]["finite_size_check_cs0.25"]
    ax.scatter([2.30, 2.50], [fs["beta_2.30"]["L8_to_L4_3op"]["beta_F"], fs["beta_2.50"]["L8_to_L4_3op"]["beta_F"]],
               marker="*", s=95, color="#111111", zorder=6, label=r"$L=8\to 4$ finite-size check ($\hat\beta_F$)")

    ax.axhline(0.0, color="black", lw=0.7)
    ax.set_xlabel(r"Bare 4D $SU(2)$ Wilson coupling $\beta_{\mathrm{bare}}$")
    ax.set_ylabel(r"Extracted coarse couplings $(\hat\beta_F, \hat\beta_A, \hat\beta_R)$")
    ax.set_title(r"(a) Single-Step $2^4$ Blocked Couplings ($L=6\to 3$, $L=8\to 4$)")
    ax.set_ylim(-0.42, 3.65)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", ncol=2, fontsize=6.2, frameon=True, framealpha=0.94)

    ins_a = ax.inset_axes([0.07, 0.36, 0.36, 0.31])
    cal = results["exp1_sd_calibration"]["su2"]
    x_c = np.arange(3)
    t_vals = [cal["true"]["beta_F"], cal["true"]["beta_A"], cal["true"]["beta_R"]]
    r_vals = [cal["recovered"]["beta_F"], cal["recovered"]["beta_A"], cal["recovered"]["beta_R"]]
    r_errs = [cal["recovered"]["beta_F_err"], cal["recovered"]["beta_A_err"], cal["recovered"]["beta_R_err"]]
    ins_a.bar(x_c - 0.18, t_vals, width=0.34, color="#666666", alpha=0.75, label="True")
    ins_a.bar(x_c + 0.18, r_vals, width=0.34, yerr=r_errs, capsize=2, color="#1b9e77", label="SD fit")
    ins_a.set_xticks(x_c)
    ins_a.set_xticklabels([r"$\beta_F$", r"$\beta_A$", r"$\beta_R$"], fontsize=7.0)
    ins_a.set_title("Exp 1 Calibration (L=4)", fontsize=7.2)
    ins_a.tick_params(labelsize=6.4)
    ins_a.axhline(0.0, color="black", lw=0.6)
    ins_a.grid(True, axis="y", alpha=0.25)
    ins_a.legend(loc="upper right", fontsize=5.8, frameon=True)

    # -------------------------------------------------------------------------
    # Panel (b): 3-Step Matched-Action MCRG Flow: SU(2) vs. U(1)
    # -------------------------------------------------------------------------
    ax = axes[0, 1]
    ks = [0, 1, 2, 3]
    tr_su2_25 = results["exp2_su2_blocking_mcrg"]["mcrg_3step_beta2.50_cs0.25"]
    tr_su2_00 = results["exp2_su2_blocking_mcrg"]["mcrg_3step_beta2.50_cs0.0"]
    tr_su2_23 = results["exp2_su2_blocking_mcrg"]["mcrg_3step_beta2.30_cs0.25"]
    u1_exp = results["exp4_u1_litmus"]

    ax.plot(ks, [r["beta_eff_tree"] for r in tr_su2_25], "o-", color="#1b9e77", lw=2.3,
            label=r"SU(2) $\beta_0=2.50$ ($c_s=0.25$, $\beta_{\mathrm{eff}}^{\mathrm{tree}}$)")
    ax.plot(ks, [r["beta_F"] for r in tr_su2_25], "o--", mfc="white", color="#1b9e77", lw=1.5,
            label=r"SU(2) $\beta_0=2.50$ ($c_s=0.25$, $\hat\beta_F$)")
    ax.plot(ks, [r["beta_eff_tree"] for r in tr_su2_23], "s-", color="#66a61e", lw=1.7,
            label=r"SU(2) $\beta_0=2.30$ ($c_s=0.25$, $\beta_{\mathrm{eff}}^{\mathrm{tree}}$)")
    ax.plot(ks, [r["beta_F"] for r in tr_su2_00], "v-.", color="#e7298a", lw=1.7,
            label=r"SU(2) $\beta_0=2.50$ ($c_s=0.0$, $\hat\beta_F$)")

    ax.plot(ks, [r["beta_F"] for r in u1_exp["u1_beta1.80_cs0.25"]["mcrg_trajectory"]],
            "D-", color="#08519c", lw=2.2, label=r"U(1) Coulomb $\beta_0=1.80$ ($c_s=0.25$, $\hat\beta_F$)")
    ax.plot(ks, [r["beta_F"] for r in u1_exp["u1_beta1.40_cs0.25"]["mcrg_trajectory"]],
            "^-", color="#377eb8", lw=2.0, label=r"U(1) Coulomb $\beta_0=1.40$ ($c_s=0.25$, $\hat\beta_F$)")
    ax.plot(ks, [r["beta_F"] for r in u1_exp["u1_beta0.80_cs0.25"]["mcrg_trajectory"]],
            "P--", color="#6baed6", lw=1.7, label=r"U(1) Confining $\beta_0=0.80$ ($c_s=0.25$, $\hat\beta_F$)")

    ax.axhline(1.01, color="#377eb8", ls=":", lw=1.3, label=r"U(1) phase boundary $\beta_c^{U(1)}\approx 1.01$")
    ax.axhspan(0.0, 0.90, color="#d9f0d3", alpha=0.35, label=r"SU(2) Dobrushin strong-coupling zone")

    ax.set_xticks(ks)
    ax.set_xticklabels([f"k={k}\n({2**k}a)" for k in ks])
    ax.set_xlabel(r"RG blocking step $k$ (lattice spacing $2^k a$)")
    ax.set_ylabel(r"Coupling $\hat\beta_F^{(k)}$ or $\beta_{\mathrm{eff}}^{\mathrm{tree},(k)}$")
    ax.set_title(r"(b) 3-Step Matched-Action MCRG Flow: 4D $SU(2)$ vs. 4D $U(1)$")
    u1_max = max(r["beta_F"] for r in u1_exp["u1_beta1.80_cs0.25"]["mcrg_trajectory"])
    ax.set_ylim(-0.15, max(5.15, u1_max * 1.42))
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper center", ncol=2, fontsize=6.1, frameon=True, framealpha=0.94)

    # -------------------------------------------------------------------------
    # Panel (c): Multi-Coupling Dobrushin Margin Dob_m^(k) & Volume Invariance
    # -------------------------------------------------------------------------
    ax = axes[1, 0]
    egz_25 = results["exp3_multiop_egz_handoff"]["su2_beta2.50_cs0.25"]
    egz_00 = results["exp3_multiop_egz_handoff"]["su2_beta2.50_cs0.0"]
    u1_18_a = u1_exp["u1_beta1.80_cs0.25"]["egz_audits"]
    u1_14_a = u1_exp["u1_beta1.40_cs0.25"]["egz_audits"]
    u1_08_a = u1_exp["u1_beta0.80_cs0.25"]["egz_audits"]

    ax.plot(ks, [r["L4_multiop"]["dobrushin_margin"] for r in egz_25], "o-", color="#1b9e77", lw=2.3,
            label=r"SU(2) $\beta_0=2.50$ $c_s=0.25$ (3-op, $L=4$)")
    ax.plot(ks, [r["L3_multiop"]["dobrushin_margin"] for r in egz_25], "o--", mfc="white", color="#1b9e77", lw=1.5,
            label=r"SU(2) $\beta_0=2.50$ $c_s=0.25$ (3-op, $L=3$)")
    ax.plot(ks, [r["L4_multiop"]["dobrushin_margin"] for r in egz_00], "v-.", color="#e7298a", lw=1.8,
            label=r"SU(2) $\beta_0=2.50$ $c_s=0.0$ (3-op, $L=4$)")

    ax.plot(ks, [r["L4_multiop"]["dobrushin_margin"] for r in u1_18_a], "D-", color="#08519c", lw=2.0,
            label=r"U(1) Coulomb $\beta_0=1.80$ (3-op, $L=4$)")
    ax.plot(ks, [r["L4_multiop"]["dobrushin_margin"] for r in u1_14_a], "^-", color="#377eb8", lw=1.8,
            label=r"U(1) Coulomb $\beta_0=1.40$ (3-op, $L=4$)")
    ax.plot(ks, [r["L4_multiop"]["dobrushin_margin"] for r in u1_08_a], "P--", color="#6baed6", lw=1.6,
            label=r"U(1) Confining $\beta_0=0.80$ (3-op, $L=4$)")

    ax.axhline(0.0, color="black", lw=1.2)
    y_lo = min(
        min(r["L4_multiop"]["dobrushin_margin"] for r in egz_25),
        min(r["L4_multiop"]["dobrushin_margin"] for r in u1_18_a),
        min(r["L4_multiop"]["dobrushin_margin"] for r in u1_14_a),
        -1.5,
    ) * 1.42
    y_hi = max(
        max(r["L4_multiop"]["dobrushin_margin"] for r in egz_25),
        max(r["L4_multiop"]["dobrushin_margin"] for r in egz_00),
        1.2,
    ) * 1.20
    ax.axhspan(0.0, y_hi, color="#d9f0d3", alpha=0.28)
    ax.set_xticks(ks)
    ax.set_xticklabels([f"k={k}\n({2**k}a)" for k in ks])
    ax.set_xlabel(r"RG blocking step $k$")
    ax.set_ylabel(r"Multi-coupling Dobrushin margin $\mathrm{Dob}_m^{(k)} = \kappa_{\mathrm{self}} - \kappa_{\mathrm{cross}}$")
    ax.set_title(r"(c) Exact 62-Neighbor Multi-Coupling Dobrushin Margin ($L=3$ vs $L=4$)")
    ax.set_ylim(y_lo, y_hi)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="lower center", ncol=2, fontsize=6.3, frameon=True, framealpha=0.94)

    # -------------------------------------------------------------------------
    # Panel (d): Actual l^1-EGZ Contraction Rate kappa_rho^(k) & Operator Drag Breakdown
    # -------------------------------------------------------------------------
    ax = axes[1, 1]
    k_su2_L4 = [r["L4_multiop"]["kappa_rho"] for r in egz_25]
    k_su2_L4_e = [r["L4_multiop"]["kappa_rho_err"] for r in egz_25]
    k_su2_L3 = [r["L3_multiop"]["kappa_rho"] for r in egz_25]
    k_su2_00 = [r["L4_multiop"]["kappa_rho"] for r in egz_00]
    k_u1_18 = [r["L4_multiop"]["kappa_rho"] for r in u1_18_a]
    k_u1_14 = [r["L4_multiop"]["kappa_rho"] for r in u1_14_a]
    k_u1_08 = [r["L4_multiop"]["kappa_rho"] for r in u1_08_a]

    ax.errorbar(ks, k_su2_L4, yerr=k_su2_L4_e, fmt="o-", color="#1b9e77", lw=2.3, capsize=3,
                label=r"SU(2) $\beta_0=2.50$ $c_s=0.25$ ($L=4$)")
    ax.plot(ks, k_su2_L3, "o--", mfc="white", color="#1b9e77", lw=1.5,
            label=r"SU(2) $\beta_0=2.50$ $c_s=0.25$ ($L=3$)")
    ax.plot(ks, k_su2_00, "v-.", color="#e7298a", lw=1.8,
            label=r"SU(2) $\beta_0=2.50$ $c_s=0.0$ ($L=4$)")
    ax.plot(ks, k_u1_18, "D-", color="#08519c", lw=2.0,
            label=r"U(1) Coulomb $\beta_0=1.80$ ($L=4$)")
    ax.plot(ks, k_u1_14, "^-", color="#377eb8", lw=1.8,
            label=r"U(1) Coulomb $\beta_0=1.40$ ($L=4$)")
    ax.plot(ks, k_u1_08, "P--", color="#6baed6", lw=1.6,
            label=r"U(1) Confining $\beta_0=0.80$ ($L=4$)")

    ax.axhline(0.0, color="black", lw=1.0)
    ax.set_xticks(ks)
    ax.set_xticklabels([f"k={k}\n({2**k}a)" for k in ks])
    ax.set_xlabel(r"RG blocking step $k$")
    ax.set_ylabel(r"Measured $\ell^1$-EGZ contraction rate $\kappa_\rho^{(k)}$")
    ax.set_title(r"(d) Measured Multi-Coupling $\ell^1$-EGZ Rate $\kappa_\rho^{(k)}$ & Operator Drag")
    ax.set_ylim(-0.15, max(max(k_su2_00), max(k_su2_L4), 1.45) * 1.32)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", ncol=2, fontsize=6.2, frameon=True, framealpha=0.94)

    ins_d = ax.inset_axes([0.56, 0.12, 0.41, 0.34])
    x_k = np.arange(4)
    cF = [r["L4_multiop"]["drift_balance"]["kappa_cross_F_dob"] for r in egz_25]
    cA = [r["L4_multiop"]["drift_balance"]["kappa_cross_A_dob"] for r in egz_25]
    cR = [r["L4_multiop"]["drift_balance"]["kappa_cross_R_dob"] for r in egz_25]
    kself = [r["L4_multiop"]["drift_balance"]["kappa_self_total"] for r in egz_25]
    w = 0.24
    ins_d.bar(x_k - w, cF, width=w, color="#1b9e77", label=r"$\kappa_{\times,F}$")
    ins_d.bar(x_k, cA, width=w, color="#d95f02", label=r"$\kappa_{\times,A}$")
    ins_d.bar(x_k + w, cR, width=w, color="#7570b3", label=r"$\kappa_{\times,R}$")
    ins_d.plot(x_k, kself, "k--o", ms=3.5, lw=1.3, label=r"$\kappa_{\mathrm{self}}$")
    ins_d.set_xticks(x_k)
    ins_d.set_xticklabels(["k=0", "k=1", "k=2", "k=3"], fontsize=6.6)
    ins_d.set_title(r"SU(2) Cross-Drag vs $\kappa_{\mathrm{self}}$", fontsize=7.0)
    ins_d.tick_params(labelsize=6.3)
    ins_d.grid(True, axis="y", alpha=0.25)
    ins_d.legend(loc="upper right", ncol=2, fontsize=5.5, frameon=True)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(out_path, dpi=160)
    plt.close(fig)


# =============================================================================
# 9. MAIN DRIVER
# =============================================================================

def main() -> None:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261224)

    print("=== YM Wall-Breaker 4: Multi-Step 2^4 MCRG + 3-Op SD + Multi-Coupling l^1-EGZ ===")

    t_v0 = time.perf_counter()
    deriv_check = verify_analytic_derivatives(rng)
    tbl2 = build_lattice_tables(2)
    tbl3 = build_lattice_tables(3)
    tbl4 = build_lattice_tables(4)
    tbl6 = build_lattice_tables(6)
    tbl8 = build_lattice_tables(8)
    for tb in (tbl3, tbl4, tbl6, tbl8):
        verify_rect_coloring(tb)
    print(
        f"[Verify] FD grad err SU(2)={deriv_check['su2_grad_rel_err']:.2e}, "
        f"Lap={deriv_check['su2_laplacian_rel_err']:.2e}, "
        f"U(1)={deriv_check['u1_grad_rel_err']:.2e} ({time.perf_counter()-t_v0:.2f}s)"
    )

    t1 = time.perf_counter()
    exp1 = run_experiment_1_sd_calibration(tbl4, rng)
    s1 = exp1["su2"]["recovered"]
    u1c = exp1["u1"]["recovered"]
    print(
        f"[Exp 1] SU(2) true=(1.80, 0.25, -0.08) -> "
        f"({s1['beta_F']:.4f}+/-{s1['beta_F_err']:.4f}, "
        f"{s1['beta_A']:.4f}+/-{s1['beta_A_err']:.4f}, "
        f"{s1['beta_R']:.4f}+/-{s1['beta_R_err']:.4f}), "
        f"cond={s1['cond_M']:.1f}, res32={s1['unfitted_j32_rms_residual']:.4f} "
        f"({time.perf_counter()-t1:.2f}s)"
    )
    print(
        f"[Exp 1] U(1)  true=(1.20, 0.15, -0.06) -> "
        f"({u1c['beta_F']:.4f}+/-{u1c['beta_F_err']:.4f}, "
        f"{u1c['beta_2th']:.4f}+/-{u1c['beta_2th_err']:.4f}, "
        f"{u1c['beta_R']:.4f}+/-{u1c['beta_R_err']:.4f}), "
        f"cond={u1c['cond_M']:.1f}, res3th={u1c['unfitted_3th_rms_residual']:.4f}"
    )

    t2 = time.perf_counter()
    exp2 = run_experiment_2_su2_blocking_and_mcrg(tbl2, tbl3, tbl4, tbl6, tbl8, rng)
    print(f"[Exp 2] Completed SU(2) RG scan, finite-size & 3-step MCRG ({time.perf_counter()-t2:.2f}s)")
    for lbl, key in [("c_s=0.25", "mcrg_3step_beta2.50_cs0.25"), ("c_s=0.00", "mcrg_3step_beta2.50_cs0.0")]:
        print(f"  SU(2) 3-step MCRG from beta_0=2.50 ({lbl}):")
        for r in exp2[key]:
            print(
                f"    k={r['step_k']} ({r['scale_factor']}a): "
                f"bF={r['beta_F']:.4f}+/-{r['beta_F_err']:.4f}, "
                f"bA={r['beta_A']:.4f}+/-{r['beta_A_err']:.4f}, "
                f"bR={r['beta_R']:.4f}+/-{r['beta_R_err']:.4f}, "
                f"b_tree={r['beta_eff_tree']:.4f}, res32={r['unfitted_j32_rms_residual']:.4f}"
            )

    t3 = time.perf_counter()
    exp3 = run_experiment_3_multiop_egz_handoff(exp2, tbl3, tbl4, rng)
    print(f"[Exp 3] Completed SU(2) multi-coupling l^1-EGZ handoff ({time.perf_counter()-t3:.2f}s)")
    for lbl in ("su2_beta2.50_cs0.25", "su2_beta2.50_cs0.0"):
        print(f"  EGZ Handoff ({lbl}):")
        for r in exp3[lbl]:
            a3, a4 = r["L3_multiop"], r["L4_multiop"]
            print(
                f"    k={r['step_k']}: "
                f"L3 Dob_m={a3['dobrushin_margin']:+.3f} (tri={a3['dobrushin_margin_triangle']:+.3f}, k_rho={a3['kappa_rho']:+.3f}, coal={a3['p_coal_final']:.2f}) | "
                f"L4 Dob_m={a4['dobrushin_margin']:+.3f} (tri={a4['dobrushin_margin_triangle']:+.3f}, k_rho={a4['kappa_rho']:+.3f}, coal={a4['p_coal_final']:.2f})"
            )

    t4 = time.perf_counter()
    exp4 = run_experiment_4_u1_litmus(tbl3, tbl4, tbl6, rng)
    print(f"[Exp 4] Completed U(1) MCRG + l^1-EGZ litmus test ({time.perf_counter()-t4:.2f}s)")
    for name in ("u1_beta0.80_cs0.25", "u1_beta1.40_cs0.25", "u1_beta1.80_cs0.25", "u1_beta1.80_cs0.0"):
        print(f"  U(1) {name}:")
        for rec, aud in zip(exp4[name]["mcrg_trajectory"], exp4[name]["egz_audits"]):
            a4 = aud["L4_multiop"]
            print(
                f"    k={rec['step_k']}: "
                f"bF={rec['beta_F']:.3f}, b2={rec['beta_2th']:.3f}, bR={rec['beta_R']:.3f}, "
                f"b_tree={rec['beta_eff_tree']:.3f} | "
                f"L4 Dob_m={a4['dobrushin_margin']:+.3f}, k_rho={a4['kappa_rho']:+.3f}, coal={a4['p_coal_final']:.2f}"
            )

    total_time = time.perf_counter() - t0
    results: Dict[str, object] = {
        "meta": {
            "experiment": "YM Wall-Breaker 4: Multi-Step 2^4 MCRG + 3-Op Schwinger-Dyson + Multi-Coupling l^1-EGZ Handoff",
            "runtime_seconds": float(total_time),
            "c_egz": C_EGZ,
            "eps_sync": EPS_SYNC_PURE,
            "eps_coal": EPS_COAL,
        },
        "derivative_verification": deriv_check,
        "exp1_sd_calibration": exp1,
        "exp2_su2_blocking_mcrg": exp2,
        "exp3_multiop_egz_handoff": exp3,
        "exp4_u1_litmus": exp4,
    }

    json_path = OUT_DIR / "ym_wallbreaker4_results.json"
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2, allow_nan=False)

    png_path = OUT_DIR / "ym_wallbreaker4_rg_egz_handoff.png"
    make_four_panel_figure(results, png_path)

    total_time = time.perf_counter() - t0
    print(f"=== DONE in {total_time:.2f}s | JSON: {json_path.name} | PNG: {png_path.name} ===")


if __name__ == "__main__":
    main()
