#!/usr/bin/env python3
"""
YM Wall-Breaker 7: Gap 2 Continuum UV Small-Field/Large-Field Audit,
4D SU(2) SO(4) Rotational-Invariance Restoration & Scaling Window,
Direct 4D Centerless SO(3) (Z={1}, Ric=+1) l^1-EGZ Dobrushin Audit,
and Universal Compact Simple Lie Group Ricci/AF Scaling Table.

Implements and audits four experiments with pure NumPy + Matplotlib (zero SciPy):
  1. 4D SU(2) SO(4) Rotational-Invariance Restoration & a -> 0 Continuum Scaling:
     - Vectorized Creutz/Kennedy-Pendleton heat-bath + over-relaxation on 6^3 x 8
       across beta in {1.80, 2.00, 2.15, 2.30, 2.45} (strictly below beta_c(Nt=8) ~ 2.51).
     - 3D spatially APE-smeared static quark-antiquark potential aV(r) at on-axis
       (1,0,0), (2,0,0), (3,0,0) vs. off-axis (1,1,0), (1,1,1), (2,1,0) separations,
       connected Polyakov-loop correlators, and 0++ spatial-plaquette glueball mass.
     - Quantifies SO(4) anisotropy delta_SO4(beta), string tension a^2 sigma(beta),
       asymptotic scaling vs. a(beta)^2, and dimensionless mass ratio m_{0++}/sqrt(sigma)
       with jackknife error bars and candid finite-volume diagnostics (L_s * a*sqrt(sigma)).
  2. Balaban Weak-Coupling UV Small-Field / Large-Field Peierls Audit:
     - Cold-start vectorized 4D SU(2) on 4^4 and 6^4 across beta in {3.0, 4.0, 6.0, 10.0, 16.0}.
     - Verifies 1-loop equipartition <d_p> = 3/(4*beta) + O(beta^-2) for d_p = 1 - (1/2)Tr(U_p).
     - Measures volume-independent Balaban large-field probability p_LF(beta; delta_0)
       at delta_0 in {0.25, 0.40, 0.60}, fitting exponential Peierls rates c_LF and
       reporting exact 95% Clopper-Pearson/Rule-of-3 upper bounds when count == 0.
     - Executes 1-step 2^4 Swendsen blocking (6^4 -> 3^4) with exact 2-operator
       (plaquette + 1x2 rectangle) Schwinger-Dyson extraction and free-Gaussian U(1)
       tree-level factor Z_UV(c_s) normalization, checking 1-loop RG contraction
       Delta_beta = beta_eff - beta < 0 vs. -Delta_beta_{1-loop} = -(11/(3*pi^2))*ln(2)
       and bounded irrelevant rectangle ratio |c_rect / c_plaq|.
  3. Direct 4D Centerless Compact Simple Group Test: SO(3) = SU(2)/Z_2 (Z={1}, Ric=+1)
     vs. SU(2) (Z=Z_2, Ric=+1) vs. Compact U(1) (Ric=0, Coulomb phase):
     - Exact adjoint SO(3) action S_SO3 = -beta_A sum_p (1/3)Tr_adj(U_p) = -beta_A sum_p (4 c_p^2 - 1)/3,
       strictly invariant under q_l -> -q_l (zero center vortices).
     - Exact projective reflection coupling on RP^3(sqrt(2)) = SO(3) with geodesic
       distance r = sqrt(2)*arccos(|<q, q'>|) in [0, pi/sqrt(2)] and l^1-EGZ concave
       Majorize-Minimize gauge alignment across beta in {0.4, 0.8, 1.2, 1.6, 2.0, 2.4}
       on BOTH L=4 and L=6 (volume independence), plus hot-vs-cold probe near the
       known 4D SO(3) first-order bulk transition at beta_A^c ~ 2.50.
  4. Universal Compact Simple Lie Group Scaling Summary:
     - Exact invariants (dim, h_vee, Ric_G = h_vee/2, b_0 = 11*h_vee/3, Z(G),
       center-vortex applicability, universal l^1-EGZ Ricci applicability) for
       SU(2), SO(3), SU(3), SU(4), SO(5), Sp(2), G_2, F_4, E_6, E_7, E_8 + U(1).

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

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_DIR = SCRIPT_DIR.parent
FIG_PATH = REPO_DIR / "figures" / "fig11_ym_wallbreaker7_uv_so4_centerless.pdf"
JSON_PATH = REPO_DIR / "results" / "ym_wallbreaker7_results.json"

SQRT2 = math.sqrt(2.0)
INV_SQRT2 = 1.0 / SQRT2

# EGZ concave metric f(r) = 1 - exp(-C_EGZ * r)
C_EGZ = 0.8
EPS_SYNC = 1e-4
EPS_COAL = 0.05

# Exact 4D SU(2) perturbative RG coefficients (beta = 4 / g^2)
B0_SU2 = 11.0 / (24.0 * math.pi * math.pi)
B1_SU2 = 17.0 / (24.0 * (math.pi ** 4))
DELTA_BETA_1LOOP_SU2 = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)  # ~0.257503


# =============================================================================
# 1. EXACT SU(2) / SO(3) QUATERNION ALGEBRA & 4D LATTICE GEOMETRY
# =============================================================================

def q_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Vectorized quaternion product a * b for U(q) = q0 I + i q.sigma."""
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


def q_tr_prod(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Fast (1/2) Tr(a * b) = a0*b0 - a1*b1 - a2*b2 - a3*b3."""
    return (
        a[..., 0] * b[..., 0]
        - a[..., 1] * b[..., 1]
        - a[..., 2] * b[..., 2]
        - a[..., 3] * b[..., 3]
    )


def q_exp_can(v: np.ndarray) -> np.ndarray:
    """
    Exact Lie/Riemannian exponential map from canonical orthonormal su(2) ~= so(3)
    basis E_a = (i / sqrt(2)) sigma_a (<X, Y>_can = -Tr(XY), Ric_can = +1.0) to S^3.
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


def build_lattice_tables(Lt: int, Ls: Optional[int] = None) -> Dict[str, object]:
    """Precompute neighbor tables and checkerboard site colorings for 4D Lt x Ls^3 torus."""
    if Ls is None:
        Ls = Lt
    dims = [Lt, Ls, Ls, Ls]
    V = Lt * (Ls ** 3)
    fwd = np.empty((4, V), dtype=np.int64)
    bwd = np.empty((4, V), dtype=np.int64)
    n_colors = 2 if (Lt % 2 == 0 and Ls % 2 == 0) else 3
    colors = np.empty(V, dtype=np.int64)
    for t in range(Lt):
        for x in range(Ls):
            for y in range(Ls):
                for z in range(Ls):
                    s = ((t * Ls + x) * Ls + y) * Ls + z
                    colors[s] = (t + x + y + z) % n_colors
                    cs = [t, x, y, z]
                    for mu in range(4):
                        cf = cs.copy()
                        cf[mu] = (cf[mu] + 1) % dims[mu]
                        cb = cs.copy()
                        cb[mu] = (cb[mu] - 1) % dims[mu]
                        fwd[mu, s] = ((cf[0] * Ls + cf[1]) * Ls + cf[2]) * Ls + cf[3]
                        bwd[mu, s] = ((cb[0] * Ls + cb[1]) * Ls + cb[2]) * Ls + cb[3]
    color_idx = [np.where(colors == c)[0] for c in range(n_colors)]
    return {
        "Lt": Lt,
        "Ls": Ls,
        "L": Lt if Lt == Ls else Ls,
        "V": V,
        "N_links": 4 * V,
        "N_plaqs": 6 * V,
        "fwd": fwd,
        "bwd": bwd,
        "color_idx": color_idx,
    }


def su2_random_hot(M: int, V: int, rng: np.random.Generator) -> np.ndarray:
    """Haar-uniform SU(2) gauge configurations of shape (M, 4, V, 4)."""
    U = rng.standard_normal((M, 4, V, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    return U


def su2_cold(M: int, V: int) -> np.ndarray:
    """Ordered identity SU(2) gauge configurations of shape (M, 4, V, 4)."""
    U = np.zeros((M, 4, V, 4), dtype=np.float64)
    U[..., 0] = 1.0
    return U


def u1_random_hot(M: int, V: int, rng: np.random.Generator) -> np.ndarray:
    """Haar-uniform compact U(1) angles in [-pi, pi) of shape (M, 4, V)."""
    return rng.uniform(-math.pi, math.pi, size=(M, 4, V))


# =============================================================================
# 2. VECTORIZED STAPLES, PLAQUETTES, HEAT-BATH / OVER-RELAXATION & BLOCKING
# =============================================================================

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


def su2_double_links(U: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """Precompute length-2 straight links L_mu(x) = U_mu(x) U_mu(x+mu)."""
    L2 = np.empty_like(U)
    for mu in range(4):
        L2[..., mu, :, :] = q_mul(U[..., mu, :, :], U[..., mu, fwd[mu], :])
    return L2


def su2_rect_staple_sum_18_fast(
    U: np.ndarray,
    L2: np.ndarray,
    mu: int,
    sites: np.ndarray,
    fwd: np.ndarray,
    bwd: np.ndarray,
) -> np.ndarray:
    """Factored exact sum W_{R,l} of all 18 1x2-rectangle staples (valid for L >= 3)."""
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

        r1 = q_mul_dag_b(q_mul_dag_b(L2[..., nu, fmu, :], U[..., mu, f2nu, :]), L2[..., nu, sites, :])
        r2 = q_mul(q_mul_dag_ab(L2[..., nu, fmu_b2nu, :], U[..., mu, b2nu, :]), L2[..., nu, b2nu, :])
        sum_short += r1 + r2

        r3_in = q_mul_dag_b(q_mul_dag_b(U[..., nu, f2mu, :], L2[..., mu, fnu, :]), U[..., nu, sites, :])
        r4_in = q_mul(q_mul_dag_ab(U[..., nu, f2mu_bnu, :], L2[..., mu, bnu, :]), U[..., nu, bnu, :])
        sum_fwd_in += r3_in + r4_in

        r5_in = q_mul_dag_b(q_mul_dag_b(U[..., nu, fmu, :], L2[..., mu, bmu_fnu, :]), U[..., nu, bmu, :])
        r6_in = q_mul(q_mul_dag_ab(U[..., nu, fmu_bnu, :], L2[..., mu, bmu_bnu, :]), U[..., nu, bmu_bnu, :])
        sum_bwd_in += r5_in + r6_in

    return sum_short + q_mul(U[..., mu, fmu, :], sum_fwd_in) + q_mul(sum_bwd_in, U[..., mu, bmu, :])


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
    n_sweeps: int = 24,
    or_per_hb: int = 2,
) -> None:
    """Vectorized Kennedy-Pendleton heat-bath + microcanonical over-relaxation for Wilson SU(2)."""
    fwd, bwd, color_idx = tbl["fwd"], tbl["bwd"], tbl["color_idx"]
    id_q = np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64)
    for sweep in range(n_sweeps):
        do_hb = (sweep % (or_per_hb + 1) == 0) or (sweep < 2)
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
                    Wh = np.where(wn > 1e-12, W / np.maximum(wn, 1e-30), id_q)
                    u_old = U[:, mu, sites, :]
                    u_new = q_mul_dag_ab(Wh, q_mul(u_old, Wh))
                    u_new /= np.linalg.norm(u_new, axis=-1, keepdims=True)
                    U[:, mu, sites, :] = np.where(wn > 1e-12, u_new, u_old)


def su2_block_2to4(U: np.ndarray, tbl_fine: Dict[str, object], c_s: float = 0.15) -> np.ndarray:
    """Exact gauge-covariant Swendsen 2^4 block-spin transformation L -> L_c = L/2."""
    L = int(tbl_fine["L"])
    assert L % 2 == 0 and int(tbl_fine["Lt"]) == L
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


def su2_sd_2op_plaq_rect(
    U: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> Dict[str, float]:
    """
    Exact 2-operator (plaquette + 1x2 rectangle) Schwinger-Dyson solver on SU(2) ensemble:
      S_eff[U] = -c_plaq sum_p (1/2)Tr(U_p) - c_rect sum_{r in 1x2} (1/2)Tr(U_r).
    Also returns 1-operator plaquette SD coupling beta_1op_SD and jackknife errors.
    """
    M_cfg = U.shape[0]
    V = U.shape[2]
    all_sites = np.arange(V, dtype=np.int64)
    L2 = su2_double_links(U, fwd)

    M_per = np.zeros((M_cfg, 2, 2), dtype=np.float64)
    b_per = np.zeros((M_cfg, 2), dtype=np.float64)
    for mu in range(4):
        u_mu = U[:, mu, :, :]
        Vp = su2_plaq_staples_6(U, mu, all_sites, fwd, bwd)
        Mp = q_mul(Vp, u_mu[:, None, :, :])
        gF = -INV_SQRT2 * np.sum(Mp[..., 1:], axis=1)
        dF = -1.5 * np.sum(Mp[..., 0], axis=1)

        WR = su2_rect_staple_sum_18_fast(U, L2, mu, all_sites, fwd, bwd)
        Mr = q_mul(WR, u_mu)
        gR = -INV_SQRT2 * Mr[..., 1:]
        dR = -1.5 * Mr[..., 0]

        gs = [gF, gR]
        ds = [dF, dR]
        for i in range(2):
            b_per[:, i] += -np.mean(ds[i], axis=-1)
            for j in range(i, 2):
                val = np.mean(np.sum(gs[i] * gs[j], axis=-1), axis=-1)
                M_per[:, i, j] += val
                if j != i:
                    M_per[:, j, i] += val

    M_per /= 4.0
    b_per /= 4.0
    M_mean = np.mean(M_per, axis=0)
    b_mean = np.mean(b_per, axis=0)
    bh = np.linalg.solve(M_mean, b_mean)
    b1 = float(b_mean[0] / max(M_mean[0, 0], 1e-15))
    eigs = np.linalg.eigvalsh(M_mean)
    cond = float(eigs[-1] / max(eigs[0], 1e-15))

    if M_cfg > 1:
        M_sum = np.sum(M_per, axis=0)
        b_sum = np.sum(b_per, axis=0)
        jk = np.empty((M_cfg, 3), dtype=np.float64)
        for m in range(M_cfg):
            Mm = (M_sum - M_per[m]) / (M_cfg - 1.0)
            bm = (b_sum - b_per[m]) / (M_cfg - 1.0)
            bhm = np.linalg.solve(Mm, bm)
            jk[m, 0] = bhm[0]
            jk[m, 1] = bhm[1]
            jk[m, 2] = bm[0] / max(Mm[0, 0], 1e-15)
        jkm = np.mean(jk, axis=0)
        errs = np.sqrt((M_cfg - 1.0) / M_cfg * np.sum((jk - jkm) ** 2, axis=0))
    else:
        errs = np.zeros(3, dtype=np.float64)

    cp, cr = float(bh[0]), float(bh[1])
    return {
        "c_plaq": cp,
        "c_plaq_err": float(errs[0]),
        "c_rect": cr,
        "c_rect_err": float(errs[1]),
        "rect_to_plaq_ratio": float(cr / cp) if abs(cp) > 1e-12 else 0.0,
        "beta_2op_tree": float(cp + 8.0 * cr),
        "beta_1op_SD": b1,
        "beta_1op_SD_err": float(errs[2]),
        "cond_M": cond,
        "blocked_dp_mean": float(np.mean(1.0 - su2_plaquettes(U, fwd))),
    }


# =============================================================================
# 3. EXPERIMENT 1: 4D SU(2) SO(4) ROTATIONAL INVARIANCE & a -> 0 SCALING
# =============================================================================

def ape_smear_spatial(
    U: np.ndarray, fwd: np.ndarray, bwd: np.ndarray, n_smear: int = 4, alpha: float = 0.5
) -> np.ndarray:
    """3D spatial APE smearing (leaves temporal links untouched -> preserves positivity)."""
    Us = U.copy()
    for _ in range(n_smear):
        Un = Us.copy()
        for i in (1, 2, 3):
            W = np.zeros_like(Us[:, i, :, :])
            fi = fwd[i]
            for j in (1, 2, 3):
                if j == i:
                    continue
                fj = fwd[j]
                bj = bwd[j]
                bj_fi = bwd[j, fi]
                t1 = q_mul(Us[:, j, :, :], Us[:, i, fj, :])
                W += q_mul_dag_b(t1, Us[:, j, fi, :])
                t2 = q_mul_dag_a(Us[:, j, bj, :], Us[:, i, bj, :])
                W += q_mul(t2, Us[:, j, bj_fi, :])
            B = (1.0 - alpha) * Us[:, i, :, :] + (alpha / 4.0) * W
            B /= np.maximum(np.linalg.norm(B, axis=-1, keepdims=True), 1e-15)
            Un[:, i, :, :] = B
        Us = Un
    return Us


def spatial_path_product(
    Us: np.ndarray, fwd: np.ndarray, steps: List[int]
) -> Tuple[np.ndarray, np.ndarray]:
    """Compute gauge-covariant spatial Wilson line along lattice step sequence."""
    V = Us.shape[2]
    cur_s = np.arange(V, dtype=np.int64)
    P = Us[:, steps[0], cur_s, :].copy()
    cur_s = fwd[steps[0], cur_s]
    for d in steps[1:]:
        P = q_mul(P, Us[:, d, cur_s, :])
        cur_s = fwd[d, cur_s]
    return P, cur_s


def free_lattice_coulomb_anisotropy(L: int = 32) -> Dict[str, float]:
    """
    Exact 3D periodic lattice 1-gluon (static Coulomb) potential baseline V_Coul(r)
    at short lattice separations r/a in {1, sqrt(2), sqrt(3), 2, sqrt(5), 3},
    providing the exact UV discretization baseline for finite r/a rotational breaking.
    """
    ks = (2.0 * math.pi / L) * np.arange(L)
    kx, ky, kz = np.meshgrid(ks, ks, ks, indexing="ij")
    k2_lat = 4.0 * (np.sin(0.5 * kx) ** 2 + np.sin(0.5 * ky) ** 2 + np.sin(0.5 * kz) ** 2)
    inv_k2 = np.where(k2_lat > 1e-12, 1.0 / np.maximum(k2_lat, 1e-30), 0.0)
    # V_Coul(r) = G(0) - G(r) (up to multiplicative g^2 C_F)
    g0 = float(np.mean(inv_k2))

    def vc(rx: int, ry: int, rz: int) -> float:
        phase = np.cos(kx * rx + ky * ry + kz * rz)
        return g0 - float(np.mean(inv_k2 * phase))

    v100, v200, v300 = vc(1, 0, 0), vc(2, 0, 0), vc(3, 0, 0)
    v110, v111, v210 = vc(1, 1, 0), vc(1, 1, 1), vc(2, 1, 0)
    D2, D3 = v200 - v100, v300 - v100
    alpha = 3.0 * (2.0 * D2 - D3)
    sig = 0.5 * (3.0 * D3 - 4.0 * D2)
    von_sq2 = v100 + sig * (SQRT2 - 1.0) + alpha * (1.0 - INV_SQRT2)
    von_sq3 = v100 + sig * (math.sqrt(3.0) - 1.0) + alpha * (1.0 - 1.0 / math.sqrt(3.0))
    von_sq5 = v100 + sig * (math.sqrt(5.0) - 1.0) + alpha * (1.0 - 1.0 / math.sqrt(5.0))
    return {
        "delta_110_free_coulomb": float((v110 - von_sq2) / D2),
        "delta_111_free_coulomb": float((v111 - von_sq3) / D2),
        "delta_210_free_coulomb": float((v210 - von_sq5) / D2),
    }


def su2_asymptotic_a_lambda(beta: float) -> Tuple[float, float]:
    """Return (a_1loop * Lambda_L, a_2loop * Lambda_L) for 4D SU(2) (beta = 4/g^2)."""
    a1 = math.exp(-beta / (8.0 * B0_SU2))
    pref = (beta / (4.0 * B0_SU2)) ** (-B1_SU2 / (2.0 * B0_SU2 * B0_SU2))
    a2 = pref * a1
    return float(a1), float(a2)


def run_experiment_1_so4_and_scaling(rng: np.random.Generator) -> Dict[str, object]:
    """
    4D SU(2) on 6^3 x 8 across beta in {1.80, 2.00, 2.15, 2.30, 2.45}:
    - On-axis vs. off-axis static quark-antiquark potential aV(r) from APE-smeared Wilson loops
    - Connected Polyakov-loop correlators & deconfinement check (<|P|>)
    - 0++ glueball effective mass a*m_{0++} and dimensionless ratio m_{0++}/sqrt(sigma)
    - Exact replica jackknife error bars.
    """
    Lt, Ls = 8, 6
    tbl = build_lattice_tables(Lt, Ls)
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    V = int(tbl["V"])
    betas = [1.80, 2.00, 2.15, 2.30, 2.45]

    path_sets = {
        "(1,0,0)": [[1], [2], [3]],
        "(2,0,0)": [[1, 1], [2, 2], [3, 3]],
        "(3,0,0)": [[1, 1, 1], [2, 2, 2], [3, 3, 3]],
        "(1,1,0)": [[1, 2], [2, 1], [1, 3], [3, 1], [2, 3], [3, 2]],
        "(1,1,1)": [[1, 2, 3], [2, 3, 1], [3, 1, 2]],
        "(2,1,0)": [[1, 1, 2], [2, 1, 1], [2, 2, 3], [3, 2, 2], [3, 3, 1], [1, 3, 3]],
    }
    seps_order = ["(1,0,0)", "(1,1,0)", "(1,1,1)", "(2,0,0)", "(2,1,0)", "(3,0,0)"]
    r_euclid = {
        "(1,0,0)": 1.0,
        "(1,1,0)": SQRT2,
        "(1,1,1)": math.sqrt(3.0),
        "(2,0,0)": 2.0,
        "(2,1,0)": math.sqrt(5.0),
        "(3,0,0)": 3.0,
    }

    M_rep = 16
    n_therm = 22
    n_meas = 10
    sweeps_between = 3
    free_coul = free_lattice_coulomb_anisotropy(32)

    records: List[Dict[str, object]] = []
    for beta in betas:
        U = su2_random_hot(M_rep, V, rng)
        su2_thermalize_wilson_hb_or(U, beta, tbl, rng, n_sweeps=n_therm, or_per_hb=2)

        # Accumulate per-replica averages (shape: (M_rep,)) for exact replica jackknife
        W_rep = {k: {T: np.zeros(M_rep, dtype=np.float64) for T in (1, 2, 3)} for k in seps_order}
        O_slices = np.zeros((n_meas, M_rep, Lt), dtype=np.float64)
        plaq_rep = np.zeros(M_rep, dtype=np.float64)
        poly_abs_rep = np.zeros(M_rep, dtype=np.float64)
        poly_c_rep = {k: np.zeros(M_rep, dtype=np.float64) for k in ("(1,0,0)", "(1,1,0)", "(1,1,1)", "(2,0,0)")}

        for im in range(n_meas):
            su2_thermalize_wilson_hb_or(U, beta, tbl, rng, n_sweeps=sweeps_between, or_per_hb=2)
            plaq_rep += np.mean(su2_plaquettes(U, fwd), axis=-1)

            # Temporal Wilson lines U_0^[T](x) for T=1,2,3 and full Polyakov loop T=Lt
            Ut_lines: Dict[int, Tuple[np.ndarray, np.ndarray]] = {}
            P_t = U[:, 0, :, :].copy()
            s_t = fwd[0].copy()
            Ut_lines[1] = (P_t.copy(), s_t.copy())
            for T in range(2, Lt + 1):
                P_t = q_mul(P_t, U[:, 0, s_t, :])
                s_t = fwd[0, s_t]
                if T in (2, 3):
                    Ut_lines[T] = (P_t.copy(), s_t.copy())

            # Polyakov loop P(x,y,z) on t=0 slice (shape: (M_rep, Ls, Ls, Ls))
            P_poly = P_t[:, : Ls ** 3, 0].reshape(M_rep, Ls, Ls, Ls)
            poly_abs_rep += np.abs(np.mean(P_poly, axis=(1, 2, 3)))
            c_100 = (
                np.mean(P_poly * np.roll(P_poly, -1, axis=1), axis=(1, 2, 3))
                + np.mean(P_poly * np.roll(P_poly, -1, axis=2), axis=(1, 2, 3))
                + np.mean(P_poly * np.roll(P_poly, -1, axis=3), axis=(1, 2, 3))
            ) / 3.0
            c_200 = (
                np.mean(P_poly * np.roll(P_poly, -2, axis=1), axis=(1, 2, 3))
                + np.mean(P_poly * np.roll(P_poly, -2, axis=2), axis=(1, 2, 3))
                + np.mean(P_poly * np.roll(P_poly, -2, axis=3), axis=(1, 2, 3))
            ) / 3.0
            c_110 = (
                np.mean(P_poly * np.roll(np.roll(P_poly, -1, axis=1), -1, axis=2), axis=(1, 2, 3))
                + np.mean(P_poly * np.roll(np.roll(P_poly, -1, axis=2), -1, axis=3), axis=(1, 2, 3))
                + np.mean(P_poly * np.roll(np.roll(P_poly, -1, axis=3), -1, axis=1), axis=(1, 2, 3))
            ) / 3.0
            c_111 = np.mean(
                P_poly * np.roll(np.roll(np.roll(P_poly, -1, axis=1), -1, axis=2), -1, axis=3),
                axis=(1, 2, 3),
            )
            poly_c_rep["(1,0,0)"] += c_100
            poly_c_rep["(2,0,0)"] += c_200
            poly_c_rep["(1,1,0)"] += c_110
            poly_c_rep["(1,1,1)"] += c_111

            # 3D APE-smeared spatial links
            Us = ape_smear_spatial(U, fwd, bwd, n_smear=4, alpha=0.5)

            for k in seps_order:
                plist = path_sets[k]
                inv_np = 1.0 / len(plist)
                for steps in plist:
                    S_x, end_s = spatial_path_product(Us, fwd, steps)
                    for T in (1, 2, 3):
                        Ut, st_idx = Ut_lines[T]
                        L1 = q_mul(S_x, Ut[:, end_s, :])
                        L2 = q_mul_dag_ab(S_x[:, st_idx, :], Ut)
                        W_rep[k][T] += inv_np * np.mean(q_tr_prod(L1, L2), axis=-1)

            # 0++ smeared spatial plaquette per time slice
            O_sp = np.zeros((M_rep, Lt), dtype=np.float64)
            for i in (1, 2, 3):
                fi = fwd[i]
                for j in range(i + 1, 4):
                    fj = fwd[j]
                    pm = q_mul(
                        q_mul(Us[:, i], Us[:, j, fi]),
                        q_mul_dag_ab(Us[:, i, fj], Us[:, j]),
                    )
                    O_sp += np.mean(pm[..., 0].reshape(M_rep, Lt, Ls ** 3), axis=-1)
            O_slices[im] = O_sp / 3.0

        # Normalize replica averages
        plaq_rep /= n_meas
        poly_abs_rep /= n_meas
        for k in seps_order:
            for T in (1, 2, 3):
                W_rep[k][T] /= n_meas
        for k in poly_c_rep:
            poly_c_rep[k] /= n_meas

        # Helper to compute potential & SO(4) observables from a subset of replicas
        def eval_pot_obs(mask_idx: np.ndarray) -> Dict[str, float]:
            Vs = {}
            V23 = {}
            for k in seps_order:
                w1 = float(np.mean(W_rep[k][1][mask_idx]))
                w2 = float(np.mean(W_rep[k][2][mask_idx]))
                w3 = float(np.mean(W_rep[k][3][mask_idx]))
                Vs[k] = -math.log(max(w2 / max(w1, 1e-15), 1e-12))
                V23[k] = -math.log(max(w3 / max(w2, 1e-15), 1e-12)) if (w3 > 0.0 and w2 > 0.0) else -1.0
            D2 = Vs["(2,0,0)"] - Vs["(1,0,0)"]
            D3 = Vs["(3,0,0)"] - Vs["(1,0,0)"]
            alpha_c = 3.0 * (2.0 * D2 - D3)
            sig = 0.5 * (3.0 * D3 - 4.0 * D2)
            von_sq2 = Vs["(1,0,0)"] + sig * (SQRT2 - 1.0) + alpha_c * (1.0 - INV_SQRT2)
            von_sq3 = Vs["(1,0,0)"] + sig * (math.sqrt(3.0) - 1.0) + alpha_c * (1.0 - 1.0 / math.sqrt(3.0))
            von_sq5 = Vs["(1,0,0)"] + sig * (math.sqrt(5.0) - 1.0) + alpha_c * (1.0 - 1.0 / math.sqrt(5.0))
            d110 = (Vs["(1,1,0)"] - von_sq2) / max(D2, 1e-12)
            d111 = (Vs["(1,1,1)"] - von_sq3) / max(D2, 1e-12)
            d210 = (Vs["(2,1,0)"] - von_sq5) / max(D2, 1e-12)
            d_rms = math.sqrt((d110 ** 2 + d111 ** 2 + d210 ** 2) / 3.0)

            # 0++ connected correlator across replicas in mask_idx
            O_sub = O_slices[:, mask_idx, :].reshape(-1, Lt)
            O_c = O_sub - np.mean(O_sub)
            c0 = float(np.mean(O_c * O_c))
            c1 = float(np.mean(O_c * np.roll(O_c, -1, axis=1)))
            c2 = float(np.mean(O_c * np.roll(O_c, -2, axis=1)))
            m01 = -math.log(max(c1 / max(c0, 1e-15), 1e-12)) if c1 > 0.0 else -1.0
            m12 = -math.log(max(c2 / max(c1, 1e-15), 1e-12)) if (c2 > 0.0 and c1 > 0.0) else -1.0
            ratio_m = m01 / math.sqrt(max(sig, 1e-12)) if (m01 > 0.0 and sig > 0.0) else -1.0

            out = {
                "a2_sigma": float(sig),
                "alpha_cornell": float(alpha_c),
                "delta_SO4_110": float(d110),
                "delta_SO4_111": float(d111),
                "delta_SO4_210": float(d210),
                "delta_SO4_rms": float(d_rms),
                "C0_0pp": c0,
                "C1_0pp": c1,
                "C2_0pp": c2,
                "am_0pp_01": float(m01),
                "am_0pp_12": float(m12),
                "m0pp_over_sqrt_sigma": float(ratio_m),
            }
            for k in seps_order:
                out[f"V12_{k}"] = float(Vs[k])
                out[f"V23_{k}"] = float(V23[k])
            return out

        all_idx = np.arange(M_rep, dtype=np.int64)
        central = eval_pot_obs(all_idx)
        jk_keys = [
            "a2_sigma", "alpha_cornell", "delta_SO4_110", "delta_SO4_111",
            "delta_SO4_210", "delta_SO4_rms", "am_0pp_01", "m0pp_over_sqrt_sigma",
        ] + [f"V12_{k}" for k in seps_order]
        jk_vals = {k: np.empty(M_rep, dtype=np.float64) for k in jk_keys}
        for m in range(M_rep):
            sub_idx = np.delete(all_idx, m)
            sub_res = eval_pot_obs(sub_idx)
            for k in jk_keys:
                jk_vals[k][m] = sub_res[k]

        errs: Dict[str, float] = {}
        for k in jk_keys:
            arr = jk_vals[k]
            mu_jk = float(np.mean(arr))
            errs[k] = float(math.sqrt((M_rep - 1.0) / M_rep * float(np.sum((arr - mu_jk) ** 2))))

        # Polyakov-loop connected correlator & screening mass check
        cP_100 = float(np.mean(poly_c_rep["(1,0,0)"]))
        cP_100_e = float(np.std(poly_c_rep["(1,0,0)"], ddof=1) / math.sqrt(M_rep))
        cP_200 = float(np.mean(poly_c_rep["(2,0,0)"]))
        cP_110 = float(np.mean(poly_c_rep["(1,1,0)"]))
        cP_111 = float(np.mean(poly_c_rep["(1,1,1)"]))
        a1, a2 = su2_asymptotic_a_lambda(beta)
        a_sqrt_sig = math.sqrt(max(central["a2_sigma"], 1e-12))

        rec: Dict[str, object] = {
            "beta": float(beta),
            "plaq_mean": float(np.mean(plaq_rep)),
            "plaq_err": float(np.std(plaq_rep, ddof=1) / math.sqrt(M_rep)),
            "polyakov_abs_mean": float(np.mean(poly_abs_rep)),
            "polyakov_abs_err": float(np.std(poly_abs_rep, ddof=1) / math.sqrt(M_rep)),
            "a_1loop_Lambda": a1,
            "a_2loop_Lambda": a2,
            "a2_sigma": central["a2_sigma"],
            "a2_sigma_err": errs["a2_sigma"],
            "a_sqrt_sigma": float(a_sqrt_sig),
            "Ls_a_sqrt_sigma": float(Ls * a_sqrt_sig),
            "Lt_a_sqrt_sigma": float(Lt * a_sqrt_sig),
            "sqrt_sigma_over_Lambda2L": float(a_sqrt_sig / max(a2, 1e-15)),
            "alpha_cornell": central["alpha_cornell"],
            "alpha_cornell_err": errs["alpha_cornell"],
            "delta_SO4_110": central["delta_SO4_110"],
            "delta_SO4_110_err": errs["delta_SO4_110"],
            "delta_SO4_111": central["delta_SO4_111"],
            "delta_SO4_111_err": errs["delta_SO4_111"],
            "delta_SO4_210": central["delta_SO4_210"],
            "delta_SO4_210_err": errs["delta_SO4_210"],
            "delta_SO4_rms": central["delta_SO4_rms"],
            "delta_SO4_rms_err": errs["delta_SO4_rms"],
            "am_0pp_01": central["am_0pp_01"],
            "am_0pp_01_err": errs["am_0pp_01"],
            "am_0pp_12": central["am_0pp_12"] if central["am_0pp_12"] > 0.0 else None,
            "C1_over_C0_0pp": float(central["C1_0pp"] / max(central["C0_0pp"], 1e-15)),
            "C2_over_C1_0pp": float(central["C2_0pp"] / max(central["C1_0pp"], 1e-15)) if central["C1_0pp"] > 0.0 else None,
            "m0pp_over_sqrt_sigma": central["m0pp_over_sqrt_sigma"],
            "m0pp_over_sqrt_sigma_err": errs["m0pp_over_sqrt_sigma"],
            "V_static_T12": {k: central[f"V12_{k}"] for k in seps_order},
            "V_static_T12_err": {k: errs[f"V12_{k}"] for k in seps_order},
            "V_static_T23": {k: (central[f"V23_{k}"] if central[f"V23_{k}"] > 0.0 else None) for k in seps_order},
            "r_euclid": r_euclid,
            "polyakov_corr": {
                "(1,0,0)": cP_100,
                "(1,0,0)_err": cP_100_e,
                "(1,1,0)": cP_110,
                "(1,1,1)": cP_111,
                "(2,0,0)": cP_200,
            },
        }
        records.append(rec)

    # Fit linear scaling delta_SO4_110(beta) ~ c0 + c1 * (a^2 sigma)
    x_sig = np.array([r["a2_sigma"] for r in records], dtype=np.float64)
    y_110 = np.array([r["delta_SO4_110"] for r in records], dtype=np.float64)
    y_111 = np.array([r["delta_SO4_111"] for r in records], dtype=np.float64)
    c1_110, c0_110 = np.polyfit(x_sig, y_110, 1)
    c1_111, c0_111 = np.polyfit(x_sig, y_111, 1)
    r2_110 = 1.0 - float(np.sum((y_110 - (c0_110 + c1_110 * x_sig)) ** 2) / max(np.sum((y_110 - np.mean(y_110)) ** 2), 1e-15))
    r2_111 = 1.0 - float(np.sum((y_111 - (c0_111 + c1_111 * x_sig)) ** 2) / max(np.sum((y_111 - np.mean(y_111)) ** 2), 1e-15))

    return {
        "lattice": f"{Ls}^3 x {Lt}",
        "M_replicas": M_rep,
        "n_meas_per_replica": n_meas,
        "total_configs_per_beta": M_rep * n_meas,
        "b0_SU2": B0_SU2,
        "b1_SU2": B1_SU2,
        "manhattan_strong_coupling_delta_110": float(2.0 - SQRT2),
        "free_lattice_coulomb_baseline": free_coul,
        "scaling_fits_vs_a2_sigma": {
            "delta_110_intercept": float(c0_110),
            "delta_110_slope": float(c1_110),
            "delta_110_R2": float(r2_110),
            "delta_111_intercept": float(c0_111),
            "delta_111_slope": float(c1_111),
            "delta_111_R2": float(r2_111),
        },
        "records": records,
    }


# =============================================================================
# 4. EXPERIMENT 2: BALABAN WEAK-COUPLING UV PEIERLS & 1-STEP RG AUDIT
# =============================================================================

def u1_thermalize_metro(
    th: np.ndarray,
    beta: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    n_sweeps: int = 24,
    n_hits: int = 3,
) -> None:
    """Vectorized multi-color multi-hit Metropolis thermalizer for compact U(1)."""
    fwd, bwd, color_idx = tbl["fwd"], tbl["bwd"], tbl["color_idx"]
    eps = min(2.8, max(0.08, 1.5 / math.sqrt(max(beta, 0.3))))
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


def u1_block_2to4(th: np.ndarray, tbl_fine: Dict[str, object], c_s: float = 0.15) -> np.ndarray:
    """Exact gauge-covariant Swendsen 2^4 block-spin transformation on compact U(1)."""
    L = int(tbl_fine["L"])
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


def u1_sd_1op(th: np.ndarray, fwd: np.ndarray, bwd: np.ndarray) -> float:
    """Exact 1-operator Schwinger-Dyson effective coupling beta_1op_SD for compact U(1)."""
    num_acc = 0.0
    den_acc = 0.0
    for mu in range(4):
        fmu = fwd[mu]
        th_mu = th[:, mu, :]
        gF = np.zeros_like(th_mu)
        dF = np.zeros_like(th_mu)
        for nu in range(4):
            if nu == mu:
                continue
            fnu = fwd[nu]
            bnu = bwd[nu]
            bnu_fmu = bwd[nu, fmu]
            pf = th[:, nu, fmu] - th[:, mu, fnu] - th[:, nu, :]
            pb = -th[:, nu, bnu_fmu] - th[:, mu, bnu] + th[:, nu, bnu]
            t1 = th_mu + pf
            t2 = th_mu + pb
            gF -= np.sin(t1) + np.sin(t2)
            dF -= np.cos(t1) + np.cos(t2)
        num_acc += float(np.mean(-dF))
        den_acc += float(np.mean(gF * gF))
    return float(num_acc / max(den_acc, 1e-15))


def chi2_3_tail_prob(x: float) -> float:
    """Exact survival function P(chi^2_3 > x) = erfc(sqrt(x/2)) + sqrt(2*x/pi)*exp(-x/2)."""
    if x <= 0.0:
        return 1.0
    return float(math.erfc(math.sqrt(0.5 * x)) + math.sqrt(2.0 * x / math.pi) * math.exp(-0.5 * x))


def run_experiment_2_balaban_uv(
    tbl3: Dict[str, object],
    tbl4: Dict[str, object],
    tbl6: Dict[str, object],
    rng: np.random.Generator,
) -> Dict[str, object]:
    """
    Balaban weak-coupling UV small-field / large-field Peierls audit & 1-step 2^4 RG
    across beta in {3.0, 4.0, 6.0, 10.0, 16.0} on 4^4 and 6^4.
    """
    betas = [3.0, 4.0, 6.0, 10.0, 16.0]
    deltas = [0.25, 0.40, 0.60]
    cs_list = [0.15, 0.25]

    # Calibrate exact free-Gaussian (Abelian U(1) at beta=100) tree-level blocking factor Z_UV(c_s)
    th_uv = np.zeros((24, 4, int(tbl6["V"])), dtype=np.float64)
    u1_thermalize_metro(th_uv, 100.0, tbl6, rng, n_sweeps=40, n_hits=3)
    z_uv: Dict[str, float] = {}
    for cs in cs_list:
        th_c = u1_block_2to4(th_uv, tbl6, c_s=cs)
        b_u1_c = u1_sd_1op(th_c, tbl3["fwd"], tbl3["bwd"])
        z_uv[f"{cs:.2f}"] = float(b_u1_c / 100.0)

    records_L4: List[Dict[str, object]] = []
    records_L6: List[Dict[str, object]] = []

    for beta in betas:
        # --- 4^4 volume check ---
        M4 = 32
        U4 = su2_cold(M4, int(tbl4["V"]))
        su2_thermalize_wilson_hb_or(U4, beta, tbl4, rng, n_sweeps=40, or_per_hb=2)
        dp4_list = []
        for _ in range(6):
            su2_thermalize_wilson_hb_or(U4, beta, tbl4, rng, n_sweeps=3, or_per_hb=2)
            dp4_list.append(1.0 - su2_plaquettes(U4, tbl4["fwd"]))
        dp4 = np.concatenate(dp4_list, axis=0)
        n_p4 = int(dp4.size)
        dp4_per_cfg = np.mean(dp4, axis=-1)
        p_lf4: Dict[str, Dict[str, object]] = {}
        for d0 in deltas:
            cnt = int(np.sum(dp4 > d0))
            p_emp = float(cnt / n_p4)
            p_err = float(math.sqrt(max(p_emp * (1.0 - p_emp), 0.0) / n_p4))
            p_ub95 = float(3.0 / n_p4) if cnt == 0 else float(p_emp + 1.96 * p_err)
            p_lf4[f"{d0:.2f}"] = {
                "count": cnt,
                "n_plaq_total": n_p4,
                "p_emp": p_emp,
                "p_err": p_err,
                "p_upper_95": p_ub95,
                "chi2_3_gaussian_pred": chi2_3_tail_prob(4.0 * beta * d0),
            }
        records_L4.append({
            "beta": float(beta),
            "dp_mean": float(np.mean(dp4_per_cfg)),
            "dp_err": float(np.std(dp4_per_cfg, ddof=1) / math.sqrt(len(dp4_per_cfg))),
            "beta_times_dp": float(beta * np.mean(dp4_per_cfg)),
            "p_LF": p_lf4,
        })

        # --- 6^4 primary audit + 1-step 6^4 -> 3^4 Swendsen blocking ---
        M6 = 16
        U6 = su2_cold(M6, int(tbl6["V"]))
        su2_thermalize_wilson_hb_or(U6, beta, tbl6, rng, n_sweeps=45, or_per_hb=2)
        dp6_list = []
        Uc_acc: Dict[float, List[np.ndarray]] = {cs: [] for cs in cs_list}
        for _ in range(8):
            su2_thermalize_wilson_hb_or(U6, beta, tbl6, rng, n_sweeps=3, or_per_hb=2)
            dp6_list.append(1.0 - su2_plaquettes(U6, tbl6["fwd"]))
            for cs in cs_list:
                Uc_acc[cs].append(su2_block_2to4(U6, tbl6, c_s=cs))
        dp6 = np.concatenate(dp6_list, axis=0)
        n_p6 = int(dp6.size)
        dp6_per_cfg = np.mean(dp6, axis=-1)
        p_lf6: Dict[str, Dict[str, object]] = {}
        for d0 in deltas:
            cnt = int(np.sum(dp6 > d0))
            p_emp = float(cnt / n_p6)
            p_err = float(math.sqrt(max(p_emp * (1.0 - p_emp), 0.0) / n_p6))
            p_ub95 = float(3.0 / n_p6) if cnt == 0 else float(p_emp + 1.96 * p_err)
            p_lf6[f"{d0:.2f}"] = {
                "count": cnt,
                "n_plaq_total": n_p6,
                "p_emp": p_emp,
                "p_err": p_err,
                "p_upper_95": p_ub95,
                "chi2_3_gaussian_pred": chi2_3_tail_prob(4.0 * beta * d0),
            }

        rg_out: Dict[str, Dict[str, float]] = {}
        for cs in cs_list:
            Uc_all = np.concatenate(Uc_acc[cs], axis=0)
            sd2 = su2_sd_2op_plaq_rect(Uc_all, tbl3["fwd"], tbl3["bwd"])
            z_val = z_uv[f"{cs:.2f}"]
            b_eff_rg = float(sd2["beta_1op_SD"] / z_val)
            b_eff_rg_err = float(sd2["beta_1op_SD_err"] / z_val)
            sd2["Z_UV_free_gaussian"] = z_val
            sd2["beta_eff_RG_norm"] = b_eff_rg
            sd2["beta_eff_RG_norm_err"] = b_eff_rg_err
            sd2["delta_beta_RG"] = float(b_eff_rg - beta)
            rg_out[f"cs_{cs:.2f}"] = sd2

        records_L6.append({
            "beta": float(beta),
            "dp_mean": float(np.mean(dp6_per_cfg)),
            "dp_err": float(np.std(dp6_per_cfg, ddof=1) / math.sqrt(len(dp6_per_cfg))),
            "beta_times_dp": float(beta * np.mean(dp6_per_cfg)),
            "dp_1loop_pred": float(0.75 / beta),
            "dp_2loop_pred": float(0.75 / beta + 0.1515 / (beta * beta)),
            "dp_q99": float(np.quantile(dp6, 0.99)),
            "dp_q999": float(np.quantile(dp6, 0.999)),
            "dp_max_observed": float(np.max(dp6)),
            "p_LF": p_lf6,
            "rg_2to4_6to3": rg_out,
        })

    # Fit exponential Peierls rate log p_LF(beta; delta_0) ~ -c_LF * (beta * delta_0) + const
    peierls_fits: Dict[str, Dict[str, object]] = {}
    for d0 in deltas:
        key = f"{d0:.2f}"
        xs, ys = [], []
        for rec in records_L6:
            info = rec["p_LF"][key]
            if int(info["count"]) >= 5:
                xs.append(float(rec["beta"]) * d0)
                ys.append(math.log(float(info["p_emp"])))
        if len(xs) >= 2:
            x_arr = np.array(xs, dtype=np.float64)
            y_arr = np.array(ys, dtype=np.float64)
            slope, intercept = np.polyfit(x_arr, y_arr, 1)
            r2 = 1.0 - float(np.sum((y_arr - (intercept + slope * x_arr)) ** 2) / max(np.sum((y_arr - np.mean(y_arr)) ** 2), 1e-15))
            peierls_fits[key] = {
                "n_points_used": len(xs),
                "c_LF_fitted": float(-slope),
                "intercept": float(intercept),
                "R2": float(r2),
                "gaussian_1loop_asymptotic_c_LF": 2.0,
            }
        else:
            peierls_fits[key] = {"n_points_used": len(xs), "c_LF_fitted": None}

    # Global collapse fit over all (beta, delta_0) with count >= 5
    gx, gy = [], []
    for d0 in deltas:
        key = f"{d0:.2f}"
        for rec in records_L6:
            info = rec["p_LF"][key]
            if int(info["count"]) >= 5:
                gx.append(float(rec["beta"]) * d0)
                gy.append(math.log(float(info["p_emp"])))
    gx_arr, gy_arr = np.array(gx, dtype=np.float64), np.array(gy, dtype=np.float64)
    g_slope, g_int = np.polyfit(gx_arr, gy_arr, 1)
    g_r2 = 1.0 - float(np.sum((gy_arr - (g_int + g_slope * gx_arr)) ** 2) / max(np.sum((gy_arr - np.mean(gy_arr)) ** 2), 1e-15))

    return {
        "betas": betas,
        "deltas": deltas,
        "delta_beta_1loop_SU2": float(DELTA_BETA_1LOOP_SU2),
        "Z_UV_free_gaussian": z_uv,
        "peierls_exponential_fits": peierls_fits,
        "peierls_global_collapse_fit": {
            "n_points_used": len(gx),
            "c_LF_global": float(-g_slope),
            "intercept": float(g_int),
            "R2": float(g_r2),
        },
        "L4_records": records_L4,
        "L6_records": records_L6,
    }


# =============================================================================
# 5. EXPERIMENT 3: DIRECT 4D CENTERLESS SO(3) VS. SU(2) VS. U(1) EGZ AUDIT
# =============================================================================

def egz_f(r: np.ndarray, c_egz: float = C_EGZ) -> np.ndarray:
    """Strictly concave EGZ link metric f(r) = 1 - exp(-c r)."""
    return 1.0 - np.exp(-c_egz * r)


# --- 4D Adjoint SO(3) = SU(2)/Z_2 = RP^3(sqrt(2)), Z(SO(3)) = {1}, Ric = +1 ---

def so3_action(U: np.ndarray, beta_A: float, fwd: np.ndarray) -> np.ndarray:
    """Exact centerless adjoint SO(3) action S = -beta_A sum_p (4 c_p^2 - 1)/3."""
    cp = su2_plaquettes(U, fwd)
    return -beta_A * np.sum((4.0 * cp * cp - 1.0) / 3.0, axis=-1)


def so3_staples_and_grad(
    U: np.ndarray, beta_A: float, fwd: np.ndarray, bwd: np.ndarray
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Exact canonical gradient of S_SO3 on RP^3(sqrt(2)):
      (nabla_l S_SO3)_a = (8 * beta_A / (3 * sqrt(2))) * sum_{p ni l} c_p * (m_p)_a
    Strictly invariant under q_l -> -q_l for any link l!
    """
    V = U.shape[-2]
    all_sites = np.arange(V, dtype=np.int64)
    Vp_all = np.empty(U.shape[:-3] + (4, 6, V, 4), dtype=np.float64)
    grad = np.empty(U.shape[:-1] + (3,), dtype=np.float64)
    scale = (8.0 / 3.0) * beta_A * INV_SQRT2
    for mu in range(4):
        Vp = su2_plaq_staples_6(U, mu, all_sites, fwd, bwd)
        Vp_all[..., mu, :, :, :] = Vp
        Mp = q_mul(Vp, U[..., mu, None, :, :])
        grad[..., mu, :, :] = scale * np.sum(Mp[..., 0:1] * Mp[..., 1:], axis=-3)
    return Vp_all, grad


def verify_so3_gradient_and_z2_invariance(rng: np.random.Generator) -> Dict[str, float]:
    """Verify SO(3) analytic gradient vs. finite differences AND exact q_l -> -q_l invariance."""
    tbl3 = build_lattice_tables(3)
    fwd, bwd = tbl3["fwd"], tbl3["bwd"]
    U = su2_random_hot(1, int(tbl3["V"]), rng)
    beta_A = 1.6
    _, g_ana = so3_staples_and_grad(U, beta_A, fwd, bwd)

    # 1. Finite-difference gradient check
    eps = 1e-5
    mu_t, s_t = 2, 11
    g_fd = np.zeros(3, dtype=np.float64)
    for a in range(3):
        v = np.zeros(3, dtype=np.float64)
        v[a] = eps
        Up, Um = U.copy(), U.copy()
        Up[0, mu_t, s_t] = q_mul(U[0, mu_t, s_t], q_exp_can(v))
        Um[0, mu_t, s_t] = q_mul(U[0, mu_t, s_t], q_exp_can(-v))
        g_fd[a] = (float(so3_action(Up, beta_A, fwd)[0]) - float(so3_action(Um, beta_A, fwd)[0])) / (2.0 * eps)
    grad_rel_err = float(np.linalg.norm(g_ana[0, mu_t, s_t] - g_fd) / max(np.linalg.norm(g_fd), 1e-12))
    assert grad_rel_err < 1e-7, f"SO(3) gradient mismatch: {grad_rel_err}"

    # 2. Exact random Z_2 link-sign-flip invariance (proves Z(SO(3)) = {1})
    signs = rng.choice([-1.0, 1.0], size=U.shape[:-1] + (1,))
    U_flip = signs * U
    s_diff = float(abs(so3_action(U, beta_A, fwd)[0] - so3_action(U_flip, beta_A, fwd)[0]))
    _, g_flip = so3_staples_and_grad(U_flip, beta_A, fwd, bwd)
    g_diff = float(np.max(np.abs(g_ana - g_flip)))
    assert s_diff < 1e-12 and g_diff < 1e-12, f"SO(3) Z2 invariance violated: {s_diff}, {g_diff}"
    return {
        "so3_grad_fd_rel_err": grad_rel_err,
        "so3_z2_flip_action_diff": s_diff,
        "so3_z2_flip_grad_diff": g_diff,
    }


def so3_thermalize_metro(
    U: np.ndarray,
    beta_A: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    n_sweeps: int = 28,
    n_hits: int = 4,
) -> None:
    """Vectorized multi-color multi-hit Metropolis thermalizer for 4D adjoint SO(3)."""
    fwd, bwd, color_idx = tbl["fwd"], tbl["bwd"], tbl["color_idx"]
    eps = min(2.4, max(0.25, 1.5 / math.sqrt(max(beta_A, 0.25))))
    for _ in range(n_sweeps):
        for mu in range(4):
            for sites in color_idx:
                Vp = su2_plaq_staples_6(U, mu, sites, fwd, bwd)
                Vp_dag = q_dag(Vp)
                u = U[:, mu, sites, :]
                cp = np.sum(Vp_dag * u[:, None, :, :], axis=-1)
                old_E = beta_A * np.sum((4.0 * cp * cp - 1.0) / 3.0, axis=1)
                for _ in range(n_hits):
                    vec = rng.standard_normal(u.shape[:-1] + (3,))
                    vec /= np.maximum(np.linalg.norm(vec, axis=-1, keepdims=True), 1e-15)
                    ang = rng.uniform(0.0, eps, size=u.shape[:-1] + (1,))
                    R = np.concatenate([np.cos(ang), np.sin(ang) * vec], axis=-1)
                    up = q_mul(R, u)
                    up /= np.linalg.norm(up, axis=-1, keepdims=True)
                    cpn = np.sum(Vp_dag * up[:, None, :, :], axis=-1)
                    new_E = beta_A * np.sum((4.0 * cpn * cpn - 1.0) / 3.0, axis=1)
                    dS = -(new_E - old_E)
                    acc = (dS <= 0.0) | (rng.random(dS.shape) < np.exp(-np.maximum(dS, 0.0)))
                    u = np.where(acc[..., None], up, u)
                    old_E = np.where(acc, new_E, old_E)
                U[:, mu, sites, :] = u


def so3_gauge_align_l1_egz(
    U: np.ndarray,
    Ut: np.ndarray,
    tbl: Dict[str, object],
    n_sweeps: int = 3,
    c_egz: float = C_EGZ,
    eps_reg: float = 0.025,
) -> np.ndarray:
    """Exact Majorize-Minimize l^1-concave gauge alignment on SO(3) = RP^3(sqrt(2))."""
    bwd, color_idx = tbl["bwd"], tbl["color_idx"]
    U_al = U.copy()
    id_q = np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64)
    for _ in range(n_sweeps):
        for sites in color_idx:
            K = np.zeros(U_al.shape[:-3] + (len(sites), 4), dtype=np.float64)
            f_old = np.zeros(U_al.shape[:-3] + (len(sites),), dtype=np.float64)
            for mu in range(4):
                uo = U_al[..., mu, sites, :]
                uto = Ut[..., mu, sites, :]
                dot_o = np.sum(uo * uto, axis=-1)
                so = np.where(dot_o >= 0.0, 1.0, -1.0)
                co = np.clip(np.abs(dot_o), 0.0, 1.0)
                tho = np.arccos(co)
                ro = SQRT2 * tho
                f_old += 1.0 - np.exp(-c_egz * ro)
                wo = (c_egz * np.exp(-c_egz * ro)) / np.maximum(np.sin(tho), eps_reg)
                K += (wo * so)[..., None] * q_mul_dag_b(uo, uto)

                bs = bwd[mu, sites]
                ui = U_al[..., mu, bs, :]
                uti = Ut[..., mu, bs, :]
                dot_i = np.sum(ui * uti, axis=-1)
                si = np.where(dot_i >= 0.0, 1.0, -1.0)
                ci = np.clip(np.abs(dot_i), 0.0, 1.0)
                thi = np.arccos(ci)
                ri = SQRT2 * thi
                f_old += 1.0 - np.exp(-c_egz * ri)
                wi = (c_egz * np.exp(-c_egz * ri)) / np.maximum(np.sin(thi), eps_reg)
                K += (wi * si)[..., None] * q_mul_dag_a(ui, uti)

            g = q_dag(K)
            gn = np.linalg.norm(g, axis=-1, keepdims=True)
            g = np.where(gn > 1e-12, g / np.maximum(gn, 1e-30), id_q)
            gd = q_dag(g)
            f_new = np.zeros_like(f_old)
            for mu in range(4):
                uon = q_mul(g, U_al[..., mu, sites, :])
                con = np.clip(np.abs(np.sum(uon * Ut[..., mu, sites, :], axis=-1)), 0.0, 1.0)
                f_new += 1.0 - np.exp(-c_egz * SQRT2 * np.arccos(con))
                bs = bwd[mu, sites]
                uin = q_mul(U_al[..., mu, bs, :], gd)
                cin = np.clip(np.abs(np.sum(uin * Ut[..., mu, bs, :], axis=-1)), 0.0, 1.0)
                f_new += 1.0 - np.exp(-c_egz * SQRT2 * np.arccos(cin))

            acc = f_new < f_old
            gu = np.where(acc[..., None], g, id_q)
            gdu = q_dag(gu)
            for mu in range(4):
                U_al[..., mu, sites, :] = q_mul(gu, U_al[..., mu, sites, :])
                bs = bwd[mu, sites]
                U_al[..., mu, bs, :] = q_mul(U_al[..., mu, bs, :], gdu)
    U_al /= np.linalg.norm(U_al, axis=-1, keepdims=True)
    return U_al


def so3_egz_drift_balance(
    U: np.ndarray,
    Ut: np.ndarray,
    Vp1: np.ndarray,
    Vp2: np.ndarray,
    g1: np.ndarray,
    g2: np.ndarray,
    beta_A: float,
    c_egz: float = C_EGZ,
) -> Dict[str, float]:
    """Exact per-link EGZ Dobrushin Ito drift balance on 4D SO(3) = RP^3(sqrt(2))."""
    sgn = np.where(np.sum(U * Ut, axis=-1, keepdims=True) >= 0.0, 1.0, -1.0)
    Utl = sgn * Ut
    scale = (8.0 / 3.0) * beta_A * INV_SQRT2
    M1m = q_mul(Vp2, U[:, :, None, :, :])
    M2m = q_mul(Vp1, Utl[:, :, None, :, :])
    g1_mix = scale * np.sum(M1m[..., 0:1] * M1m[..., 1:], axis=-3)
    g2_mix = scale * np.sum(M2m[..., 0:1] * M2m[..., 1:], axis=-3)

    c = np.clip(np.sum(U * Utl, axis=-1, keepdims=True), 0.0, 1.0)
    theta = np.arccos(c)
    r = SQRT2 * theta
    sin_th = np.sqrt(np.maximum(1.0 - c * c, 0.0))

    u1 = np.where(sin_th > 1e-10, (Utl - c * U) / np.maximum(sin_th, 1e-30), 0.0)
    u2 = np.where(sin_th > 1e-10, (c * Utl - U) / np.maximum(sin_th, 1e-30), 0.0)
    e1 = q_mul_dag_a(U, u1)[..., 1:]
    e2 = q_mul_dag_a(Utl, u2)[..., 1:]

    b_ric = -2.0 * SQRT2 * np.tan(0.5 * theta)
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
    refl_on = r >= max(EPS_SYNC, 1e-3)
    fv = egz_f(r, c_egz)
    fp = c_egz * np.exp(-c_egz * r)
    fpp = -(c_egz * c_egz) * np.exp(-c_egz * r)
    denom = max(float(np.mean(fv)), 1e-12)

    k_ito = float(np.mean(np.where(refl_on, -4.0 * fpp, 0.0)) / denom)
    k_ric = float(np.mean(np.where(active, -fp * b_ric, 0.0)) / denom)
    k_self_act = float(np.mean(np.where(active, -fp * b_self, 0.0)) / denom)
    k_self_tot = k_ito + k_ric + k_self_act
    k_cross_dob = float(np.mean(np.where(active, fp * np.abs(b_cross), c_egz * kick_norm)) / denom)
    k_cross_signed = float(np.mean(np.where(active, fp * b_cross, c_egz * kick_norm)) / denom)
    return {
        "kappa_ric": k_ric,
        "kappa_ito": k_ito,
        "kappa_self_act": k_self_act,
        "kappa_self_total": k_self_tot,
        "kappa_cross_dob": k_cross_dob,
        "kappa_cross_signed": k_cross_signed,
        "dobrushin_margin": k_self_tot - k_cross_dob,
        "kappa_net_signed": k_self_tot - k_cross_signed,
    }


def so3_coupled_step(
    U: np.ndarray,
    Ut: np.ndarray,
    beta_A: float,
    dt: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
) -> Tuple[np.ndarray, np.ndarray, Dict[str, float]]:
    """One exact projective reflection-coupling Langevin step on SO(3) = RP^3(sqrt(2))."""
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    sig = math.sqrt(2.0 * dt)
    M = U.shape[0]

    sgn = np.where(np.sum(U * Ut, axis=-1, keepdims=True) >= 0.0, 1.0, -1.0)
    Ut_l = sgn * Ut
    Vp_b, g_b = so3_staples_and_grad(np.concatenate([U, Ut_l], axis=0), beta_A, fwd, bwd)
    Vp1, Vp2 = Vp_b[:M], Vp_b[M:]
    g1, g2 = g_b[:M], g_b[M:]
    bal = so3_egz_drift_balance(U, Ut_l, Vp1, Vp2, g1, g2, beta_A)

    U1 = q_mul(U, q_exp_can(-dt * g1))
    U1 /= np.linalg.norm(U1, axis=-1, keepdims=True)
    U2 = q_mul(Ut_l, q_exp_can(-dt * g2))
    U2 /= np.linalg.norm(U2, axis=-1, keepdims=True)
    sgn2 = np.where(np.sum(U1 * U2, axis=-1, keepdims=True) >= 0.0, 1.0, -1.0)
    U2 = sgn2 * U2

    xi1 = rng.standard_normal(g1.shape)
    zeros = np.zeros(xi1.shape[:-1] + (1,), dtype=np.float64)
    w1 = q_mul(U1, np.concatenate([zeros, xi1], axis=-1))

    c = np.clip(np.sum(U1 * U2, axis=-1, keepdims=True), 0.0, 1.0)
    w1_dot_U2 = np.sum(w1 * U2, axis=-1, keepdims=True)
    w2_sync = w1 - (w1_dot_U2 / (1.0 + c)) * (U1 + U2)

    theta = np.arccos(c)
    r = SQRT2 * theta
    sin_th = np.sqrt(np.maximum(1.0 - c * c, 0.0))
    u1 = np.where(sin_th > 1e-10, (U2 - c * U1) / np.maximum(sin_th, 1e-30), 0.0)
    u2 = np.where(sin_th > 1e-10, (c * U2 - U1) / np.maximum(sin_th, 1e-30), 0.0)
    X = np.sum(w1 * u1, axis=-1, keepdims=True)
    z = r / sig
    log_p = z * X - 0.5 * z * z
    couple = (log_p >= 0.0) | (np.log(np.maximum(rng.random(X.shape), 1e-300)) <= log_p)
    dX = np.where(couple, -z, -2.0 * X)
    w2 = np.where(r >= EPS_SYNC, w2_sync + dX * u2, w2_sync)

    xi2 = q_mul_dag_a(U2, w2)[..., 1:]
    U_new = q_mul(U1, q_exp_can(sig * xi1))
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    Ut_new = q_mul(U2, q_exp_can(sig * xi2))
    Ut_new /= np.linalg.norm(Ut_new, axis=-1, keepdims=True)
    return U_new, Ut_new, bal


# --- 4D Fundamental SU(2) = S^3(sqrt(2)), Z(SU(2)) = Z_2, Ric = +1 ---

def su2_staples_and_grad(
    U: np.ndarray, beta: float, fwd: np.ndarray, bwd: np.ndarray
) -> Tuple[np.ndarray, np.ndarray]:
    """Return (W_all, grad_all) for fundamental Wilson SU(2)."""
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
    grad = (beta * INV_SQRT2) * q_mul(W_all, U)[..., 1:]
    return W_all, grad


def su2_gauge_align_l1_egz(
    U: np.ndarray,
    Ut: np.ndarray,
    tbl: Dict[str, object],
    n_sweeps: int = 3,
    c_egz: float = C_EGZ,
    eps_reg: float = 0.025,
) -> np.ndarray:
    """Exact Majorize-Minimize l^1-concave gauge alignment on SU(2) = S^3(sqrt(2))."""
    bwd, color_idx = tbl["bwd"], tbl["color_idx"]
    U_al = U.copy()
    id_q = np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64)
    for _ in range(n_sweeps):
        for sites in color_idx:
            K = np.zeros(U_al.shape[:-3] + (len(sites), 4), dtype=np.float64)
            f_old = np.zeros(U_al.shape[:-3] + (len(sites),), dtype=np.float64)
            for mu in range(4):
                uo = U_al[..., mu, sites, :]
                uto = Ut[..., mu, sites, :]
                co = np.clip(np.sum(uo * uto, axis=-1), -1.0, 1.0)
                tho = np.arccos(co)
                ro = SQRT2 * tho
                f_old += 1.0 - np.exp(-c_egz * ro)
                wo = (c_egz * np.exp(-c_egz * ro)) / np.maximum(np.sin(tho), eps_reg)
                K += wo[..., None] * q_mul_dag_b(uo, uto)

                bs = bwd[mu, sites]
                ui = U_al[..., mu, bs, :]
                uti = Ut[..., mu, bs, :]
                ci = np.clip(np.sum(ui * uti, axis=-1), -1.0, 1.0)
                thi = np.arccos(ci)
                ri = SQRT2 * thi
                f_old += 1.0 - np.exp(-c_egz * ri)
                wi = (c_egz * np.exp(-c_egz * ri)) / np.maximum(np.sin(thi), eps_reg)
                K += wi[..., None] * q_mul_dag_a(ui, uti)

            g = q_dag(K)
            gn = np.linalg.norm(g, axis=-1, keepdims=True)
            g = np.where(gn > 1e-12, g / np.maximum(gn, 1e-30), id_q)
            gd = q_dag(g)
            f_new = np.zeros_like(f_old)
            for mu in range(4):
                uon = q_mul(g, U_al[..., mu, sites, :])
                con = np.clip(np.sum(uon * Ut[..., mu, sites, :], axis=-1), -1.0, 1.0)
                f_new += 1.0 - np.exp(-c_egz * SQRT2 * np.arccos(con))
                bs = bwd[mu, sites]
                uin = q_mul(U_al[..., mu, bs, :], gd)
                cin = np.clip(np.sum(uin * Ut[..., mu, bs, :], axis=-1), -1.0, 1.0)
                f_new += 1.0 - np.exp(-c_egz * SQRT2 * np.arccos(cin))

            acc = f_new < f_old
            gu = np.where(acc[..., None], g, id_q)
            gdu = q_dag(gu)
            for mu in range(4):
                U_al[..., mu, sites, :] = q_mul(gu, U_al[..., mu, sites, :])
                bs = bwd[mu, sites]
                U_al[..., mu, bs, :] = q_mul(U_al[..., mu, bs, :], gdu)
    U_al /= np.linalg.norm(U_al, axis=-1, keepdims=True)
    return U_al


def su2_egz_drift_balance(
    U: np.ndarray,
    Ut: np.ndarray,
    W1: np.ndarray,
    W2: np.ndarray,
    g1: np.ndarray,
    g2: np.ndarray,
    beta: float,
    c_egz: float = C_EGZ,
) -> Dict[str, float]:
    """Exact per-link EGZ Dobrushin Ito drift balance on 4D SU(2) = S^3(sqrt(2))."""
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
    refl_on = r >= max(EPS_SYNC, 1e-3)
    fv = egz_f(r, c_egz)
    fp = c_egz * np.exp(-c_egz * r)
    fpp = -(c_egz * c_egz) * np.exp(-c_egz * r)
    denom = max(float(np.mean(fv)), 1e-12)

    k_ito = float(np.mean(np.where(refl_on, -4.0 * fpp, 0.0)) / denom)
    k_ric = float(np.mean(np.where(active, -fp * b_ric, 0.0)) / denom)
    k_self_act = float(np.mean(np.where(active, -fp * b_self, 0.0)) / denom)
    k_self_tot = k_ito + k_ric + k_self_act
    k_cross_dob = float(np.mean(np.where(active, fp * np.abs(b_cross), c_egz * kick_norm)) / denom)
    k_cross_signed = float(np.mean(np.where(active, fp * b_cross, c_egz * kick_norm)) / denom)
    return {
        "kappa_ric": k_ric,
        "kappa_ito": k_ito,
        "kappa_self_act": k_self_act,
        "kappa_self_total": k_self_tot,
        "kappa_cross_dob": k_cross_dob,
        "kappa_cross_signed": k_cross_signed,
        "dobrushin_margin": k_self_tot - k_cross_dob,
        "kappa_net_signed": k_self_tot - k_cross_signed,
    }


def su2_coupled_step(
    U: np.ndarray,
    Ut: np.ndarray,
    beta: float,
    dt: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
) -> Tuple[np.ndarray, np.ndarray, Dict[str, float]]:
    """One exact linkwise reflection-coupling Langevin step on 4D SU(2)."""
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    sig = math.sqrt(2.0 * dt)
    M = U.shape[0]
    W_b, g_b = su2_staples_and_grad(np.concatenate([U, Ut], axis=0), beta, fwd, bwd)
    W1, W2 = W_b[:M], W_b[M:]
    g1, g2 = g_b[:M], g_b[M:]
    bal = su2_egz_drift_balance(U, Ut, W1, W2, g1, g2, beta)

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
    couple = (log_p >= 0.0) | (np.log(np.maximum(rng.random(X.shape), 1e-300)) <= log_p)
    dX = np.where(couple, -z, -2.0 * X)
    w2 = np.where(r >= EPS_SYNC, w2_sync + dX * u2, w2_sync)

    xi2 = q_mul_dag_a(U2, w2)[..., 1:]
    U_new = q_mul(U1, q_exp_can(sig * xi1))
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    Ut_new = q_mul(U2, q_exp_can(sig * xi2))
    Ut_new /= np.linalg.norm(Ut_new, axis=-1, keepdims=True)
    return U_new, Ut_new, bal


# --- 4D Compact U(1) (Abelian null control, Ric = 0, Coulomb phase beta > 1.01) ---

def u1_staples_and_grad(
    th: np.ndarray, beta: float, fwd: np.ndarray, bwd: np.ndarray
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return (Wc, Ws, grad) for compact U(1) Wilson action."""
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
    """Exact per-link EGZ Dobrushin Ito drift balance on 4D compact U(1) (Ric = 0)."""
    g1_mix = beta * (Wc2 * np.sin(th) + Ws2 * np.cos(th))
    g2_mix = beta * (Wc1 * np.sin(tht) + Ws1 * np.cos(tht))
    diff = (tht - th + math.pi) % (2.0 * math.pi) - math.pi
    r = np.abs(diff)
    e = np.where(diff >= 0.0, 1.0, -1.0)
    b_self = 0.5 * ((g1 - g2_mix) + (g1_mix - g2)) * e
    b_cross = 0.5 * ((g1 - g1_mix) + (g2_mix - g2)) * e
    kick_norm = np.abs(g1 - g2)

    active = r > 1e-3
    refl_on = r >= max(EPS_SYNC, 1e-3)
    fv = egz_f(r, c_egz)
    fp = c_egz * np.exp(-c_egz * r)
    fpp = -(c_egz * c_egz) * np.exp(-c_egz * r)
    denom = max(float(np.mean(fv)), 1e-12)

    k_ito = float(np.mean(np.where(refl_on, -4.0 * fpp, 0.0)) / denom)
    k_self_act = float(np.mean(np.where(active, -fp * b_self, 0.0)) / denom)
    k_self_tot = k_ito + k_self_act
    k_cross_dob = float(np.mean(np.where(active, fp * np.abs(b_cross), c_egz * kick_norm)) / denom)
    k_cross_signed = float(np.mean(np.where(active, fp * b_cross, c_egz * kick_norm)) / denom)
    return {
        "kappa_ric": 0.0,
        "kappa_ito": k_ito,
        "kappa_self_act": k_self_act,
        "kappa_self_total": k_self_tot,
        "kappa_cross_dob": k_cross_dob,
        "kappa_cross_signed": k_cross_signed,
        "dobrushin_margin": k_self_tot - k_cross_dob,
        "kappa_net_signed": k_self_tot - k_cross_signed,
    }


def u1_coupled_step(
    th: np.ndarray,
    tht: np.ndarray,
    beta: float,
    dt: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
) -> Tuple[np.ndarray, np.ndarray, Dict[str, float]]:
    """One exact linkwise reflection-coupling Langevin step on 4D compact U(1)."""
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    sig = math.sqrt(2.0 * dt)
    M = th.shape[0]
    Wc_b, Ws_b, g_b = u1_staples_and_grad(np.concatenate([th, tht], axis=0), beta, fwd, bwd)
    Wc1, Wc2 = Wc_b[:M], Wc_b[M:]
    Ws1, Ws2 = Ws_b[:M], Ws_b[M:]
    g1, g2 = g_b[:M], g_b[M:]
    bal = u1_egz_drift_balance(th, tht, Wc1, Ws1, Wc2, Ws2, g1, g2, beta)

    t1 = (th - dt * g1 + math.pi) % (2.0 * math.pi) - math.pi
    t2 = (tht - dt * g2 + math.pi) % (2.0 * math.pi) - math.pi
    xi1 = rng.standard_normal(g1.shape)
    diff = (t2 - t1 + math.pi) % (2.0 * math.pi) - math.pi
    r = np.abs(diff)
    e = np.where(diff >= 0.0, 1.0, -1.0)
    X = xi1 * e
    z = r / sig
    log_p = z * X - 0.5 * z * z
    couple = (log_p >= 0.0) | (np.log(np.maximum(rng.random(X.shape), 1e-300)) <= log_p)
    dX = np.where(couple, -z, -2.0 * X)
    xi2 = np.where(r >= EPS_SYNC, xi1 + dX * e, xi1)

    th_new = (t1 + sig * xi1 + math.pi) % (2.0 * math.pi) - math.pi
    tht_new = (t2 + sig * xi2 + math.pi) % (2.0 * math.pi) - math.pi
    return th_new, tht_new, bal


def run_egz_audit_single(
    group: str,
    beta: float,
    tbl: Dict[str, object],
    M_pairs: int,
    rng: np.random.Generator,
    n_steps: int = 36,
    dt: float = 0.015,
    align_every: int = 12,
) -> Dict[str, object]:
    """Run dynamic l^1-EGZ reflection-coupling Dobrushin audit for SO(3), SU(2), or U(1)."""
    V = int(tbl["V"])
    fwd = tbl["fwd"]

    if group == "SO3":
        U1 = su2_random_hot(M_pairs, V, rng)
        U2 = su2_random_hot(M_pairs, V, rng)
        so3_thermalize_metro(U1, beta, tbl, rng, n_sweeps=20, n_hits=4)
        so3_thermalize_metro(U2, beta, tbl, rng, n_sweeps=20, n_hits=4)
        U1 = so3_gauge_align_l1_egz(U1, U2, tbl, n_sweeps=3)
        cp = su2_plaquettes(U1, fwd)
        plaq_mean = float(np.mean((4.0 * cp * cp - 1.0) / 3.0))
    elif group == "SU2":
        U1 = su2_random_hot(M_pairs, V, rng)
        U2 = su2_random_hot(M_pairs, V, rng)
        su2_thermalize_wilson_hb_or(U1, beta, tbl, rng, n_sweeps=20, or_per_hb=2)
        su2_thermalize_wilson_hb_or(U2, beta, tbl, rng, n_sweeps=20, or_per_hb=2)
        U1 = su2_gauge_align_l1_egz(U1, U2, tbl, n_sweeps=3)
        plaq_mean = float(np.mean(su2_plaquettes(U1, fwd)))
    elif group == "U1":
        U1 = u1_random_hot(M_pairs, V, rng)
        U2 = u1_random_hot(M_pairs, V, rng)
        u1_thermalize_metro(U1, beta, tbl, rng, n_sweeps=20, n_hits=4)
        u1_thermalize_metro(U2, beta, tbl, rng, n_sweeps=20, n_hits=4)
        U1 = u1_gauge_align_l1_egz(U1, U2, tbl, n_sweeps=3)
        ps = []
        for mu in range(4):
            fmu = fwd[mu]
            for nu in range(mu + 1, 4):
                fnu = fwd[nu]
                ps.append(np.cos(U1[:, mu, :] + U1[:, nu, fmu] - U1[:, mu, fnu] - U1[:, nu, :]))
        plaq_mean = float(np.mean(np.concatenate(ps, axis=-1)))
    else:
        raise ValueError(f"Unknown group: {group}")

    def pair_rho_and_coal(A: np.ndarray, B: np.ndarray) -> Tuple[np.ndarray, float]:
        if group == "SO3":
            c = np.clip(np.abs(np.sum(A * B, axis=-1)), 0.0, 1.0)
            r = SQRT2 * np.arccos(c)
        elif group == "SU2":
            c = np.clip(np.sum(A * B, axis=-1), -1.0, 1.0)
            r = SQRT2 * np.arccos(c)
        else:
            r = np.abs((B - A + math.pi) % (2.0 * math.pi) - math.pi)
        rho_per = np.mean(egz_f(r), axis=(-2, -1))
        p_coal = float(np.mean(r < EPS_COAL))
        return rho_per, p_coal

    rho0_per, _ = pair_rho_and_coal(U1, U2)
    bal_hist: List[Dict[str, float]] = []

    for st in range(n_steps):
        if st > 0 and (st % align_every == 0):
            if group == "SO3":
                U1 = so3_gauge_align_l1_egz(U1, U2, tbl, n_sweeps=2)
            elif group == "SU2":
                U1 = su2_gauge_align_l1_egz(U1, U2, tbl, n_sweeps=2)
            else:
                U1 = u1_gauge_align_l1_egz(U1, U2, tbl, n_sweeps=2)

        if group == "SO3":
            U1, U2, bal = so3_coupled_step(U1, U2, beta, dt, tbl, rng)
        elif group == "SU2":
            U1, U2, bal = su2_coupled_step(U1, U2, beta, dt, tbl, rng)
        else:
            U1, U2, bal = u1_coupled_step(U1, U2, beta, dt, tbl, rng)

        if st >= 6:
            bal_hist.append(bal)

    rhoF_per, p_coal_f = pair_rho_and_coal(U1, U2)
    tau_tot = n_steps * dt
    k_rho_per = -np.log(np.maximum(rhoF_per, 1e-12) / np.maximum(rho0_per, 1e-12)) / tau_tot
    k_rho_mean = float(np.mean(k_rho_per))
    k_rho_err = float(np.std(k_rho_per, ddof=1) / math.sqrt(M_pairs)) if M_pairs > 1 else 0.0

    bal_avg: Dict[str, float] = {}
    for k in bal_hist[0]:
        vals = [b[k] for b in bal_hist]
        bal_avg[k] = float(np.mean(vals))
    dob_std = float(np.std([b["dobrushin_margin"] for b in bal_hist], ddof=1) / math.sqrt(len(bal_hist)))

    return {
        "group": group,
        "L": int(tbl["L"]),
        "beta": float(beta),
        "plaq_mean": plaq_mean,
        "rho_0": float(np.mean(rho0_per)),
        "rho_final": float(np.mean(rhoF_per)),
        "kappa_rho": k_rho_mean,
        "kappa_rho_err": k_rho_err,
        "p_coal_final": p_coal_f,
        "dobrushin_margin": bal_avg["dobrushin_margin"],
        "dobrushin_margin_err": dob_std,
        "drift_balance": bal_avg,
    }


def run_experiment_3_centerless_so3_audit(
    tbl4: Dict[str, object],
    tbl6: Dict[str, object],
    rng: np.random.Generator,
) -> Dict[str, object]:
    """
    Head-to-head l^1-EGZ Dobrushin audit on 4D centerless SO(3) (Z={1}, Ric=+1)
    vs. 4D SU(2) (Z=Z_2, Ric=+1) vs. 4D U(1) (Ric=0, massless Coulomb for beta > 1.01)
    across beta in {0.4, 0.8, 1.2, 1.6, 2.0, 2.4} on L=4 and L=6, plus a direct
    hot-vs-cold hysteresis probe near the 4D SO(3) first-order bulk transition (beta_A^c ~ 2.50).
    """
    so3_verify = verify_so3_gradient_and_z2_invariance(rng)
    betas = [0.4, 0.8, 1.2, 1.6, 2.0, 2.4]

    results_by_group: Dict[str, Dict[str, List[Dict[str, object]]]] = {
        "SO3": {"L4": [], "L6": []},
        "SU2": {"L4": [], "L6": []},
        "U1": {"L4": [], "L6": []},
    }
    for grp in ("SO3", "SU2", "U1"):
        for beta in betas:
            r4 = run_egz_audit_single(grp, beta, tbl4, M_pairs=6, rng=rng, n_steps=28, dt=0.015, align_every=10)
            r6 = run_egz_audit_single(grp, beta, tbl6, M_pairs=3, rng=rng, n_steps=28, dt=0.015, align_every=10)
            results_by_group[grp]["L4"].append(r4)
            results_by_group[grp]["L6"].append(r6)

    # Document the well-known 4D SO(3) first-order bulk transition near beta_A^c ~ 2.50 via hot vs. cold starts on 4^4
    hysteresis_probe: List[Dict[str, float]] = []
    for bA in [2.30, 2.45, 2.55, 2.70]:
        Uh = su2_random_hot(6, int(tbl4["V"]), rng)
        Uc = su2_cold(6, int(tbl4["V"]))
        so3_thermalize_metro(Uh, bA, tbl4, rng, n_sweeps=40, n_hits=4)
        so3_thermalize_metro(Uc, bA, tbl4, rng, n_sweeps=40, n_hits=4)
        ch = su2_plaquettes(Uh, tbl4["fwd"])
        cc = su2_plaquettes(Uc, tbl4["fwd"])
        ph = float(np.mean((4.0 * ch * ch - 1.0) / 3.0))
        pc = float(np.mean((4.0 * cc * cc - 1.0) / 3.0))
        hysteresis_probe.append({
            "beta_A": float(bA),
            "P_adj_hot_start": ph,
            "P_adj_cold_start": pc,
            "hysteresis_gap": float(pc - ph),
        })

    return {
        "betas": betas,
        "so3_verification": so3_verify,
        "so3_bulk_transition_probe_L4": hysteresis_probe,
        "so3_bulk_transition_literature_beta_c": 2.50,
        "u1_coulomb_transition_literature_beta_c": 1.01,
        "audits": results_by_group,
    }


# =============================================================================
# 6. EXPERIMENT 4: UNIVERSAL COMPACT SIMPLE LIE GROUP SCALING TABLE
# =============================================================================

def run_experiment_4_universal_lie_table() -> Dict[str, object]:
    """
    Exact analytic invariants for 10 representative compact simple Lie groups
    + centerless SO(3) + Abelian U(1) null control.
    In canonical long-root normalization (|alpha_long|^2 = 2, i.e., -Tr_fund(XY) for SU(N)):
      Ric_G = h_vee / 2,   b_0 = (11 / 3) * h_vee = (22 / 3) * Ric_G.
    """
    raw_groups = [
        ("SU(2)", "A_1", 3, 2, "Z_2", True, True, "Compact simple (fund. lattice)"),
        ("SO(3)", "A_1/Z_2", 3, 2, "{1}", False, True, "Centerless compact simple (tested in Exp 3)"),
        ("SU(3)", "A_2", 8, 3, "Z_3", True, True, "Compact simple (QCD gauge group)"),
        ("SU(4)", "A_3", 15, 4, "Z_4", True, True, "Compact simple"),
        ("SO(5)", "B_2", 10, 3, "{1}", False, True, "Centerless compact simple (Spin(5)/Z_2)"),
        ("Sp(2)", "C_2", 10, 3, "Z_2", True, True, "Compact simple (= Spin(5))"),
        ("G_2", "G_2", 14, 4, "{1}", False, True, "Centerless exceptional simple"),
        ("F_4", "F_4", 52, 9, "{1}", False, True, "Centerless exceptional simple"),
        ("E_6", "E_6", 78, 12, "Z_3", True, True, "Exceptional simple"),
        ("E_7", "E_7", 133, 18, "Z_2", True, True, "Exceptional simple"),
        ("E_8", "E_8", 248, 30, "{1}", False, True, "Centerless exceptional simple"),
        ("U(1)", "Abelian", 1, 0, "U(1)", False, False, "Abelian null control (massless Coulomb phase)"),
    ]
    rows: List[Dict[str, object]] = []
    for name, cartan, dim_g, h_vee, center, cv_app, ric_app, note in raw_groups:
        ric = 0.5 * h_vee
        b0 = (11.0 / 3.0) * h_vee
        rows.append({
            "group": name,
            "cartan_type": cartan,
            "dim_G": int(dim_g),
            "h_vee": int(h_vee),
            "Ric_G": float(ric),
            "b0_1loop": float(b0),
            "b0_over_Ric_G": float(b0 / ric) if ric > 0.0 else None,
            "center_Z_G": center,
            "center_vortex_applicable": "Yes" if cv_app else ("N/A (Abelian)" if name == "U(1)" else "No"),
            "egz_ricci_applicable": "Yes" if ric_app else "No",
            "note": note,
        })
    return {
        "identity": "Ric_G = h_vee / 2 > 0  <=>  b_0 = (11/3)*h_vee = (22/3)*Ric_G > 0 for all compact simple G",
        "n_compact_simple_listed": 11,
        "n_centerless_compact_simple": sum(1 for r in rows if r["center_Z_G"] == "{1}"),
        "groups": rows,
    }


# =============================================================================
# 7. PUBLICATION-GRADE 4-PANEL VECTOR PDF FIGURE
# =============================================================================

def make_four_panel_figure(results: Dict[str, object], out_path: Path) -> None:
    """Create 4-panel publication-grade PDF figure for YM Wall-Breaker 7."""
    plt.rcParams.update({
        "font.size": 8.5,
        "axes.titlesize": 9.6,
        "axes.labelsize": 8.6,
        "legend.fontsize": 7.0,
        "xtick.labelsize": 7.8,
        "ytick.labelsize": 7.8,
        "axes.linewidth": 0.9,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    fig, axes = plt.subplots(2, 2, figsize=(13.6, 9.6))
    fig.suptitle(
        r"YM Wall-Breaker 7: Gap 2 Continuum $SO(4)$ Restoration, Balaban UV Peierls/RG Audit, Centerless $SO(3)$, & Universal Ricci Scaling",
        fontsize=11.0,
        fontweight="bold",
        y=0.985,
    )

    # -------------------------------------------------------------------------
    # Panel (a): 4D SU(2) SO(4) Rotational-Invariance Restoration & Scaling
    # -------------------------------------------------------------------------
    ax = axes[0, 0]
    e1 = results["exp1_so4_continuum_scaling"]
    recs1 = e1["records"]
    betas1 = np.array([r["beta"] for r in recs1])
    d110 = np.array([r["delta_SO4_110"] for r in recs1])
    d110_e = np.array([r["delta_SO4_110_err"] for r in recs1])
    d111 = np.array([r["delta_SO4_111"] for r in recs1])
    d111_e = np.array([r["delta_SO4_111_err"] for r in recs1])
    a2sig = np.array([r["a2_sigma"] for r in recs1])
    a2sig_e = np.array([r["a2_sigma_err"] for r in recs1])

    ax.errorbar(betas1, d110, yerr=d110_e, fmt="o-", color="#1b9e77", lw=2.1, ms=5.5, capsize=3,
                label=r"$\delta_{SO(4)}^{(1,1,0)}(\beta)$ (planar diag)")
    ax.errorbar(betas1, d111, yerr=d111_e, fmt="s-", color="#d95f02", lw=2.1, ms=5.2, capsize=3,
                label=r"$\delta_{SO(4)}^{(1,1,1)}(\beta)$ (body diag)")
    ax.axhline(e1["manhattan_strong_coupling_delta_110"], color="#777777", ls=":", lw=1.2,
               label=r"Strong-coupling Manhattan $(2-\sqrt{2}\approx 0.586)$")
    ax.axhline(e1["free_lattice_coulomb_baseline"]["delta_110_free_coulomb"], color="#1b9e77", ls="--", lw=1.0, alpha=0.65,
               label=r"Free lattice 1-gluon baseline at $r/a=\sqrt{2}$")

    ax_r = ax.twinx()
    ax_r.errorbar(betas1, a2sig, yerr=a2sig_e, fmt="^--", color="#7570b3", lw=1.6, ms=5.0, capsize=2.5,
                  alpha=0.9, label=r"$a^2\sigma(\beta)$ (right axis)")
    ax_r.set_ylabel(r"String tension $a^2\sigma(\beta)$", color="#7570b3")
    ax_r.tick_params(axis="y", labelcolor="#7570b3")
    ax_r.set_ylim(0.0, max(a2sig) * 1.28)

    ax.set_xlabel(r"4D $SU(2)$ Wilson coupling $\beta = 4/g^2$ ($6^3 \times 8$)")
    ax.set_ylabel(r"$SO(4)$ rotational-breaking anisotropy $\delta_{SO(4)}$")
    ax.set_title(r"(a) 4D $SU(2)$ $SO(4)$ Rotational Restoration & $a^2\sigma$ Scaling")
    ax.set_ylim(0.0, 0.66)
    ax.grid(True, alpha=0.25)

    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax_r.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="upper right", fontsize=6.3, frameon=True, framealpha=0.93)

    # Inset: Static potential collapse V(r)-V(1) at beta=1.80 vs beta=2.30
    ins_a = ax.inset_axes([0.54, 0.34, 0.42, 0.32])
    ins_a.set_facecolor("white")
    ins_a.set_zorder(6)
    r180 = recs1[0]
    r230 = recs1[3]
    on_keys = ["(1,0,0)", "(2,0,0)", "(3,0,0)"]
    off_keys = ["(1,1,0)", "(1,1,1)", "(2,1,0)"]
    r_grid = np.linspace(1.0, 3.0, 60)
    for rec_i, col, lbl_i in [(r180, "#d95f02", r"$\beta=1.80$"), (r230, "#1b9e77", r"$\beta=2.30$")]:
        v1 = rec_i["V_static_T12"]["(1,0,0)"]
        d2 = rec_i["V_static_T12"]["(2,0,0)"] - v1
        sig_i, alp_i = rec_i["a2_sigma"], rec_i["alpha_cornell"]
        curve = (sig_i * (r_grid - 1.0) + alp_i * (1.0 - 1.0 / r_grid)) / max(d2, 1e-9)
        ins_a.plot(r_grid, curve, "-", color=col, lw=1.3, alpha=0.85, label=lbl_i)
        ins_a.plot([rec_i["r_euclid"][k] for k in on_keys],
                   [(rec_i["V_static_T12"][k] - v1) / max(d2, 1e-9) for k in on_keys],
                   "o", color=col, ms=3.5)
        ins_a.plot([rec_i["r_euclid"][k] for k in off_keys],
                   [(rec_i["V_static_T12"][k] - v1) / max(d2, 1e-9) for k in off_keys],
                   "D", mfc="white", mec=col, ms=4.2, mew=1.1)
    ins_a.set_xlabel(r"$|\vec{r}|/a$", fontsize=6.6, labelpad=1)
    ins_a.set_ylabel(r"$\Delta V / \Delta V_2$", fontsize=6.6, labelpad=1)
    ins_a.set_title(r"On-axis ($\bullet$) vs Off-axis ($\diamond$)", fontsize=6.8, pad=2)
    ins_a.tick_params(labelsize=6.0)
    ins_a.grid(True, alpha=0.22)
    ins_a.legend(loc="upper left", fontsize=5.8, frameon=True)

    # -------------------------------------------------------------------------
    # Panel (b): Balaban UV Large-Field Peierls Suppression & 1-Step 2^4 RG
    # -------------------------------------------------------------------------
    ax = axes[0, 1]
    e2 = results["exp2_balaban_uv_peierls_rg"]
    recs2_6 = e2["L6_records"]
    recs2_4 = e2["L4_records"]
    betas2 = np.array([r["beta"] for r in recs2_6])
    d_colors = {"0.25": "#1b9e77", "0.40": "#d95f02", "0.60": "#7570b3"}
    d_markers = {"0.25": "o", "0.40": "s", "0.60": "^"}

    for d_key in ("0.25", "0.40", "0.60"):
        d0 = float(d_key)
        col = d_colors[d_key]
        mk = d_markers[d_key]
        b_pos, p_pos, p_pos_e = [], [], []
        b_zero, p_ub = [], []
        for r6 in recs2_6:
            info = r6["p_LF"][d_key]
            if int(info["count"]) > 0:
                b_pos.append(r6["beta"])
                p_pos.append(info["p_emp"])
                p_pos_e.append(info["p_err"])
            else:
                b_zero.append(r6["beta"])
                p_ub.append(info["p_upper_95"])
        fit_info = e2["peierls_exponential_fits"][d_key]
        c_lbl = f", $c_{{LF}}={fit_info['c_LF_fitted']:.2f}$" if fit_info.get("c_LF_fitted") is not None else ""
        ax.errorbar(b_pos, p_pos, yerr=p_pos_e, fmt=f"{mk}-", color=col, lw=1.9, ms=5.2, capsize=2.5,
                    label=rf"$\delta_0={d_key}$ ($6^4${c_lbl})")
        if b_zero:
            ax.plot(b_zero, p_ub, "v", color=col, mfc="white", ms=5.8, mew=1.2)
        # Overlay L=4 open markers for volume independence
        b4_pos = [r4["beta"] for r4 in recs2_4 if int(r4["p_LF"][d_key]["count"]) > 0]
        p4_pos = [r4["p_LF"][d_key]["p_emp"] for r4 in recs2_4 if int(r4["p_LF"][d_key]["count"]) > 0]
        ax.plot(b4_pos, p4_pos, mk, mfc="none", mec=col, ms=7.2, mew=1.0, alpha=0.8)
        # 1-loop chi^2_3 Gaussian tail curve
        b_dense = np.linspace(3.0, 16.0, 80)
        p_chi2 = [chi2_3_tail_prob(4.0 * b * d0) for b in b_dense]
        ax.plot(b_dense, p_chi2, "--", color=col, lw=1.0, alpha=0.55)

    ax.set_yscale("log")
    ax.set_ylim(8e-7, 1.4)
    ax.set_xlim(2.5, 16.8)
    ax.set_xlabel(r"Weak-coupling UV $\beta = 4/g^2$")
    ax.set_ylabel(r"Balaban large-field prob. $p_{\mathrm{LF}}(\beta;\delta_0)=\mathbb{P}(d_p>\delta_0)$")
    ax.set_title(r"(b) Balaban UV Peierls Suppression ($6^4$ solid, $4^4$ open, $\chi^2_3$ dashed)")
    ax.grid(True, which="both", alpha=0.22)
    ax.legend(loc="lower left", fontsize=6.4, frameon=True, framealpha=0.93)

    # Inset: 1-step 2^4 RG contraction Delta_beta & irrelevant ratio |c_rect/c_plaq|
    ins_b = ax.inset_axes([0.50, 0.55, 0.47, 0.41])
    db_15 = [r["rg_2to4_6to3"]["cs_0.15"]["delta_beta_RG"] for r in recs2_6]
    db_25 = [r["rg_2to4_6to3"]["cs_0.25"]["delta_beta_RG"] for r in recs2_6]
    rat_15 = [abs(r["rg_2to4_6to3"]["cs_0.15"]["rect_to_plaq_ratio"]) for r in recs2_6]
    ins_b.plot(betas2, db_15, "o-", color="#1b9e77", lw=1.5, ms=4.0, label=r"$\Delta\beta_{\mathrm{RG}}$ ($c_s=0.15$)")
    ins_b.plot(betas2, db_25, "s--", color="#377eb8", lw=1.3, ms=3.8, label=r"$\Delta\beta_{\mathrm{RG}}$ ($c_s=0.25$)")
    ins_b.axhline(-DELTA_BETA_1LOOP_SU2, color="#e41a1c", ls=":", lw=1.3, label=r"$-\Delta\beta_{1\mathrm{-loop}}=-0.258$")
    ins_b.axhline(0.0, color="black", lw=0.7)
    ins_b.set_xlabel(r"$\beta$", fontsize=6.6, labelpad=1)
    ins_b.set_ylabel(r"$\beta_{\mathrm{eff}}^{\mathrm{RG}}-\beta$", fontsize=6.6, labelpad=1)
    ins_b.set_title(rf"1-Step $2^4$ UV RG ($|c_R/c_P| \leq {max(rat_15):.2f}$)", fontsize=6.8, pad=2)
    ins_b.tick_params(labelsize=6.0)
    ins_b.grid(True, alpha=0.22)
    ins_b.legend(loc="lower right", fontsize=5.4, frameon=True)

    # -------------------------------------------------------------------------
    # Panel (c): Direct 4D Centerless SO(3) vs. SU(2) vs. U(1) Dobrushin Audit
    # -------------------------------------------------------------------------
    ax = axes[1, 0]
    e3 = results["exp3_centerless_so3_audit"]
    betas3 = np.array(e3["betas"])
    aud = e3["audits"]

    so3_d4 = [r["dobrushin_margin"] for r in aud["SO3"]["L4"]]
    so3_d4e = [r["dobrushin_margin_err"] for r in aud["SO3"]["L4"]]
    so3_d6 = [r["dobrushin_margin"] for r in aud["SO3"]["L6"]]
    su2_d4 = [r["dobrushin_margin"] for r in aud["SU2"]["L4"]]
    su2_d6 = [r["dobrushin_margin"] for r in aud["SU2"]["L6"]]
    u1_d4 = [r["dobrushin_margin"] for r in aud["U1"]["L4"]]
    u1_d6 = [r["dobrushin_margin"] for r in aud["U1"]["L6"]]

    ax.axhspan(0.0, 2.3, color="#e5f5e0", alpha=0.35, zorder=0)
    ax.axhline(0.0, color="black", lw=1.1, zorder=1)
    ax.axvline(1.01, color="#377eb8", ls=":", lw=1.2, alpha=0.8)
    ax.text(1.05, 1.58, r"$U(1)$ Coulomb" + "\n" + r"$\beta_c\approx 1.01$", color="#377eb8", fontsize=6.6)
    ax.axvline(2.50, color="#d95f02", ls="--", lw=1.2, alpha=0.8)
    ax.text(2.12, 1.58, r"$SO(3)$ bulk" + "\n" + r"$\beta_A^c\approx 2.50$", color="#d95f02", fontsize=6.6)

    ax.errorbar(betas3, so3_d4, yerr=so3_d4e, fmt="o-", color="#d95f02", lw=2.2, ms=5.5, capsize=3,
                label=r"Centerless $SO(3)$ ($Z=\{1\},\mathrm{Ric}=+1$, $L=4$)")
    ax.plot(betas3, so3_d6, "o--", mfc="white", color="#d95f02", lw=1.4, ms=5.5,
            label=r"Centerless $SO(3)$ ($L=6$, vol-indep.)")
    ax.plot(betas3, su2_d4, "s-", color="#1b9e77", lw=2.0, ms=5.0,
            label=r"$SU(2)$ ($Z=\mathbb{Z}_2,\mathrm{Ric}=+1$, $L=4$)")
    ax.plot(betas3, su2_d6, "s--", mfc="white", color="#1b9e77", lw=1.3, ms=5.0,
            label=r"$SU(2)$ ($L=6$)")
    ax.plot(betas3, u1_d4, "D-", color="#377eb8", lw=2.0, ms=5.0,
            label=r"$U(1)$ null control ($\mathrm{Ric}=0$, $L=4$)")
    ax.plot(betas3, u1_d6, "D--", mfc="white", color="#377eb8", lw=1.3, ms=5.0,
            label=r"$U(1)$ ($L=6$)")

    ax.set_xlabel(r"Lattice coupling ($\beta_A$ for $SO(3)$, $\beta$ for $SU(2), U(1)$)")
    ax.set_ylabel(r"Dynamic $\ell^1$-EGZ Dobrushin margin $\mathrm{Dob}_m$")
    ax.set_title(r"(c) Direct 4D Centerless $SO(3)$ Audit vs. $SU(2)$ & $U(1)$ ($L=4$ vs $L=6$)")
    ax.set_xlim(0.28, 2.58)
    ax.set_ylim(-2.1, 2.2)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="lower left", fontsize=6.0, frameon=True, framealpha=0.93)

    # Inset: measured contraction rate kappa_rho on L=6
    ins_c = ax.inset_axes([0.56, 0.14, 0.41, 0.34])
    ins_c.plot(betas3, [r["kappa_rho"] for r in aud["SO3"]["L6"]], "o-", color="#d95f02", lw=1.5, ms=3.8, label=r"$SO(3)$")
    ins_c.plot(betas3, [r["kappa_rho"] for r in aud["SU2"]["L6"]], "s-", color="#1b9e77", lw=1.5, ms=3.8, label=r"$SU(2)$")
    ins_c.plot(betas3, [r["kappa_rho"] for r in aud["U1"]["L6"]], "D-", color="#377eb8", lw=1.5, ms=3.8, label=r"$U(1)$")
    ins_c.axhline(0.0, color="black", lw=0.7)
    ins_c.set_title(r"Measured Rate $\kappa_\rho$ ($L=6$)", fontsize=6.8, pad=2)
    ins_c.set_xlabel(r"$\beta$", fontsize=6.4, labelpad=1)
    ins_c.set_ylabel(r"$\kappa_\rho$", fontsize=6.4, labelpad=1)
    ins_c.tick_params(labelsize=6.0)
    ins_c.grid(True, alpha=0.22)
    ins_c.legend(loc="upper right", fontsize=5.6, frameon=True)

    # -------------------------------------------------------------------------
    # Panel (d): Universal Compact Simple Lie Group Ricci / AF Scaling Table
    # -------------------------------------------------------------------------
    ax = axes[1, 1]
    e4 = results["exp4_universal_lie_groups"]
    groups = e4["groups"]

    r_line = np.linspace(0.0, 16.0, 100)
    ax.plot(r_line, (22.0 / 3.0) * r_line, "-", color="#444444", lw=1.5, alpha=0.7,
            label=r"Universal law: $b_0 = \frac{11}{3}h^\vee = \frac{22}{3}\mathrm{Ric}_G$")

    # Plot groups separated by center type (staggered non-overlapping leader labels)
    offsets = {
        "U(1)": (-0.55, 10.0),
        "SO(3)": (-0.55, 18.0),
        "SO(5)": (0.05, 27.0),
        "G_2": (1.05, 36.0),
        "SU(2)": (1.45, -4.5),
        "SU(3)": (2.35, 3.5),
        "Sp(2)": (2.85, 12.5),
        "SU(4)": (3.30, 21.5),
        "F_4": (0.85, -3.5),
        "E_6": (0.85, -3.5),
        "E_7": (0.85, -3.5),
        "E_8": (-1.95, -5.5),
    }
    plotted_lbls = set()
    for row in groups:
        name = str(row["group"])
        ric = float(row["Ric_G"])
        b0 = float(row["b0_1loop"])
        if name == "U(1)":
            col, mk, sz, lbl = "#377eb8", "X", 85, r"Abelian $U(1)$ ($\mathrm{Ric}=0, b_0=0$, gapless)"
        elif row["center_Z_G"] == "{1}":
            col, mk, sz, lbl = "#d95f02", "D", 62, r"Centerless compact simple ($Z=\{1\}$, $\mathrm{Ric}_G>0$)"
        else:
            col, mk, sz, lbl = "#1b9e77", "o", 58, r"Nontrivial-center compact simple ($\mathrm{Ric}_G>0$)"
        use_lbl = lbl if lbl not in plotted_lbls else None
        plotted_lbls.add(lbl)
        ax.scatter([ric], [b0], color=col, marker=mk, s=sz, edgecolors="black", linewidths=0.6, zorder=4, label=use_lbl)
        dx, dy = offsets.get(name, (0.3, 2.0))
        tex_name = {
            "G_2": r"$G_2$", "F_4": r"$F_4$", "E_6": r"$E_6$", "E_7": r"$E_7$", "E_8": r"$E_8$"
        }.get(name, name)
        ax.annotate(
            tex_name,
            xy=(ric, b0),
            xytext=(ric + dx, b0 + dy),
            fontsize=6.9,
            fontweight="bold" if row["center_Z_G"] == "{1}" else "normal",
            color=col,
            arrowprops={"arrowstyle": "-", "color": col, "lw": 0.6, "alpha": 0.6} if abs(dx) > 0.25 or abs(dy) > 4.0 else None,
        )

    ax.set_xlabel(r"Canonical Ricci curvature $\mathrm{Ric}_G = h^\vee / 2$")
    ax.set_ylabel(r"1-loop asymptotic-freedom coeff. $b_0 = \frac{11}{3} h^\vee$")
    ax.set_title(r"(d) Universal Compact Simple Lie Group Scaling (Theorem #11)")
    ax.set_xlim(-0.8, 16.5)
    ax.set_ylim(-8.0, 122.0)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", fontsize=6.4, frameon=True, framealpha=0.94)

    # Compact summary text box highlighting centerless universality
    summary_lines = [
        "Group   dim  h^v  Ric   b0    Z(G)   CV?  EGZ?",
        "----------------------------------------------",
    ]
    for nm in ("SU(2)", "SO(3)", "SU(3)", "SO(5)", "G_2", "F_4", "E_8", "U(1)"):
        r = next(x for x in groups if x["group"] == nm)
        cv_s = "Yes" if r["center_vortex_applicable"] == "Yes" else ("N/A" if nm == "U(1)" else "No")
        summary_lines.append(
            f"{nm:<6s} {int(r['dim_G']):>3d}  {int(r['h_vee']):>2d}  {r['Ric_G']:>4.1f} {r['b0_1loop']:>5.1f}  {str(r['center_Z_G']):<5s}  {cv_s:<3s}  {r['egz_ricci_applicable']}"
        )
    ax.text(
        0.47, 0.05, "\n".join(summary_lines),
        transform=ax.transAxes,
        fontsize=5.8,
        family="monospace",
        va="bottom",
        ha="left",
        bbox={"boxstyle": "round,pad=0.35", "facecolor": "#f9f9f9", "edgecolor": "#bbbbbb", "alpha": 0.95},
    )

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.96])
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, format="pdf")
    plt.close(fig)


# =============================================================================
# 8. MAIN DRIVER
# =============================================================================

def main() -> None:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261224)

    print("=== YM Wall-Breaker 7: Gap 2 SO(4), Balaban UV, Centerless SO(3), & Universal Lie Scaling ===")

    tbl3 = build_lattice_tables(3)
    tbl4 = build_lattice_tables(4)
    tbl6 = build_lattice_tables(6)

    # Experiment 1
    t1 = time.perf_counter()
    exp1 = run_experiment_1_so4_and_scaling(rng)
    print(f"[Exp 1] 4D SU(2) 6^3x8 SO(4) & scaling completed ({time.perf_counter() - t1:.2f}s):")
    for r in exp1["records"]:
        print(
            f"  beta={r['beta']:.2f}: a2_sig={r['a2_sigma']:.4f}+/-{r['a2_sigma_err']:.4f}, "
            f"d110={r['delta_SO4_110']:+.4f}+/-{r['delta_SO4_110_err']:.4f}, "
            f"d111={r['delta_SO4_111']:+.4f}+/-{r['delta_SO4_111_err']:.4f}, "
            f"m0++/sqrt(sig)={r['m0pp_over_sqrt_sigma']:.2f}+/-{r['m0pp_over_sqrt_sigma_err']:.2f}, "
            f"Ls*a*sqrt(sig)={r['Ls_a_sqrt_sigma']:.2f}, <|P|>={r['polyakov_abs_mean']:.4f}"
        )

    # Experiment 2
    t2 = time.perf_counter()
    exp2 = run_experiment_2_balaban_uv(tbl3, tbl4, tbl6, rng)
    print(f"[Exp 2] Balaban UV Peierls & 1-step 2^4 RG completed ({time.perf_counter() - t2:.2f}s):")
    for r in exp2["L6_records"]:
        rg15 = r["rg_2to4_6to3"]["cs_0.15"]
        p25 = r["p_LF"]["0.25"]
        p40 = r["p_LF"]["0.40"]
        print(
            f"  beta={r['beta']:4.1f}: beta*<dp>={r['beta_times_dp']:.4f} (pred={r['beta']*r['dp_2loop_pred']:.4f}), "
            f"pLF(.25)={p25['p_emp']:.3e}, pLF(.40)={p40['p_emp']:.3e} (cnt={p40['count']}), "
            f"Delta_b_RG(cs=.15)={rg15['delta_beta_RG']:+.3f}, cR/cP={rg15['rect_to_plaq_ratio']:+.4f}"
        )
    print(f"  Global Peierls fit: c_LF={exp2['peierls_global_collapse_fit']['c_LF_global']:.3f} (R2={exp2['peierls_global_collapse_fit']['R2']:.4f})")

    # Experiment 3
    t3 = time.perf_counter()
    exp3 = run_experiment_3_centerless_so3_audit(tbl4, tbl6, rng)
    sv = exp3["so3_verification"]
    print(
        f"[Exp 3] Centerless SO(3) vs SU(2) vs U(1) audit completed ({time.perf_counter() - t3:.2f}s) | "
        f"SO(3) grad_err={sv['so3_grad_fd_rel_err']:.2e}, Z2_diff={sv['so3_z2_flip_grad_diff']:.2e}:"
    )
    for i, b in enumerate(exp3["betas"]):
        s4 = exp3["audits"]["SO3"]["L4"][i]
        s6 = exp3["audits"]["SO3"]["L6"][i]
        f6 = exp3["audits"]["SU2"]["L6"][i]
        u6 = exp3["audits"]["U1"]["L6"][i]
        print(
            f"  beta={b:.1f}: SO(3) L4/L6 Dob_m={s4['dobrushin_margin']:+.3f}/{s6['dobrushin_margin']:+.3f} "
            f"(k_rho={s6['kappa_rho']:+.3f}) | SU(2) L6 Dob_m={f6['dobrushin_margin']:+.3f} | "
            f"U(1) L6 Dob_m={u6['dobrushin_margin']:+.3f} (k_rho={u6['kappa_rho']:+.3f})"
        )

    # Experiment 4
    exp4 = run_experiment_4_universal_lie_table()
    print(f"[Exp 4] Universal Lie group table: {exp4['n_compact_simple_listed']} compact simple ({exp4['n_centerless_compact_simple']} centerless) + U(1).")

    total_time = time.perf_counter() - t0
    results: Dict[str, object] = {
        "meta": {
            "experiment": "YM Wall-Breaker 7: Gap 2 Continuum SO(4), Balaban UV Peierls/RG, Centerless SO(3), & Universal Lie Scaling",
            "runtime_seconds": float(total_time),
            "c_egz": C_EGZ,
            "eps_sync": EPS_SYNC,
            "eps_coal": EPS_COAL,
            "delta_beta_1loop_SU2": float(DELTA_BETA_1LOOP_SU2),
        },
        "exp1_so4_continuum_scaling": exp1,
        "exp2_balaban_uv_peierls_rg": exp2,
        "exp3_centerless_so3_audit": exp3,
        "exp4_universal_lie_groups": exp4,
    }

    with open(JSON_PATH, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2, allow_nan=False)

    make_four_panel_figure(results, FIG_PATH)

    total_time = time.perf_counter() - t0
    # Update runtime_seconds in JSON accurately after figure save
    results["meta"]["runtime_seconds"] = float(total_time)
    with open(JSON_PATH, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2, allow_nan=False)

    print(f"=== DONE in {total_time:.2f}s | JSON: {JSON_PATH.name} | PDF: {FIG_PATH.name} ===")


if __name__ == "__main__":
    main()
