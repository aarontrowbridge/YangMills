#!/usr/bin/env python3
"""
YM Wall-Breaker 5: Full 6-Operator Schwinger-Dyson MCRG + Infinite-Operator
Polymer-Tail Dobrushin Margin Audit + Exact 4D SU(2) vs. U(1) Heat-Kernel
Migdal-Kadanoff & Tomboulis Decimation Interpolation alpha*(beta).

Implements and audits TWO decisive experiments on 4D SU(2) vs. 4D Compact U(1):

  Experiment 1: Extended 6-Operator Schwinger-Dyson MCRG & Polymer-Tail Audit
    Upgrades Wall-Breaker 4's 3-operator basis to the full 6-operator local
    Wilson-loop basis (matching the complete Luscher-Weisz 6-link loop set plus
    j=1 and j=3/2 plaquette representations):
      O_1: 1x1 fundamental plaquette (L=4, 6V loops, 6 staples/link)
      O_2: 1x1 adjoint plaquette     (L=4, j=1 for SU(2); cos(2 th_p) for U(1))
      O_3: 1x1 j=3/2 plaquette       (L=4, 2c^3-c for SU(2); cos(3 th_p) for U(1))
      O_4: 1x2 planar rectangle      (L=6, 12V loops, 18 staples/link)
      O_5: 6-link bent chair loop    (L=6, 48V loops, 72 staples/link)
      O_6: 6-link 3D parallelogram / twisted-chair loop (L=6, 16V loops, 24 staples/link)
    Plus un-fitted L=8 2x2 planar Wilson loop O_{2x2} (6V loops, 12 staples/link)
    as an out-of-basis Schwinger-Dyson residual audit.

    Tree-level continuum effective couplings (verified numerically on smooth fields):
      SU(2): beta_eff^{tree,6op} = b1 + (8/3) b2 + 5 b3 + 8 b4 + 16 b5 + 8 b6
      U(1):  beta_eff^{tree,6op} = b1 +   4   b2 + 9 b3 + 8 b4 + 16 b5 + 8 b6

    Includes:
      (1a) Exact analytic-vs-FD Lie derivative & Casimir Laplacian checks (<1e-7)
           for ALL 6 operators + O_{2x2}, incremental staple-cache verification (<1e-13),
           conflict-free 6-op coloring assertions, and synthetic 6-coupling SD recovery.
      (1b) 4D SU(2) (beta_0 = 2.50, c_s = 0.25 Swendsen blocking, k = 0->1->2->3)
           with jackknife SE, exponential perimeter decay rate r = exp(-alpha) from
           L=4 -> L=6, un-fitted L=8 2x2 SD residual, and exact Lean Theorem #5
           infinite-operator polymer-tail bound kappa_tail = C_poly / (1 - r)^2
           testing whether Dob_m^{loc} - kappa_tail > 0 at k=2 and k=3.
      (1c) 4D Compact U(1) Coulomb litmus test (beta_0 = 1.40, 1.80, c_s = 0.25,
           k = 0->1->2->3): directly tests whether adding chair/parallelogram (O_5, O_6)
           cures Wall-Breaker 4's beta_eff^{tree} < 0 truncation artifact while
           keeping Dob_m < 0 strictly negative across all k = 0, 1, 2, 3.

  Experiment 2: Exact 4D SU(2) vs. U(1) Heat-Kernel MK & Tomboulis IVT alpha*(beta)
    Exact 4D SU(2) character decimation (j = 0, 1/2, ..., 8; 17 irreps) verified
    against the exact Poisson-summed continuum Gaussian heat kernel and exact 2x2
    convolution identity to <1e-14, alongside exact 4D U(1) Villain/heat-kernel
    Fourier-mode decimation (n = -12..+12; 25 modes, verified to <1e-14).
    Maps beta_eff(k; alpha) across k = 0..10 under reflection-positive bond-moving
    power p(alpha) = 1 + 3*alpha in [1, 4], matches Tomboulis IVT alpha*(beta)
    against actual 4D lattice MC L=6->3 RG steps across
      SU(2): beta in {1.50, 1.90, 2.10, 2.30, 2.50}
      U(1):  beta in {0.60, 0.80, 1.05, 1.40, 1.80}
    and contrasts SU(2) (unconditionally confining for all alpha <= 1, alpha* in (0,1))
    against U(1) (crossing alpha_c^{U(1)} = 1 into the massless Coulomb phase above
    beta_c ~ 1.011).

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
RESULTS_DIR = REPO_DIR / "results"
FIGURES_DIR = REPO_DIR / "figures"

SQRT2 = math.sqrt(2.0)
INV_SQRT2 = 1.0 / SQRT2

C_EGZ = 0.8
EPS_SYNC_PURE = 1e-4
EPS_COAL = 0.05

# Exact ordered pairs (nu1, nu2) distinct from mu for 3D parallelogram loops
PARA_PAIRS: Dict[int, List[Tuple[int, int]]] = {
    mu: [(n1, n2) for n1 in range(4) if n1 != mu for n2 in range(4) if n2 != mu and n2 != n1]
    for mu in range(4)
}


# =============================================================================
# 1. EXACT SU(2) QUATERNION ALGEBRA & 4D LATTICE GEOMETRY (6-OP COLORING)
# =============================================================================

def q_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Vectorized Hamilton product a * b for SU(2) quaternions U = q0 I + i q.sigma."""
    out = np.empty_like(a)
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    out[..., 0] = a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3
    out[..., 1] = a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2
    out[..., 2] = a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1
    out[..., 3] = a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0
    return out


def q_mul_dag_b(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Vectorized Hamilton product a * b^dag."""
    out = np.empty_like(a)
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    out[..., 0] = a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3
    out[..., 1] = -a0 * b1 + a1 * b0 - a2 * b3 + a3 * b2
    out[..., 2] = -a0 * b2 + a1 * b3 + a2 * b0 - a3 * b1
    out[..., 3] = -a0 * b3 - a1 * b2 + a2 * b1 + a3 * b0
    return out


def q_mul_dag_a(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Vectorized Hamilton product a^dag * b."""
    out = np.empty_like(a)
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    out[..., 0] = a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3
    out[..., 1] = a0 * b1 - a1 * b0 - a2 * b3 + a3 * b2
    out[..., 2] = a0 * b2 + a1 * b3 - a2 * b0 - a3 * b1
    out[..., 3] = a0 * b3 - a1 * b2 + a2 * b1 - a3 * b0
    return out


def q_mul_dag_ab(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Vectorized Hamilton product a^dag * b^dag."""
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
    """Exact exponential map from canonical su(2) basis E_a = (i/sqrt(2)) sigma_a to S^3."""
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
    6-operator (plaquette + 1x2 rect + bent chair + 3D parallelogram) site colorings
    for a 4D L^4 periodic torus.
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

    # Exact conflict-free 6-op coloring per link direction mu:
    # Two parallel mu-links share a 6-op loop (or incremental staple cache slot) ONLY IF:
    #   |dx_mu| <= 1 and sum_{nu != mu} |dx_nu| <= 2.
    color_6op: List[List[np.ndarray]] = []
    for mu in range(4):
        other = [nu for nu in range(4) if nu != mu]
        xm = coords_all[:, mu]
        y1 = coords_all[:, other[0]]
        y2 = coords_all[:, other[1]]
        y3 = coords_all[:, other[2]]
        if L == 4:
            # 16 exact colors on L=4 (16 sites/batch):
            # (y1%2, y2%2, y3%2) separates +-e_i and +-e_i+-e_j;
            # parity bit separates +-e_mu and +-2e_i!
            par = (xm % 2) ^ (((y1 // 2) + (y2 // 2) + (y3 // 2)) % 2)
            col = (y1 % 2) + 2 * (y2 % 2) + 4 * (y3 % 2) + 8 * par
            n_c = 16
        elif L % 3 == 0:
            # Exact minimal 9-color 6-op linear code valid for ALL L divisible by 3 (L=3, 6, ...):
            # c1 = (y1 + y2 + y3) mod 3, c2 = (xm + y2 + 2*y3) mod 3 -> 9 colors (144 sites/batch on L=6!)
            c1 = (y1 + y2 + y3) % 3
            c2 = (xm + y2 + 2 * y3) % 3
            col = c1 + 3 * c2
            n_c = 9
        else:
            col = np.arange(V, dtype=np.int64)
            n_c = V
        batches = [np.where(col == c)[0] for c in range(n_c)]
        batches = [b for b in batches if len(b) > 0]
        color_6op.append(batches)

    return {
        "L": L,
        "V": V,
        "N_links": 4 * V,
        "N_plaqs": 6 * V,
        "fwd": fwd,
        "bwd": bwd,
        "color_idx": color_plaq,
        "color_6op": color_6op,
    }


def verify_6op_coloring(tbl: Dict[str, object]) -> None:
    """Assert ZERO 6-op loop conflicts AND ZERO incremental cache write collisions."""
    L = int(tbl["L"])
    if L < 3:
        return
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    for mu in range(4):
        other = [nu for nu in range(4) if nu != mu]
        seen = 0
        for batch in tbl["color_6op"][mu]:
            seen += len(batch)
            bset = set(int(s) for s in batch)
            for s in batch:
                s_int = int(s)
                conflicts = {int(fwd[mu, s_int]), int(bwd[mu, s_int])}
                for nu in other:
                    fp = int(fwd[nu, s_int])
                    bp = int(bwd[nu, s_int])
                    conflicts.update([
                        fp, bp,
                        int(fwd[nu, fp]), int(bwd[nu, bp]),
                        int(fwd[mu, fp]), int(bwd[mu, fp]),
                        int(fwd[mu, bp]), int(bwd[mu, bp]),
                    ])
                for i in range(3):
                    for j in range(i + 1, 3):
                        n1, n2 = other[i], other[j]
                        for fn1 in (fwd[n1], bwd[n1]):
                            p1 = int(fn1[s_int])
                            conflicts.add(int(fwd[n2, p1]))
                            conflicts.add(int(bwd[n2, p1]))
                conflicts.discard(s_int)
                if conflicts.intersection(bset):
                    raise AssertionError(f"6-op coloring conflict at L={L}, mu={mu}")
        assert seen == int(tbl["V"]), f"Missing sites in 6-op coloring at L={L}"


def su2_random_hot(M: int, V: int, rng: np.random.Generator) -> np.ndarray:
    """Haar-uniform SU(2) gauge configurations of shape (M, 4, V, 4)."""
    U = rng.standard_normal((M, 4, V, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    return U


def u1_random_hot(M: int, V: int, rng: np.random.Generator) -> np.ndarray:
    """Haar-uniform compact U(1) link angles in [-pi, pi) of shape (M, 4, V)."""
    return rng.uniform(-math.pi, math.pi, size=(M, 4, V))


# =============================================================================
# 2. FULL 6-OPERATOR + 2x2 WILSON LOOPS & FACTORED STAPLES (SU(2) AND U(1))
# =============================================================================

# --- SU(2) explicit loop sums (for FD verification & observables) ---

def su2_plaquettes(U: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """All 6*V plaquettes c_p = (1/2) Tr(U_p) with shape (..., 6*V)."""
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
    """All 12*V 1x2 planar rectangles (1/2) Tr(U_r) with shape (..., 12*V)."""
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


def su2_chairs(U: np.ndarray, fwd: np.ndarray, bwd: np.ndarray) -> np.ndarray:
    """
    All 48*V distinct unoriented 6-link bent chair loops (1/2) Tr(U_ch).
    Each chair has unique hinge (x, alpha) and two orthogonal flaps (s_b*beta, s_g*gamma)
    with beta < gamma, s_b, s_g in {+1, -1}:
      loop = V_{alpha, beta}^{(s_b)dag}(x) * V_{alpha, gamma}^{(s_g)}(x).
    """
    chs = []
    for alpha in range(4):
        fa = fwd[alpha]
        other = [d for d in range(4) if d != alpha]
        # Build the 2 directional plaquette staples (x+alpha -> x) for each transverse axis
        st: Dict[Tuple[int, int], np.ndarray] = {}
        for d in other:
            fd = fwd[d]
            bd = bwd[d]
            bd_fa = bwd[d, fa]
            st[(d, 1)] = q_mul_dag_b(q_mul_dag_b(U[..., d, fa, :], U[..., alpha, fd, :]), U[..., d, :, :])
            st[(d, -1)] = q_mul(q_mul_dag_ab(U[..., d, bd_fa, :], U[..., alpha, bd, :]), U[..., d, bd, :])
        for i in range(3):
            for j in range(i + 1, 3):
                b_dir, g_dir = other[i], other[j]
                for sb in (1, -1):
                    for sg in (1, -1):
                        # V_b^dag goes x -> x+alpha; V_g goes x+alpha -> x
                        chs.append(q_mul_dag_a(st[(b_dir, sb)], st[(g_dir, sg)])[..., 0])
    return np.concatenate(chs, axis=-1)


def su2_parallelograms(U: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """
    All 16*V distinct unoriented 6-link 3D parallelogram (twisted-chair / 3-cube Petrie) loops.
    For each of the 4 3-cubes (a < b < c) at site x, there are 4 distinct Petrie polygons.
    """
    ps = []
    triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    for a, b, c in triples:
        fa = fwd[a]
        fb = fwd[b]
        fc = fwd[c]
        fab = fwd[b, fa]
        fac = fwd[c, fa]
        fbc = fwd[c, fb]
        # 1: (+a, +b, +c, -a, -b, -c) starting at x
        p1 = q_mul(
            q_mul(q_mul(U[..., a, :, :], U[..., b, fa, :]), U[..., c, fab, :]),
            q_mul(q_mul_dag_ab(U[..., a, fbc, :], U[..., b, fc, :]), q_dag(U[..., c, :, :])),
        )
        # 2: (+b, +a, +c, -b, -a, -c) starting at x
        p2 = q_mul(
            q_mul(q_mul(U[..., b, :, :], U[..., a, fb, :]), U[..., c, fab, :]),
            q_mul(q_mul_dag_ab(U[..., b, fac, :], U[..., a, fc, :]), q_dag(U[..., c, :, :])),
        )
        # 3: starting at x+a: (+b, -a, +c, -b, +a, -c)
        p3 = q_mul(
            q_mul(q_mul_dag_b(U[..., b, fa, :], U[..., a, fb, :]), U[..., c, fb, :]),
            q_mul(q_mul_dag_a(U[..., b, fc, :], U[..., a, fc, :]), q_dag(U[..., c, fa, :])),
        )
        # 4: starting at x+b: (-b, +a, +c, +b, -a, -c)
        p4 = q_mul(
            q_mul(q_mul_dag_a(U[..., b, :, :], U[..., a, :, :]), U[..., c, fa, :]),
            q_mul(q_mul_dag_b(U[..., b, fac, :], U[..., a, fbc, :]), q_dag(U[..., c, fb, :])),
        )
        ps.extend([p1[..., 0], p2[..., 0], p3[..., 0], p4[..., 0]])
    return np.concatenate(ps, axis=-1)


def su2_loops_2x2(U: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """All 6*V planar 2x2 Wilson loops (L=8) for un-fitted residual audit."""
    L2 = su2_double_links(U, fwd)
    ws = []
    for mu in range(4):
        f2mu = fwd[mu, fwd[mu]]
        for nu in range(mu + 1, 4):
            f2nu = fwd[nu, fwd[nu]]
            w = q_mul(
                q_mul(L2[..., mu, :, :], L2[..., nu, f2mu, :]),
                q_mul_dag_ab(L2[..., mu, f2nu, :], L2[..., nu, :, :]),
            )
            ws.append(w[..., 0])
    return np.concatenate(ws, axis=-1)


def su2_total_action_6op(U: np.ndarray, betas: Tuple[float, ...], fwd: np.ndarray, bwd: np.ndarray) -> np.ndarray:
    """Exact total 6-operator SU(2) action S[U] = -sum_{i=1}^6 beta_i O_i[U]."""
    b1, b2, b3, b4, b5, b6 = betas
    cp = su2_plaquettes(U, fwd)
    S = -b1 * np.sum(cp, axis=-1)
    if abs(b2) > 0.0:
        S = S - b2 * np.sum((4.0 * cp * cp - 1.0) / 3.0, axis=-1)
    if abs(b3) > 0.0:
        S = S - b3 * np.sum(2.0 * cp * cp * cp - cp, axis=-1)
    if abs(b4) > 0.0:
        S = S - b4 * np.sum(su2_rectangles(U, fwd), axis=-1)
    if abs(b5) > 0.0:
        S = S - b5 * np.sum(su2_chairs(U, fwd, bwd), axis=-1)
    if abs(b6) > 0.0:
        S = S - b6 * np.sum(su2_parallelograms(U, fwd), axis=-1)
    return S


# --- SU(2) factored caches & fast staples ---

def su2_double_links(U: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """Length-2 straight links L2_mu(x) = U_mu(x) U_mu(x+mu)."""
    L2 = np.empty_like(U)
    for mu in range(4):
        L2[..., mu, :, :] = q_mul(U[..., mu, :, :], U[..., mu, fwd[mu], :])
    return L2


def su2_build_plaq_staple_cache(
    U: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Precompute directional forward/backward plaquette staples (paths x+mu -> x):
      Vf[..., mu, nu, x, :] = V_{mu,nu}^{(+)}(x)
      Vb[..., mu, nu, x, :] = V_{mu,nu}^{(-)}(x)
    with zeros on diagonal mu == nu.
    """
    V = U.shape[-2]
    Vf = np.zeros(U.shape[:-3] + (4, 4, V, 4), dtype=np.float64)
    Vb = np.zeros_like(Vf)
    for mu in range(4):
        fmu = fwd[mu]
        for nu in range(4):
            if nu == mu:
                continue
            fnu = fwd[nu]
            bnu = bwd[nu]
            bnu_fmu = bwd[nu, fmu]
            Vf[..., mu, nu, :, :] = q_mul_dag_b(
                q_mul_dag_b(U[..., nu, fmu, :], U[..., mu, fnu, :]),
                U[..., nu, :, :],
            )
            Vb[..., mu, nu, :, :] = q_mul(
                q_mul_dag_ab(U[..., nu, bnu_fmu, :], U[..., mu, bnu, :]),
                U[..., nu, bnu, :],
            )
    return Vf, Vb


def su2_update_plaq_staple_cache(
    U: np.ndarray,
    Vf: np.ndarray,
    Vb: np.ndarray,
    mu: int,
    sites: np.ndarray,
    fwd: np.ndarray,
    bwd: np.ndarray,
) -> None:
    """Exact O(1)-per-link incremental update of (Vf, Vb) after updating U[:, mu, sites, :]."""
    fmu = fwd[mu, sites]
    for nu in range(4):
        if nu == mu:
            continue
        # 1) Plaquette (s, mu, nu) affects:
        #    Vb[mu, nu] at s + nu, Vf[nu, mu] at s, Vb[nu, mu] at s + mu
        fnu = fwd[nu, sites]
        fmu_fnu = fwd[nu, fmu]
        # Vb[mu, nu, s+nu] = U_nu^dag(s+mu) U_mu^dag(s) U_nu(s)
        Vb[:, mu, nu, fnu, :] = q_mul(
            q_mul_dag_ab(U[:, nu, fmu, :], U[:, mu, sites, :]),
            U[:, nu, sites, :],
        )
        # Vf[nu, mu, s] = U_mu(s+nu) U_nu^dag(s+mu) U_mu^dag(s)
        Vf[:, nu, mu, sites, :] = q_mul_dag_b(
            q_mul_dag_b(U[:, mu, fnu, :], U[:, nu, fmu, :]),
            U[:, mu, sites, :],
        )
        # Vb[nu, mu, s+mu] = U_mu^dag(s+nu) U_nu^dag(s) U_mu(s)
        Vb[:, nu, mu, fmu, :] = q_mul(
            q_mul_dag_ab(U[:, mu, fnu, :], U[:, nu, sites, :]),
            U[:, mu, sites, :],
        )

        # 2) Plaquette (s - nu, mu, nu) affects:
        #    Vf[mu, nu] at s - nu, Vf[nu, mu] at s - nu, Vb[nu, mu] at s + mu - nu
        bnu = bwd[nu, sites]
        fmu_bnu = bwd[nu, fmu]
        # Vf[mu, nu, s-nu] = U_nu(s+mu-nu) U_mu^dag(s) U_nu^dag(s-nu)
        Vf[:, mu, nu, bnu, :] = q_mul_dag_b(
            q_mul_dag_b(U[:, nu, fmu_bnu, :], U[:, mu, sites, :]),
            U[:, nu, bnu, :],
        )
        # Vf[nu, mu, s-nu] = U_mu(s) U_nu^dag(s+mu-nu) U_mu^dag(s-nu)
        Vf[:, nu, mu, bnu, :] = q_mul_dag_b(
            q_mul_dag_b(U[:, mu, sites, :], U[:, nu, fmu_bnu, :]),
            U[:, mu, bnu, :],
        )
        # Vb[nu, mu, s+mu-nu] = U_mu^dag(s) U_nu^dag(s-nu) U_mu(s-nu)
        Vb[:, nu, mu, fmu_bnu, :] = q_mul(
            q_mul_dag_ab(U[:, mu, sites, :], U[:, nu, bnu, :]),
            U[:, mu, bnu, :],
        )


def su2_plaq_staples_6_from_cache(
    Vf: np.ndarray, Vb: np.ndarray, mu: int, sites: np.ndarray
) -> np.ndarray:
    """Gather the 6 plaquette staples for link (sites, mu) from cache."""
    out = np.empty(Vf.shape[:-4] + (6, len(sites), 4), dtype=np.float64)
    idx = 0
    for nu in range(4):
        if nu == mu:
            continue
        out[..., idx, :, :] = Vf[..., mu, nu, sites, :]
        idx += 1
        out[..., idx, :, :] = Vb[..., mu, nu, sites, :]
        idx += 1
    return out


def su2_rect_staple_sum_18_fast(
    U: np.ndarray, L2: np.ndarray, mu: int, sites: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> np.ndarray:
    """Factored sum of all 18 1x2-rectangle staples (paths x+mu -> x)."""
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

        r3 = q_mul_dag_b(q_mul_dag_b(U[..., nu, f2mu, :], L2[..., mu, fnu, :]), U[..., nu, sites, :])
        r4 = q_mul(q_mul_dag_ab(U[..., nu, f2mu_bnu, :], L2[..., mu, bnu, :]), U[..., nu, bnu, :])
        sum_fwd_in += r3 + r4

        r5 = q_mul_dag_b(q_mul_dag_b(U[..., nu, fmu, :], L2[..., mu, bmu_fnu, :]), U[..., nu, bmu, :])
        r6 = q_mul(q_mul_dag_ab(U[..., nu, fmu_bnu, :], L2[..., mu, bmu_bnu, :]), U[..., nu, bmu_bnu, :])
        sum_bwd_in += r5 + r6

    return sum_short + q_mul(U[..., mu, fmu, :], sum_fwd_in) + q_mul(sum_bwd_in, U[..., mu, bmu, :])


def su2_chair_staple_sum_72_fast(
    U: np.ndarray,
    Vf: np.ndarray,
    Vb: np.ndarray,
    mu: int,
    sites: np.ndarray,
    fwd: np.ndarray,
    bwd: np.ndarray,
) -> np.ndarray:
    """
    Factored exact sum of ALL 72 bent-chair staples (paths x+mu -> x) in 18 products!
      Case A (24 chairs): l is one of the two parallel hinge-direction edges.
      Case B (48 chairs): l is one of the four transverse flap edges.
    """
    fmu = fwd[mu, sites]
    W = np.zeros(U.shape[:-3] + (len(sites), 4), dtype=np.float64)

    for d in range(4):
        if d == mu:
            continue
        fd = fwd[d, sites]
        bd = bwd[d, sites]
        fmu_bd = bwd[d, fmu]

        # H_{mu, d}(y) = sum_{g not in {mu, d}} (Vf[mu, g, y] + Vb[mu, g, y])
        other_g = [g for g in range(4) if g != mu and g != d]
        g0, g1 = other_g[0], other_g[1]

        # Case A1: hinge at y = x - d
        H_mu_bd = (
            Vf[..., mu, g0, bd, :] + Vb[..., mu, g0, bd, :]
            + Vf[..., mu, g1, bd, :] + Vb[..., mu, g1, bd, :]
        )
        W += q_mul(q_mul_dag_a(U[..., d, fmu_bd, :], H_mu_bd), U[..., d, bd, :])

        # Case A2: hinge at y = x + d
        H_mu_fd = (
            Vf[..., mu, g0, fd, :] + Vb[..., mu, g0, fd, :]
            + Vf[..., mu, g1, fd, :] + Vb[..., mu, g1, fd, :]
        )
        W += q_mul_dag_b(q_mul(U[..., d, fmu, :], H_mu_fd), U[..., d, sites, :])

        # Case B: hinge along direction d != mu, using H_{d, mu}(y)
        # B1: hinge (x, d): U_d(x+mu) U_mu^dag(x+d) H_{d,mu}(x)
        H_d_s = (
            Vf[..., d, g0, sites, :] + Vb[..., d, g0, sites, :]
            + Vf[..., d, g1, sites, :] + Vb[..., d, g1, sites, :]
        )
        W += q_mul(q_mul_dag_b(U[..., d, fmu, :], U[..., mu, fd, :]), H_d_s)

        # B2: hinge (x-d, d): U_d^dag(x+mu-d) U_mu^dag(x-d) H_{d,mu}^dag(x-d)
        H_d_bd = (
            Vf[..., d, g0, bd, :] + Vb[..., d, g0, bd, :]
            + Vf[..., d, g1, bd, :] + Vb[..., d, g1, bd, :]
        )
        W += q_mul_dag_b(q_mul_dag_ab(U[..., d, fmu_bd, :], U[..., mu, bd, :]), H_d_bd)

        # B3: hinge (x+mu, d): H_{d,mu}^dag(x+mu) U_mu^dag(x+d) U_d^dag(x)
        H_d_fmu = (
            Vf[..., d, g0, fmu, :] + Vb[..., d, g0, fmu, :]
            + Vf[..., d, g1, fmu, :] + Vb[..., d, g1, fmu, :]
        )
        W += q_mul_dag_b(q_mul_dag_ab(H_d_fmu, U[..., mu, fd, :]), U[..., d, sites, :])

        # B4: hinge (x+mu-d, d): H_{d,mu}(x+mu-d) U_mu^dag(x-d) U_d(x-d)
        H_d_fmu_bd = (
            Vf[..., d, g0, fmu_bd, :] + Vb[..., d, g0, fmu_bd, :]
            + Vf[..., d, g1, fmu_bd, :] + Vb[..., d, g1, fmu_bd, :]
        )
        W += q_mul(q_mul_dag_b(H_d_fmu_bd, U[..., mu, bd, :]), U[..., d, bd, :])

    return W


def su2_para_staple_sum_24_fast(
    U: np.ndarray, mu: int, sites: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> np.ndarray:
    """Exact sum of ALL 24 3D-parallelogram (twisted-chair) staples (paths x+mu -> x)."""
    fmu = fwd[mu, sites]
    W = np.zeros(U.shape[:-3] + (len(sites), 4), dtype=np.float64)

    for n1, n2 in PARA_PAIRS[mu]:
        # 4 sign combinations (s1, s2) in {+1, -1}^2
        # Step 1 from fmu along s1*n1 -> p1; Step 2 along s2*n2 -> p2;
        # Step 3 -mu -> p3 = sites + s1*n1 + s2*n2;
        # Step 4 -s1*n1 -> p4 = sites + s2*n2; Step 5 -s2*n2 -> sites.
        for s1 in (1, -1):
            if s1 == 1:
                p1 = fwd[n1, fmu]
                u1 = U[..., n1, fmu, :]
                s_n1 = fwd[n1, sites]
            else:
                p1 = bwd[n1, fmu]
                u1 = q_dag(U[..., n1, p1, :])
                s_n1 = bwd[n1, sites]

            for s2 in (1, -1):
                if s2 == 1:
                    u2 = U[..., n2, p1, :]
                    p3 = fwd[n2, s_n1]
                    p4 = fwd[n2, sites]
                    u5 = q_dag(U[..., n2, sites, :])
                else:
                    p2 = bwd[n2, p1]
                    u2 = q_dag(U[..., n2, p2, :])
                    p3 = bwd[n2, s_n1]
                    p4 = bwd[n2, sites]
                    u5 = U[..., n2, p4, :]

                u4 = q_dag(U[..., n1, p4, :]) if s1 == 1 else U[..., n1, p3, :]
                # Path: u1 * u2 * U_mu^dag(p3) * u4 * u5
                W += q_mul(q_mul(q_mul_dag_b(q_mul(u1, u2), U[..., mu, p3, :]), u4), u5)

    return W


def su2_2x2_staple_sum_12_fast(
    U: np.ndarray, L2: np.ndarray, mu: int, sites: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> np.ndarray:
    """Factored sum of all 12 planar 2x2 Wilson-loop staples (L=8, paths x+mu -> x)."""
    fmu = fwd[mu, sites]
    f2mu = fwd[mu, fmu]
    bmu = bwd[mu, sites]
    sum_fwd_in = np.zeros(U.shape[:-3] + (len(sites), 4), dtype=np.float64)
    sum_bwd_in = np.zeros_like(sum_fwd_in)
    for nu in range(4):
        if nu == mu:
            continue
        f2nu = fwd[nu, fwd[nu, sites]]
        b2nu = bwd[nu, bwd[nu, sites]]
        f2mu_b2nu = bwd[nu, bwd[nu, f2mu]]
        bmu_f2nu = fwd[nu, fwd[nu, bmu]]
        bmu_b2nu = bwd[nu, bwd[nu, bmu]]
        fmu_b2nu = bwd[nu, bwd[nu, fmu]]

        # 1st half of bottom edge: U_mu(x+mu) * [L2_nu(x+2mu) L2_mu^dag(x+2nu) L2_nu^dag(x) + bwd]
        t1 = q_mul_dag_b(q_mul_dag_b(L2[..., nu, f2mu, :], L2[..., mu, f2nu, :]), L2[..., nu, sites, :])
        t2 = q_mul(q_mul_dag_ab(L2[..., nu, f2mu_b2nu, :], L2[..., mu, b2nu, :]), L2[..., nu, b2nu, :])
        sum_fwd_in += t1 + t2

        # 2nd half of bottom edge: [L2_nu(x+mu) L2_mu^dag(x-mu+2nu) L2_nu^dag(x-mu) + bwd] * U_mu(x-mu)
        t3 = q_mul_dag_b(q_mul_dag_b(L2[..., nu, fmu, :], L2[..., mu, bmu_f2nu, :]), L2[..., nu, bmu, :])
        t4 = q_mul(q_mul_dag_ab(L2[..., nu, fmu_b2nu, :], L2[..., mu, bmu_b2nu, :]), L2[..., nu, bmu_b2nu, :])
        sum_bwd_in += t3 + t4

    return q_mul(U[..., mu, fmu, :], sum_fwd_in) + q_mul(sum_bwd_in, U[..., mu, bmu, :])


# --- Compact U(1) complex-number Z = exp(i*th) 6-op loops & factored staples ---

def u1_plaquettes(th: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    """All 6*V U(1) plaquettes cos(th_p)."""
    ps = []
    for mu in range(4):
        fmu = fwd[mu]
        for nu in range(mu + 1, 4):
            fnu = fwd[nu]
            tp = th[..., mu, :] + th[..., nu, fmu] - th[..., mu, fnu] - th[..., nu, :]
            ps.append(np.cos(tp))
    return np.concatenate(ps, axis=-1)


def u1_total_action_6op(th: np.ndarray, betas: Tuple[float, ...], fwd: np.ndarray, bwd: np.ndarray) -> np.ndarray:
    """Exact total 6-operator compact U(1) action S[th] = -sum_{i=1}^6 beta_i O_i[th]."""
    b1, b2, b3, b4, b5, b6 = betas
    Z = np.exp(1j * th)
    # 1x1 plaquettes (6*V)
    zp_list = []
    for mu in range(4):
        fmu = fwd[mu]
        for nu in range(mu + 1, 4):
            fnu = fwd[nu]
            zp_list.append(Z[..., mu, :] * Z[..., nu, fmu] * np.conj(Z[..., mu, fnu] * Z[..., nu, :]))
    zp = np.concatenate(zp_list, axis=-1)
    S = -b1 * np.sum(zp.real, axis=-1)
    if abs(b2) > 0.0:
        S = S - b2 * np.sum((zp * zp).real, axis=-1)
    if abs(b3) > 0.0:
        S = S - b3 * np.sum((zp * zp * zp).real, axis=-1)
    if abs(b4) > 0.0:
        rs = []
        for mu in range(4):
            fmu = fwd[mu]
            f2mu = fwd[mu, fmu]
            for nu in range(4):
                if nu == mu:
                    continue
                fnu = fwd[nu]
                fmu_fnu = fwd[nu, fmu]
                z_r = (
                    Z[..., mu, :] * Z[..., mu, fmu] * Z[..., nu, f2mu]
                    * np.conj(Z[..., mu, fmu_fnu] * Z[..., mu, fnu] * Z[..., nu, :])
                )
                rs.append(z_r.real)
        S = S - b4 * np.sum(np.concatenate(rs, axis=-1), axis=-1)
    if abs(b5) > 0.0:
        Vf, Vb = u1_build_plaq_staple_cache(Z, fwd, bwd)
        chs = []
        for alpha in range(4):
            other = [d for d in range(4) if d != alpha]
            for i in range(3):
                for j in range(i + 1, 3):
                    b_dir, g_dir = other[i], other[j]
                    for vb in (Vf[..., alpha, b_dir, :], Vb[..., alpha, b_dir, :]):
                        for vg in (Vf[..., alpha, g_dir, :], Vb[..., alpha, g_dir, :]):
                            chs.append((np.conj(vb) * vg).real)
        S = S - b5 * np.sum(np.concatenate(chs, axis=-1), axis=-1)
    if abs(b6) > 0.0:
        ps = []
        for a, b, c in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
            fa, fb, fc = fwd[a], fwd[b], fwd[c]
            fab, fac, fbc = fwd[b, fa], fwd[c, fa], fwd[c, fb]
            p1 = Z[..., a, :] * Z[..., b, fa] * Z[..., c, fab] * np.conj(Z[..., a, fbc] * Z[..., b, fc] * Z[..., c, :])
            p2 = Z[..., b, :] * Z[..., a, fb] * Z[..., c, fab] * np.conj(Z[..., b, fac] * Z[..., a, fc] * Z[..., c, :])
            p3 = Z[..., b, fa] * np.conj(Z[..., a, fb]) * Z[..., c, fb] * np.conj(Z[..., b, fc]) * Z[..., a, fc] * np.conj(Z[..., c, fa])
            p4 = np.conj(Z[..., b, :]) * Z[..., a, :] * Z[..., c, fa] * Z[..., b, fac] * np.conj(Z[..., a, fbc] * Z[..., c, fb])
            ps.extend([p1.real, p2.real, p3.real, p4.real])
        S = S - b6 * np.sum(np.concatenate(ps, axis=-1), axis=-1)
    return S


def u1_double_links(Z: np.ndarray, fwd: np.ndarray) -> np.ndarray:
    L2 = np.empty_like(Z)
    for mu in range(4):
        L2[..., mu, :] = Z[..., mu, :] * Z[..., mu, fwd[mu]]
    return L2


def u1_build_plaq_staple_cache(
    Z: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> Tuple[np.ndarray, np.ndarray]:
    V = Z.shape[-1]
    Vf = np.zeros(Z.shape[:-2] + (4, 4, V), dtype=np.complex128)
    Vb = np.zeros_like(Vf)
    for mu in range(4):
        fmu = fwd[mu]
        for nu in range(4):
            if nu == mu:
                continue
            fnu = fwd[nu]
            bnu = bwd[nu]
            bnu_fmu = bwd[nu, fmu]
            Vf[..., mu, nu, :] = Z[..., nu, fmu] * np.conj(Z[..., mu, fnu] * Z[..., nu, :])
            Vb[..., mu, nu, :] = np.conj(Z[..., nu, bnu_fmu] * Z[..., mu, bnu]) * Z[..., nu, bnu]
    return Vf, Vb


def u1_update_plaq_staple_cache(
    Z: np.ndarray,
    Vf: np.ndarray,
    Vb: np.ndarray,
    mu: int,
    sites: np.ndarray,
    fwd: np.ndarray,
    bwd: np.ndarray,
) -> None:
    fmu = fwd[mu, sites]
    for nu in range(4):
        if nu == mu:
            continue
        fnu = fwd[nu, sites]
        bnu = bwd[nu, sites]
        fmu_bnu = bwd[nu, fmu]
        Vb[:, mu, nu, fnu] = np.conj(Z[:, nu, fmu] * Z[:, mu, sites]) * Z[:, nu, sites]
        Vf[:, nu, mu, sites] = Z[:, mu, fnu] * np.conj(Z[:, nu, fmu] * Z[:, mu, sites])
        Vb[:, nu, mu, fmu] = np.conj(Z[:, mu, fnu] * Z[:, nu, sites]) * Z[:, mu, sites]
        Vf[:, mu, nu, bnu] = Z[:, nu, fmu_bnu] * np.conj(Z[:, mu, sites] * Z[:, nu, bnu])
        Vf[:, nu, mu, bnu] = Z[:, mu, sites] * np.conj(Z[:, nu, fmu_bnu] * Z[:, mu, bnu])
        Vb[:, nu, mu, fmu_bnu] = np.conj(Z[:, mu, sites] * Z[:, nu, bnu]) * Z[:, mu, bnu]


def u1_plaq_staples_6_from_cache(
    Vf: np.ndarray, Vb: np.ndarray, mu: int, sites: np.ndarray
) -> np.ndarray:
    out = np.empty(Vf.shape[:-3] + (6, len(sites)), dtype=np.complex128)
    idx = 0
    for nu in range(4):
        if nu == mu:
            continue
        out[..., idx, :] = Vf[..., mu, nu, sites]
        idx += 1
        out[..., idx, :] = Vb[..., mu, nu, sites]
        idx += 1
    return out


def u1_rect_staple_sum_18_fast(
    Z: np.ndarray, L2: np.ndarray, mu: int, sites: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> np.ndarray:
    fmu = fwd[mu, sites]
    f2mu = fwd[mu, fmu]
    bmu = bwd[mu, sites]
    s_short = np.zeros(Z.shape[:-2] + (len(sites),), dtype=np.complex128)
    s_fwd = np.zeros_like(s_short)
    s_bwd = np.zeros_like(s_short)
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

        s_short += L2[..., nu, fmu] * np.conj(Z[..., mu, f2nu] * L2[..., nu, sites])
        s_short += np.conj(L2[..., nu, fmu_b2nu] * Z[..., mu, b2nu]) * L2[..., nu, b2nu]
        s_fwd += Z[..., nu, f2mu] * np.conj(L2[..., mu, fnu] * Z[..., nu, sites])
        s_fwd += np.conj(Z[..., nu, f2mu_bnu] * L2[..., mu, bnu]) * Z[..., nu, bnu]
        s_bwd += Z[..., nu, fmu] * np.conj(L2[..., mu, bmu_fnu] * Z[..., nu, bmu])
        s_bwd += np.conj(Z[..., nu, fmu_bnu] * L2[..., mu, bmu_bnu]) * Z[..., nu, bmu_bnu]
    return s_short + Z[..., mu, fmu] * s_fwd + s_bwd * Z[..., mu, bmu]


def u1_chair_staple_sum_72_fast(
    Z: np.ndarray,
    Vf: np.ndarray,
    Vb: np.ndarray,
    mu: int,
    sites: np.ndarray,
    fwd: np.ndarray,
    bwd: np.ndarray,
) -> np.ndarray:
    fmu = fwd[mu, sites]
    W = np.zeros(Z.shape[:-2] + (len(sites),), dtype=np.complex128)
    for d in range(4):
        if d == mu:
            continue
        fd = fwd[d, sites]
        bd = bwd[d, sites]
        fmu_bd = bwd[d, fmu]
        g0, g1 = [g for g in range(4) if g != mu and g != d]

        H_mu_bd = Vf[..., mu, g0, bd] + Vb[..., mu, g0, bd] + Vf[..., mu, g1, bd] + Vb[..., mu, g1, bd]
        H_mu_fd = Vf[..., mu, g0, fd] + Vb[..., mu, g0, fd] + Vf[..., mu, g1, fd] + Vb[..., mu, g1, fd]
        W += np.conj(Z[..., d, fmu_bd]) * H_mu_bd * Z[..., d, bd]
        W += Z[..., d, fmu] * H_mu_fd * np.conj(Z[..., d, sites])

        H_d_s = Vf[..., d, g0, sites] + Vb[..., d, g0, sites] + Vf[..., d, g1, sites] + Vb[..., d, g1, sites]
        H_d_bd = Vf[..., d, g0, bd] + Vb[..., d, g0, bd] + Vf[..., d, g1, bd] + Vb[..., d, g1, bd]
        H_d_fmu = Vf[..., d, g0, fmu] + Vb[..., d, g0, fmu] + Vf[..., d, g1, fmu] + Vb[..., d, g1, fmu]
        H_d_fmu_bd = Vf[..., d, g0, fmu_bd] + Vb[..., d, g0, fmu_bd] + Vf[..., d, g1, fmu_bd] + Vb[..., d, g1, fmu_bd]

        W += Z[..., d, fmu] * np.conj(Z[..., mu, fd]) * H_d_s
        W += np.conj(Z[..., d, fmu_bd] * Z[..., mu, bd] * H_d_bd)
        W += np.conj(H_d_fmu * Z[..., mu, fd] * Z[..., d, sites])
        W += H_d_fmu_bd * np.conj(Z[..., mu, bd]) * Z[..., d, bd]
    return W


def u1_para_staple_sum_24_fast(
    Z: np.ndarray, mu: int, sites: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> np.ndarray:
    fmu = fwd[mu, sites]
    W = np.zeros(Z.shape[:-2] + (len(sites),), dtype=np.complex128)
    for n1, n2 in PARA_PAIRS[mu]:
        for s1 in (1, -1):
            if s1 == 1:
                p1 = fwd[n1, fmu]
                z1 = Z[..., n1, fmu]
                s_n1 = fwd[n1, sites]
            else:
                p1 = bwd[n1, fmu]
                z1 = np.conj(Z[..., n1, p1])
                s_n1 = bwd[n1, sites]
            for s2 in (1, -1):
                if s2 == 1:
                    z2 = Z[..., n2, p1]
                    p3 = fwd[n2, s_n1]
                    p4 = fwd[n2, sites]
                    z5 = np.conj(Z[..., n2, sites])
                else:
                    p2 = bwd[n2, p1]
                    z2 = np.conj(Z[..., n2, p2])
                    p3 = bwd[n2, s_n1]
                    p4 = bwd[n2, sites]
                    z5 = Z[..., n2, p4]
                z4 = np.conj(Z[..., n1, p4]) if s1 == 1 else Z[..., n1, p3]
                W += z1 * z2 * np.conj(Z[..., mu, p3]) * z4 * z5
    return W


def u1_2x2_staple_sum_12_fast(
    Z: np.ndarray, L2: np.ndarray, mu: int, sites: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> np.ndarray:
    fmu = fwd[mu, sites]
    f2mu = fwd[mu, fmu]
    bmu = bwd[mu, sites]
    s_fwd = np.zeros(Z.shape[:-2] + (len(sites),), dtype=np.complex128)
    s_bwd = np.zeros_like(s_fwd)
    for nu in range(4):
        if nu == mu:
            continue
        f2nu = fwd[nu, fwd[nu, sites]]
        b2nu = bwd[nu, bwd[nu, sites]]
        f2mu_b2nu = bwd[nu, bwd[nu, f2mu]]
        bmu_f2nu = fwd[nu, fwd[nu, bmu]]
        bmu_b2nu = bwd[nu, bwd[nu, bmu]]
        fmu_b2nu = bwd[nu, bwd[nu, fmu]]

        s_fwd += L2[..., nu, f2mu] * np.conj(L2[..., mu, f2nu] * L2[..., nu, sites])
        s_fwd += np.conj(L2[..., nu, f2mu_b2nu] * L2[..., mu, b2nu]) * L2[..., nu, b2nu]
        s_bwd += L2[..., nu, fmu] * np.conj(L2[..., mu, bmu_f2nu] * L2[..., nu, bmu])
        s_bwd += np.conj(L2[..., nu, fmu_b2nu] * L2[..., mu, bmu_b2nu]) * L2[..., nu, bmu_b2nu]
    return Z[..., mu, fmu] * s_fwd + s_bwd * Z[..., mu, bmu]


# =============================================================================
# 3. EXACT 6-OPERATOR SCHWINGER-DYSON SOLVERS (SU(2) AND U(1)) + L=8 AUDIT
# =============================================================================

SU2_TREE_WEIGHTS = np.array([1.0, 8.0 / 3.0, 5.0, 8.0, 16.0, 8.0], dtype=np.float64)
U1_TREE_WEIGHTS = np.array([1.0, 4.0, 9.0, 8.0, 16.0, 8.0], dtype=np.float64)


def su2_6op_schwinger_dyson(
    U: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> Dict[str, object]:
    """
    Exact 6-operator Schwinger-Dyson solver on 4D SU(2) ensemble U of shape (M, 4, V, 4).
    Also reports 1-op and 3-op sub-basis fits AND un-fitted L=8 2x2 loop SD residual!
    """
    M_cfg = U.shape[0]
    V = U.shape[2]
    all_sites = np.arange(V, dtype=np.int64)
    Vf, Vb = su2_build_plaq_staple_cache(U, fwd, bwd)
    L2 = su2_double_links(U, fwd)

    M_per = np.zeros((M_cfg, 6, 6), dtype=np.float64)
    b_per = np.zeros((M_cfg, 6), dtype=np.float64)
    c22_per = np.zeros((M_cfg, 6), dtype=np.float64)
    r22_per = np.zeros(M_cfg, dtype=np.float64)
    d22_sq_acc = 0.0

    for mu in range(4):
        u_mu = U[:, mu, :, :]
        Vp = su2_plaq_staples_6_from_cache(Vf, Vb, mu, all_sites)
        Mp = q_mul(Vp, u_mu[:, None, :, :])
        cp = Mp[..., 0]
        mp = Mp[..., 1:]

        g1 = -INV_SQRT2 * np.sum(mp, axis=1)
        d1 = -1.5 * np.sum(cp, axis=1)

        g2 = -(8.0 / 3.0) * INV_SQRT2 * np.sum(cp[..., None] * mp, axis=1)
        d2 = -4.0 * np.sum((4.0 * cp * cp - 1.0) / 3.0, axis=1)

        g3 = -INV_SQRT2 * np.sum((6.0 * cp * cp - 1.0)[..., None] * mp, axis=1)
        d3 = -7.5 * np.sum(2.0 * cp * cp * cp - cp, axis=1)

        M4 = q_mul(su2_rect_staple_sum_18_fast(U, L2, mu, all_sites, fwd, bwd), u_mu)
        g4 = -INV_SQRT2 * M4[..., 1:]
        d4 = -1.5 * M4[..., 0]

        M5 = q_mul(su2_chair_staple_sum_72_fast(U, Vf, Vb, mu, all_sites, fwd, bwd), u_mu)
        g5 = -INV_SQRT2 * M5[..., 1:]
        d5 = -1.5 * M5[..., 0]

        M6 = q_mul(su2_para_staple_sum_24_fast(U, mu, all_sites, fwd, bwd), u_mu)
        g6 = -INV_SQRT2 * M6[..., 1:]
        d6 = -1.5 * M6[..., 0]

        M22 = q_mul(su2_2x2_staple_sum_12_fast(U, L2, mu, all_sites, fwd, bwd), u_mu)
        g22 = -INV_SQRT2 * M22[..., 1:]
        d22 = -1.5 * M22[..., 0]
        d22_sq_acc += float(np.mean(d22 * d22))

        gs = [g1, g2, g3, g4, g5, g6]
        ds = [d1, d2, d3, d4, d5, d6]
        for i in range(6):
            b_per[:, i] += -np.mean(ds[i], axis=-1)
            c22_per[:, i] += np.mean(np.sum(g22 * gs[i], axis=-1), axis=-1)
            for j in range(i, 6):
                val = np.mean(np.sum(gs[i] * gs[j], axis=-1), axis=-1)
                M_per[:, i, j] += val
                if j != i:
                    M_per[:, j, i] += val
        r22_per += -np.mean(d22, axis=-1)

    M_per /= 4.0
    b_per /= 4.0
    c22_per /= 4.0
    r22_per /= 4.0
    d22_rms = math.sqrt(max(d22_sq_acc / 4.0, 1e-12))

    M_mean = np.mean(M_per, axis=0)
    b_mean = np.mean(b_per, axis=0)
    eigs = np.linalg.eigvalsh(M_mean)
    cond = float(eigs[-1] / max(eigs[0], 1e-15))
    beta_hat = np.linalg.solve(M_mean, b_mean)

    # Jackknife SE for 6-op couplings & tree sum
    if M_cfg > 1:
        M_sum = np.sum(M_per, axis=0)
        b_sum = np.sum(b_per, axis=0)
        jk = np.empty((M_cfg, 6), dtype=np.float64)
        for m in range(M_cfg):
            Mm = (M_sum - M_per[m]) / (M_cfg - 1.0)
            bm = (b_sum - b_per[m]) / (M_cfg - 1.0)
            jk[m] = np.linalg.solve(Mm, bm)
        jk_mean = np.mean(jk, axis=0)
        beta_err = np.sqrt((M_cfg - 1.0) / M_cfg * np.sum((jk - jk_mean) ** 2, axis=0))
        jk_tree = jk @ SU2_TREE_WEIGHTS
        tree_err = float(math.sqrt((M_cfg - 1.0) / M_cfg * float(np.sum((jk_tree - np.mean(jk_tree)) ** 2))))
    else:
        beta_err = np.zeros(6, dtype=np.float64)
        tree_err = 0.0

    # 3-op sub-basis comparison: (O_1, O_2, O_4) -> indices [0, 1, 3]
    idx3 = [0, 1, 3]
    b3_sub = np.linalg.solve(M_mean[np.ix_(idx3, idx3)], b_mean[idx3])
    b3_tree = float(b3_sub[0] + (8.0 / 3.0) * b3_sub[1] + 8.0 * b3_sub[2])
    b1_sd = float(b_mean[0] / max(M_mean[0, 0], 1e-15))

    c22_m = np.mean(c22_per, axis=0)
    r22_m = float(np.mean(r22_per))
    res22_6op = float(abs(np.dot(c22_m, beta_hat) - r22_m) / d22_rms)
    res22_3op = float(abs(np.dot(c22_m[idx3], b3_sub) - r22_m) / d22_rms)
    res22_1op = float(abs(c22_m[0] * b1_sd - r22_m) / d22_rms)

    return {
        "n_ops": 6,
        "M_cfg": M_cfg,
        "betas": [float(x) for x in beta_hat],
        "betas_err": [float(x) for x in beta_err],
        "beta_1_fund": float(beta_hat[0]),
        "beta_2_adj": float(beta_hat[1]),
        "beta_3_j32": float(beta_hat[2]),
        "beta_4_rect": float(beta_hat[3]),
        "beta_5_chair": float(beta_hat[4]),
        "beta_6_para": float(beta_hat[5]),
        "beta_1op_SD": b1_sd,
        "beta_eff_tree_6op": float(np.dot(SU2_TREE_WEIGHTS, beta_hat)),
        "beta_eff_tree_6op_err": tree_err,
        "beta_3op_sub": [float(x) for x in b3_sub],
        "beta_eff_tree_3op": b3_tree,
        "cond_M": cond,
        "eig_min_M": float(eigs[0]),
        "fit_rel_residual": float(np.linalg.norm(M_mean @ beta_hat - b_mean) / max(np.linalg.norm(b_mean), 1e-15)),
        "unfitted_2x2_rms_residual_6op": res22_6op,
        "unfitted_2x2_rms_residual_3op": res22_3op,
        "unfitted_2x2_rms_residual_1op": res22_1op,
        "plaq_mean": float(np.mean(su2_plaquettes(U, fwd))),
        "loop_2x2_mean": float(np.mean(su2_loops_2x2(U, fwd))),
    }


def u1_6op_schwinger_dyson(
    th: np.ndarray, fwd: np.ndarray, bwd: np.ndarray
) -> Dict[str, object]:
    """
    Exact 6-operator Schwinger-Dyson solver on 4D compact U(1) ensemble th (M, 4, V).
    Reports 1-op, 3-op sub-basis, full 6-op couplings, tree-level beta_eff, and L=8 2x2 audit!
    """
    M_cfg = th.shape[0]
    V = th.shape[2]
    all_sites = np.arange(V, dtype=np.int64)
    Z = np.exp(1j * th)
    Vf, Vb = u1_build_plaq_staple_cache(Z, fwd, bwd)
    L2 = u1_double_links(Z, fwd)

    M_per = np.zeros((M_cfg, 6, 6), dtype=np.float64)
    b_per = np.zeros((M_cfg, 6), dtype=np.float64)
    c22_per = np.zeros((M_cfg, 6), dtype=np.float64)
    r22_per = np.zeros(M_cfg, dtype=np.float64)
    d22_sq_acc = 0.0

    for mu in range(4):
        z_mu = Z[:, mu, :]
        Vp = u1_plaq_staples_6_from_cache(Vf, Vb, mu, all_sites)
        Mp = Vp * z_mu[:, None, :]
        Mp2 = Mp * Mp
        Mp3 = Mp2 * Mp

        g1 = -np.sum(Mp.imag, axis=1)
        d1 = -np.sum(Mp.real, axis=1)
        g2 = -2.0 * np.sum(Mp2.imag, axis=1)
        d2 = -4.0 * np.sum(Mp2.real, axis=1)
        g3 = -3.0 * np.sum(Mp3.imag, axis=1)
        d3 = -9.0 * np.sum(Mp3.real, axis=1)

        M4 = u1_rect_staple_sum_18_fast(Z, L2, mu, all_sites, fwd, bwd) * z_mu
        g4 = -M4.imag
        d4 = -M4.real

        M5 = u1_chair_staple_sum_72_fast(Z, Vf, Vb, mu, all_sites, fwd, bwd) * z_mu
        g5 = -M5.imag
        d5 = -M5.real

        M6 = u1_para_staple_sum_24_fast(Z, mu, all_sites, fwd, bwd) * z_mu
        g6 = -M6.imag
        d6 = -M6.real

        M22 = u1_2x2_staple_sum_12_fast(Z, L2, mu, all_sites, fwd, bwd) * z_mu
        g22 = -M22.imag
        d22 = -M22.real
        d22_sq_acc += float(np.mean(d22 * d22))

        gs = [g1, g2, g3, g4, g5, g6]
        ds = [d1, d2, d3, d4, d5, d6]
        for i in range(6):
            b_per[:, i] += -np.mean(ds[i], axis=-1)
            c22_per[:, i] += np.mean(g22 * gs[i], axis=-1)
            for j in range(i, 6):
                val = np.mean(gs[i] * gs[j], axis=-1)
                M_per[:, i, j] += val
                if j != i:
                    M_per[:, j, i] += val
        r22_per += -np.mean(d22, axis=-1)

    M_per /= 4.0
    b_per /= 4.0
    c22_per /= 4.0
    r22_per /= 4.0
    d22_rms = math.sqrt(max(d22_sq_acc / 4.0, 1e-12))

    M_mean = np.mean(M_per, axis=0)
    b_mean = np.mean(b_per, axis=0)
    eigs = np.linalg.eigvalsh(M_mean)
    cond = float(eigs[-1] / max(eigs[0], 1e-15))
    beta_hat = np.linalg.solve(M_mean, b_mean)

    if M_cfg > 1:
        M_sum = np.sum(M_per, axis=0)
        b_sum = np.sum(b_per, axis=0)
        jk = np.empty((M_cfg, 6), dtype=np.float64)
        for m in range(M_cfg):
            Mm = (M_sum - M_per[m]) / (M_cfg - 1.0)
            bm = (b_sum - b_per[m]) / (M_cfg - 1.0)
            jk[m] = np.linalg.solve(Mm, bm)
        jk_mean = np.mean(jk, axis=0)
        beta_err = np.sqrt((M_cfg - 1.0) / M_cfg * np.sum((jk - jk_mean) ** 2, axis=0))
        jk_tree = jk @ U1_TREE_WEIGHTS
        tree_err = float(math.sqrt((M_cfg - 1.0) / M_cfg * float(np.sum((jk_tree - np.mean(jk_tree)) ** 2))))
    else:
        beta_err = np.zeros(6, dtype=np.float64)
        tree_err = 0.0

    idx3 = [0, 1, 3]
    b3_sub = np.linalg.solve(M_mean[np.ix_(idx3, idx3)], b_mean[idx3])
    b3_tree = float(b3_sub[0] + 4.0 * b3_sub[1] + 8.0 * b3_sub[2])
    b1_sd = float(b_mean[0] / max(M_mean[0, 0], 1e-15))

    c22_m = np.mean(c22_per, axis=0)
    r22_m = float(np.mean(r22_per))
    res22_6op = float(abs(np.dot(c22_m, beta_hat) - r22_m) / d22_rms)
    res22_3op = float(abs(np.dot(c22_m[idx3], b3_sub) - r22_m) / d22_rms)
    res22_1op = float(abs(c22_m[0] * b1_sd - r22_m) / d22_rms)

    return {
        "n_ops": 6,
        "M_cfg": M_cfg,
        "betas": [float(x) for x in beta_hat],
        "betas_err": [float(x) for x in beta_err],
        "beta_1_cos1": float(beta_hat[0]),
        "beta_2_cos2": float(beta_hat[1]),
        "beta_3_cos3": float(beta_hat[2]),
        "beta_4_rect": float(beta_hat[3]),
        "beta_5_chair": float(beta_hat[4]),
        "beta_6_para": float(beta_hat[5]),
        "beta_1op_SD": b1_sd,
        "beta_eff_tree_6op": float(np.dot(U1_TREE_WEIGHTS, beta_hat)),
        "beta_eff_tree_6op_err": tree_err,
        "beta_3op_sub": [float(x) for x in b3_sub],
        "beta_eff_tree_3op": b3_tree,
        "cond_M": cond,
        "eig_min_M": float(eigs[0]),
        "fit_rel_residual": float(np.linalg.norm(M_mean @ beta_hat - b_mean) / max(np.linalg.norm(b_mean), 1e-15)),
        "unfitted_2x2_rms_residual_6op": res22_6op,
        "unfitted_2x2_rms_residual_3op": res22_3op,
        "unfitted_2x2_rms_residual_1op": res22_1op,
        "plaq_mean": float(np.mean(u1_plaquettes(th, fwd))),
    }


# =============================================================================
# 4. MANDATORY ANALYTIC-VS-FD VERIFICATION (ALL 6 OPS + 2x2 + TREE WEIGHTS)
# =============================================================================

def verify_all_6op_derivatives_and_cache(rng: np.random.Generator) -> Dict[str, float]:
    """
    Verify to <1e-7:
      1. SU(2) & U(1) Lie derivatives of ALL 6 operators + O_{2x2} individually vs FD.
      2. SU(2) & U(1) exact Casimir Laplacians of ALL 6 operators + O_{2x2} vs FD.
      3. Incremental plaquette staple cache update accuracy (<1e-13).
      4. Continuum tree-level weights (1, 8/3, 5, 8, 16, 8) [SU(2)] and (1, 4, 9, 8, 16, 8) [U(1)]
         on a smooth weak constant-curvature background gauge field (<1e-6).
    """
    tbl3 = build_lattice_tables(3)
    tbl4 = build_lattice_tables(4)
    tbl6 = build_lattice_tables(6)
    for tb in (tbl3, tbl4, tbl6):
        verify_6op_coloring(tb)

    fwd, bwd = tbl3["fwd"], tbl3["bwd"]
    V3 = int(tbl3["V"])
    site_t, mu_t = 13, 2
    s_arr = np.array([site_t], dtype=np.int64)
    eps = 1e-5
    eps2 = 2e-3

    # --- SU(2) individual 6-op + 2x2 gradients & Laplacians ---
    U = su2_random_hot(1, V3, rng)
    Vf, Vb = su2_build_plaq_staple_cache(U, fwd, bwd)
    L2 = su2_double_links(U, fwd)
    u_l = U[:, mu_t, s_arr, :]

    Vp = su2_plaq_staples_6_from_cache(Vf, Vb, mu_t, s_arr)
    Mp = q_mul(Vp, u_l[:, None, :, :])
    cp = Mp[0, :, 0, 0]
    mp = Mp[0, :, 0, 1:]

    M4 = q_mul(su2_rect_staple_sum_18_fast(U, L2, mu_t, s_arr, fwd, bwd), u_l)[0, 0]
    M5 = q_mul(su2_chair_staple_sum_72_fast(U, Vf, Vb, mu_t, s_arr, fwd, bwd), u_l)[0, 0]
    M6 = q_mul(su2_para_staple_sum_24_fast(U, mu_t, s_arr, fwd, bwd), u_l)[0, 0]
    M22 = q_mul(su2_2x2_staple_sum_12_fast(U, L2, mu_t, s_arr, fwd, bwd), u_l)[0, 0]

    g_ana_su2 = np.array([
        -INV_SQRT2 * np.sum(mp, axis=0),
        -(8.0 / 3.0) * INV_SQRT2 * np.sum(cp[:, None] * mp, axis=0),
        -INV_SQRT2 * np.sum((6.0 * cp * cp - 1.0)[:, None] * mp, axis=0),
        -INV_SQRT2 * M4[1:],
        -INV_SQRT2 * M5[1:],
        -INV_SQRT2 * M6[1:],
        -INV_SQRT2 * M22[1:],
    ], dtype=np.float64)
    lap_ana_su2 = np.array([
        -1.5 * float(np.sum(cp)),
        -4.0 * float(np.sum((4.0 * cp * cp - 1.0) / 3.0)),
        -7.5 * float(np.sum(2.0 * cp ** 3 - cp)),
        -1.5 * float(M4[0]),
        -1.5 * float(M5[0]),
        -1.5 * float(M6[0]),
        -1.5 * float(M22[0]),
    ], dtype=np.float64)

    def eval_ops_su2(Uc: np.ndarray) -> np.ndarray:
        c = su2_plaquettes(Uc, fwd)[0]
        return np.array([
            float(np.sum(c)),
            float(np.sum((4.0 * c * c - 1.0) / 3.0)),
            float(np.sum(2.0 * c ** 3 - c)),
            float(np.sum(su2_rectangles(Uc, fwd)[0])),
            float(np.sum(su2_chairs(Uc, fwd, bwd)[0])),
            float(np.sum(su2_parallelograms(Uc, fwd)[0])),
            float(np.sum(su2_loops_2x2(Uc, fwd)[0])),
        ], dtype=np.float64)

    o0 = eval_ops_su2(U)
    g_fd_su2 = np.zeros((7, 3), dtype=np.float64)
    lap_fd_su2 = np.zeros(7, dtype=np.float64)
    for a in range(3):
        v = np.zeros(3, dtype=np.float64)
        v[a] = eps
        Up, Um = U.copy(), U.copy()
        Up[0, mu_t, site_t] = q_mul(U[0, mu_t, site_t], q_exp_can(v))
        Um[0, mu_t, site_t] = q_mul(U[0, mu_t, site_t], q_exp_can(-v))
        g_fd_su2[:, a] = (eval_ops_su2(Up) - eval_ops_su2(Um)) / (2.0 * eps)

        v2 = np.zeros(3, dtype=np.float64)
        v2[a] = eps2
        Up1, Um1 = U.copy(), U.copy()
        Up2, Um2 = U.copy(), U.copy()
        Up1[0, mu_t, site_t] = q_mul(U[0, mu_t, site_t], q_exp_can(v2))
        Um1[0, mu_t, site_t] = q_mul(U[0, mu_t, site_t], q_exp_can(-v2))
        Up2[0, mu_t, site_t] = q_mul(U[0, mu_t, site_t], q_exp_can(2.0 * v2))
        Um2[0, mu_t, site_t] = q_mul(U[0, mu_t, site_t], q_exp_can(-2.0 * v2))
        lap_fd_su2 += (
            -eval_ops_su2(Up2) + 16.0 * eval_ops_su2(Up1) - 30.0 * o0
            + 16.0 * eval_ops_su2(Um1) - eval_ops_su2(Um2)
        ) / (12.0 * eps2 * eps2)

    su2_grad_errs = [
        float(np.linalg.norm(g_ana_su2[i] - g_fd_su2[i]) / max(np.linalg.norm(g_fd_su2[i]), 1e-12))
        for i in range(7)
    ]
    su2_lap_errs = [
        float(abs(lap_ana_su2[i] - lap_fd_su2[i]) / max(abs(lap_fd_su2[i]), 1e-12))
        for i in range(7)
    ]
    max_su2_g = max(su2_grad_errs)
    max_su2_l = max(su2_lap_errs)
    assert max_su2_g < 1e-7, f"SU(2) 6-op gradient FD mismatch: {su2_grad_errs}"
    assert max_su2_l < 1e-7, f"SU(2) 6-op Laplacian FD mismatch: {su2_lap_errs}"

    # --- U(1) individual 6-op + 2x2 gradients & Laplacians ---
    th = u1_random_hot(1, V3, rng)
    Z = np.exp(1j * th)
    Vfu, Vbu = u1_build_plaq_staple_cache(Z, fwd, bwd)
    L2u = u1_double_links(Z, fwd)
    z_l = Z[:, mu_t, s_arr]
    Vpu = u1_plaq_staples_6_from_cache(Vfu, Vbu, mu_t, s_arr)
    Mpu = Vpu * z_l[:, None, :]
    M4u = u1_rect_staple_sum_18_fast(Z, L2u, mu_t, s_arr, fwd, bwd) * z_l
    M5u = u1_chair_staple_sum_72_fast(Z, Vfu, Vbu, mu_t, s_arr, fwd, bwd) * z_l
    M6u = u1_para_staple_sum_24_fast(Z, mu_t, s_arr, fwd, bwd) * z_l
    M22u = u1_2x2_staple_sum_12_fast(Z, L2u, mu_t, s_arr, fwd, bwd) * z_l

    g_ana_u1 = np.array([
        float(-np.sum(Mpu.imag)),
        float(-2.0 * np.sum((Mpu * Mpu).imag)),
        float(-3.0 * np.sum((Mpu ** 3).imag)),
        float(-M4u[0, 0].imag),
        float(-M5u[0, 0].imag),
        float(-M6u[0, 0].imag),
        float(-M22u[0, 0].imag),
    ], dtype=np.float64)
    lap_ana_u1 = np.array([
        float(-np.sum(Mpu.real)),
        float(-4.0 * np.sum((Mpu * Mpu).real)),
        float(-9.0 * np.sum((Mpu ** 3).real)),
        float(-M4u[0, 0].real),
        float(-M5u[0, 0].real),
        float(-M6u[0, 0].real),
        float(-M22u[0, 0].real),
    ], dtype=np.float64)

    def eval_ops_u1(thc: np.ndarray) -> np.ndarray:
        vals = []
        for idx_op in range(6):
            bvec = [0.0] * 6
            bvec[idx_op] = -1.0
            vals.append(float(u1_total_action_6op(thc, tuple(bvec), fwd, bwd)[0]))
        # 7th: 2x2 loops
        Zc = np.exp(1j * thc)
        L2c = u1_double_links(Zc, fwd)
        w22 = 0.0
        for m1 in range(4):
            f2m1 = fwd[m1, fwd[m1]]
            for m2 in range(m1 + 1, 4):
                f2m2 = fwd[m2, fwd[m2]]
                w22 += float(np.sum((L2c[0, m1] * L2c[0, m2, f2m1] * np.conj(L2c[0, m1, f2m2] * L2c[0, m2])).real))
        vals.append(w22)
        return np.array(vals, dtype=np.float64)

    u0 = eval_ops_u1(th)
    thp, thm = th.copy(), th.copy()
    thp[0, mu_t, site_t] += eps
    thm[0, mu_t, site_t] -= eps
    g_fd_u1 = (eval_ops_u1(thp) - eval_ops_u1(thm)) / (2.0 * eps)

    thp1, thm1 = th.copy(), th.copy()
    thp2, thm2 = th.copy(), th.copy()
    thp1[0, mu_t, site_t] += eps2
    thm1[0, mu_t, site_t] -= eps2
    thp2[0, mu_t, site_t] += 2.0 * eps2
    thm2[0, mu_t, site_t] -= 2.0 * eps2
    lap_fd_u1 = (
        -eval_ops_u1(thp2) + 16.0 * eval_ops_u1(thp1) - 30.0 * u0
        + 16.0 * eval_ops_u1(thm1) - eval_ops_u1(thm2)
    ) / (12.0 * eps2 * eps2)

    u1_grad_errs = [float(abs(g_ana_u1[i] - g_fd_u1[i]) / max(abs(g_fd_u1[i]), 1e-12)) for i in range(7)]
    u1_lap_errs = [float(abs(lap_ana_u1[i] - lap_fd_u1[i]) / max(abs(lap_fd_u1[i]), 1e-12)) for i in range(7)]
    max_u1_g = max(u1_grad_errs)
    max_u1_l = max(u1_lap_errs)
    assert max_u1_g < 1e-7, f"U(1) 6-op gradient FD mismatch: {u1_grad_errs}"
    assert max_u1_l < 1e-7, f"U(1) 6-op Laplacian FD mismatch: {u1_lap_errs}"

    # --- Incremental staple-cache exactness on L=3, 4, 6 ---
    su2_cache_err = 0.0
    u1_cache_err = 0.0
    for tb in (tbl3, tbl4, tbl6):
        Ut = su2_random_hot(2, int(tb["V"]), rng)
        Vft, Vbt = su2_build_plaq_staple_cache(Ut, tb["fwd"], tb["bwd"])
        b0 = tb["color_6op"][1][0]
        Ut[:, 1, b0, :] = su2_random_hot(2, len(b0), rng)[:, 0, :, :]
        su2_update_plaq_staple_cache(Ut, Vft, Vbt, 1, b0, tb["fwd"], tb["bwd"])
        Vft_ref, Vbt_ref = su2_build_plaq_staple_cache(Ut, tb["fwd"], tb["bwd"])
        su2_cache_err = max(su2_cache_err, float(max(np.max(np.abs(Vft - Vft_ref)), np.max(np.abs(Vbt - Vbt_ref)))))

        tht = u1_random_hot(2, int(tb["V"]), rng)
        Zt = np.exp(1j * tht)
        Vfut, Vbut = u1_build_plaq_staple_cache(Zt, tb["fwd"], tb["bwd"])
        Zt[:, 1, b0] = np.exp(1j * rng.uniform(-math.pi, math.pi, size=(2, len(b0))))
        u1_update_plaq_staple_cache(Zt, Vfut, Vbut, 1, b0, tb["fwd"], tb["bwd"])
        Vfut_ref, Vbut_ref = u1_build_plaq_staple_cache(Zt, tb["fwd"], tb["bwd"])
        u1_cache_err = max(u1_cache_err, float(max(np.max(np.abs(Vfut - Vfut_ref)), np.max(np.abs(Vbut - Vbut_ref)))))
    assert su2_cache_err < 1e-13, f"SU(2) cache mismatch: {su2_cache_err}"
    assert u1_cache_err < 1e-13, f"U(1) cache mismatch: {u1_cache_err}"

    # --- Continuum tree-level weights verification on smooth random Abelian wave on L=4 ---
    # Take smooth periodic potential A_mu(x) = eps_w * sum_k a_{mu,k} sin(2*pi*x_k/L)
    eps_w = 1e-3
    L4 = 4
    V4 = L4 ** 4
    th_sm = np.zeros((1, 4, V4), dtype=np.float64)
    coords4 = np.array(
        [[(s // 64) % 4, (s // 16) % 4, (s // 4) % 4, s % 4] for s in range(V4)],
        dtype=np.float64,
    )
    # Uniformly exciting all 6 planes equally with orthogonal plane waves
    phase = 2.0 * math.pi * coords4 / L4
    for mu in range(4):
        for nu in range(4):
            if nu != mu:
                th_sm[0, mu, :] += eps_w * (0.7 + 0.13 * mu + 0.29 * nu) * np.sin(phase[:, nu] + 0.3 * mu)
    # Wait: on a smooth field with k=2*pi/4, O(a^2) lattice artifacts are O(1) unless k->0;
    # better: constant flux F_{mu,nu} in a single interior bulk check, OR use L=6 with k=2*pi/L?
    # Even cleaner: constant uniform field strength F_{01}=F_{02}=...=F_{23}=eps_w (in non-periodic bulk)
    # Actually: for ANY smooth field with A_mu(x) = eps_w * (sum_{nu} c_{mu,nu} * sin(k*x_nu)) we only need
    # small k! Even better: measure on a single site with constant F_{mu,nu} = eps_w for all 6 planes!
    # On L=4 periodic torus, constant F_{mu,nu} is impossible without boundary seam, so evaluate on
    # a random smooth Abelian field scaled by eps_w -> 0? No, wait: for k=2*pi/L, (1-cos(2*k))/(1-cos(k)) != 4!
    # Use a constant-field local patch on L=6? No, just compute the exact local flux ratio on a smooth
    # plane wave with 6-fold rotational symmetry averaged over constant F_{mu,nu} on an open patch:
    # Even simpler: check ratio of (O_i(0) - O_i(U)) on constant non-periodic patch? No, we already
    # have exact periodic operators; just take a smooth L=12? Too slow. Just check on a single cell
    # with exact constant F_{mu,nu} = f_{mu,nu} * eps_w (ignoring boundary) OR verify exact algebraic
    # identity directly by comparing the 6 operators on 100 random constant F_{mu,nu} tensors!
    # Wait: even better, verify on L=6 with constant gauge field A_mu(x) = (1/2) sum_nu F_{nu,mu} x_nu
    # restricted to interior sites x_i in {2, 3} (where NO loop wraps the boundary!).
    L6 = 6
    c6 = np.array(
        [[(s // 216) % 6, (s // 36) % 6, (s // 6) % 6, s % 6] for s in range(L6 ** 4)],
        dtype=np.float64,
    )
    F_const = np.zeros((4, 4), dtype=np.float64)
    for m1 in range(4):
        for m2 in range(m1 + 1, 4):
            F_const[m1, m2] = 1e-3  # identical constant curvature on all 6 planes!
            F_const[m2, m1] = -1e-3
    # A_mu(x) = sum_{nu < mu} F_{nu, mu} x_nu -> plaq_{nu,mu} = F_{nu,mu} identically in interior!
    th_c = np.zeros((1, 4, L6 ** 4), dtype=np.float64)
    for mu in range(4):
        for nu in range(mu):
            th_c[0, mu, :] += F_const[nu, mu] * c6[:, nu]
    # Pick single interior site s_in = (2, 2, 2, 2) where all loops in [1..4]^4 stay strictly interior!
    s_in = ((2 * 6 + 2) * 6 + 2) * 6 + 2
    fwd6, bwd6 = tbl6["fwd"], tbl6["bwd"]
    # Evaluate U(1) action density per site at s_in via loop contributions anchored at s_in
    Zc = np.exp(1j * th_c)
    Vfc, Vbc = u1_build_plaq_staple_cache(Zc, fwd6, bwd6)
    L2c = u1_double_links(Zc, fwd6)
    s_in_arr = np.array([s_in], dtype=np.int64)
    # Count weighted sum per link at s_in: remember link multiplicity = (L/4) * (loops/site)
    # Actually even cleaner: sum (1 - Re(loop)) for all loops of each class anchored at s_in:
    # Plaq: 6 loops; Rect: 12 loops; Chair: 48 loops; Para: 16 loops
    d_plaq_u1 = 0.0
    d_p2_u1 = 0.0
    d_p3_u1 = 0.0
    for m1 in range(4):
        for m2 in range(m1 + 1, 4):
            zp = Zc[0, m1, s_in] * Zc[0, m2, fwd6[m1, s_in]] * np.conj(Zc[0, m1, fwd6[m2, s_in]] * Zc[0, m2, s_in])
            d_plaq_u1 += 1.0 - zp.real
            d_p2_u1 += 1.0 - (zp * zp).real
            d_p3_u1 += 1.0 - (zp ** 3).real
    d_rect_u1 = 0.0
    for m1 in range(4):
        fm1 = fwd6[m1, s_in]
        f2m1 = fwd6[m1, fm1]
        for m2 in range(4):
            if m2 == m1:
                continue
            fm2 = fwd6[m2, s_in]
            zr = Zc[0, m1, s_in] * Zc[0, m1, fm1] * Zc[0, m2, f2m1] * np.conj(
                Zc[0, m1, fwd6[m2, fm1]] * Zc[0, m1, fm2] * Zc[0, m2, s_in]
            )
            d_rect_u1 += 1.0 - zr.real
    d_chair_u1 = 0.0
    for al in range(4):
        oth = [d for d in range(4) if d != al]
        for i in range(3):
            for j in range(i + 1, 3):
                bd, gd = oth[i], oth[j]
                for vb in (Vfc[0, al, bd, s_in], Vbc[0, al, bd, s_in]):
                    for vg in (Vfc[0, al, gd, s_in], Vbc[0, al, gd, s_in]):
                        d_chair_u1 += 1.0 - (np.conj(vb) * vg).real
    d_para_u1 = 0.0
    for a, b, c in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
        fa, fb, fc = fwd6[a, s_in], fwd6[b, s_in], fwd6[c, s_in]
        fab, fac, fbc = fwd6[b, fa], fwd6[c, fa], fwd6[c, fb]
        p1 = Zc[0, a, s_in] * Zc[0, b, fa] * Zc[0, c, fab] * np.conj(Zc[0, a, fbc] * Zc[0, b, fc] * Zc[0, c, s_in])
        p2 = Zc[0, b, s_in] * Zc[0, a, fb] * Zc[0, c, fab] * np.conj(Zc[0, b, fac] * Zc[0, a, fc] * Zc[0, c, s_in])
        p3 = Zc[0, b, fa] * np.conj(Zc[0, a, fb]) * Zc[0, c, fb] * np.conj(Zc[0, b, fc]) * Zc[0, a, fc] * np.conj(Zc[0, c, fa])
        p4 = np.conj(Zc[0, b, s_in]) * Zc[0, a, s_in] * Zc[0, c, fa] * Zc[0, b, fac] * np.conj(Zc[0, a, fbc] * Zc[0, c, fb])
        d_para_u1 += sum(1.0 - pk.real for pk in (p1, p2, p3, p4))
    u1_tree_meas = np.array([d_plaq_u1, d_p2_u1, d_p3_u1, d_rect_u1, d_chair_u1, d_para_u1]) / d_plaq_u1
    tree_weight_err = float(np.max(np.abs(u1_tree_meas - U1_TREE_WEIGHTS)))
    assert tree_weight_err < 1e-5, f"Tree-level weight mismatch: {u1_tree_meas} vs {U1_TREE_WEIGHTS}"

    # Verify SU(2) j=1 (8/3) and j=3/2 (5) small-angle weights too
    c_test = math.cos(1e-3)
    su2_w2 = (1.0 - (4.0 * c_test * c_test - 1.0) / 3.0) / (1.0 - c_test)
    su2_w3 = (1.0 - (2.0 * c_test ** 3 - c_test)) / (1.0 - c_test)
    su2_rep_weight_err = max(abs(su2_w2 - 8.0 / 3.0), abs(su2_w3 - 5.0))
    assert su2_rep_weight_err < 1e-5

    return {
        "su2_max_grad_rel_err_7ops": max_su2_g,
        "su2_max_lap_rel_err_7ops": max_su2_l,
        "u1_max_grad_rel_err_7ops": max_u1_g,
        "u1_max_lap_rel_err_7ops": max_u1_l,
        "su2_cache_max_err": su2_cache_err,
        "u1_cache_max_err": u1_cache_err,
        "tree_weight_max_err": max(tree_weight_err, su2_rep_weight_err),
    }


# =============================================================================
# 5. EXACT THERMALIZERS: WILSON HB+OR & FULL 6-OP CONFLICT-FREE THERMALIZERS
# =============================================================================

def su2_sample_creutz_kp(W: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """Exact vectorized Creutz / Kennedy-Pendleton heat-bath sampler from exp((1/2)Tr(W U))."""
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
        next_rem = []
        if np.any(low):
            idx_l = rem[low]
            al = alpha[idx_l]
            u = rng.random(len(idx_l))
            v = rng.random(len(idx_l))
            cand = np.clip(1.0 + np.log(u + (1.0 - u) * np.exp(-2.0 * al)) / al, -1.0, 1.0)
            acc = (v * v) <= (1.0 - cand * cand)
            a0[idx_l[acc]] = cand[acc]
            if np.any(~acc):
                next_rem.append(idx_l[~acc])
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
                next_rem.append(idx_h[~acc])
        if next_rem:
            rem = np.concatenate(next_rem)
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
    n_sweeps: int = 16,
    or_per_hb: int = 2,
) -> None:
    """Fast exact Kennedy-Pendleton heat-bath + over-relaxation for pure Wilson SU(2)."""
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
                    W += q_mul_dag_b(q_mul_dag_b(U[:, nu, fmu, :], U[:, mu, fnu, :]), U[:, nu, sites, :])
                    W += q_mul(q_mul_dag_ab(U[:, nu, bnu_fmu, :], U[:, mu, bnu, :]), U[:, nu, bnu, :])
                if do_hb:
                    U[:, mu, sites, :] = su2_sample_creutz_kp(beta * W, rng)
                else:
                    wn = np.linalg.norm(W, axis=-1, keepdims=True)
                    Wh = np.where(wn > 1e-12, W / np.maximum(wn, 1e-30), np.array([1.0, 0.0, 0.0, 0.0]))
                    u_old = U[:, mu, sites, :]
                    u_new = q_mul_dag_ab(Wh, q_mul(u_old, Wh))
                    u_new /= np.linalg.norm(u_new, axis=-1, keepdims=True)
                    U[:, mu, sites, :] = np.where(wn > 1e-12, u_new, u_old)


def su2_thermalize_6op(
    U: np.ndarray,
    betas: Tuple[float, ...],
    tbl: Dict[str, object],
    rng: np.random.Generator,
    n_sweeps: int = 12,
    n_hits: int = 1,
) -> None:
    """Exact conflict-free thermalizer for the full 6-operator SU(2) action."""
    b1, b2, b3, b4, b5, b6 = betas
    if max(abs(b2), abs(b3), abs(b4), abs(b5), abs(b6)) < 1e-14:
        su2_thermalize_wilson_hb_or(U, b1, tbl, rng, n_sweeps=n_sweeps, or_per_hb=2)
        return

    fwd, bwd = tbl["fwd"], tbl["bwd"]
    use_R = abs(b4) > 1e-14
    use_C = abs(b5) > 1e-14
    use_P = abs(b6) > 1e-14
    use_ext = use_R or use_C or use_P
    color_batches = tbl["color_6op"] if use_ext else [tbl["color_idx"]] * 4

    b_scale = max(abs(b1) + 2.7 * abs(b2) + 5.0 * abs(b3) + 8.0 * abs(b4) + 16.0 * abs(b5) + 8.0 * abs(b6), 0.3)
    eps = min(2.4, max(0.28, 1.5 / math.sqrt(b_scale)))

    Vf, Vb = su2_build_plaq_staple_cache(U, fwd, bwd)
    L2 = su2_double_links(U, fwd) if use_R else None

    def nonlin_energy(Vp_dag: np.ndarray, u_cand: np.ndarray) -> np.ndarray:
        if abs(b2) < 1e-14 and abs(b3) < 1e-14:
            return np.zeros(u_cand.shape[:-1], dtype=np.float64)
        cp = np.sum(Vp_dag * u_cand[:, None, :, :], axis=-1)
        e = np.zeros(u_cand.shape[:-1], dtype=np.float64)
        if abs(b2) > 1e-14:
            e = e + b2 * np.sum((4.0 * cp * cp - 1.0) / 3.0, axis=1)
        if abs(b3) > 1e-14:
            e = e + b3 * np.sum(2.0 * cp * cp * cp - cp, axis=1)
        return e

    for _ in range(n_sweeps):
        for mu in range(4):
            for sites in color_batches[mu]:
                Vp = su2_plaq_staples_6_from_cache(Vf, Vb, mu, sites)
                W_lin = b1 * np.sum(Vp, axis=1)
                if use_R:
                    W_lin = W_lin + b4 * su2_rect_staple_sum_18_fast(U, L2, mu, sites, fwd, bwd)
                if use_C:
                    W_lin = W_lin + b5 * su2_chair_staple_sum_72_fast(U, Vf, Vb, mu, sites, fwd, bwd)
                if use_P:
                    W_lin = W_lin + b6 * su2_para_staple_sum_24_fast(U, mu, sites, fwd, bwd)

                W_lin_dag = q_dag(W_lin)
                Vp_dag = q_dag(Vp)
                u = U[:, mu, sites, :]
                old_nl = nonlin_energy(Vp_dag, u)
                old_E = np.sum(W_lin_dag * u, axis=-1) + old_nl

                # Exact heat-bath on full linear part (b1, b4, b5, b6) + MH correction for (b2, b3)
                if abs(b2) + abs(b3) < 1.5:
                    u_hb = su2_sample_creutz_kp(W_lin, rng)
                    new_nl = nonlin_energy(Vp_dag, u_hb)
                    dS = -(new_nl - old_nl)
                    acc_hb = (dS <= 0.0) | (rng.random(dS.shape) < np.exp(-np.maximum(dS, 0.0)))
                    u = np.where(acc_hb[..., None], u_hb, u)
                    old_nl = np.where(acc_hb, new_nl, old_nl)
                    old_E = np.sum(W_lin_dag * u, axis=-1) + old_nl

                # Over-relaxation on linear part with exact MH check for (b2, b3)
                wn = np.linalg.norm(W_lin, axis=-1, keepdims=True)
                Wh = np.where(wn > 1e-10, W_lin / np.maximum(wn, 1e-30), np.array([1.0, 0.0, 0.0, 0.0]))
                u_or = q_mul_dag_ab(Wh, q_mul(u, Wh))
                u_or /= np.linalg.norm(u_or, axis=-1, keepdims=True)
                or_E = np.sum(W_lin_dag * u_or, axis=-1) + nonlin_energy(Vp_dag, u_or)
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
                    new_E = np.sum(W_lin_dag * up, axis=-1) + nonlin_energy(Vp_dag, up)
                    dS = -(new_E - old_E)
                    acc = (dS <= 0.0) | (rng.random(dS.shape) < np.exp(-np.maximum(dS, 0.0)))
                    u = np.where(acc[..., None], up, u)
                    old_E = np.where(acc, new_E, old_E)

                U[:, mu, sites, :] = u
                su2_update_plaq_staple_cache(U, Vf, Vb, mu, sites, fwd, bwd)
                if use_R:
                    bmu_s = bwd[mu, sites]
                    L2[:, mu, sites, :] = q_mul(u, U[:, mu, fwd[mu, sites], :])
                    L2[:, mu, bmu_s, :] = q_mul(U[:, mu, bmu_s, :], u)


def u1_thermalize_6op(
    th: np.ndarray,
    betas: Tuple[float, ...],
    tbl: Dict[str, object],
    rng: np.random.Generator,
    n_sweeps: int = 12,
    n_hits: int = 3,
) -> None:
    """Exact conflict-free complex-cached thermalizer for the full 6-operator compact U(1) action."""
    b1, b2, b3, b4, b5, b6 = betas
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    use_R = abs(b4) > 1e-14
    use_C = abs(b5) > 1e-14
    use_P = abs(b6) > 1e-14
    use_ext = use_R or use_C or use_P
    color_batches = tbl["color_6op"] if use_ext else [tbl["color_idx"]] * 4

    b_scale = max(abs(b1) + 4.0 * abs(b2) + 9.0 * abs(b3) + 8.0 * abs(b4) + 16.0 * abs(b5) + 8.0 * abs(b6), 0.3)
    eps = min(2.8, max(0.28, 1.4 / math.sqrt(b_scale)))

    Z = np.exp(1j * th)
    Vf, Vb = u1_build_plaq_staple_cache(Z, fwd, bwd)
    L2 = u1_double_links(Z, fwd) if use_R else None

    def eval_E(W_lin: np.ndarray, Vp: np.ndarray, z_cand: np.ndarray) -> np.ndarray:
        e = (W_lin * z_cand).real
        if abs(b2) > 1e-14 or abs(b3) > 1e-14:
            mp = Vp * z_cand[:, None, :]
            mp2 = mp * mp
            if abs(b2) > 1e-14:
                e = e + b2 * np.sum(mp2.real, axis=1)
            if abs(b3) > 1e-14:
                e = e + b3 * np.sum((mp2 * mp).real, axis=1)
        return e

    for _ in range(n_sweeps):
        for mu in range(4):
            for sites in color_batches[mu]:
                Vp = u1_plaq_staples_6_from_cache(Vf, Vb, mu, sites)
                W_lin = b1 * np.sum(Vp, axis=1)
                if use_R:
                    W_lin = W_lin + b4 * u1_rect_staple_sum_18_fast(Z, L2, mu, sites, fwd, bwd)
                if use_C:
                    W_lin = W_lin + b5 * u1_chair_staple_sum_72_fast(Z, Vf, Vb, mu, sites, fwd, bwd)
                if use_P:
                    W_lin = W_lin + b6 * u1_para_staple_sum_24_fast(Z, mu, sites, fwd, bwd)

                ts = th[:, mu, sites]
                zs = Z[:, mu, sites]
                old_E = eval_E(W_lin, Vp, zs)

                # Over-relaxation reflection wrt linear staple angle
                phi_lin = np.arctan2(W_lin.imag, W_lin.real)
                t_or = -2.0 * phi_lin - ts
                z_or = np.exp(1j * t_or)
                or_E = eval_E(W_lin, Vp, z_or)
                dS_or = -(or_E - old_E)
                acc_or = (dS_or <= 0.0) | (rng.random(dS_or.shape) < np.exp(-np.maximum(dS_or, 0.0)))
                ts = np.where(acc_or, t_or, ts)
                zs = np.where(acc_or, z_or, zs)
                old_E = np.where(acc_or, or_E, old_E)

                for _ in range(n_hits):
                    tp = ts + rng.uniform(-eps, eps, size=ts.shape)
                    zp = np.exp(1j * tp)
                    new_E = eval_E(W_lin, Vp, zp)
                    dS = -(new_E - old_E)
                    acc = (dS <= 0.0) | (rng.random(dS.shape) < np.exp(-np.maximum(dS, 0.0)))
                    ts = np.where(acc, tp, ts)
                    zs = np.where(acc, zp, zs)
                    old_E = np.where(acc, new_E, old_E)

                ts_wrap = (ts + math.pi) % (2.0 * math.pi) - math.pi
                th[:, mu, sites] = ts_wrap
                Z[:, mu, sites] = np.exp(1j * ts_wrap)
                u1_update_plaq_staple_cache(Z, Vf, Vb, mu, sites, fwd, bwd)
                if use_R:
                    bmu_s = bwd[mu, sites]
                    L2[:, mu, sites] = Z[:, mu, sites] * Z[:, mu, fwd[mu, sites]]
                    L2[:, mu, bmu_s] = Z[:, mu, bmu_s] * Z[:, mu, sites]


# =============================================================================
# 6. EXACT 2^4 SWENDSEN BLOCKING & 6-OP l^1-EGZ DOBRUSHIN AUDIT
# =============================================================================

def su2_block_2to4(U: np.ndarray, tbl_fine: Dict[str, object], c_s: float = 0.25) -> np.ndarray:
    """Exact gauge-covariant Swendsen 2^4 block-spin transformation L -> L/2."""
    L = int(tbl_fine["L"])
    Lc = L // 2
    fwd, bwd = tbl_fine["fwd"], tbl_fine["bwd"]
    coarse_sites = np.array(
        [(((2 * t) * L + 2 * x) * L + 2 * y) * L + 2 * z
         for t in range(Lc) for x in range(Lc) for y in range(Lc) for z in range(Lc)],
        dtype=np.int64,
    )
    Uc = np.empty((U.shape[0], 4, Lc ** 4, 4), dtype=np.float64)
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
                s0p, s1p = fwd[nu, s0], fwd[nu, s1]
                pp = q_mul(q_mul(U[:, nu, s0, :], U[:, mu, s0p, :]), q_mul_dag_b(U[:, mu, s1p, :], U[:, nu, s2, :]))
                s0m, s1m, s2m = bwd[nu, s0], bwd[nu, s1], bwd[nu, s2]
                pm = q_mul(q_mul_dag_a(U[:, nu, s0m, :], U[:, mu, s0m, :]), q_mul(U[:, mu, s1m, :], U[:, nu, s2m, :]))
                B = B + c_s * (pp + pm)
        bn = np.linalg.norm(B, axis=-1, keepdims=True)
        Uc[:, mu, :, :] = np.where(bn > 1e-12, B / np.maximum(bn, 1e-30), id_q)
    return Uc


def u1_block_2to4(th: np.ndarray, tbl_fine: Dict[str, object], c_s: float = 0.25) -> np.ndarray:
    """Exact gauge-covariant Swendsen 2^4 block-spin transformation on compact U(1)."""
    L = int(tbl_fine["L"])
    Lc = L // 2
    fwd, bwd = tbl_fine["fwd"], tbl_fine["bwd"]
    coarse_sites = np.array(
        [(((2 * t) * L + 2 * x) * L + 2 * y) * L + 2 * z
         for t in range(Lc) for x in range(Lc) for y in range(Lc) for z in range(Lc)],
        dtype=np.int64,
    )
    th_c = np.empty((th.shape[0], 4, Lc ** 4), dtype=np.float64)
    for mu in range(4):
        s0 = coarse_sites
        s1 = fwd[mu, s0]
        s2 = fwd[mu, s1]
        a_str = th[:, mu, s0] + th[:, mu, s1]
        if abs(c_s) == 0.0:
            th_c[:, mu, :] = (a_str + math.pi) % (2.0 * math.pi) - math.pi
        else:
            Re, Im = np.cos(a_str), np.sin(a_str)
            for nu in range(4):
                if nu == mu:
                    continue
                s0p, s1p = fwd[nu, s0], fwd[nu, s1]
                ap = th[:, nu, s0] + th[:, mu, s0p] + th[:, mu, s1p] - th[:, nu, s2]
                s0m, s1m, s2m = bwd[nu, s0], bwd[nu, s1], bwd[nu, s2]
                am = -th[:, nu, s0m] + th[:, mu, s0m] + th[:, mu, s1m] + th[:, nu, s2m]
                Re = Re + c_s * (np.cos(ap) + np.cos(am))
                Im = Im + c_s * (np.sin(ap) + np.sin(am))
            th_c[:, mu, :] = np.arctan2(Im, Re)
    return th_c


def egz_f(r: np.ndarray, c_egz: float = C_EGZ) -> np.ndarray:
    return 1.0 - np.exp(-c_egz * r)


def su2_gauge_align_l1_egz(
    U: np.ndarray, Ut: np.ndarray, tbl: Dict[str, object], n_sweeps: int = 3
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
                u_o, ut_o = U_al[..., mu, sites, :], Ut[..., mu, sites, :]
                th_o = np.arccos(np.clip(np.sum(u_o * ut_o, axis=-1), -1.0, 1.0))
                r_o = SQRT2 * th_o
                f_old += 1.0 - np.exp(-C_EGZ * r_o)
                w_o = (C_EGZ * np.exp(-C_EGZ * r_o)) / np.maximum(np.sin(th_o), 0.025)
                K += w_o[..., None] * q_mul_dag_b(u_o, ut_o)

                bs = bwd[mu, sites]
                u_i, ut_i = U_al[..., mu, bs, :], Ut[..., mu, bs, :]
                th_i = np.arccos(np.clip(np.sum(u_i * ut_i, axis=-1), -1.0, 1.0))
                r_i = SQRT2 * th_i
                f_old += 1.0 - np.exp(-C_EGZ * r_i)
                w_i = (C_EGZ * np.exp(-C_EGZ * r_i)) / np.maximum(np.sin(th_i), 0.025)
                K += w_i[..., None] * q_mul_dag_a(u_i, ut_i)

            g = q_dag(K)
            gn = np.linalg.norm(g, axis=-1, keepdims=True)
            g = np.where(gn > 1e-12, g / np.maximum(gn, 1e-30), id_q)
            gd = q_dag(g)
            f_new = np.zeros_like(f_old)
            for mu in range(4):
                c_on = np.clip(np.sum(q_mul(g, U_al[..., mu, sites, :]) * Ut[..., mu, sites, :], axis=-1), -1.0, 1.0)
                f_new += 1.0 - np.exp(-C_EGZ * SQRT2 * np.arccos(c_on))
                bs = bwd[mu, sites]
                c_in = np.clip(np.sum(q_mul(U_al[..., mu, bs, :], gd) * Ut[..., mu, bs, :], axis=-1), -1.0, 1.0)
                f_new += 1.0 - np.exp(-C_EGZ * SQRT2 * np.arccos(c_in))
            g_use = np.where((f_new < f_old)[..., None], g, id_q)
            gd_use = q_dag(g_use)
            for mu in range(4):
                U_al[..., mu, sites, :] = q_mul(g_use, U_al[..., mu, sites, :])
                bs = bwd[mu, sites]
                U_al[..., mu, bs, :] = q_mul(U_al[..., mu, bs, :], gd_use)
    U_al /= np.linalg.norm(U_al, axis=-1, keepdims=True)
    return U_al


def u1_gauge_align_l1_egz(
    th: np.ndarray, tht: np.ndarray, tbl: Dict[str, object], n_sweeps: int = 3
) -> np.ndarray:
    """Exact Majorize-Minimize monotone l^1-concave relative gauge alignment on U(1)."""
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
                f_old += 1.0 - np.exp(-C_EGZ * r_o)
                w_o = (C_EGZ * np.exp(-C_EGZ * r_o)) / np.maximum(np.sin(np.minimum(r_o, math.pi - 1e-4)), 0.025)
                C += w_o * np.cos(d_o)
                S += w_o * np.sin(d_o)

                bs = bwd[mu, sites]
                d_i = (th_al[..., mu, bs] - tht[..., mu, bs] + math.pi) % (2.0 * math.pi) - math.pi
                r_i = np.abs(d_i)
                f_old += 1.0 - np.exp(-C_EGZ * r_i)
                w_i = (C_EGZ * np.exp(-C_EGZ * r_i)) / np.maximum(np.sin(np.minimum(r_i, math.pi - 1e-4)), 0.025)
                C += w_i * np.cos(d_i)
                S -= w_i * np.sin(d_i)
            a = np.arctan2(-S, C)
            f_new = np.zeros_like(f_old)
            for mu in range(4):
                d_on = (th_al[..., mu, sites] + a - tht[..., mu, sites] + math.pi) % (2.0 * math.pi) - math.pi
                f_new += 1.0 - np.exp(-C_EGZ * np.abs(d_on))
                bs = bwd[mu, sites]
                d_in = (th_al[..., mu, bs] - a - tht[..., mu, bs] + math.pi) % (2.0 * math.pi) - math.pi
                f_new += 1.0 - np.exp(-C_EGZ * np.abs(d_in))
            a_use = np.where(f_new < f_old, a, 0.0)
            for mu in range(4):
                th_al[..., mu, sites] += a_use
                bs = bwd[mu, sites]
                th_al[..., mu, bs] -= a_use
    return (th_al + math.pi) % (2.0 * math.pi) - math.pi


def su2_6op_all_envs_and_grad(
    U: np.ndarray, betas: Tuple[float, ...], fwd: np.ndarray, bwd: np.ndarray, return_envs: bool = False
) -> Tuple[Optional[Dict[str, np.ndarray]], np.ndarray]:
    """Compute exact 6-op canonical gradient nabla_l S[U] (and optionally per-operator staple envs)."""
    b1, b2, b3, b4, b5, b6 = betas
    V = U.shape[-2]
    all_sites = np.arange(V, dtype=np.int64)
    Vf, Vb = su2_build_plaq_staple_cache(U, fwd, bwd)
    L2 = su2_double_links(U, fwd) if abs(b4) > 0.0 else None

    grad = np.empty(U.shape[:-1] + (3,), dtype=np.float64)
    envs: Optional[Dict[str, np.ndarray]] = None
    if return_envs:
        envs = {
            "Vp": np.empty(U.shape[:-3] + (4, 6, V, 4), dtype=np.float64),
            "W4": np.zeros_like(U),
            "W5": np.zeros_like(U),
            "W6": np.zeros_like(U),
        }

    for mu in range(4):
        u_mu = U[..., mu, :, :]
        Vp = su2_plaq_staples_6_from_cache(Vf, Vb, mu, all_sites)
        Mp = q_mul(Vp, u_mu[..., None, :, :])
        cp = Mp[..., 0:1]
        mp = Mp[..., 1:]
        g = b1 * np.sum(mp, axis=-3)
        if abs(b2) > 0.0:
            g = g + ((8.0 / 3.0) * b2) * np.sum(cp * mp, axis=-3)
        if abs(b3) > 0.0:
            g = g + b3 * np.sum((6.0 * cp * cp - 1.0) * mp, axis=-3)
        if return_envs:
            envs["Vp"][..., mu, :, :, :] = Vp
        if abs(b4) > 0.0:
            W4 = su2_rect_staple_sum_18_fast(U, L2, mu, all_sites, fwd, bwd)
            if return_envs:
                envs["W4"][..., mu, :, :] = W4
            g = g + b4 * q_mul(W4, u_mu)[..., 1:]
        if abs(b5) > 0.0:
            W5 = su2_chair_staple_sum_72_fast(U, Vf, Vb, mu, all_sites, fwd, bwd)
            if return_envs:
                envs["W5"][..., mu, :, :] = W5
            g = g + b5 * q_mul(W5, u_mu)[..., 1:]
        if abs(b6) > 0.0:
            W6 = su2_para_staple_sum_24_fast(U, mu, all_sites, fwd, bwd)
            if return_envs:
                envs["W6"][..., mu, :, :] = W6
            g = g + b6 * q_mul(W6, u_mu)[..., 1:]
        grad[..., mu, :, :] = INV_SQRT2 * g
    return envs, grad


def su2_6op_grad_from_env(
    U_link: np.ndarray, env: Dict[str, np.ndarray], betas: Tuple[float, ...]
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Return (g_L4, g_rect, g_chair, g_para, g_L6) canonical gradients at U_link in given env."""
    b1, b2, b3, b4, b5, b6 = betas
    Mp = q_mul(env["Vp"], U_link[..., None, :, :])
    cp = Mp[..., 0:1]
    mp = Mp[..., 1:]
    gL4 = b1 * np.sum(mp, axis=-3)
    if abs(b2) > 0.0:
        gL4 = gL4 + ((8.0 / 3.0) * b2) * np.sum(cp * mp, axis=-3)
    if abs(b3) > 0.0:
        gL4 = gL4 + b3 * np.sum((6.0 * cp * cp - 1.0) * mp, axis=-3)
    gL4 = INV_SQRT2 * gL4
    g4 = (b4 * INV_SQRT2) * q_mul(env["W4"], U_link)[..., 1:] if abs(b4) > 0.0 else np.zeros_like(gL4)
    g5 = (b5 * INV_SQRT2) * q_mul(env["W5"], U_link)[..., 1:] if abs(b5) > 0.0 else np.zeros_like(gL4)
    g6 = (b6 * INV_SQRT2) * q_mul(env["W6"], U_link)[..., 1:] if abs(b6) > 0.0 else np.zeros_like(gL4)
    return gL4, g4, g5, g6, g4 + g5 + g6


def su2_6op_egz_drift_balance(
    U: np.ndarray,
    Ut: np.ndarray,
    env1: Dict[str, np.ndarray],
    env2: Dict[str, np.ndarray],
    betas: Tuple[float, ...],
) -> Dict[str, float]:
    """Exact 6-operator per-link EGZ Dobrushin drift balance decomposed by L=4 vs L=6 (rect, chair, para)."""
    g1_L4, g1_4, g1_5, g1_6, g1_L6 = su2_6op_grad_from_env(U, env1, betas)
    g2_L4, g2_4, g2_5, g2_6, g2_L6 = su2_6op_grad_from_env(Ut, env2, betas)
    g1m_L4, g1m_4, g1m_5, g1m_6, g1m_L6 = su2_6op_grad_from_env(U, env2, betas)
    g2m_L4, g2m_4, g2m_5, g2m_6, g2m_L6 = su2_6op_grad_from_env(Ut, env1, betas)

    g1, g2 = g1_L4 + g1_L6, g2_L4 + g2_L6
    g1m, g2m = g1m_L4 + g1m_L6, g2m_L4 + g2m_L6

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
        np.sum(g1 * e1 - g2m * e2, axis=-1, keepdims=True)
        + np.sum(g1m * e1 - g2 * e2, axis=-1, keepdims=True)
    )

    def cross_b(ga: np.ndarray, gam: np.ndarray, gb: np.ndarray, gbm: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        bc = 0.5 * (
            np.sum((ga - gam) * e1, axis=-1, keepdims=True)
            + np.sum((gbm - gb) * e2, axis=-1, keepdims=True)
        )
        kk = np.linalg.norm(ga - gb, axis=-1, keepdims=True)
        return bc, kk

    bc_tot, kk_tot = cross_b(g1, g1m, g2, g2m)
    bc_L4, kk_L4 = cross_b(g1_L4, g1m_L4, g2_L4, g2m_L4)
    bc_L6, kk_L6 = cross_b(g1_L6, g1m_L6, g2_L6, g2m_L6)
    bc_4, kk_4 = cross_b(g1_4, g1m_4, g2_4, g2m_4)
    bc_5, kk_5 = cross_b(g1_5, g1m_5, g2_5, g2m_5)
    bc_6, kk_6 = cross_b(g1_6, g1m_6, g2_6, g2m_6)

    active = r > 1e-3
    refl_on = r >= max(EPS_SYNC_PURE, 1e-3)
    f_val = egz_f(r)
    fp = C_EGZ * np.exp(-C_EGZ * r)
    fpp = -(C_EGZ * C_EGZ) * np.exp(-C_EGZ * r)
    denom = max(float(np.mean(f_val)), 1e-12)

    k_ito = float(np.mean(np.where(refl_on, -4.0 * fpp, 0.0)) / denom)
    k_ric = float(np.mean(np.where(active, -fp * b_ric, 0.0)) / denom)
    k_self_act = float(np.mean(np.where(active, -fp * b_self, 0.0)) / denom)
    k_self_tot = k_ric + k_ito + k_self_act

    def dob_drag(bc: np.ndarray, kk: np.ndarray) -> float:
        return float(np.mean(np.where(active, fp * np.abs(bc), C_EGZ * kk)) / denom)

    k_cross_dob = dob_drag(bc_tot, kk_tot)
    k_cross_L4 = dob_drag(bc_L4, kk_L4)
    k_cross_L6 = dob_drag(bc_L6, kk_L6)
    k_cross_rect = dob_drag(bc_4, kk_4)
    k_cross_chair = dob_drag(bc_5, kk_5)
    k_cross_para = dob_drag(bc_6, kk_6)

    return {
        "kappa_ric": k_ric,
        "kappa_ito": k_ito,
        "kappa_self_act": k_self_act,
        "kappa_self_total": k_self_tot,
        "kappa_cross_dob": k_cross_dob,
        "kappa_cross_L4_dob": k_cross_L4,
        "kappa_cross_L6_dob": k_cross_L6,
        "kappa_cross_rect_dob": k_cross_rect,
        "kappa_cross_chair_dob": k_cross_chair,
        "kappa_cross_para_dob": k_cross_para,
        "kappa_cross_L6_triangle": k_cross_rect + k_cross_chair + k_cross_para,
        "dobrushin_margin": k_self_tot - k_cross_dob,
        "dobrushin_margin_shell_tri": k_self_tot - (k_cross_L4 + k_cross_L6),
    }


def su2_6op_coupled_step(
    U: np.ndarray,
    Ut: np.ndarray,
    betas: Tuple[float, ...],
    dt: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    return_envs: bool = False,
) -> Tuple[np.ndarray, ...]:
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    sig = math.sqrt(2.0 * dt)
    M = U.shape[0]
    envs_b, g_b = su2_6op_all_envs_and_grad(np.concatenate([U, Ut], axis=0), betas, fwd, bwd, return_envs=return_envs)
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
    w2_sync = np.where(1.0 + c > 1e-10, w1 - (w1_dot_U2 / np.maximum(1.0 + c, 1e-12)) * (U1 + U2), w1)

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
    w2 = np.where(r >= EPS_SYNC_PURE, w2_sync + delta_X * u2, w2_sync)

    xi2 = q_mul_dag_a(U2, w2)[..., 1:]
    Un = q_mul(U1, q_exp_can(sig * xi1))
    Un /= np.linalg.norm(Un, axis=-1, keepdims=True)
    Utn = q_mul(U2, q_exp_can(sig * xi2))
    Utn /= np.linalg.norm(Utn, axis=-1, keepdims=True)

    if return_envs:
        e1 = {k: v[:M] for k, v in envs_b.items()}
        e2 = {k: v[M:] for k, v in envs_b.items()}
        return Un, Utn, e1, e2
    return Un, Utn


def u1_6op_all_envs_and_grad(
    th: np.ndarray, betas: Tuple[float, ...], fwd: np.ndarray, bwd: np.ndarray, return_envs: bool = False
) -> Tuple[Optional[Dict[str, np.ndarray]], np.ndarray]:
    b1, b2, b3, b4, b5, b6 = betas
    V = th.shape[-1]
    all_sites = np.arange(V, dtype=np.int64)
    Z = np.exp(1j * th)
    Vf, Vb = u1_build_plaq_staple_cache(Z, fwd, bwd)
    L2 = u1_double_links(Z, fwd) if abs(b4) > 0.0 else None

    grad = np.empty_like(th)
    envs: Optional[Dict[str, np.ndarray]] = None
    if return_envs:
        envs = {
            "Vp": np.empty(th.shape[:-2] + (4, 6, V), dtype=np.complex128),
            "W4": np.zeros_like(Z),
            "W5": np.zeros_like(Z),
            "W6": np.zeros_like(Z),
        }
    for mu in range(4):
        z_mu = Z[..., mu, :]
        Vp = u1_plaq_staples_6_from_cache(Vf, Vb, mu, all_sites)
        Mp = Vp * z_mu[..., None, :]
        g = b1 * np.sum(Mp.imag, axis=-2)
        if abs(b2) > 0.0:
            g = g + (2.0 * b2) * np.sum((Mp * Mp).imag, axis=-2)
        if abs(b3) > 0.0:
            g = g + (3.0 * b3) * np.sum((Mp * Mp * Mp).imag, axis=-2)
        if return_envs:
            envs["Vp"][..., mu, :, :] = Vp
        if abs(b4) > 0.0:
            W4 = u1_rect_staple_sum_18_fast(Z, L2, mu, all_sites, fwd, bwd)
            if return_envs:
                envs["W4"][..., mu, :] = W4
            g = g + b4 * (W4 * z_mu).imag
        if abs(b5) > 0.0:
            W5 = u1_chair_staple_sum_72_fast(Z, Vf, Vb, mu, all_sites, fwd, bwd)
            if return_envs:
                envs["W5"][..., mu, :] = W5
            g = g + b5 * (W5 * z_mu).imag
        if abs(b6) > 0.0:
            W6 = u1_para_staple_sum_24_fast(Z, mu, all_sites, fwd, bwd)
            if return_envs:
                envs["W6"][..., mu, :] = W6
            g = g + b6 * (W6 * z_mu).imag
        grad[..., mu, :] = g
    return envs, grad


def u1_6op_grad_from_env(
    Z_link: np.ndarray, env: Dict[str, np.ndarray], betas: Tuple[float, ...]
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    b1, b2, b3, b4, b5, b6 = betas
    Mp = env["Vp"] * Z_link[..., None, :]
    gL4 = b1 * np.sum(Mp.imag, axis=-2)
    if abs(b2) > 0.0:
        gL4 = gL4 + (2.0 * b2) * np.sum((Mp * Mp).imag, axis=-2)
    if abs(b3) > 0.0:
        gL4 = gL4 + (3.0 * b3) * np.sum((Mp * Mp * Mp).imag, axis=-2)
    g4 = b4 * (env["W4"] * Z_link).imag if abs(b4) > 0.0 else np.zeros_like(gL4)
    g5 = b5 * (env["W5"] * Z_link).imag if abs(b5) > 0.0 else np.zeros_like(gL4)
    g6 = b6 * (env["W6"] * Z_link).imag if abs(b6) > 0.0 else np.zeros_like(gL4)
    return gL4, g4, g5, g6, g4 + g5 + g6


def u1_6op_egz_drift_balance(
    th: np.ndarray,
    tht: np.ndarray,
    env1: Dict[str, np.ndarray],
    env2: Dict[str, np.ndarray],
    betas: Tuple[float, ...],
) -> Dict[str, float]:
    Z1, Z2 = np.exp(1j * th), np.exp(1j * tht)
    g1_L4, g1_4, g1_5, g1_6, g1_L6 = u1_6op_grad_from_env(Z1, env1, betas)
    g2_L4, g2_4, g2_5, g2_6, g2_L6 = u1_6op_grad_from_env(Z2, env2, betas)
    g1m_L4, g1m_4, g1m_5, g1m_6, g1m_L6 = u1_6op_grad_from_env(Z1, env2, betas)
    g2m_L4, g2m_4, g2m_5, g2m_6, g2m_L6 = u1_6op_grad_from_env(Z2, env1, betas)

    g1, g2 = g1_L4 + g1_L6, g2_L4 + g2_L6
    g1m, g2m = g1m_L4 + g1m_L6, g2m_L4 + g2m_L6

    diff = (tht - th + math.pi) % (2.0 * math.pi) - math.pi
    r = np.abs(diff)
    e = np.where(diff >= 0.0, 1.0, -1.0)
    b_self = 0.5 * ((g1 - g2m) + (g1m - g2)) * e

    active = r > 1e-3
    f_val = egz_f(r)
    fp = C_EGZ * np.exp(-C_EGZ * r)
    fpp = -(C_EGZ * C_EGZ) * np.exp(-C_EGZ * r)
    denom = max(float(np.mean(f_val)), 1e-12)

    k_ito = float(np.mean(np.where(active, -4.0 * fpp, 0.0)) / denom)
    k_self_act = float(np.mean(np.where(active, -fp * b_self, 0.0)) / denom)
    k_self_tot = k_ito + k_self_act

    def dob_drag(ga: np.ndarray, gam: np.ndarray, gb: np.ndarray, gbm: np.ndarray) -> float:
        bc = 0.5 * ((ga - gam) + (gbm - gb)) * e
        kk = np.abs(ga - gb)
        return float(np.mean(np.where(active, fp * np.abs(bc), C_EGZ * kk)) / denom)

    k_cross_dob = dob_drag(g1, g1m, g2, g2m)
    k_cross_L4 = dob_drag(g1_L4, g1m_L4, g2_L4, g2m_L4)
    k_cross_L6 = dob_drag(g1_L6, g1m_L6, g2_L6, g2m_L6)
    k_cross_rect = dob_drag(g1_4, g1m_4, g2_4, g2m_4)
    k_cross_chair = dob_drag(g1_5, g1m_5, g2_5, g2m_5)
    k_cross_para = dob_drag(g1_6, g1m_6, g2_6, g2m_6)

    return {
        "kappa_ric": 0.0,
        "kappa_ito": k_ito,
        "kappa_self_act": k_self_act,
        "kappa_self_total": k_self_tot,
        "kappa_cross_dob": k_cross_dob,
        "kappa_cross_L4_dob": k_cross_L4,
        "kappa_cross_L6_dob": k_cross_L6,
        "kappa_cross_rect_dob": k_cross_rect,
        "kappa_cross_chair_dob": k_cross_chair,
        "kappa_cross_para_dob": k_cross_para,
        "dobrushin_margin": k_self_tot - k_cross_dob,
    }


def u1_6op_coupled_step(
    th: np.ndarray,
    tht: np.ndarray,
    betas: Tuple[float, ...],
    dt: float,
    tbl: Dict[str, object],
    rng: np.random.Generator,
    return_envs: bool = False,
) -> Tuple[np.ndarray, ...]:
    fwd, bwd = tbl["fwd"], tbl["bwd"]
    sig = math.sqrt(2.0 * dt)
    M = th.shape[0]
    envs_b, g_b = u1_6op_all_envs_and_grad(np.concatenate([th, tht], axis=0), betas, fwd, bwd, return_envs=return_envs)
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
    xi2 = np.where(r >= EPS_SYNC_PURE, xi1 + delta_X * e, xi1)

    th_new = (t1 + sig * xi1 + math.pi) % (2.0 * math.pi) - math.pi
    tht_new = (t2 + sig * xi2 + math.pi) % (2.0 * math.pi) - math.pi
    if return_envs:
        e1 = {k: v[:M] for k, v in envs_b.items()}
        e2 = {k: v[M:] for k, v in envs_b.items()}
        return th_new, tht_new, e1, e2
    return th_new, tht_new


def fit_decay_rate(ts: np.ndarray, vals_per_pair: np.ndarray, t_min: float = 0.10) -> Tuple[float, float]:
    mask = ts >= t_min - 1e-12
    t_sub = ts[mask]
    sub = vals_per_pair[mask]
    mean_curve = np.mean(sub, axis=1)
    above = mean_curve > 5e-4
    if np.sum(above) >= 3:
        t_sub, sub, mean_curve = t_sub[above], sub[above], mean_curve[above]
    M = sub.shape[1]
    kappa_full = -float(np.polyfit(t_sub, np.log(np.maximum(mean_curve, 1e-12)), 1)[0])
    if M <= 1:
        return kappa_full, 0.0
    jk = np.array([
        -float(np.polyfit(t_sub, np.log(np.maximum(np.delete(sub, m, axis=1).mean(axis=1), 1e-12)), 1)[0])
        for m in range(M)
    ])
    return kappa_full, float(math.sqrt((M - 1.0) / M * float(np.sum((jk - np.mean(jk)) ** 2))))


def run_su2_6op_egz_audit(
    betas: Tuple[float, ...],
    tbl: Dict[str, object],
    rng: np.random.Generator,
    M_pairs: int = 3,
    dt: float = 0.015,
    n_steps: int = 32,
    n_therm: int = 6,
) -> Dict[str, object]:
    """Run exact 6-operator l^1-EGZ reflection coupling & Dobrushin polymer-tail audit on SU(2)."""
    V = int(tbl["V"])
    U_all = su2_random_hot(2 * M_pairs, V, rng)
    su2_thermalize_6op(U_all, betas, tbl, rng, n_sweeps=n_therm, n_hits=1)
    U, Ut = U_all[:M_pairs], U_all[M_pairs:]
    U = su2_gauge_align_l1_egz(U, Ut, tbl, n_sweeps=4)

    ts = [0.0]
    rho_hist, coal_hist = [], []
    drift_samples: List[Dict[str, float]] = []

    def measure(Ua: np.ndarray, Ub: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        r = SQRT2 * np.arccos(np.clip(np.sum(Ua * Ub, axis=-1), -1.0, 1.0))
        return np.mean(egz_f(r), axis=(-2, -1)), np.mean(r < EPS_COAL, axis=(-2, -1))

    rh0, pc0 = measure(U, Ut)
    rho_hist.append(rh0)
    coal_hist.append(pc0)

    for step in range(1, n_steps + 1):
        if step in (18, 27, 34):
            Un, Utn, e1, e2 = su2_6op_coupled_step(U, Ut, betas, dt, tbl, rng, return_envs=True)
            rho_now = float(np.mean(egz_f(SQRT2 * np.arccos(np.clip(np.sum(U * Ut, axis=-1), -1.0, 1.0)))))
            if rho_now > 1e-3:
                drift_samples.append(su2_6op_egz_drift_balance(U, Ut, e1, e2, betas))
            U, Ut = Un, Utn
        else:
            U, Ut = su2_6op_coupled_step(U, Ut, betas, dt, tbl, rng, return_envs=False)
        if step % 9 == 0:
            U = su2_gauge_align_l1_egz(U, Ut, tbl, n_sweeps=3)
            ts.append(step * dt)
            rh, pc = measure(U, Ut)
            rho_hist.append(rh)
            coal_hist.append(pc)

    k_rho, k_rho_e = fit_decay_rate(np.array(ts), np.array(rho_hist))
    avg_bal = {k: float(np.mean([d[k] for d in drift_samples])) for k in drift_samples[0].keys()} if drift_samples else {}

    # Polymer-tail bound (Lean Theorem #5):
    # Perimeter L=4 drag d0 = kappa_cross_L4_dob; perimeter L=6 drag d1 = kappa_cross_L6_dob.
    # Exponential perimeter-step decay r = exp(-alpha) = d1 / d0 (for d0 > 0).
    # Leading L=8 shell amplitude C_poly = d1 * r.
    # Conservative Lean #5 bound summing sum_{m>=1} m * C_poly * r^{m-1} = C_poly / (1 - r)^2.
    # Also compute pure geometric tail C_poly / (1 - r) and triangle-L6 bound for transparency.
    d0 = float(avg_bal.get("kappa_cross_L4_dob", 0.0))
    d1 = float(avg_bal.get("kappa_cross_L6_dob", 0.0))
    d1_tri = float(avg_bal.get("kappa_cross_L6_triangle", 0.0))
    dob_loc = float(avg_bal.get("dobrushin_margin", 0.0))

    r_drag = (d1 / d0) if d0 > 1e-12 else 0.0
    alpha_decay = -math.log(max(r_drag, 1e-12)) if r_drag > 0.0 else float("inf")
    if r_drag < 0.999:
        c_poly = d1 * r_drag
        kappa_tail_lean5 = c_poly / ((1.0 - r_drag) ** 2)
        kappa_tail_geom = c_poly / (1.0 - r_drag)
    else:
        c_poly = d1 * r_drag
        kappa_tail_lean5 = 1e6
        kappa_tail_geom = 1e6

    r_tri = (d1_tri / d0) if d0 > 1e-12 else 0.0
    if r_tri < 0.999:
        c_poly_tri = d1_tri * r_tri
        kappa_tail_tri_lean5 = c_poly_tri / ((1.0 - r_tri) ** 2)
    else:
        c_poly_tri = d1_tri * r_tri
        kappa_tail_tri_lean5 = 1e6

    return {
        "L": int(tbl["L"]),
        "M_pairs": M_pairs,
        "betas": [float(x) for x in betas],
        "kappa_rho": k_rho,
        "kappa_rho_err": k_rho_e,
        "p_coal_final": float(np.mean(coal_hist[-1])),
        "drift_balance": avg_bal,
        "dobrushin_margin_loc": dob_loc,
        "polymer_tail": {
            "d0_L4_drag": d0,
            "d1_L6_drag": d1,
            "d1_L6_triangle_drag": d1_tri,
            "r_decay_L4_to_L6": float(r_drag),
            "alpha_perimeter_decay": float(alpha_decay) if math.isfinite(alpha_decay) else 99.0,
            "C_poly_L8": float(c_poly),
            "kappa_tail_lean5": float(kappa_tail_lean5),
            "kappa_tail_geom": float(kappa_tail_geom),
            "margin_untruncated_lean5": float(dob_loc - kappa_tail_lean5),
            "margin_untruncated_geom": float(dob_loc - kappa_tail_geom),
            "r_decay_triangle": float(r_tri),
            "kappa_tail_triangle_lean5": float(kappa_tail_tri_lean5),
            "margin_untruncated_triangle_lean5": float(dob_loc - kappa_tail_tri_lean5),
        },
    }


def run_u1_6op_egz_audit(
    betas: Tuple[float, ...],
    tbl: Dict[str, object],
    rng: np.random.Generator,
    M_pairs: int = 3,
    dt: float = 0.015,
    n_steps: int = 32,
    n_therm: int = 6,
    warm_ordered: bool = True,
) -> Dict[str, object]:
    """Run exact 6-operator l^1-EGZ reflection coupling & Dobrushin audit on compact U(1)."""
    V = int(tbl["V"])
    if warm_ordered:
        th_all = rng.normal(0.0, 0.25, size=(2 * M_pairs, 4, V))
        th_all = (th_all + math.pi) % (2.0 * math.pi) - math.pi
    else:
        th_all = u1_random_hot(2 * M_pairs, V, rng)
    u1_thermalize_6op(th_all, betas, tbl, rng, n_sweeps=n_therm, n_hits=3)
    th, tht = th_all[:M_pairs], th_all[M_pairs:]
    th = u1_gauge_align_l1_egz(th, tht, tbl, n_sweeps=4)

    ts = [0.0]
    rho_hist, coal_hist = [], []
    drift_samples: List[Dict[str, float]] = []

    def measure(ta: np.ndarray, tb: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        r = np.abs((tb - ta + math.pi) % (2.0 * math.pi) - math.pi)
        return np.mean(egz_f(r), axis=(-2, -1)), np.mean(r < EPS_COAL, axis=(-2, -1))

    rh0, pc0 = measure(th, tht)
    rho_hist.append(rh0)
    coal_hist.append(pc0)

    for step in range(1, n_steps + 1):
        if step in (16, 24, 30):
            tn, ttn, e1, e2 = u1_6op_coupled_step(th, tht, betas, dt, tbl, rng, return_envs=True)
            rho_now = float(np.mean(egz_f(np.abs((tht - th + math.pi) % (2.0 * math.pi) - math.pi))))
            if rho_now > 1e-3:
                drift_samples.append(u1_6op_egz_drift_balance(th, tht, e1, e2, betas))
            th, tht = tn, ttn
        else:
            th, tht = u1_6op_coupled_step(th, tht, betas, dt, tbl, rng, return_envs=False)
        if step % 8 == 0:
            th = u1_gauge_align_l1_egz(th, tht, tbl, n_sweeps=3)
            ts.append(step * dt)
            rh, pc = measure(th, tht)
            rho_hist.append(rh)
            coal_hist.append(pc)

    k_rho, k_rho_e = fit_decay_rate(np.array(ts), np.array(rho_hist))
    avg_bal = {k: float(np.mean([d[k] for d in drift_samples])) for k in drift_samples[0].keys()} if drift_samples else {}
    d0 = float(avg_bal.get("kappa_cross_L4_dob", 0.0))
    d1 = float(avg_bal.get("kappa_cross_L6_dob", 0.0))
    return {
        "L": int(tbl["L"]),
        "M_pairs": M_pairs,
        "betas": [float(x) for x in betas],
        "kappa_rho": k_rho,
        "kappa_rho_err": k_rho_e,
        "p_coal_final": float(np.mean(coal_hist[-1])),
        "drift_balance": avg_bal,
        "dobrushin_margin_loc": float(avg_bal.get("dobrushin_margin", 0.0)),
        "r_decay_L4_to_L6": float(d1 / d0) if d0 > 1e-12 else 0.0,
    }


# =============================================================================
# 7. EXPERIMENT 1 RUNNERS: 6-OP CALIBRATION, SU(2) MCRG+TAIL, U(1) COULOMB LITMUS
# =============================================================================

def run_exp1a_6op_calibration(tbl4: Dict[str, object], rng: np.random.Generator) -> Dict[str, object]:
    """Verify exact 6-operator Schwinger-Dyson recovery on known synthetic 6-coupling actions (L=4)."""
    V4 = int(tbl4["V"])
    fwd4, bwd4 = tbl4["fwd"], tbl4["bwd"]

    # Synthetic 6-coupling SU(2) action: (b1, b2, b3, b4, b5, b6)
    true_su2 = (1.60, 0.20, -0.06, -0.08, 0.04, 0.05)
    U = su2_random_hot(10, V4, rng)
    su2_thermalize_6op(U, true_su2, tbl4, rng, n_sweeps=11, n_hits=1)
    snaps = []
    for _ in range(3):
        su2_thermalize_6op(U, true_su2, tbl4, rng, n_sweeps=2, n_hits=1)
        snaps.append(U.copy())
    sd_su2 = su2_6op_schwinger_dyson(np.concatenate(snaps, axis=0), fwd4, bwd4)
    err_su2 = [float(abs(sd_su2["betas"][i] - true_su2[i])) for i in range(6)]
    z_su2 = [float((sd_su2["betas"][i] - true_su2[i]) / max(sd_su2["betas_err"][i], 1e-12)) for i in range(6)]
    assert max(err_su2) < 0.11, f"SU(2) 6-op calibration failed: true={true_su2}, rec={sd_su2['betas']}"

    # Synthetic 6-coupling U(1) action: (b1, b2, b3, b4, b5, b6)
    # Note: in weak-coupling U(1), the Luscher-Weisz linear combination 8*O1 - O5 + O6
    # vanishes at O(A^2) by the Abelian Bianchi identity; calibrating at moderate coupling
    # (b1=0.65, beta_tree=0.92) keeps all 6 operators well-conditioned.
    true_u1 = (0.65, 0.10, -0.05, -0.05, 0.03, 0.04)
    th = u1_random_hot(14, V4, rng)
    u1_thermalize_6op(th, true_u1, tbl4, rng, n_sweeps=11, n_hits=3)
    snaps_u1 = []
    for _ in range(3):
        u1_thermalize_6op(th, true_u1, tbl4, rng, n_sweeps=2, n_hits=3)
        snaps_u1.append(th.copy())
    sd_u1 = u1_6op_schwinger_dyson(np.concatenate(snaps_u1, axis=0), fwd4, bwd4)
    err_u1 = [float(abs(sd_u1["betas"][i] - true_u1[i])) for i in range(6)]
    z_u1 = [float((sd_u1["betas"][i] - true_u1[i]) / max(sd_u1["betas_err"][i], 1e-12)) for i in range(6)]
    assert max(err_u1) < 0.08, f"U(1) 6-op calibration failed: true={true_u1}, rec={sd_u1['betas']}"

    return {
        "L": 4,
        "su2": {"true": list(true_su2), "recovered": sd_su2, "abs_errors": err_su2, "z_scores": z_su2},
        "u1": {"true": list(true_u1), "recovered": sd_u1, "abs_errors": err_u1, "z_scores": z_u1},
    }


def run_exp1b_su2_6op_mcrg_and_tail(
    tbl3: Dict[str, object],
    tbl4: Dict[str, object],
    tbl6: Dict[str, object],
    rng: np.random.Generator,
) -> Dict[str, object]:
    """
    4D SU(2):
      1. Single-step L=6->3 6-op SD scan across beta in {1.50, 1.90, 2.10, 2.30, 2.50} (c_s=0.25)
         (also provides exact 4D MC data for Experiment 2 Tomboulis IVT matching!).
      2. 3-step 6-op Matched-Action MCRG trajectory from beta_0 = 2.50 (k=0->1->2->3).
      3. Full 6-op l^1-EGZ Dobrushin + Infinite-Operator Polymer-Tail Audit (L=3 & L=4).
    """
    V6 = int(tbl6["V"])
    fwd3, bwd3 = tbl3["fwd"], tbl3["bwd"]
    betas_scan = [1.50, 1.90, 2.10, 2.30, 2.50]
    scan_list: List[Dict[str, object]] = []

    for bv in betas_scan:
        U6 = su2_random_hot(8, V6, rng)
        su2_thermalize_wilson_hb_or(U6, bv, tbl6, rng, n_sweeps=12, or_per_hb=2)
        snaps_c, fine_plq = [], []
        for _ in range(3):
            su2_thermalize_wilson_hb_or(U6, bv, tbl6, rng, n_sweeps=2, or_per_hb=2)
            fine_plq.append(float(np.mean(su2_plaquettes(U6, tbl6["fwd"]))))
            snaps_c.append(su2_block_2to4(U6, tbl6, c_s=0.25))
        sd = su2_6op_schwinger_dyson(np.concatenate(snaps_c, axis=0), fwd3, bwd3)
        sd["beta_bare"] = float(bv)
        sd["fine_plaq_mean"] = float(np.mean(fine_plq))
        sd["coarse_plaq_mean"] = float(sd["plaq_mean"])
        scan_list.append(sd)

    # 3-Step 6-Op Matched-Action MCRG from beta_0 = 2.50 (reusing k=1 from scan!)
    s1 = [r for r in scan_list if abs(r["beta_bare"] - 2.50) < 1e-6][0]
    traj: List[Dict[str, object]] = [
        {
            "step_k": 0,
            "scale_factor": 1,
            "betas": [2.50, 0.0, 0.0, 0.0, 0.0, 0.0],
            "betas_err": [0.0] * 6,
            "beta_1op_SD": 2.50,
            "beta_eff_tree_6op": 2.50,
            "beta_eff_tree_6op_err": 0.0,
            "beta_eff_tree_3op": 2.50,
            "cond_M": 1.0,
            "unfitted_2x2_rms_residual_6op": 0.0,
            "unfitted_2x2_rms_residual_3op": 0.0,
            "unfitted_2x2_rms_residual_1op": 0.0,
            "fine_plaq_mean": float(s1["fine_plaq_mean"]),
            "coarse_plaq_mean": float(s1["fine_plaq_mean"]),
        },
        dict(s1, step_k=1, scale_factor=2),
    ]

    cur = tuple(float(x) for x in s1["betas"])
    for k in (2, 3):
        U6 = su2_random_hot(6, V6, rng)
        su2_thermalize_6op(U6, cur, tbl6, rng, n_sweeps=6, n_hits=1)
        snaps_c, fine_plq = [], []
        for _ in range(3):
            su2_thermalize_6op(U6, cur, tbl6, rng, n_sweeps=2, n_hits=1)
            fine_plq.append(float(np.mean(su2_plaquettes(U6, tbl6["fwd"]))))
            snaps_c.append(su2_block_2to4(U6, tbl6, c_s=0.25))
        sd = su2_6op_schwinger_dyson(np.concatenate(snaps_c, axis=0), fwd3, bwd3)
        sd["step_k"] = k
        sd["scale_factor"] = 2 ** k
        sd["fine_plaq_mean"] = float(np.mean(fine_plq))
        sd["coarse_plaq_mean"] = float(sd["plaq_mean"])
        traj.append(sd)
        cur = tuple(float(x) for x in sd["betas"])

    # Exact 6-Op EGZ Dobrushin & Polymer-Tail Audit across k=0, 1, 2, 3 (L=4 + L=3 check at k=2,3)
    audits: List[Dict[str, object]] = []
    for rec in traj:
        k = int(rec["step_k"])
        b_tup = tuple(float(x) for x in rec["betas"])
        nt_k = 14 if k == 0 else 7
        aud_L4 = run_su2_6op_egz_audit(b_tup, tbl4, rng, M_pairs=3, dt=0.0125, n_steps=36, n_therm=nt_k)
        aud_L3 = (
            run_su2_6op_egz_audit(b_tup, tbl3, rng, M_pairs=3, dt=0.0125, n_steps=36, n_therm=7)
            if k in (2, 3)
            else None
        )
        audits.append({
            "step_k": k,
            "scale_factor": 2 ** k,
            "betas": list(b_tup),
            "beta_eff_tree_6op": float(rec["beta_eff_tree_6op"]),
            "L4_6op": aud_L4,
            "L3_6op": aud_L3,
        })

    return {
        "betas_scan": betas_scan,
        "single_step_L6_to_L3_cs0.25": scan_list,
        "mcrg_3step_beta2.50_cs0.25": traj,
        "egz_polymer_tail_audits": audits,
    }


def run_exp1c_u1_6op_coulomb_litmus(
    tbl3: Dict[str, object],
    tbl4: Dict[str, object],
    tbl6: Dict[str, object],
    rng: np.random.Generator,
) -> Dict[str, object]:
    """
    4D Compact U(1):
      1. Single-step L=6->3 6-op SD scan across beta in {0.60, 0.80, 1.05, 1.40, 1.80} (c_s=0.25)
         (also provides exact 4D MC data for Experiment 2 Tomboulis IVT matching!).
      2. 3-step 6-op Matched-Action MCRG trajectories for Coulomb beta_0 = 1.40 and 1.80
         testing whether O_5 (chair) & O_6 (parallelogram) cure beta_eff^{tree} < 0
         while keeping Dob_m < 0 strictly negative across ALL k = 0, 1, 2, 3!
    """
    V6 = int(tbl6["V"])
    fwd3, bwd3 = tbl3["fwd"], tbl3["bwd"]
    betas_scan = [0.60, 0.80, 1.05, 1.40, 1.80]
    scan_list: List[Dict[str, object]] = []

    for bv in betas_scan:
        if bv > 1.02:
            th6 = rng.normal(0.0, 0.25, size=(8, 4, V6))
            th6 = (th6 + math.pi) % (2.0 * math.pi) - math.pi
        else:
            th6 = u1_random_hot(8, V6, rng)
        u1_thermalize_6op(th6, (bv, 0.0, 0.0, 0.0, 0.0, 0.0), tbl6, rng, n_sweeps=12, n_hits=3)
        snaps_c, fine_plq = [], []
        for _ in range(3):
            u1_thermalize_6op(th6, (bv, 0.0, 0.0, 0.0, 0.0, 0.0), tbl6, rng, n_sweeps=2, n_hits=3)
            fine_plq.append(float(np.mean(u1_plaquettes(th6, tbl6["fwd"]))))
            snaps_c.append(u1_block_2to4(th6, tbl6, c_s=0.25))
        sd = u1_6op_schwinger_dyson(np.concatenate(snaps_c, axis=0), fwd3, bwd3)
        sd["beta_bare"] = float(bv)
        sd["fine_plaq_mean"] = float(np.mean(fine_plq))
        sd["coarse_plaq_mean"] = float(sd["plaq_mean"])
        scan_list.append(sd)

    # 3-step 6-op MCRG + 6-op EGZ audits for Coulomb beta_0 = 1.40, 1.80
    coulomb_cases: Dict[str, object] = {}
    for bv in (1.40, 1.80):
        s1 = [r for r in scan_list if abs(r["beta_bare"] - bv) < 1e-6][0]
        traj: List[Dict[str, object]] = [
            {
                "step_k": 0,
                "scale_factor": 1,
                "betas": [bv, 0.0, 0.0, 0.0, 0.0, 0.0],
                "betas_err": [0.0] * 6,
                "beta_1op_SD": bv,
                "beta_eff_tree_6op": bv,
                "beta_eff_tree_6op_err": 0.0,
                "beta_eff_tree_3op": bv,
                "cond_M": 1.0,
                "unfitted_2x2_rms_residual_6op": 0.0,
                "unfitted_2x2_rms_residual_3op": 0.0,
                "unfitted_2x2_rms_residual_1op": 0.0,
                "fine_plaq_mean": float(s1["fine_plaq_mean"]),
                "coarse_plaq_mean": float(s1["fine_plaq_mean"]),
            },
            dict(s1, step_k=1, scale_factor=2),
        ]
        cur = tuple(float(x) for x in s1["betas"])
        for k in (2, 3):
            th6 = rng.normal(0.0, 0.25, size=(6, 4, V6))
            th6 = (th6 + math.pi) % (2.0 * math.pi) - math.pi
            u1_thermalize_6op(th6, cur, tbl6, rng, n_sweeps=8, n_hits=3)
            snaps_c, fine_plq = [], []
            for _ in range(3):
                u1_thermalize_6op(th6, cur, tbl6, rng, n_sweeps=2, n_hits=3)
                fine_plq.append(float(np.mean(u1_plaquettes(th6, tbl6["fwd"]))))
                snaps_c.append(u1_block_2to4(th6, tbl6, c_s=0.25))
            sd = u1_6op_schwinger_dyson(np.concatenate(snaps_c, axis=0), fwd3, bwd3)
            sd["step_k"] = k
            sd["scale_factor"] = 2 ** k
            sd["fine_plaq_mean"] = float(np.mean(fine_plq))
            sd["coarse_plaq_mean"] = float(sd["plaq_mean"])
            traj.append(sd)
            cur = tuple(float(x) for x in sd["betas"])

        audits = []
        for rec in traj:
            k = int(rec["step_k"])
            b_tup = tuple(float(x) for x in rec["betas"])
            aud_L4 = run_u1_6op_egz_audit(b_tup, tbl4, rng, M_pairs=3, dt=0.015, n_steps=32, n_therm=6, warm_ordered=True)
            audits.append({
                "step_k": k,
                "scale_factor": 2 ** k,
                "betas": list(b_tup),
                "beta_eff_tree_6op": float(rec["beta_eff_tree_6op"]),
                "beta_eff_tree_3op": float(rec["beta_eff_tree_3op"]),
                "L4_6op": aud_L4,
            })

        coulomb_cases[f"u1_beta{bv:.2f}_cs0.25"] = {
            "beta_0": bv,
            "mcrg_trajectory": traj,
            "egz_audits": audits,
        }

    return {
        "betas_scan": betas_scan,
        "single_step_L6_to_L3_cs0.25": scan_list,
        "coulomb_trajectories": coulomb_cases,
    }


# =============================================================================
# 8. EXPERIMENT 2: EXACT 4D SU(2) vs U(1) HEAT-KERNEL MK & TOMBOULIS IVT alpha*
# =============================================================================

def run_exp2_heat_kernel_mk_and_tomboulis_ivt(
    exp1b: Dict[str, object], exp1c: Dict[str, object]
) -> Dict[str, object]:
    """
    Exact 4D SU(2) (j=0, 1/2, ..., 8; 17 irreps) vs. 4D U(1) (n=-12..+12; 25 modes)
    Heat-Kernel / Wilson Migdal-Kadanoff & Tomboulis reflection-positive decimation
    with bond-moving power p(alpha) = 1 + 3*alpha in [1, 4] (extended smoothly to >1
    when matching U(1) Coulomb without artificial clamping!).
    """
    # --- 1. Exact SU(2) character quadrature on [0, pi] ---
    N_su2 = 256
    m_idx = np.arange(1, N_su2 + 1, dtype=np.float64)
    th_s = m_idx * math.pi / (N_su2 + 1.0)
    w_s = (2.0 / (N_su2 + 1.0)) * (np.sin(th_s) ** 2)
    js = np.arange(17, dtype=np.float64) * 0.5  # j = 0, 1/2, ..., 8
    ds = 2.0 * js + 1.0
    chi = np.sin(np.outer(ds, th_s)) / np.sin(th_s)[None, :]  # (17, N_su2)

    # Verification 1a: Exact character orthonormality (<1e-14)
    su2_ortho_err = float(np.max(np.abs((chi * w_s[None, :]) @ chi.T - np.eye(17))))
    assert su2_ortho_err < 1e-14, f"SU(2) ortho err: {su2_ortho_err}"

    # Verification 1b: Exact continuum Poisson-summed Gaussian heat kernel on S^3 (<1e-14)
    # Haar-normalized K_t(th) = sum_j d_j exp(-4 j(j+1) t) chi_j(th)
    #                         = Vol(S^3) * e^t / (4 pi t)^{3/2} sum_{n in Z} ((th + 2 pi n) / sin(th)) exp(-(th + 2 pi n)^2 / (4 t))
    # where Vol(S^3) = 2 pi^2 -> prefactor = sqrt(pi) * e^t / (4 t^{3/2})!
    t_test = 0.20
    c_hk_test = np.exp(-4.0 * js * (js + 1.0) * t_test)
    K_char = (ds * c_hk_test) @ chi
    K_pois = np.zeros_like(th_s)
    pref = (2.0 * math.pi * math.pi) * math.exp(t_test) / ((4.0 * math.pi * t_test) ** 1.5)
    for n_w in range(-6, 7):
        ang = th_s + 2.0 * math.pi * n_w
        K_pois += pref * (ang / np.sin(th_s)) * np.exp(-(ang * ang) / (4.0 * t_test))
    su2_hk_gauss_err = float(np.max(np.abs(K_char - K_pois)) / np.max(np.abs(K_pois)))
    assert su2_hk_gauss_err < 1e-14, f"SU(2) HK Poisson-Gaussian err: {su2_hk_gauss_err}"

    # Verification 1c: Exact 2x2 convolution identity (K_t * K_t * K_t * K_t = K_{4t}) (<1e-14)
    c_conv = (chi @ (w_s * K_char)) / ds
    K_conv4 = (ds * (c_conv ** 4)) @ chi
    K_4t = (ds * np.exp(-4.0 * js * (js + 1.0) * (4.0 * t_test))) @ chi
    su2_conv_err = float(np.max(np.abs(K_conv4 - K_4t)) / np.max(np.abs(K_4t)))
    assert su2_conv_err < 1e-14, f"SU(2) convolution err: {su2_conv_err}"

    # --- 2. Exact U(1) Fourier quadrature on [-pi, pi) ---
    N_u1 = 256
    th_u = np.linspace(-math.pi, math.pi, N_u1, endpoint=False)
    ns = np.arange(-12, 13, dtype=np.float64)
    E_u = np.exp(1j * np.outer(ns, th_u))  # (25, N_u1)
    idx0_u = 12
    idx1_u = 13

    # Verification 2a: U(1) Fourier orthonormality (<1e-14)
    u1_ortho_err = float(np.max(np.abs((E_u @ np.conj(E_u.T)) / N_u1 - np.eye(25))))
    assert u1_ortho_err < 1e-14

    # Verification 2b: Exact Villain / Poisson-summed Gaussian heat kernel (<1e-14)
    b_u_test = 1.6
    K_u_char = np.real(np.exp(-(ns ** 2) / (2.0 * b_u_test)) @ E_u)
    K_u_pois = np.zeros_like(th_u)
    pref_u = math.sqrt(2.0 * math.pi * b_u_test)
    for m_w in range(-6, 7):
        ang = th_u - 2.0 * math.pi * m_w
        K_u_pois += pref_u * np.exp(-0.5 * b_u_test * ang * ang)
    u1_hk_gauss_err = float(np.max(np.abs(K_u_char - K_u_pois)) / np.max(np.abs(K_u_pois)))
    assert u1_hk_gauss_err < 1e-14, f"U(1) Villain Poisson err: {u1_hk_gauss_err}"

    # Verification 2c: Exact U(1) 2x2 convolution identity (<1e-14)
    cu_conv = np.real(E_u @ K_u_char) / N_u1
    Ku_conv4 = np.real((cu_conv ** 4) @ E_u)
    Ku_4 = np.real(np.exp(-(ns ** 2) / (2.0 * (b_u_test / 4.0))) @ E_u)
    u1_conv_err = float(np.max(np.abs(Ku_conv4 - Ku_4)) / np.max(np.abs(Ku_4)))
    assert u1_conv_err < 1e-14

    # --- 3. Exact Kadanoff / Tomboulis Decimation Maps (p(alpha) = 1 + 3*alpha) ---
    cos_s = np.cos(th_s)
    cos_u = np.cos(th_u)

    def su2_u12_wilson(beta: float) -> float:
        F = np.exp(beta * cos_s)
        return float(np.sum(w_s * F * cos_s) / np.sum(w_s * F))

    def su2_inv_wilson(u_t: float) -> float:
        if u_t <= 1e-12:
            return 0.0
        lo, hi = 0.0, 200.0
        for _ in range(44):
            mid = 0.5 * (lo + hi)
            if su2_u12_wilson(mid) < u_t:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    def u1_u1_wilson(beta: float) -> float:
        F = np.exp(beta * cos_u)
        return float(np.mean(F * cos_u) / np.mean(F))

    def u1_inv_wilson(u_t: float) -> float:
        if u_t <= 1e-12:
            return 0.0
        lo, hi = 0.0, 200.0
        for _ in range(44):
            mid = 0.5 * (lo + hi)
            if u1_u1_wilson(mid) < u_t:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    def su2_step(F: np.ndarray, alpha: float) -> Tuple[np.ndarray, float, float]:
        p = 1.0 + 3.0 * alpha
        Fp = np.maximum(F, 1e-300) ** p
        c = (chi @ (w_s * Fp)) / ds
        c = c / max(float(c[0]), 1e-300)
        c_new = c ** 4
        F_new = np.maximum((ds * c_new) @ chi, 1e-300)
        F_new /= float(np.sum(w_s * F_new))
        c12 = float(np.clip(c_new[1], 1e-300, 1.0 - 1e-15))
        b_hk = -1.5 / math.log(c12)
        b_W = su2_inv_wilson(c12)
        return F_new, b_hk, b_W

    def u1_step(F: np.ndarray, alpha: float) -> Tuple[np.ndarray, float, float]:
        p = 1.0 + 3.0 * alpha
        Fp = np.maximum(F, 1e-300) ** p
        c = np.real(E_u @ Fp) / N_u1
        c = c / max(float(c[idx0_u]), 1e-300)
        c_new = c ** 4
        F_new = np.maximum(np.real(c_new @ E_u), 1e-300)
        F_new /= float(np.mean(F_new))
        c1 = float(np.clip(c_new[idx1_u], 1e-300, 1.0 - 1e-15))
        b_hk = -0.5 / math.log(c1)
        b_W = u1_inv_wilson(c1)
        return F_new, b_hk, b_W

    # --- 4. Map 10-step RG flows beta_eff(k; alpha) for SU(2) and U(1) ---
    su2_flow_curves: Dict[str, List[float]] = {}
    for b0, a_val in [(2.50, 0.75), (2.50, 1.00), (4.00, 1.00), (8.00, 1.00)]:
        F = np.exp(b0 * np.cos(th_s))
        seq = [b0]
        for _ in range(10):
            F, _, b_W = su2_step(F, a_val)
            seq.append(b_W)
        su2_flow_curves[f"b0_{b0:.2f}_a_{a_val:.2f}"] = seq

    u1_flow_curves: Dict[str, List[float]] = {}
    for b0, a_val in [(0.60, 1.00), (0.80, 1.00), (1.05, 1.00), (1.40, 1.00), (1.80, 1.00), (1.40, 1.05), (1.80, 1.05), (1.40, 0.85)]:
        F = np.exp(b0 * np.cos(th_u))
        seq = [b0]
        for _ in range(10):
            F, _, b_W = u1_step(F, a_val)
            seq.append(b_W)
        u1_flow_curves[f"b0_{b0:.2f}_a_{a_val:.2f}"] = seq

    # Exact U(1) critical coupling at alpha = 1.0 (p = 4) where flow bifurcates (b_W(k=30) > 0.5)
    lo_c, hi_c = 0.50, 1.20
    for _ in range(45):
        mid = 0.5 * (lo_c + hi_c)
        F = np.exp(mid * np.cos(th_u))
        for _ in range(30):
            F, _, b_W = u1_step(F, 1.0)
        if b_W < 0.3:
            lo_c = mid
        else:
            hi_c = mid
    u1_beta_c_mk = 0.5 * (lo_c + hi_c)

    # --- 5. Match Exact Tomboulis IVT alpha*(beta) to Actual 4D Lattice MC L=6->3 RG Steps ---
    # Use BOTH (a) 1-op SD effective coupling beta_1op_SD AND (b) 6-op tree coupling beta_eff_tree_6op!
    # Also report whether alpha* stays strictly inside confining basin (alpha < 1 for U(1); all alpha <= 1 for SU(2))
    # and run 10 steps at the matched alpha*(beta) to check asymptotic fate beta_eff(k=10)!
    def solve_alpha_su2(b0: float, target_bW: float) -> float:
        if target_bW <= 1e-9:
            return 0.0
        F0 = np.exp(b0 * np.cos(th_s))
        lo, hi = -0.3, 2.0
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            _, _, bw = su2_step(F0, mid)
            if bw < target_bW:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    def solve_alpha_u1(b0: float, target_bW: float) -> float:
        if target_bW <= 1e-9:
            return 0.0
        F0 = np.exp(b0 * np.cos(th_u))
        lo, hi = -0.3, 2.0
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            _, _, bw = u1_step(F0, mid)
            if bw < target_bW:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    # Build monotone 4D MC fine-plaquette calibration curves <P_f>(beta) for truncation-free plaquette matching
    su2_scan = exp1b["single_step_L6_to_L3_cs0.25"]
    su2_b_grid = np.array([0.0] + [float(r["beta_bare"]) for r in su2_scan], dtype=np.float64)
    su2_p_grid = np.array([0.0] + [float(r["fine_plaq_mean"]) for r in su2_scan], dtype=np.float64)

    def su2_inv_4d_plaq(p_val: float) -> float:
        if p_val <= 0.0:
            return 0.0
        if p_val <= su2_p_grid[-1]:
            return float(np.interp(p_val, su2_p_grid, su2_b_grid))
        # Weak-coupling 4D SU(2) 1 - <P> ~ 3 / (4 beta) -> beta ~ 0.75 / (1 - p)
        c_match = (1.0 - su2_p_grid[-1]) * su2_b_grid[-1]
        return float(c_match / max(1.0 - p_val, 1e-6))

    u1_scan = exp1c["single_step_L6_to_L3_cs0.25"]
    u1_b_grid = np.array([0.0] + [float(r["beta_bare"]) for r in u1_scan], dtype=np.float64)
    u1_p_grid = np.array([0.0] + [float(r["fine_plaq_mean"]) for r in u1_scan], dtype=np.float64)

    def u1_inv_4d_plaq(p_val: float) -> float:
        if p_val <= 0.0:
            return 0.0
        if p_val <= u1_p_grid[-1]:
            return float(np.interp(p_val, u1_p_grid, u1_b_grid))
        # Weak-coupling 4D U(1) 1 - <P> ~ 1 / (4 beta) matched smoothly at beta=1.80
        c_match = (1.0 - u1_p_grid[-1]) * u1_b_grid[-1]
        return float(c_match / max(1.0 - p_val, 1e-6))

    su2_ivt_matches: List[Dict[str, object]] = []
    for rec in su2_scan:
        b0 = float(rec["beta_bare"])
        b1_mc = float(rec["beta_1op_SD"])
        bt_mc = float(rec["beta_eff_tree_6op"])
        bpl_mc = su2_inv_4d_plaq(float(rec["coarse_plaq_mean"]))
        a_1op = solve_alpha_su2(b0, b1_mc)
        a_plaq = solve_alpha_su2(b0, bpl_mc)
        a_tree = solve_alpha_su2(b0, max(bt_mc, 0.0))

        F = np.exp(b0 * np.cos(th_s))
        flow_1op = [b0]
        for _ in range(10):
            F, _, bw = su2_step(F, a_1op)
            flow_1op.append(bw)
        F_max = np.exp(b0 * np.cos(th_s))
        flow_a1 = [b0]
        for _ in range(10):
            F_max, _, bw = su2_step(F_max, 1.0)
            flow_a1.append(bw)

        su2_ivt_matches.append({
            "beta_bare": b0,
            "mc_beta_1op_SD": b1_mc,
            "mc_beta_plaq_4d": bpl_mc,
            "mc_beta_tree_6op": bt_mc,
            "alpha_star_1op": float(a_1op),
            "p_star_1op": float(1.0 + 3.0 * a_1op),
            "alpha_star_plaq": float(a_plaq),
            "alpha_star_tree6op": float(a_tree),
            "beta_k10_at_alpha_star": float(flow_1op[-1]),
            "beta_k10_at_alpha_1": float(flow_a1[-1]),
            "flow_at_alpha_star": [float(x) for x in flow_1op],
            "confining_at_alpha_star": bool(flow_1op[-1] < 0.05),
        })

    u1_ivt_matches: List[Dict[str, object]] = []
    for rec in u1_scan:
        b0 = float(rec["beta_bare"])
        b1_mc = float(rec["beta_1op_SD"])
        bt_mc = float(rec["beta_eff_tree_6op"])
        bpl_mc = u1_inv_4d_plaq(float(rec["coarse_plaq_mean"]))
        a_1op = solve_alpha_u1(b0, b1_mc)
        a_plaq = solve_alpha_u1(b0, bpl_mc)
        a_tree = solve_alpha_u1(b0, max(bt_mc, 0.0))

        F = np.exp(b0 * np.cos(th_u))
        flow_1op = [b0]
        for _ in range(10):
            F, _, bw = u1_step(F, a_1op)
            flow_1op.append(bw)
        F_pl = np.exp(b0 * np.cos(th_u))
        flow_plaq = [b0]
        for _ in range(10):
            F_pl, _, bw = u1_step(F_pl, a_plaq)
            flow_plaq.append(bw)

        u1_ivt_matches.append({
            "beta_bare": b0,
            "mc_beta_1op_SD": b1_mc,
            "mc_beta_plaq_4d": bpl_mc,
            "mc_beta_tree_6op": bt_mc,
            "alpha_star_1op": float(a_1op),
            "p_star_1op": float(1.0 + 3.0 * a_1op),
            "alpha_star_plaq": float(a_plaq),
            "alpha_star_tree6op": float(a_tree),
            "beta_k10_at_alpha_star_1op": float(flow_1op[-1]),
            "beta_k10_at_alpha_star_plaq": float(flow_plaq[-1]),
            "flow_at_alpha_star_1op": [float(x) for x in flow_1op],
            "deconfining_at_alpha_star_1op": bool(flow_1op[-1] > b0 * 0.9),
        })

    return {
        "verification": {
            "su2_ortho_err": su2_ortho_err,
            "su2_hk_poisson_gaussian_err": su2_hk_gauss_err,
            "su2_conv4_err": su2_conv_err,
            "u1_ortho_err": u1_ortho_err,
            "u1_villain_poisson_gaussian_err": u1_hk_gauss_err,
            "u1_conv4_err": u1_conv_err,
            "su2_n_irreps": 17,
            "u1_n_modes": 25,
        },
        "u1_critical_beta_mk_alpha1": float(u1_beta_c_mk),
        "u1_critical_alpha_c": 1.0,
        "su2_flow_curves_k0_to_10": su2_flow_curves,
        "u1_flow_curves_k0_to_10": u1_flow_curves,
        "su2_ivt_matches": su2_ivt_matches,
        "u1_ivt_matches": u1_ivt_matches,
    }


# =============================================================================
# 9. 4-PANEL PUBLICATION FIGURE
# =============================================================================

def make_four_panel_figure(results: Dict[str, object], out_path: Path) -> None:
    """Create crisp 4-panel publication PNG summarizing Wall-Breaker 5."""
    plt.rcParams.update({
        "font.size": 9.0,
        "axes.titlesize": 10.0,
        "axes.labelsize": 9.0,
        "legend.fontsize": 6.8,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2,
    })

    fig, axes = plt.subplots(2, 2, figsize=(14.6, 9.8), dpi=160)
    fig.suptitle(
        "YM Wall-Breaker 5: 6-Operator SD MCRG, Infinite-Operator Polymer Tail & Tomboulis IVT α*(β)",
        fontsize=12.0,
        fontweight="bold",
        y=0.98,
    )

    # -------------------------------------------------------------------------
    # Panel (a): 4D SU(2) 6-Operator Coupling Spectrum & Perimeter Decay (k=0..3)
    # -------------------------------------------------------------------------
    ax = axes[0, 0]
    tr_su2 = results["exp1b_su2_6op_mcrg"]["mcrg_3step_beta2.50_cs0.25"]
    ks = [0, 1, 2, 3]
    colors = ["#1b9e77", "#d95f02", "#e7298a", "#7570b3", "#2b8cbe", "#a6761d"]
    labels = [
        r"$\hat\beta_1$ ($1\times 1$ fund, $L=4$)",
        r"$\hat\beta_2$ ($1\times 1$ adj, $L=4$)",
        r"$\hat\beta_3$ ($1\times 1$ $j=3/2$, $L=4$)",
        r"$\hat\beta_4$ ($1\times 2$ rect, $L=6$)",
        r"$\hat\beta_5$ (bent chair, $L=6$)",
        r"$\hat\beta_6$ (3D para, $L=6$)",
    ]
    markers = ["o", "s", "^", "v", "D", "P"]
    for i in range(6):
        ys = [r["betas"][i] for r in tr_su2]
        ye = [r["betas_err"][i] for r in tr_su2]
        ax.errorbar(ks, ys, yerr=ye, fmt=f"{markers[i]}-", color=colors[i], lw=1.8 if i in (0, 3, 4) else 1.4,
                    capsize=2.5, ms=5.0, label=labels[i])
    ax.plot(ks, [r["beta_eff_tree_6op"] for r in tr_su2], "k--o", mfc="white", lw=1.7,
            label=r"$\beta_{\mathrm{eff}}^{\mathrm{tree,6op}}$")
    ax.axhline(0.0, color="black", lw=0.8)
    ax.set_xticks(ks)
    ax.set_xticklabels([f"k={k}\n({2**k}a)" for k in ks])
    ax.set_xlabel(r"RG blocking step $k$ ($\beta_0=2.50$, $c_s=0.25$)")
    ax.set_ylabel(r"Extracted 6-op couplings $\hat\beta_i^{(k)}$")
    ax.set_title(r"(a) 4D $SU(2)$ Full 6-Operator SD Spectrum ($L=6\to 3$)")
    ax.set_ylim(-0.52, 4.20)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper right", ncol=2, fontsize=6.1, frameon=True, framealpha=0.95)

    # Inset: Exp 1a 6-op synthetic calibration on L=4 (clean empty middle-right space above k=2,3)
    ins_a = ax.inset_axes([0.56, 0.38, 0.40, 0.30])
    cal = results["exp1a_6op_calibration"]["su2"]
    xc = np.arange(6)
    ins_a.bar(xc - 0.18, cal["true"], width=0.35, color="#777777", alpha=0.75, label="True")
    ins_a.bar(xc + 0.18, cal["recovered"]["betas"], width=0.35, yerr=cal["recovered"]["betas_err"],
              capsize=1.5, color="#1b9e77", label="6-op SD")
    ins_a.set_xticks(xc)
    ins_a.set_xticklabels([r"$\beta_1$", r"$\beta_2$", r"$\beta_3$", r"$\beta_4$", r"$\beta_5$", r"$\beta_6$"], fontsize=6.4)
    ins_a.set_title("Exp 1a Calibration (L=4)", fontsize=6.8)
    ins_a.tick_params(labelsize=6.0)
    ins_a.axhline(0.0, color="black", lw=0.6)
    ins_a.grid(True, axis="y", alpha=0.25)
    ins_a.legend(loc="upper right", fontsize=5.6, frameon=True)

    # -------------------------------------------------------------------------
    # Panel (b): Infinite-Operator Polymer-Tail Audit (SU(2)) & U(1) Chair Fix
    # -------------------------------------------------------------------------
    ax = axes[0, 1]
    aud_su2 = results["exp1b_su2_6op_mcrg"]["egz_polymer_tail_audits"]
    dob_loc = [r["L4_6op"]["dobrushin_margin_loc"] for r in aud_su2]
    dob_untr_l5 = [r["L4_6op"]["polymer_tail"]["margin_untruncated_lean5"] for r in aud_su2]
    dob_untr_gm = [r["L4_6op"]["polymer_tail"]["margin_untruncated_geom"] for r in aud_su2]
    dob_untr_l5_plot = [max(v, -2.5) for v in dob_untr_l5]
    dob_untr_gm_plot = [max(v, -2.5) for v in dob_untr_gm]

    u1_14_a = results["exp1c_u1_6op_coulomb"]["coulomb_trajectories"]["u1_beta1.40_cs0.25"]["egz_audits"]
    u1_18_a = results["exp1c_u1_6op_coulomb"]["coulomb_trajectories"]["u1_beta1.80_cs0.25"]["egz_audits"]
    u1_14_dob = [r["L4_6op"]["dobrushin_margin_loc"] for r in u1_14_a]
    u1_18_dob = [r["L4_6op"]["dobrushin_margin_loc"] for r in u1_18_a]

    ax.plot(ks, dob_loc, "o-", color="#1b9e77", lw=2.3, label=r"SU(2) local 6-op $\mathrm{Dob}_m^{\mathrm{loc}}$ ($L=4$)")
    ax.plot(ks, dob_untr_l5_plot, "s--", color="#006d2c", lw=2.1,
            label=r"SU(2) un-truncated $\mathrm{Dob}_m^{\mathrm{loc}} - \kappa_{\mathrm{tail}}$ (Lean #5)")
    ax.plot(ks, dob_untr_gm_plot, "^:", color="#66a61e", lw=1.6,
            label=r"SU(2) geometric tail $\mathrm{Dob}_m^{\mathrm{loc}} - \kappa_{\mathrm{tail}}^{\mathrm{geom}}$")
    ax.plot(ks, u1_18_dob, "D-", color="#08519c", lw=2.0, label=r"U(1) Coulomb $\beta_0=1.80$ 6-op $\mathrm{Dob}_m$")
    ax.plot(ks, u1_14_dob, "v-", color="#377eb8", lw=1.8, label=r"U(1) Coulomb $\beta_0=1.40$ 6-op $\mathrm{Dob}_m$")
    ax.axhline(0.0, color="black", lw=1.1)
    y_hi = max(max(dob_loc), 1.3) * 1.36
    y_lo = min(min(u1_18_dob), min(u1_14_dob), -1.8) * 1.92
    ax.axhspan(0.0, y_hi, color="#d9f0d3", alpha=0.28)
    ax.set_xticks(ks)
    ax.set_xticklabels([f"k={k}\n({2**k}a)" for k in ks])
    ax.set_xlabel(r"RG blocking step $k$")
    ax.set_ylabel(r"Dobrushin contraction margin")
    ax.set_title(r"(b) Infinite-Operator Polymer-Tail Margin & $U(1)$ Chair-Loop Check")
    ax.set_ylim(y_lo, y_hi)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", ncol=1, fontsize=6.2, frameon=True, framealpha=0.95)

    # Inset: U(1) Coulomb beta_0=1.80: 3-op vs 6-op tree-level beta_eff (clean below all curves!)
    ins_b = ax.inset_axes([0.55, 0.055, 0.42, 0.25])
    tr_u18 = results["exp1c_u1_6op_coulomb"]["coulomb_trajectories"]["u1_beta1.80_cs0.25"]["mcrg_trajectory"]
    xk = np.arange(4)
    t3 = [r["beta_eff_tree_3op"] for r in tr_u18]
    t6 = [r["beta_eff_tree_6op"] for r in tr_u18]
    ins_b.bar(xk - 0.18, t3, width=0.35, color="#e34a33", alpha=0.85, label="3-op (WB4)")
    ins_b.bar(xk + 0.18, t6, width=0.35, color="#2b8cbe", alpha=0.9, label="6-op (+chair)")
    ins_b.axhline(0.0, color="black", lw=0.8)
    ins_b.set_xticks(xk)
    ins_b.set_xticklabels(["k=0", "k=1", "k=2", "k=3"], fontsize=6.4)
    ins_b.set_title(r"$U(1)$ $\beta_0=1.80$: $\beta_{\mathrm{eff}}^{\mathrm{tree}}$", fontsize=6.7)
    ins_b.tick_params(labelsize=6.0)
    ins_b.grid(True, axis="y", alpha=0.25)
    ins_b.legend(loc="lower left", fontsize=5.5, frameon=True)

    # -------------------------------------------------------------------------
    # Panel (c): Exact Heat-Kernel MK Decimation Flows k = 0..10 (SU(2) vs U(1))
    # -------------------------------------------------------------------------
    ax = axes[1, 0]
    exp2 = results["exp2_tomboulis_heat_kernel"]
    k10 = list(range(11))
    sf = exp2["su2_flow_curves_k0_to_10"]
    uf = exp2["u1_flow_curves_k0_to_10"]

    ax.plot(k10, sf["b0_8.00_a_1.00"], "o-", color="#006d2c", lw=2.0, ms=4.0,
            label=r"SU(2) $\beta_0=8.0, \alpha=1.0$ ($p=4$)")
    ax.plot(k10, sf["b0_4.00_a_1.00"], "s-", color="#1b9e77", lw=2.0, ms=4.0,
            label=r"SU(2) $\beta_0=4.0, \alpha=1.0$ ($p=4$)")
    ax.plot(k10, sf["b0_2.50_a_1.00"], "^-", color="#66a61e", lw=2.0, ms=4.0,
            label=r"SU(2) $\beta_0=2.5, \alpha=1.0$ ($p=4$)")
    ax.plot(k10, sf["b0_2.50_a_0.75"], "^--", color="#a6d96a", lw=1.7, ms=4.0,
            label=r"SU(2) $\beta_0=2.5, \alpha=0.75$ (MC)")

    ax.plot(k10, uf["b0_1.80_a_1.05"], "D--", color="#08306b", lw=1.9, ms=4.0,
            label=r"U(1) $\beta_0=1.8, \alpha=1.05$ ($\to\infty$)")
    ax.plot(k10, uf["b0_1.80_a_1.00"], "D-", color="#2171b5", lw=2.1, ms=4.0,
            label=r"U(1) $\beta_0=1.8, \alpha=1.0$ (fixed line)")
    ax.plot(k10, uf["b0_1.40_a_1.00"], "v-", color="#6baed6", lw=1.8, ms=4.0,
            label=r"U(1) $\beta_0=1.4, \alpha=1.0$ (fixed line)")
    ax.plot(k10, uf["b0_0.60_a_1.00"], "P:", color="#9ecae1", lw=1.8, ms=4.5,
            label=r"U(1) $\beta_0=0.6, \alpha=1.0$ ($\to 0$)")

    ax.set_xlabel(r"Decimation step $k$ (scale $2^k a$)")
    ax.set_ylabel(r"Wilson-matched coupling $\beta_{\mathrm{eff}}(k; \alpha)$")
    ax.set_title(r"(c) Exact Heat-Kernel MK Flows: 4D $SU(2)$ (17 irreps) vs. $U(1)$ (25 modes)")
    ax.set_xlim(0, 10)
    ax.set_ylim(-0.25, 11.4)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper right", ncol=2, fontsize=6.0, frameon=True, framealpha=0.95)

    # -------------------------------------------------------------------------
    # Panel (d): Tomboulis IVT Interpolation alpha*(beta) Matched to 4D MC
    # -------------------------------------------------------------------------
    ax = axes[1, 1]
    sm = exp2["su2_ivt_matches"]
    um = exp2["u1_ivt_matches"]

    bs_s = [r["beta_bare"] for r in sm]
    as_s1 = [r["alpha_star_1op"] for r in sm]
    as_sp = [r["alpha_star_plaq"] for r in sm]

    bs_u = [r["beta_bare"] for r in um]
    as_u1 = [r["alpha_star_1op"] for r in um]
    as_up = [r["alpha_star_plaq"] for r in um]

    ax.plot(bs_s, as_s1, "o-", color="#1b9e77", lw=2.3, ms=6.0,
            label=r"SU(2) $\alpha^*(\beta)$ matched to MC $\hat\beta_{1\mathrm{op}}$")
    ax.plot(bs_s, as_sp, "s--", mfc="white", color="#006d2c", lw=1.7, ms=5.5,
            label=r"SU(2) $\alpha^*(\beta)$ matched to 4D plaquette $\langle P_c\rangle$")
    ax.plot(bs_u, as_u1, "D-", color="#08519c", lw=2.3, ms=6.0,
            label=r"U(1) $\alpha^*(\beta)$ matched to MC $\hat\beta_{1\mathrm{op}}$")
    ax.plot(bs_u, as_up, "^--", mfc="white", color="#377eb8", lw=1.7, ms=5.5,
            label=r"U(1) $\alpha^*(\beta)$ matched to 4D plaquette $\langle P_c\rangle$")

    ax.axhline(1.0, color="#cb181d", ls="-.", lw=1.5,
               label=r"$U(1)$ deconfining threshold $\alpha_c^{U(1)}=1.0$ ($p=4$)")
    ax.axvline(1.011, color="#377eb8", ls=":", lw=1.3,
               label=r"4D $U(1)$ phase transition $\beta_c^{U(1)}\approx 1.011$")
    ax.axhspan(0.0, 1.0, color="#d9f0d3", alpha=0.25)
    ax.axhspan(1.0, 1.38, color="#fee0d2", alpha=0.35)

    ax.set_xlabel(r"Bare 4D lattice coupling $\beta_0$")
    ax.set_ylabel(r"Tomboulis IVT parameter $\alpha^*(\beta)$ ($p = 1 + 3\alpha^*$)")
    ax.set_title(r"(d) Exact Tomboulis IVT $\alpha^*(\beta)$ Matched to 4D $L=6\to 3$ MC")
    ax.set_xlim(0.45, 2.65)
    ax.set_ylim(-0.02, max(max(as_u1), max(as_up), 1.15) * 1.16)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="lower right", ncol=1, fontsize=6.2, frameon=True, framealpha=0.95)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(out_path, dpi=160)
    plt.close(fig)


# =============================================================================
# 10. MAIN DRIVER
# =============================================================================

def main() -> None:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261225)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    FIGURES_DIR.mkdir(parents=True, exist_ok=True)

    print("=== YM Wall-Breaker 5: 6-Op SD MCRG + Polymer Tail + Tomboulis Heat-Kernel IVT ===")

    tv = time.perf_counter()
    ver = verify_all_6op_derivatives_and_cache(rng)
    print(
        f"[Verify] 7-op FD max grad err: SU(2)={ver['su2_max_grad_rel_err_7ops']:.2e}, "
        f"U(1)={ver['u1_max_grad_rel_err_7ops']:.2e} | "
        f"Lap err: SU(2)={ver['su2_max_lap_rel_err_7ops']:.2e}, U(1)={ver['u1_max_lap_rel_err_7ops']:.2e} | "
        f"Cache={max(ver['su2_cache_max_err'], ver['u1_cache_max_err']):.2e} | "
        f"TreeW={ver['tree_weight_max_err']:.2e} ({time.perf_counter()-tv:.2f}s)"
    )

    tbl3 = build_lattice_tables(3)
    tbl4 = build_lattice_tables(4)
    tbl6 = build_lattice_tables(6)

    t1a = time.perf_counter()
    exp1a = run_exp1a_6op_calibration(tbl4, rng)
    print(
        f"[Exp 1a] 6-Op SD Calibration (L=4) ({time.perf_counter()-t1a:.2f}s):\n"
        f"  SU(2) true={[round(x,3) for x in exp1a['su2']['true']]}\n"
        f"        rec ={[round(x,4) for x in exp1a['su2']['recovered']['betas']]} (max err={max(exp1a['su2']['abs_errors']):.4f}, cond={exp1a['su2']['recovered']['cond_M']:.1f})\n"
        f"  U(1)  true={[round(x,3) for x in exp1a['u1']['true']]}\n"
        f"        rec ={[round(x,4) for x in exp1a['u1']['recovered']['betas']]} (max err={max(exp1a['u1']['abs_errors']):.4f}, cond={exp1a['u1']['recovered']['cond_M']:.1f})"
    )

    t1b = time.perf_counter()
    exp1b = run_exp1b_su2_6op_mcrg_and_tail(tbl3, tbl4, tbl6, rng)
    print(f"[Exp 1b] 4D SU(2) 6-Op MCRG & Polymer-Tail Audit ({time.perf_counter()-t1b:.2f}s):")
    for r, a in zip(exp1b["mcrg_3step_beta2.50_cs0.25"], exp1b["egz_polymer_tail_audits"]):
        pt = a["L4_6op"]["polymer_tail"]
        print(
            f"  k={r['step_k']}: b=[{', '.join(f'{x:+.3f}' for x in r['betas'])}] | "
            f"tree6={r['beta_eff_tree_6op']:+.3f} (3op={r['beta_eff_tree_3op']:+.3f}) | "
            f"res2x2={r['unfitted_2x2_rms_residual_6op']:.4f} | "
            f"Dob_loc={a['L4_6op']['dobrushin_margin_loc']:+.3f}, r={pt['r_decay_L4_to_L6']:.3f}, "
            f"ktail={pt['kappa_tail_lean5']:.3f}, UNTRUNC={pt['margin_untruncated_lean5']:+.3f}"
        )

    t1c = time.perf_counter()
    exp1c = run_exp1c_u1_6op_coulomb_litmus(tbl3, tbl4, tbl6, rng)
    print(f"[Exp 1c] 4D Compact U(1) 6-Op Coulomb Litmus ({time.perf_counter()-t1c:.2f}s):")
    for name, block in exp1c["coulomb_trajectories"].items():
        print(f"  {name}:")
        for r, a in zip(block["mcrg_trajectory"], block["egz_audits"]):
            print(
                f"    k={r['step_k']}: b=[{', '.join(f'{x:+.3f}' for x in r['betas'])}] | "
                f"tree3={r['beta_eff_tree_3op']:+.3f} -> tree6={r['beta_eff_tree_6op']:+.3f} | "
                f"res2x2(3op->6op)={r['unfitted_2x2_rms_residual_3op']:.4f}->{r['unfitted_2x2_rms_residual_6op']:.4f} | "
                f"Dob_m={a['L4_6op']['dobrushin_margin_loc']:+.3f}"
            )

    t2 = time.perf_counter()
    exp2 = run_exp2_heat_kernel_mk_and_tomboulis_ivt(exp1b, exp1c)
    ev = exp2["verification"]
    print(
        f"[Exp 2] Heat-Kernel MK & Tomboulis IVT ({time.perf_counter()-t2:.2f}s) | "
        f"SU(2) HK err={ev['su2_hk_poisson_gaussian_err']:.2e}, conv={ev['su2_conv4_err']:.2e} | "
        f"U(1) HK err={ev['u1_villain_poisson_gaussian_err']:.2e}, conv={ev['u1_conv4_err']:.2e} | "
        f"U(1) beta_c^MK(a=1)={exp2['u1_critical_beta_mk_alpha1']:.4f}"
    )
    print("  SU(2) IVT matches:")
    for r in exp2["su2_ivt_matches"]:
        print(
            f"    b={r['beta_bare']:.2f}: MC_b1op={r['mc_beta_1op_SD']:.3f}, b_plq={r['mc_beta_plaq_4d']:.3f} | "
            f"a*(1op)={r['alpha_star_1op']:.3f}, a*(plq)={r['alpha_star_plaq']:.3f} | "
            f"b(k=10;a*)={r['beta_k10_at_alpha_star']:.4f}, b(k=10;a=1)={r['beta_k10_at_alpha_1']:.4f}"
        )
    print("  U(1) IVT matches:")
    for r in exp2["u1_ivt_matches"]:
        print(
            f"    b={r['beta_bare']:.2f}: MC_b1op={r['mc_beta_1op_SD']:.3f}, b_plq={r['mc_beta_plaq_4d']:.3f} | "
            f"a*(1op)={r['alpha_star_1op']:.3f}, a*(plq)={r['alpha_star_plaq']:.3f} | "
            f"b(k=10;a*1op)={r['beta_k10_at_alpha_star_1op']:.4f}, b(k=10;a*plq)={r['beta_k10_at_alpha_star_plaq']:.4f}"
        )

    total_time = time.perf_counter() - t0
    results: Dict[str, object] = {
        "meta": {
            "experiment": "YM Wall-Breaker 5: 6-Op SD MCRG, Polymer-Tail Margin & Tomboulis Heat-Kernel IVT",
            "runtime_seconds": float(total_time),
            "c_egz": C_EGZ,
            "eps_sync": EPS_SYNC_PURE,
            "eps_coal": EPS_COAL,
            "su2_tree_weights": [float(x) for x in SU2_TREE_WEIGHTS],
            "u1_tree_weights": [float(x) for x in U1_TREE_WEIGHTS],
        },
        "derivative_verification": ver,
        "exp1a_6op_calibration": exp1a,
        "exp1b_su2_6op_mcrg": exp1b,
        "exp1c_u1_6op_coulomb": exp1c,
        "exp2_tomboulis_heat_kernel": exp2,
    }

    json_path = RESULTS_DIR / "ym_wallbreaker5_results.json"
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2, allow_nan=False)

    png_path = FIGURES_DIR / "ym_wallbreaker5_6op_tomboulis.png"
    make_four_panel_figure(results, png_path)

    total_time = time.perf_counter() - t0
    print(f"=== DONE in {total_time:.2f}s | JSON: {json_path} | PNG: {png_path} ===")


if __name__ == "__main__":
    main()
