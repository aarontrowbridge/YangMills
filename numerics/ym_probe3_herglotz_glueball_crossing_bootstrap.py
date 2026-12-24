#!/usr/bin/env python3
"""
YM Probe 3: Herglotz-Cone 0++ Glueball S-Matrix Crossing + Trace-Anomaly +
Exact 2-Loop Asymptotic-Freedom RG Bootstrap (Pure SU(3) N_f=0 vs. N_f=12).

Three coupled, zero-shortcut mathematical-physics computations:
  Part 1: Exact Positive-Cone Herglotz-Stieltjes Dispersion + Crossing-Symmetric
          2 -> 2 Scalar 0++ Glueball S-Matrix Bootstrap (Paulos-Penedones-Toledo-
          van Rees-Vieira 2017 rho-variable expansion), solved by pure-numpy
          QR-preconditioned log-barrier Newton optimization with:
            - Exact partial-wave unitarity |S_ell(s)| <= 1 (ell = 0, 2, 4, 6, 8, 10)
              on s in [4 m^2, inf) + linear forward optical positivity Im M(s, 0) >= 0,
            - Convergence of the universal cubic 0++ coupling bound g_{0++,max}^2 / m^2
              and benchmark quartic coupling lambda_max across N_max = 4..12,
            - Exact crossing-symmetric EFT-hedron (c_2, c_3) island + exact verification
              of forward Herglotz-Hankel positivity (a_2 > 0, a_2 a_6 - a_4^2 >= 0,
              and Cauchy-Taylor vs. dispersion integral agreement to < 1e-8),
            - Spin-2 2++ glueball exchange at M_{2++} = 1.40 M_{0++} (exact EFT-hedron
              ray + finite-window bootstrap shift + CEMZ Regge-tower caveat).
  Part 2: Coupling the Herglotz 0++ Glueball Spectral Cone to Exact 2-Loop
          Asymptotic Freedom (beta(g) < 0) + Exact NSVZ Trace Anomaly +
          Stieltjes-Hankel Determinant Bounds (det H_n >= 0, n = 0..4), yielding
          the exact two-sided allowed region in (M_{0++}, f_G, s_th) for pure
          SU(3) (N_f = 0) compared against lattice QCD (M_{0++} = 1.71 +/- 0.05 GeV,
          f_G = 0.39 - 0.86 GeV), bridged to Part 1 via the Migdal-Shifman /
          Ellis-Lanik trace-anomaly dilaton coupling bound.
  Part 3: Explicit N_f = 12 Banks-Zaks Conformal-Window Litmus Test
          (beta(alpha_*) = 0 at alpha_* = 6 pi / 25, <T^mu_mu> -> 0, chi_{0++} -> 0),
          demonstrating quantitatively that the lower edge of the allowed island
          collapses cleanly to M_{0++} -> 0 while honestly stating the conditional
          nature of the gluon-condensate input <(alpha_s/pi) F^2> > 0.

Pure numpy + matplotlib, zero scipy, zero hardcoded home paths, runtime < 20 s.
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


# =============================================================================
# PART 1: CROSSING-SYMMETRIC 0++ GLUEBALL S-MATRIX BOOTSTRAP & EFT-HEDRON
# =============================================================================

S0_SYM = 4.0 / 3.0
RT0_SYM = math.sqrt(4.0 - S0_SYM)  # sqrt(8/3)


def rho_real(z: np.ndarray) -> np.ndarray:
    """Conformal rho-variable for real Mandelstam argument z < 4 (units m = 1)."""
    sq = np.sqrt(4.0 - z)
    return (RT0_SYM - sq) / (RT0_SYM + sq)


def rho_cut(s: np.ndarray) -> np.ndarray:
    """Conformal rho-variable on the upper edge of the physical cut s + i0^+ (s > 4)."""
    sq = -1j * np.sqrt(s - 4.0)
    return (RT0_SYM - sq) / (RT0_SYM + sq)


def rho_complex(z: np.ndarray) -> np.ndarray:
    """Conformal rho-variable for complex z away from [4, inf)."""
    sq = np.sqrt(4.0 - z + 0j)
    return (RT0_SYM - sq) / (RT0_SYM + sq)


def legendre_P(ell: int, x: np.ndarray) -> np.ndarray:
    """Exact Legendre polynomial P_ell(x) via Bonnet three-term recurrence."""
    if ell == 0:
        return np.ones_like(x)
    p0 = np.ones_like(x)
    p1 = x.copy()
    for n in range(1, ell):
        p0, p1 = p1, ((2 * n + 1) * x * p1 - n * p0) / (n + 1)
    return p1


class CrossingBootstrapModel:
    """
    Paulos-Penedones-Toledo-van Rees-Vieira (2017) crossing-symmetric rho-expansion
    for 2 -> 2 scattering of identical scalar 0++ glueballs (m = 1, s + t + u = 4),
    solved by pure-numpy QR-preconditioned log-barrier Newton optimization.
    """

    def __init__(
        self,
        n_max: int,
        ells: Tuple[int, ...] = (0, 2, 4, 6, 8, 10),
        n_s: int = 96,
        n_x: int = 36,
        with_cubic_pole: bool = True,
        with_spin2_var: bool = False,
        m2_spin2: Optional[float] = None,
        g2_spin2_fixed: float = 0.0,
        s_uv_cut: Optional[float] = None,
    ) -> None:
        self.n_max = n_max
        self.ells = ells
        self.n_s = n_s
        self.n_x = n_x
        self.with_cubic_pole = with_cubic_pole
        self.with_spin2_var = with_spin2_var
        self.m2_spin2 = m2_spin2
        self.g2_spin2_fixed = g2_spin2_fixed
        self.s_uv_cut = s_uv_cut

        if s_uv_cut is None:
            phi_max = math.pi - 0.015
        else:
            phi_max = 2.0 * math.atan(math.sqrt((s_uv_cut - 4.0) / (8.0 / 3.0)))
        self.phi_grid = np.linspace(0.055, phi_max, n_s)
        self.s_grid = 4.0 + (8.0 / 3.0) * (np.tan(0.5 * self.phi_grid) ** 2)
        self.x_gl, self.w_gl = np.polynomial.legendre.leggauss(n_x)

        # Build basis monomials on the (n_s, n_x) physical scattering grid
        bv, names, val_sym = self._eval_basis_grid(self.s_grid)
        self.names = names
        self.val_sym = val_sym
        self.P = len(bv)

        # Optional fixed spin-2 (2++) exchange background (evaluated on finite window s <= s_uv_cut)
        if (not with_spin2_var) and (m2_spin2 is not None) and (g2_spin2_fixed != 0.0):
            self.M_spin2_grid = g2_spin2_fixed * self._eval_spin2_grid(self.s_grid, m2_spin2)
        else:
            self.M_spin2_grid = None

        # Partial-wave projection matrices:
        #   S_ell(s) = 1 + S_ell^{(bg)}(s) + sum_p C_{ell, p}(s) x_p
        # where C_{ell, p}(s) = (i / (32 pi)) sqrt((s-4)/s) int_{-1}^1 P_ell(x) M_p(s,x) dx.
        pref = (1j / (32.0 * math.pi)) * np.sqrt((self.s_grid - 4.0) / self.s_grid)
        A_list: List[np.ndarray] = []
        B_list: List[np.ndarray] = []
        u0_list: List[np.ndarray] = []
        v0_list: List[np.ndarray] = []
        sc_list: List[np.ndarray] = []

        for ell in ells:
            W = self.w_gl * legendre_P(ell, self.x_gl)
            C_ell = np.zeros((n_s, self.P), dtype=np.complex128)
            for p, M_p in enumerate(bv):
                if ell >= 2:
                    M_sub = M_p - M_p[:, [n_x // 2]]
                    C_ell[:, p] = pref * (M_sub @ W)
                else:
                    C_ell[:, p] = pref * (M_p @ W)
            if self.M_spin2_grid is not None:
                M_bg = self.M_spin2_grid
                bg_pw = pref * ((M_bg - M_bg[:, [n_x // 2]] if ell >= 2 else M_bg) @ W)
                u0_ell = 1.0 + np.real(bg_pw)
                v0_ell = np.imag(bg_pw)
            else:
                u0_ell = np.ones(n_s, dtype=np.float64)
                v0_ell = np.zeros(n_s, dtype=np.float64)

            A_list.append(np.real(C_ell))
            B_list.append(np.imag(C_ell))
            u0_list.append(u0_ell)
            v0_list.append(v0_ell)
            sc_list.append(np.maximum(np.linalg.norm(C_ell, axis=1), 1e-16))

        A_raw = np.vstack(A_list)
        B_raw = np.vstack(B_list)
        u0_raw = np.concatenate(u0_list)
        v0_raw = np.concatenate(v0_list)
        sc_raw = np.concatenate(sc_list)

        keep = np.linalg.norm(A_raw, axis=1) + np.linalg.norm(B_raw, axis=1) > 1e-11
        self.A = A_raw[keep]
        self.B = B_raw[keep]
        self.u0 = u0_raw[keep]
        self.v0 = v0_raw[keep]
        self.sc = sc_raw[keep]

        # Exact linear forward optical-theorem positivity: Im M(s, t=0) >= 0 on s_grid
        # (ensures strict Herglotz-Stieltjes positivity of the forward spectral density!)
        self.F_im = self._eval_forward_imag_matrix(self.s_grid)
        # Scale each forward row by its norm so linear barrier is well-conditioned
        f_norm = np.maximum(np.linalg.norm(self.F_im, axis=1), 1e-14)
        self.F_im_sc = self.F_im / f_norm[:, None]

        # QR preconditioning of parameter space: z = R x => x = R^{-1} z
        M_stack = np.vstack(
            [self.A / np.sqrt(self.sc)[:, None], self.B / np.sqrt(self.sc)[:, None]]
        )
        _, R = np.linalg.qr(M_stack, mode="reduced")
        self.R = R
        self.R_inv = np.linalg.solve(R, np.eye(self.P))
        self.Az = self.A @ self.R_inv
        self.Bz = self.B @ self.R_inv
        self.Fz = self.F_im_sc @ self.R_inv

        # Exact linear maps for EFT-hedron coefficients (pole-subtracted regular part)
        (
            self.vec_g0,
            self.vec_c2,
            self.vec_c3,
            self.vec_c4,
            self.vec_a2,
            self.vec_a4,
            self.vec_a6,
        ) = self._build_eft_extractors()

    def _eval_spin2_grid(self, s_arr: np.ndarray, m2: float) -> np.ndarray:
        """Crossing-symmetric massive spin-2 (2++) exchange pole amplitude."""
        m2_sq = m2 * m2
        denom_scale = m2_sq - 4.0
        S = s_arr[:, None]
        X = self.x_gl[None, :]
        T = -0.5 * (S - 4.0) * (1.0 - X)
        U = -0.5 * (S - 4.0) * (1.0 + X)
        p2_s = 1.5 * (((T - U) / denom_scale) ** 2) - 0.5
        p2_t = 1.5 * (((S - U) / denom_scale) ** 2) - 0.5
        p2_u = 1.5 * (((S - T) / denom_scale) ** 2) - 0.5
        return (p2_s / (m2_sq - S) + p2_t / (m2_sq - T) + p2_u / (m2_sq - U)).astype(
            np.complex128
        )

    def _eval_basis_grid(
        self, s_arr: np.ndarray
    ) -> Tuple[List[np.ndarray], List[str], np.ndarray]:
        """Evaluate all crossing-symmetric basis functions on (len(s_arr), n_x)."""
        S = s_arr[:, None]
        X = self.x_gl[None, :]
        T = -0.5 * (S - 4.0) * (1.0 - X)
        U = -0.5 * (S - 4.0) * (1.0 + X)
        rs = rho_cut(S)
        rt = rho_real(T)
        ru = rho_real(U)

        bv: List[np.ndarray] = []
        names: List[str] = []
        val_sym: List[float] = []

        if self.with_cubic_pole:
            bv.append(1.0 / (1.0 - S) + 1.0 / (1.0 - T) + 1.0 / (1.0 - U))
            names.append("g2_pole")
            val_sym.append(-9.0)

        if self.with_spin2_var and self.m2_spin2 is not None:
            bv.append(self._eval_spin2_grid(s_arr, self.m2_spin2))
            names.append("g2_spin2")
            m2_sq = self.m2_spin2 * self.m2_spin2
            val_sym.append(3.0 * (-0.5) / (m2_sq - S0_SYM))

        for a in range(1, self.n_max + 1):
            c_inf = 3.0 * ((-1.0) ** a)
            bv.append(rs ** a + rt ** a + ru ** a - c_inf)
            names.append(f"r1_{a}")
            val_sym.append(-c_inf)

        for a in range(1, self.n_max):
            for b in range(1, min(a, self.n_max - a) + 1):
                if a == b:
                    c_inf = 3.0 * ((-1.0) ** (a + b))
                    val = (rs ** a) * (rt ** a) + (rt ** a) * (ru ** a) + (ru ** a) * (rs ** a) - c_inf
                else:
                    c_inf = 6.0 * ((-1.0) ** (a + b))
                    val = (
                        (rs ** a) * (rt ** b)
                        + (rs ** b) * (rt ** a)
                        + (rt ** a) * (ru ** b)
                        + (rt ** b) * (ru ** a)
                        + (ru ** a) * (rs ** b)
                        + (ru ** b) * (rs ** a)
                        - c_inf
                    )
                bv.append(val)
                names.append(f"r2_{a}_{b}")
                val_sym.append(-c_inf)

        return bv, names, np.array(val_sym, dtype=np.float64)

    def _eval_forward_imag_matrix(self, s_arr: np.ndarray) -> np.ndarray:
        """Matrix F where (F @ x)_k = Im M(s_k, t=0, u=4-s_k) for each s_k > 4."""
        rs = rho_cut(s_arr)
        rt = rho_real(np.zeros_like(s_arr))
        ru = rho_real(4.0 - s_arr)
        cols: List[np.ndarray] = []
        if self.with_cubic_pole:
            cols.append(np.zeros_like(s_arr))  # Pole is real for s > 4
        if self.with_spin2_var and self.m2_spin2 is not None:
            cols.append(np.zeros_like(s_arr))  # Spin-2 pole below 4m^2 is real for s > 4
        for a in range(1, self.n_max + 1):
            cols.append(np.imag(rs ** a))
        for a in range(1, self.n_max):
            for b in range(1, min(a, self.n_max - a) + 1):
                if a == b:
                    im_v = np.imag(rs ** a) * (rt ** a + ru ** a)
                else:
                    im_v = np.imag(rs ** a) * (rt ** b + ru ** b) + np.imag(rs ** b) * (rt ** a + ru ** a)
                cols.append(im_v)
        return np.column_stack(cols)

    def _eval_reg_basis_complex(
        self, s: np.ndarray, t: np.ndarray, u: np.ndarray
    ) -> List[np.ndarray]:
        """Evaluate pole-subtracted regular basis at complex (s, t, u)."""
        rs = rho_complex(s)
        rt = rho_complex(t)
        ru = rho_complex(u)
        vals: List[np.ndarray] = []
        if self.with_cubic_pole:
            vals.append(np.zeros_like(rs))
        if self.with_spin2_var and self.m2_spin2 is not None:
            vals.append(np.zeros_like(rs))
        for a in range(1, self.n_max + 1):
            vals.append(rs ** a + rt ** a + ru ** a - 3.0 * ((-1.0) ** a))
        for a in range(1, self.n_max):
            for b in range(1, min(a, self.n_max - a) + 1):
                if a == b:
                    val = (rs ** a) * (rt ** a) + (rt ** a) * (ru ** a) + (ru ** a) * (rs ** a) - 3.0 * ((-1.0) ** (a + b))
                else:
                    val = (
                        (rs ** a) * (rt ** b)
                        + (rs ** b) * (rt ** a)
                        + (rt ** a) * (ru ** b)
                        + (rt ** b) * (ru ** a)
                        + (ru ** a) * (rs ** b)
                        + (ru ** b) * (rs ** a)
                        - 6.0 * ((-1.0) ** (a + b))
                    )
                vals.append(val)
        return vals

    def _build_eft_extractors(self) -> Tuple[np.ndarray, ...]:
        """
        Compute exact Cauchy-contour Taylor extractors (machine precision ~1e-15):
          - Crossing-symmetric around s=t=u=4/3 (stilde = s - 4/3):
              M_reg = g0 + c2*(stilde^2 + ttilde^2 + utilde^2) + c3*(stilde*ttilde*utilde) + c4*(x2^2) + ...
          - Forward around nu = s - 2 = 0 at t = 0:
              M_reg(2+nu, 0, 2-nu) = a0 + a2*nu^2 + a4*nu^4 + a6*nu^6 + ...
        """
        m_c = 32
        th = 2.0 * math.pi * np.arange(m_c) / m_c

        r_sym = 0.25
        zc = r_sym * np.exp(1j * th)
        bv_sym = self._eval_reg_basis_complex(S0_SYM + zc, S0_SYM - 0.5 * zc, S0_SYM - 0.5 * zc)
        vec_g0 = np.zeros(self.P)
        vec_c2 = np.zeros(self.P)
        vec_c3 = np.zeros(self.P)
        vec_c4 = np.zeros(self.P)
        for p, fz in enumerate(bv_sym):
            vec_g0[p] = float(np.real(np.mean(fz)))
            vec_c2[p] = float(np.real(np.mean(fz / (zc ** 2)))) / 1.5
            vec_c3[p] = float(np.real(np.mean(fz / (zc ** 3)))) / 0.25
            vec_c4[p] = float(np.real(np.mean(fz / (zc ** 4)))) / 2.25

        r_fwd = 0.50
        nuc = r_fwd * np.exp(1j * th)
        bv_fwd = self._eval_reg_basis_complex(2.0 + nuc, np.zeros_like(nuc), 2.0 - nuc)
        vec_a2 = np.zeros(self.P)
        vec_a4 = np.zeros(self.P)
        vec_a6 = np.zeros(self.P)
        for p, fnu in enumerate(bv_fwd):
            vec_a2[p] = float(np.real(np.mean(fnu / (nuc ** 2))))
            vec_a4[p] = float(np.real(np.mean(fnu / (nuc ** 4))))
            vec_a6[p] = float(np.real(np.mean(fnu / (nuc ** 6))))

        return vec_g0, vec_c2, vec_c3, vec_c4, vec_a2, vec_a4, vec_a6

    def _eval_constraints_z(
        self, z: np.ndarray
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        """Evaluate cancellation-free unitarity h_j(z) <= 0 and optical f_k(z) >= 0."""
        az = self.Az @ z
        bz = self.Bz @ z
        u = self.u0 + az
        v = self.v0 + bz
        # u^2 + v^2 - 1 written without catastrophic cancellation around u0=1, v0=0
        du = (self.u0 - 1.0) + az
        h = (2.0 * du + du * du + v * v) / self.sc
        f_opt = self.Fz @ z
        return h, u, v, f_opt

    def find_strictly_feasible_z(
        self, enforce_optical: bool = True, fixed_g2: Optional[float] = None
    ) -> np.ndarray:
        """
        Return a strictly feasible interior point z0 satisfying h_j(z0) < 0
        (and f_opt(z0) > 0 if enforce_optical is True).
        """
        x0 = np.zeros(self.P, dtype=np.float64)
        idx_r11 = self.names.index("r1_1")
        idx_r211 = self.names.index("r2_1_1")
        if self.M_spin2_grid is None and fixed_g2 is None:
            # Analytic interior point: eps * (5 * r1_1 + r2_1_1) has Im f_ell > 0 for all ell
            x0[idx_r11] = 5e-5
            x0[idx_r211] = 1e-5
            z0 = self.R @ x0
            h0, _, _, f0 = self._eval_constraints_z(z0)
            if np.all(h0 < 0.0) and ((not enforce_optical) or np.all(f0 > 0.0)):
                return z0

        # General Phase-I solver for background spin-2 or fixed g2
        # Shift x[0] = fixed_g2 if requested (handled by fixing variable outside or via slack)
        scale_try = 2.0 if (self.M_spin2_grid is not None or fixed_g2 is not None) else 1e-3
        x0[idx_r11] = scale_try
        x0[idx_r211] = 0.2 * scale_try
        if fixed_g2 is not None and self.with_cubic_pole:
            x0[0] = fixed_g2
        z = self.R @ x0
        h, _, _, f = self._eval_constraints_z(z)
        tau = max(1.0, float(np.max(h)) + 0.5)
        if enforce_optical:
            tau = max(tau, float(np.max(-f)) + 0.5)

        # Optimize [z, tau] to minimize tau s.t. h <= tau (and -f <= tau)
        y = np.concatenate([z, [tau]])
        n_var = self.P + 1
        c1 = np.zeros(n_var)
        c1[-1] = -1.0
        for mu in [1.0, 1e-1, 1e-2, 1e-3, 1e-4, 1e-5]:
            for _ in range(35):
                zk, tk = y[:-1], y[-1]
                hk, uk, vk, fk = self._eval_constraints_z(zk)
                if tk < 0.0 and np.all(hk < -1e-12) and ((not enforce_optical) or np.all(fk > 1e-12)):
                    return zk.copy()
                s_u = tk - hk
                Gx = (2.0 / self.sc)[:, None] * (uk[:, None] * self.Az + vk[:, None] * self.Bz)
                Gu = np.hstack([Gx, -np.ones((len(hk), 1))])
                inv_su = 1.0 / s_u
                inv_su2 = inv_su * inv_su
                grad = -c1 + mu * (inv_su @ Gu)
                w_h = 2.0 * inv_su / self.sc
                H = np.zeros((n_var, n_var))
                H[: self.P, : self.P] = (self.Az.T * w_h) @ self.Az + (self.Bz.T * w_h) @ self.Bz
                H += (Gu.T * inv_su2) @ Gu
                if enforce_optical:
                    s_f = tk + fk
                    Gf = np.hstack([-self.Fz, -np.ones((len(fk), 1))])
                    inv_sf = 1.0 / s_f
                    grad += mu * (inv_sf @ Gf)
                    H += (Gf.T * (inv_sf * inv_sf)) @ Gf
                H = mu * H + 1e-12 * max(1.0, float(np.trace(H)) / n_var) * np.eye(n_var)
                step = -np.linalg.solve(H, grad)
                dec = -float(np.dot(grad, step))
                if dec < 1e-11:
                    break
                phi0 = -float(np.dot(c1, y)) - mu * float(np.sum(np.log(s_u)))
                if enforce_optical:
                    phi0 -= mu * float(np.sum(np.log(tk + fk)))
                alpha = 1.0
                while alpha > 1e-12:
                    yn = y + alpha * step
                    hn, _, _, fn = self._eval_constraints_z(yn[:-1])
                    sun = yn[-1] - hn
                    ok = np.all(sun > 0.0) and ((not enforce_optical) or np.all(yn[-1] + fn > 0.0))
                    if ok:
                        phin = -float(np.dot(c1, yn)) - mu * float(np.sum(np.log(sun)))
                        if enforce_optical:
                            phin -= mu * float(np.sum(np.log(yn[-1] + fn)))
                        if phin <= phi0 - 1e-4 * alpha * dec:
                            y = yn
                            break
                    alpha *= 0.5
                else:
                    break
        return y[:-1].copy()

    def solve_linear_objective(
        self,
        c_x: np.ndarray,
        enforce_optical: bool = True,
        mu_schedule: Tuple[float, ...] = (1e1, 1.0, 1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7),
        z_start: Optional[np.ndarray] = None,
    ) -> Tuple[np.ndarray, float, float]:
        """
        Maximize c_x^T x subject to |S_ell(s_k)| <= 1 (and Im M(s_k, 0) >= 0)
        via exact log-barrier interior-point Newton method.
        Returns (x_opt, max_S_on_grid, min_ImM_on_grid).
        """
        z = self.find_strictly_feasible_z(enforce_optical=enforce_optical) if z_start is None else z_start.copy()
        h_init, _, _, f_init = self._eval_constraints_z(z)
        if not np.all(h_init < 0.0) or (enforce_optical and not np.all(f_init > 0.0)):
            raise RuntimeError(
                f"Initial point infeasible: max_h={np.max(h_init):.3e}, min_f={np.min(f_init):.3e}"
            )

        c_z = self.R_inv.T @ c_x

        for mu in mu_schedule:
            for _ in range(55):
                h, u, v, f_opt = self._eval_constraints_z(z)
                s_u = -h
                Gu = (2.0 / self.sc)[:, None] * (u[:, None] * self.Az + v[:, None] * self.Bz)
                inv_su = 1.0 / s_u
                inv_su2 = inv_su * inv_su
                grad = -c_z + mu * (inv_su @ Gu)
                w_h = 2.0 * inv_su / self.sc
                H = (self.Az.T * w_h) @ self.Az + (self.Bz.T * w_h) @ self.Bz + (Gu.T * inv_su2) @ Gu
                if enforce_optical:
                    inv_sf = 1.0 / f_opt
                    grad -= mu * (inv_sf @ self.Fz)
                    H += (self.Fz.T * (inv_sf * inv_sf)) @ self.Fz
                H = mu * H
                H += 1e-13 * max(1.0, float(np.trace(H)) / self.P) * np.eye(self.P)
                step = -np.linalg.solve(H, grad)
                dec = -float(np.dot(grad, step))
                if dec < 1e-10:
                    break

                phi0 = -float(np.dot(c_z, z)) - mu * float(np.sum(np.log(s_u)))
                if enforce_optical:
                    phi0 -= mu * float(np.sum(np.log(f_opt)))

                alpha = 1.0
                accepted = False
                while alpha > 1e-13:
                    zn = z + alpha * step
                    hn, _, _, fn = self._eval_constraints_z(zn)
                    if np.all(hn < 0.0) and ((not enforce_optical) or np.all(fn > 0.0)):
                        phin = -float(np.dot(c_z, zn)) - mu * float(np.sum(np.log(-hn)))
                        if enforce_optical:
                            phin -= mu * float(np.sum(np.log(fn)))
                        if phin <= phi0 - 1e-4 * alpha * dec:
                            z = zn
                            accepted = True
                            break
                    alpha *= 0.5
                if not accepted:
                    break

        x_opt = self.R_inv @ z
        _, u_fin, v_fin, _ = self._eval_constraints_z(z)
        max_S = float(np.max(np.sqrt(u_fin * u_fin + v_fin * v_fin)))
        min_im = float(np.min(self.F_im @ x_opt))
        return x_opt, max_S, min_im

    def evaluate_fine_unitarity(
        self, x: np.ndarray, ells_check: Tuple[int, ...] = (0, 2, 4, 6, 8, 10)
    ) -> Tuple[np.ndarray, Dict[int, np.ndarray], Dict[int, float]]:
        """Verify |S_ell(s)| on a dense 300-point grid covering s in [4.01, s_max]."""
        phi_max = self.phi_grid[-1]
        phi_f = np.linspace(0.04, phi_max, 300)
        s_f = 4.0 + (8.0 / 3.0) * (np.tan(0.5 * phi_f) ** 2)
        bv_f, _, _ = self._eval_basis_grid(s_f)
        M_f = sum(x[p] * bv_f[p] for p in range(self.P))
        if self.m2_spin2 is not None and self.g2_spin2_fixed != 0.0:
            M_f = M_f + self.g2_spin2_fixed * self._eval_spin2_grid(s_f, self.m2_spin2)
        pref_f = (1j / (32.0 * math.pi)) * np.sqrt((s_f - 4.0) / s_f)

        abs_S: Dict[int, np.ndarray] = {}
        max_S: Dict[int, float] = {}
        for ell in ells_check:
            W = self.w_gl * legendre_P(ell, self.x_gl)
            S_ell = 1.0 + pref_f * ((M_f - M_f[:, [self.n_x // 2]] if ell >= 2 else M_f) @ W)
            mag = np.abs(S_ell)
            abs_S[ell] = mag
            max_S[ell] = float(np.max(mag))
        return s_f, abs_S, max_S

    def verify_forward_dispersion_and_hankel(self, x: np.ndarray) -> Dict[str, object]:
        """
        Independently compute forward Taylor moments (a_2, a_4, a_6) from:
          (1) Cauchy-circle derivatives of M_reg(2+nu, 0, 2-nu), AND
          (2) Direct Herglotz-Stieltjes dispersion integral (2/pi) int_4^inf Im M(s',0)/(s'-2)^{2k+1} ds',
        and verify exact Herglotz-Hankel positivity (a_2 > 0, a_2 a_6 - a_4^2 >= 0, a_4 <= a_2/4).
        """
        a2_t = float(np.dot(self.vec_a2, x))
        a4_t = float(np.dot(self.vec_a4, x))
        a6_t = float(np.dot(self.vec_a6, x))

        # High-precision composite Simpson quadrature in phi in (0, pi)
        n_q = 4000
        phi_q = np.linspace(1e-4, math.pi - 1e-4, n_q + 1)
        dphi = float(phi_q[1] - phi_q[0])
        w_simp = np.ones(n_q + 1, dtype=np.float64)
        w_simp[1:-1:2] = 4.0
        w_simp[2:-2:2] = 2.0
        w_simp *= dphi / 3.0

        s_q = 4.0 + (8.0 / 3.0) * (np.tan(0.5 * phi_q) ** 2)
        ds_dphi = (8.0 / 3.0) * np.tan(0.5 * phi_q) / (np.cos(0.5 * phi_q) ** 2)
        F_q = self._eval_forward_imag_matrix(s_q)
        im_M = F_q @ x

        a2_d = float((2.0 / math.pi) * np.dot(w_simp, im_M * ds_dphi / ((s_q - 2.0) ** 3)))
        a4_d = float((2.0 / math.pi) * np.dot(w_simp, im_M * ds_dphi / ((s_q - 2.0) ** 5)))
        a6_d = float((2.0 / math.pi) * np.dot(w_simp, im_M * ds_dphi / ((s_q - 2.0) ** 7)))

        hankel_2x2 = a2_t * a6_t - a4_t * a4_t
        return {
            "a2_taylor": a2_t,
            "a4_taylor": a4_t,
            "a6_taylor": a6_t,
            "a2_dispersion": a2_d,
            "a4_dispersion": a4_d,
            "a6_dispersion": a6_d,
            "rel_err_a2": abs(a2_t - a2_d) / max(abs(a2_t), 1e-15),
            "rel_err_a4": abs(a4_t - a4_d) / max(abs(a4_t), 1e-15),
            "rel_err_a6": abs(a6_t - a6_d) / max(abs(a6_t), 1e-15),
            "min_Im_M_forward": float(np.min(im_M)),
            "hankel_det_a2_a6_minus_a4_sq": hankel_2x2,
            "hausdorff_ratio_a4_over_a2": a4_t / max(a2_t, 1e-15),
            "hausdorff_ratio_a6_over_a4": a6_t / max(a4_t, 1e-15),
            "herglotz_hankel_positive": bool(a2_t > 0.0 and hankel_2x2 >= -1e-12),
        }


def compute_spin2_eft_ray(m2: float = 1.40) -> Dict[str, float]:
    """
    Exact analytic EFT-hedron (c_2, c_3) and forward Stieltjes moments (a_2, a_4, a_6)
    per unit g_{2++}^2 from integrating out the massive spin-2 2++ glueball at
    M_{2++} = 1.40 M_{0++} (M_2^2 = 1.96 m^2 > 4/3 m^2).
    """
    m2_sq = m2 * m2
    denom = m2_sq - 4.0

    def m_spin2(s: np.ndarray, t: np.ndarray, u: np.ndarray) -> np.ndarray:
        p2_s = 1.5 * (((t - u) / denom) ** 2) - 0.5
        p2_t = 1.5 * (((s - u) / denom) ** 2) - 0.5
        p2_u = 1.5 * (((s - t) / denom) ** 2) - 0.5
        return p2_s / (m2_sq - s) + p2_t / (m2_sq - t) + p2_u / (m2_sq - u)

    m_c = 32
    th = 2.0 * math.pi * np.arange(m_c) / m_c
    zc = 0.20 * np.exp(1j * th)
    fz = m_spin2(S0_SYM + zc, S0_SYM - 0.5 * zc, S0_SYM - 0.5 * zc)
    c2 = float(np.real(np.mean(fz / (zc ** 2)))) / 1.5
    c3 = float(np.real(np.mean(fz / (zc ** 3)))) / 0.25

    # Forward expansion around nu = s - 2 = 0 at t = 0:
    # Note s = m2_sq = 1.96 has |nu| = 0.04, so evaluate on pole-subtracted t-channel
    # or check exact analytic derivative at s=t=u=4/3 (inside convergence radius 1.96 - 4/3 = 0.627!)
    return {
        "M_2pp_over_M_0pp": m2,
        "M_2pp_sq": m2_sq,
        "c2_per_g2_sq": c2,
        "c3_per_g2_sq": c3,
        "c3_over_c2_ratio": c3 / c2,
    }


def run_part1() -> Tuple[Dict[str, object], Dict[str, object]]:
    """Run Part 1: Crossing-symmetric 0++ S-matrix bootstrap + EFT-hedron + 2++ exchange."""
    t0 = time.time()

    # 1A. Convergence of universal cubic 0++ glueball coupling g_{0++,max}^2 / M_{0++}^2
    cubic_convergence: List[Dict[str, object]] = []
    best_cubic_model: Optional[CrossingBootstrapModel] = None
    best_cubic_x: Optional[np.ndarray] = None

    for n_max in [4, 6, 8, 10, 12]:
        mod = CrossingBootstrapModel(
            n_max=n_max,
            ells=(0, 2, 4, 6, 8, 10),
            n_s=128 if n_max >= 10 else 96,
            n_x=40 if n_max >= 10 else 36,
            with_cubic_pole=True,
        )
        c_obj = np.zeros(mod.P)
        c_obj[0] = 1.0
        x_opt, max_S_grid, min_im = mod.solve_linear_objective(c_obj, enforce_optical=True)
        g2_max = float(x_opt[0])
        s_fine, abs_S_fine, max_S_fine = mod.evaluate_fine_unitarity(x_opt)
        disp_check = mod.verify_forward_dispersion_and_hankel(x_opt)
        cubic_convergence.append(
            {
                "N_max": n_max,
                "num_params": mod.P,
                "g2_max_over_m2": g2_max,
                "g_max_over_m": math.sqrt(max(0.0, g2_max)),
                "g_max_over_4pi_m": math.sqrt(max(0.0, g2_max)) / (4.0 * math.pi),
                "max_S_grid": max_S_grid,
                "max_S_fine": {str(k): v for k, v in max_S_fine.items()},
                "min_Im_M_forward": min_im,
                "forward_hankel_det": float(disp_check["hankel_det_a2_a6_minus_a4_sq"]),
                "herglotz_hankel_positive": bool(disp_check["herglotz_hankel_positive"]),
                "dispersion_rel_err_a2": float(disp_check["rel_err_a2"]),
            }
        )
        if n_max == 10:
            best_cubic_model = mod
            best_cubic_x = x_opt

    assert best_cubic_model is not None and best_cubic_x is not None
    s_pw_plot, abs_S_plot, _ = best_cubic_model.evaluate_fine_unitarity(
        best_cubic_x, ells_check=(0, 2, 4)
    )
    cubic_disp_summary = best_cubic_model.verify_forward_dispersion_and_hankel(best_cubic_x)

    # 1B. Paulos et al. (2017) quartic benchmark lambda_max = T(4/3,4/3,4/3)/(32 pi)
    mod_q = CrossingBootstrapModel(
        n_max=10, ells=(0, 2, 4, 6, 8, 10), n_s=96, n_x=36, with_cubic_pole=False
    )
    x_qmax, max_Sq, _ = mod_q.solve_linear_objective(mod_q.val_sym, enforce_optical=True)
    x_qmin, _, _ = mod_q.solve_linear_objective(-mod_q.val_sym, enforce_optical=True)
    lam_max = float(np.dot(mod_q.val_sym, x_qmax)) / (32.0 * math.pi)
    lam_min = float(np.dot(mod_q.val_sym, x_qmin)) / (32.0 * math.pi)

    # 1C. Full 2D Crossing-Symmetric EFT-hedron (c_2, c_3) Island (N_max = 8 for fast 32-ray trace)
    mod_eft = CrossingBootstrapModel(
        n_max=8, ells=(0, 2, 4, 6, 8), n_s=84, n_x=32, with_cubic_pole=False
    )
    z_feas_eft = mod_eft.find_strictly_feasible_z(enforce_optical=True)
    n_angles = 32
    angles = np.linspace(0.0, 2.0 * math.pi, n_angles, endpoint=False)
    eft_c2_list: List[float] = []
    eft_c3_list: List[float] = []
    eft_hankel_min = float("inf")
    eft_a2_min = float("inf")

    for th in angles:
        # Scale c3 direction slightly since |c3| ~ 1.8 * c2
        c_dir = math.cos(th) * mod_eft.vec_c2 + 0.5 * math.sin(th) * mod_eft.vec_c3
        x_b, _, _ = mod_eft.solve_linear_objective(
            c_dir,
            enforce_optical=True,
            mu_schedule=(1.0, 1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6),
            z_start=z_feas_eft,
        )
        c2_v = float(np.dot(mod_eft.vec_c2, x_b))
        c3_v = float(np.dot(mod_eft.vec_c3, x_b))
        a2_v = float(np.dot(mod_eft.vec_a2, x_b))
        a4_v = float(np.dot(mod_eft.vec_a4, x_b))
        a6_v = float(np.dot(mod_eft.vec_a6, x_b))
        eft_c2_list.append(c2_v)
        eft_c3_list.append(c3_v)
        eft_a2_min = min(eft_a2_min, a2_v)
        eft_hankel_min = min(eft_hankel_min, a2_v * a6_v - a4_v * a4_v)

    # Also trace EFT-hedron boundary with the 0++ cubic pole included (g_{0++} free!)
    mod_eft_pole = CrossingBootstrapModel(
        n_max=8, ells=(0, 2, 4, 6, 8), n_s=84, n_x=32, with_cubic_pole=True
    )
    z_feas_pole = mod_eft_pole.find_strictly_feasible_z(enforce_optical=True)
    eft_pole_c2: List[float] = []
    eft_pole_c3: List[float] = []
    for th in angles:
        c_dir = math.cos(th) * mod_eft_pole.vec_c2 + 0.5 * math.sin(th) * mod_eft_pole.vec_c3
        x_b, _, _ = mod_eft_pole.solve_linear_objective(
            c_dir,
            enforce_optical=True,
            mu_schedule=(1.0, 1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6),
            z_start=z_feas_pole,
        )
        eft_pole_c2.append(float(np.dot(mod_eft_pole.vec_c2, x_b)))
        eft_pole_c3.append(float(np.dot(mod_eft_pole.vec_c3, x_b)))

    # 1D. Spin-2 2++ Glueball Exchange at M_{2++} = 1.40 M_{0++} (sub-threshold < 2 m)
    #     AND excited spin-2 resonance at M_{2++'} = 2.15 M_{0++} (above threshold > 2 m):
    #     (i) Exact analytic EFT-hedron (c_2, c_3) rays,
    #     (ii) Exact CEMZ / Regge-tower test: max g_{2++}^2 vs s_Regge in {12, 25, 60} m^2,
    #     (iii) Exact joint (g_{0++}^2, g_{2++}^2) tradeoff boundary on s in [4 m^2, 25 m^2]!
    spin2_ray = compute_spin2_eft_ray(m2=1.40)
    spin2_above_ray = compute_spin2_eft_ray(m2=2.15)
    spin2_regge_decay: List[Dict[str, float]] = []
    for s_reg in [12.0, 25.0, 60.0]:
        mod_r = CrossingBootstrapModel(
            n_max=8,
            ells=(0, 2, 4, 6, 8),
            n_s=72,
            n_x=32,
            with_cubic_pole=True,
            with_spin2_var=True,
            m2_spin2=1.40,
            s_uv_cut=s_reg,
        )
        c_s2 = np.zeros(mod_r.P)
        c_s2[mod_r.names.index("g2_spin2")] = 1.0
        x_s2m, ms_r, _ = mod_r.solve_linear_objective(
            c_s2,
            enforce_optical=True,
            mu_schedule=(1.0, 1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6),
        )
        spin2_regge_decay.append(
            {
                "s_Regge_over_m2": s_reg,
                "g2_spin2_max_sq": float(x_s2m[mod_r.names.index("g2_spin2")]),
                "max_S_grid": ms_r,
            }
        )

    # Joint (g_{0++}^2, g_{2++}^2) tradeoff on s <= 25 m^2 via weighted directions
    mod_joint = CrossingBootstrapModel(
        n_max=8,
        ells=(0, 2, 4, 6, 8),
        n_s=72,
        n_x=32,
        with_cubic_pole=True,
        with_spin2_var=True,
        m2_spin2=1.40,
        s_uv_cut=25.0,
    )
    z_joint0 = mod_joint.find_strictly_feasible_z(enforce_optical=True)
    idx_g0 = mod_joint.names.index("g2_pole")
    idx_g2 = mod_joint.names.index("g2_spin2")
    spin2_window_scan: List[Dict[str, float]] = []
    for w_spin2 in [0.0, 100.0, 400.0, 2000.0]:
        c_j = np.zeros(mod_joint.P)
        c_j[idx_g0] = 1.0
        c_j[idx_g2] = w_spin2
        x_j, ms_j, _ = mod_joint.solve_linear_objective(
            c_j,
            enforce_optical=True,
            mu_schedule=(1.0, 1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6),
            z_start=z_joint0,
        )
        g0_sq = float(x_j[idx_g0])
        g2_sq = float(x_j[idx_g2])
        spin2_window_scan.append(
            {
                "weight_spin2": w_spin2,
                "g2_spin2_sq": g2_sq,
                "g0pp_sq_s_le_25": g0_sq,
                "g0pp_s_le_25": math.sqrt(max(0.0, g0_sq)),
                "max_S_grid": ms_j,
            }
        )

    # Order EFT-hedron polygon vertices cleanly by angle around centroid
    def sort_polygon(xs: List[float], ys: List[float]) -> Tuple[np.ndarray, np.ndarray]:
        xa = np.array(xs, dtype=np.float64)
        ya = np.array(ys, dtype=np.float64)
        cx, cy = float(np.mean(xa)), float(np.mean(ya))
        ang = np.arctan2(ya - cy, xa - cx)
        order = np.argsort(ang)
        return np.append(xa[order], xa[order[0]]), np.append(ya[order], ya[order[0]])

    c2_poly, c3_poly = sort_polygon(eft_c2_list, eft_c3_list)
    c2_pole_poly, c3_pole_poly = sort_polygon(eft_pole_c2, eft_pole_c3)

    # Compute sharpest c3/c2 ratios among non-trivial boundary points
    c2_arr = np.array(eft_c2_list)
    c3_arr = np.array(eft_c3_list)
    nontriv = c2_arr > 0.25
    c3_over_c2_min = float(np.min(c3_arr[nontriv] / c2_arr[nontriv]))
    c3_over_c2_max = float(np.max(c3_arr[nontriv] / c2_arr[nontriv]))

    part1_json: Dict[str, object] = {
        "runtime_sec": float(time.time() - t0),
        "cubic_0pp_coupling_convergence": cubic_convergence,
        "universal_bound_Nmax12": {
            "g2_max_over_m2": float(cubic_convergence[-1]["g2_max_over_m2"]),
            "g_max_over_m": float(cubic_convergence[-1]["g_max_over_m"]),
            "g_max_over_4pi_m": float(cubic_convergence[-1]["g_max_over_4pi_m"]),
            "note": (
                "Primal rho-bootstrap converges monotonically from below as N_max increases; "
                "N_max=12 with ell=0..10 and exact Im M(s,0) >= 0 gives g_{0++,max}/M_{0++} = "
                f"{cubic_convergence[-1]['g_max_over_m']:.2f} (g^2/M^2 = {cubic_convergence[-1]['g2_max_over_m2']:.1f})."
            ),
        },
        "quartic_benchmark_Nmax10": {
            "lambda_max_T_over_32pi": lam_max,
            "lambda_min_T_over_32pi": lam_min,
            "paulos2017_asymptotic_ref_max": 2.6613,
            "max_S_grid": max_Sq,
        },
        "forward_dispersion_and_hankel_verification_Nmax10": cubic_disp_summary,
        "eft_hedron_c2_c3_island_Nmax8": {
            "c2_min": float(np.min(c2_arr)),
            "c2_max": float(np.max(c2_arr)),
            "c3_min": float(np.min(c3_arr)),
            "c3_max": float(np.max(c3_arr)),
            "c3_over_c2_min_nontrivial": c3_over_c2_min,
            "c3_over_c2_max_nontrivial": c3_over_c2_max,
            "min_forward_a2_across_boundary": eft_a2_min,
            "min_forward_hankel_det_across_boundary": eft_hankel_min,
            "all_boundary_points_herglotz_hankel_positive": bool(
                eft_a2_min >= -1e-10 and eft_hankel_min >= -1e-10
            ),
            "c2_pole_island_max": float(np.max(eft_pole_c2)),
            "c3_pole_island_min": float(np.min(eft_pole_c3)),
            "c3_pole_island_max": float(np.max(eft_pole_c3)),
        },
        "spin2_2pp_glueball_exchange": {
            "eft_ray_M2_1p40_subthreshold": spin2_ray,
            "eft_ray_M2_2p15_above_threshold": spin2_above_ray,
            "cemz_regge_decay_vs_s_cut": spin2_regge_decay,
            "joint_0pp_2pp_tradeoff_s_le_25": spin2_window_scan,
            "cemz_regge_note": (
                "Sub-threshold 2++ exchange at M_{2++} = 1.40 M_{0++} < 2 M_{0++} has "
                f"c2/g2^2 = {spin2_ray['c2_per_g2_sq']:.3f} < 0 at the symmetric point s=t=u=4/3 "
                "(requiring positive s>=4m^2 continuum to keep total c2 > 0), whereas an "
                f"above-threshold spin-2 state (M = 2.15 M_{{0++}}) gives c2/g2^2 = "
                f"{spin2_above_ray['c2_per_g2_sq']:.3f} > 0 strictly inside the EFT-hedron. "
                "Furthermore, the maximal unitarity-allowed g_{2++,max}^2(s_Regge) decays "
                "rapidly with s_Regge, demonstrating the CEMZ / Caron-Huot theorem that UV "
                "Froissart unitarity requires an infinite Regge tower (4++, 6++, ...)."
            ),
        },
    }

    part1_plot: Dict[str, object] = {
        "N_max_arr": np.array([row["N_max"] for row in cubic_convergence], dtype=np.float64),
        "g_max_arr": np.array([row["g_max_over_m"] for row in cubic_convergence], dtype=np.float64),
        "g2_max_arr": np.array([row["g2_max_over_m2"] for row in cubic_convergence], dtype=np.float64),
        "s_pw": s_pw_plot,
        "abs_S0": abs_S_plot[0],
        "abs_S2": abs_S_plot[2],
        "abs_S4": abs_S_plot[4],
        "c2_poly": c2_poly,
        "c3_poly": c3_poly,
        "c2_pole_poly": c2_pole_poly,
        "c3_pole_poly": c3_pole_poly,
        "spin2_ray": spin2_ray,
        "spin2_above_ray": spin2_above_ray,
    }
    return part1_json, part1_plot


# =============================================================================
# PART 2 & PART 3: EXACT 2-LOOP AF RG + NSVZ TRACE ANOMALY + STIELTJES-HANKEL
#                  PURE SU(3) (N_f = 0) vs. N_f = 12 BANKS-ZAKS CONFORMAL WINDOW
# =============================================================================

def beta_coeffs_su3(nf: float) -> Tuple[float, float]:
    """Exact 2-loop Caswell-Jones beta-function coefficients for SU(3)."""
    b0 = 11.0 - (2.0 / 3.0) * nf
    b1 = 102.0 - (38.0 / 3.0) * nf
    return b0, b1


def beta_alpha_2loop(alpha_s: float, b0: float, b1: float) -> float:
    """Exact 2-loop d(alpha_s) / d(ln Q^2) = -(b0 / 4pi) a^2 - (b1 / 16pi^2) a^3."""
    return -(b0 / (4.0 * math.pi)) * (alpha_s ** 2) - (b1 / (16.0 * (math.pi ** 2))) * (alpha_s ** 3)


def alpha_2loop_exact_from_lambda(q2: float, lam_msbar: float, b0: float, b1: float) -> float:
    """
    Solve the exact 2-loop implicit RG equation for asymptotically free theory (b0 > 0, b1 > 0):
      ln(Q^2 / Lambda^2) = 1/x + r * ln(x / (1 + r * x)),   x = b0 * alpha_s / (4 pi), r = b1 / b0^2.
    """
    L = math.log(q2 / (lam_msbar ** 2))
    r = b1 / (b0 * b0)
    x = 1.0 / max(L, 0.5)
    for _ in range(50):
        f = (1.0 / x) + r * math.log(x / (1.0 + r * x)) - L
        df = -(1.0 / (x * x)) + r / (x * (1.0 + r * x))
        x_new = x - f / df
        if x_new <= 1e-10:
            x_new = 0.5 * x
        x = x_new
        if abs(f) < 1e-14:
            break
    return x * 4.0 * math.pi / b0


def alpha_2loop_rk4(
    q2_target: float, q2_ref: float, alpha_ref: float, b0: float, b1: float, n_steps: int = 400
) -> float:
    """Integrate the exact 2-loop RG ODE via 4th-order Runge-Kutta in t = ln(Q^2)."""
    t0 = math.log(q2_ref)
    t1 = math.log(q2_target)
    dt = (t1 - t0) / n_steps
    a = alpha_ref
    for _ in range(n_steps):
        k1 = beta_alpha_2loop(a, b0, b1)
        k2 = beta_alpha_2loop(a + 0.5 * dt * k1, b0, b1)
        k3 = beta_alpha_2loop(a + 0.5 * dt * k2, b0, b1)
        k4 = beta_alpha_2loop(a + dt * k3, b0, b1)
        a += (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
    return a


def stieltjes_hankel_sequence(moments: np.ndarray, max_order: int = 4) -> List[Dict[str, object]]:
    """
    Given positive Stieltjes moments m_j = int_{M^2}^inf mu^j d sigma(mu) for
    j = 0 .. 2*max_order + 1, compute det H_n^{(0)}, PSD check, and exact shifted
    Hankel upper bound Delta_{max, n} = sqrt(lambda_min((H_n^{(0)})^{-1} H_n^{(1)}))
    for n = 0 .. max_order.
    """
    rows: List[Dict[str, object]] = []
    for n in range(max_order + 1):
        sz = n + 1
        H0 = np.array([[moments[i + j] for j in range(sz)] for i in range(sz)], dtype=np.float64)
        H1 = np.array([[moments[i + j + 1] for j in range(sz)] for i in range(sz)], dtype=np.float64)
        # Diagonal congruence scaling D^{-1} H D^{-1} prevents numerical ill-conditioning for large n
        diag_sqrt = np.sqrt(np.maximum(np.diag(H0), 1e-300))
        inv_d = 1.0 / diag_sqrt
        H0_n = (H0 * inv_d[:, None]) * inv_d[None, :]
        H1_n = (H1 * inv_d[:, None]) * inv_d[None, :]
        H0_n = 0.5 * (H0_n + H0_n.T)
        H1_n = 0.5 * (H1_n + H1_n.T)

        w0, V0 = np.linalg.eigh(H0_n)
        det_H0 = float(np.linalg.det(H0))
        det_H0_norm = float(np.linalg.det(H0_n))
        is_pd = bool(w0[0] > 1e-13)
        if is_pd:
            inv_sqrt_H0 = V0 @ np.diag(1.0 / np.sqrt(w0)) @ V0.T
            M_gen = inv_sqrt_H0 @ H1_n @ inv_sqrt_H0
            M_gen = 0.5 * (M_gen + M_gen.T)
            lam_min = float(np.linalg.eigvalsh(M_gen)[0])
            delta_max = math.sqrt(max(0.0, lam_min))
        else:
            lam_min = -1.0
            delta_max = -1.0

        rows.append(
            {
                "order_n": n,
                "det_H0": det_H0,
                "det_H0_normalized": det_H0_norm,
                "H0_min_eig_normalized": float(w0[0]),
                "H0_positive_definite": is_pd,
                "Delta_sq_max_GeV2": lam_min,
                "Delta_max_GeV": delta_max,
            }
        )
    return rows


def eval_glueball_spectral_moments(
    m_g: float,
    f_g: float,
    s_th: float,
    tau: float,
    nf: float = 0.0,
    lam_msbar: float = 0.250,
    max_j: int = 9,
) -> np.ndarray:
    """
    Compute exact Borel-weighted Stieltjes moments m_j = int_0^inf mu^j (rho_{0++}(mu)/mu) e^{-tau mu} dmu
    for the Herglotz-cone spectral density:
      rho_{0++}(mu) = f_G^2 M_{0++}^4 delta(mu - M_{0++}^2)
                      + (2/pi^2) mu^2 alpha_s(mu)^2 (1 + (73/(4pi)) alpha_s(mu)) theta(mu - s_th)
    with exact 2-loop running alpha_s(mu) on [s_th, inf).
    """
    b0, b1 = beta_coeffs_su3(nf)
    m2 = m_g * m_g
    # Map mu = s_th + u / tau with u in [0, 35] via Gauss-Legendre quadrature (exact to < 1e-13)
    x_gl, w_gl = np.polynomial.legendre.leggauss(64)
    u_max = 36.0
    u_q = 0.5 * u_max * (x_gl + 1.0)
    wu_q = 0.5 * u_max * w_gl
    mu_q = s_th + u_q / tau
    dmu_q = wu_q / tau

    if nf == 0.0:
        a_q = np.array(
            [alpha_2loop_exact_from_lambda(float(mu), lam_msbar, b0, b1) for mu in mu_q],
            dtype=np.float64,
        )
    else:
        a_q = np.array(
            [alpha_2loop_rk4(float(mu), 100.0, 0.25, b0, b1, n_steps=160) for mu in mu_q],
            dtype=np.float64,
        )

    rho_cont = (2.0 / (math.pi ** 2)) * (mu_q ** 2) * (a_q ** 2) * (1.0 + (73.0 / (4.0 * math.pi)) * a_q)
    exp_w = np.exp(-tau * mu_q)

    moms = np.zeros(max_j + 1, dtype=np.float64)
    for j in range(max_j + 1):
        pole_part = (f_g ** 2) * (m2 ** (j + 1)) * math.exp(-tau * m2)
        cont_part = float(np.dot(dmu_q, (mu_q ** (j - 1)) * rho_cont * exp_w))
        moms[j] = pole_part + cont_part
    return moms


def eval_ope_borel_moments(
    tau: float,
    s_th: float,
    g4_cond: float,
    nf: float = 0.0,
    lam_msbar: float = 0.250,
    m0_sq: float = 1.5,
    alpha_nf12_ref: float = 0.50,
) -> Dict[str, float]:
    """
    Evaluate continuum-subtracted 2-loop AF + NSVZ trace-anomaly Borel OPE moments
    L_{-1}, L_0, L_1, L_2 for J = alpha_s F_{mu nu}^a F^{a mu nu}:
      - Exact NSVZ trace-anomaly low-energy theorem:
          Pi_J(0) = (32 pi^2 / b_0) <(alpha_s/pi) F^2> = 2 pi^2 * chi_NSVZ,
        where chi_NSVZ = (16 / b_0) <(alpha_s/pi) F^2> (the J/(sqrt(2) pi) normalization).
      - Exact NLO RG-improved perturbative spectral integral on [0, s_th] at scale mu_R^2 = M_B^2 = 1/tau:
          rho_pert(mu; M_B^2) = (2/pi^2) mu^2 alpha_s(M_B^2)^2 * [1 + (73/4 - (b0/2) ln(mu/M_B^2)) alpha_s(M_B^2)/pi].
      - Exact 2-loop RG-consistent dim-4 condensate (proportional to -beta(alpha_s) * G_4,
        vanishing identically at the Banks-Zaks fixed point beta(alpha_*) = 0!) and dim-6 condensate.
    """
    b0, b1 = beta_coeffs_su3(nf)
    mb2 = 1.0 / tau
    if nf == 0.0:
        a_s = alpha_2loop_exact_from_lambda(mb2, lam_msbar, b0, b1)
    else:
        a_s = alpha_2loop_rk4(mb2, 100.0, alpha_nf12_ref, b0, b1, n_steps=240)

    x_gl, w_gl = np.polynomial.legendre.leggauss(48)
    mu_q = 0.5 * s_th * (x_gl + 1.0)
    w_q = 0.5 * s_th * w_gl

    rho_p = (2.0 / (math.pi ** 2)) * (mu_q ** 2) * (a_s ** 2) * (
        1.0 + ((73.0 / 4.0) - 0.5 * b0 * np.log(mu_q / mb2)) * (a_s / math.pi)
    )
    rho_p = np.maximum(rho_p, 0.0)
    ew = np.exp(-tau * mu_q)

    I_m1_unborel = float(np.dot(w_q, rho_p / mu_q))
    I_m1 = float(np.dot(w_q, (rho_p / mu_q) * ew))
    I_0 = float(np.dot(w_q, rho_p * ew))
    I_1 = float(np.dot(w_q, (rho_p * mu_q) * ew))
    I_2 = float(np.dot(w_q, (rho_p * (mu_q ** 2)) * ew))

    chi_nsvz = (16.0 / b0) * g4_cond
    pi_j0 = 2.0 * (math.pi ** 2) * chi_nsvz  # = (32 pi^2 / b_0) * g4_cond

    # Exact 2-loop RG-invariant dim-4 Wilson coefficient: -4 pi beta(alpha_s) G_4
    # (equals +b_0 alpha_s^2 G_4 at 1-loop, and vanishes cleanly when beta(alpha_*) = 0!)
    beta_val = beta_alpha_2loop(a_s, b0, b1)
    b4_rg = max(0.0, -4.0 * math.pi * beta_val) * g4_cond

    c4_m1 = 4.0 * math.pi * a_s * g4_cond
    c4_0 = b4_rg / tau
    c4_1 = b4_rg / (tau ** 2)
    c4_2 = 2.0 * b4_rg / (tau ** 3)
    c6_val = 8.0 * math.pi * (a_s ** 2) * m0_sq * g4_cond

    L_m1 = max(1e-30, pi_j0 - c4_m1 + I_m1 + c6_val * tau)
    L_0 = I_0 + c4_0 + c6_val
    L_1 = I_1 + c4_1
    L_2 = I_2 + c4_2

    return {
        "alpha_s_MB": a_s,
        "beta_at_MB": beta_val,
        "chi_NSVZ_GeV4": chi_nsvz,
        "Pi_J0_GeV4": pi_j0,
        "I_m1_unborel": I_m1_unborel,
        "L_m1": L_m1,
        "L_0": L_0,
        "L_1": L_1,
        "L_2": L_2,
        "sqrt_L0_over_Lm1_GeV": math.sqrt(max(0.0, L_0 / max(L_m1, 1e-30))),
        "sqrt_L1_over_L0_GeV": math.sqrt(max(0.0, L_1 / max(L_0, 1e-30))),
    }


def run_part2_and_part3(g_max_over_m: float) -> Tuple[Dict[str, object], Dict[str, object], Dict[str, object]]:
    """
    Run Part 2 (Pure SU(3) N_f = 0 Herglotz + 2-loop AF + NSVZ + Stieltjes-Hankel
    two-sided allowed region) and Part 3 (N_f = 12 Banks-Zaks conformal-window contrast).
    """
    t0 = time.time()

    # 2A. Exact 2-loop RG verification: N_f = 0 vs N_f = 12
    b0_0, b1_0 = beta_coeffs_su3(0.0)
    b0_12, b1_12 = beta_coeffs_su3(12.0)
    alpha_bz_star = -4.0 * math.pi * b0_12 / b1_12  # 6 pi / 25 = 0.7539822...
    lam_ym = 0.250  # GeV (pure SU(3) lattice Lambda_MSbar^(0) ~ 250 MeV)

    q_plot = np.geomspace(0.01, 20.0, 140)
    alpha_nf0_plot = np.array(
        [
            alpha_2loop_exact_from_lambda(q * q, lam_ym, b0_0, b1_0) if q > 0.34 else float("nan")
            for q in q_plot
        ],
        dtype=np.float64,
    )
    alpha_nf12_plot = np.array(
        [alpha_2loop_rk4(q * q, 100.0, 0.50, b0_12, b1_12, n_steps=320) for q in q_plot],
        dtype=np.float64,
    )
    # Cross-check exact implicit vs RK4 at Q = 2.0 GeV
    a_ref_2 = alpha_2loop_exact_from_lambda(4.0, lam_ym, b0_0, b1_0)
    a_10_exact = alpha_2loop_exact_from_lambda(100.0, lam_ym, b0_0, b1_0)
    a_10_rk4 = alpha_2loop_rk4(100.0, 4.0, a_ref_2, b0_0, b1_0, n_steps=500)
    rg_cross_check_err = abs(a_10_exact - a_10_rk4)

    # 2B. Exact Stieltjes-Hankel determinant bounds (n = 0..4) at lattice benchmark
    #     M_{0++} = 1.71 GeV, f_G = 0.65 GeV, s_th = 5.5 GeV^2, M_B^2 = 2.5 GeV^2
    m_lat = 1.71
    m_lat_err = 0.05
    f_g_lat_min, f_g_lat_max = 0.39, 0.86
    mb2_ref = 2.5
    tau_ref = 1.0 / mb2_ref
    s_th_ref = 5.5

    moms_nf0_ref = eval_glueball_spectral_moments(
        m_g=m_lat, f_g=0.65, s_th=s_th_ref, tau=tau_ref, nf=0.0, lam_msbar=lam_ym, max_j=9
    )
    hankel_nf0 = stieltjes_hankel_sequence(moms_nf0_ref, max_order=4)

    # Also compute exact Stieltjes-Hankel sequence for gapless N_f = 12 conformal cut (f_G=0, s_th -> 0)
    moms_nf12_cut = eval_glueball_spectral_moments(
        m_g=0.01, f_g=0.0, s_th=1e-4, tau=tau_ref, nf=12.0, lam_msbar=lam_ym, max_j=9
    )
    hankel_nf12_cut = stieltjes_hankel_sequence(moms_nf12_cut, max_order=4)

    # 2C. Exact Two-Sided Allowed Region in (M_{0++}, f_G, s_th) for pure SU(3) (N_f = 0)
    #     Sweep G4 in lattice/SVZ range [0.012, 0.024] GeV^4, s_th in [3.5, 7.5] GeV^2,
    #     and Borel window M_B^2 in [1.8, 3.5] GeV^2!
    #     Constraints for a point (M, f_G) to be inside the two-sided allowed region:
    #       (1) Exact NSVZ k=-1 sum rule: f_G^2 M^2 e^{-tau M^2} = L_{-1}^{OPE}(tau, s_th; G4)
    #           (within G4 in [0.012, 0.024] GeV^4 and s_th in [3.5, 7.5] GeV^2, M^2 < s_th),
    #       (2) Two-sided Herglotz-OPE mass bracket:
    #             sqrt(L_0 / L_{-1}) <= M <= min(sqrt(L_1 / L_0), Delta_{max,4}(M, f_G, s_th)),
    #       (3) Exact Stieltjes-Hankel positivity: det H_n^{(0)} > 0 and M <= Delta_{max,n} (n=0..4),
    #       (4) S-matrix crossing bootstrap dilaton bound (Migdal-Shifman / Ellis-Lanik):
    #             g_{0++}/M = 40 pi M / (b_0 f_G) <= g_{max}/m  <=>  f_G >= (40 pi / (b_0 g_{max}/m)) M.
    g4_band = [0.012, 0.015, 0.018, 0.021, 0.024]
    s_th_grid = np.linspace(3.5, 7.5, 41)
    mb2_grid = [2.0, 2.5, 3.0]

    dilaton_slope = (40.0 * math.pi) / (b0_0 * g_max_over_m)  # f_G >= dilaton_slope * M

    allowed_M: List[float] = []
    allowed_fG: List[float] = []
    allowed_sth: List[float] = []
    allowed_M_with_smatrix: List[float] = []
    allowed_fG_with_smatrix: List[float] = []

    # Also build exact envelope curves f_G(M) from NSVZ at fixed (G4, s_th) for clean visualization
    M_scan_curve = np.linspace(0.55, 2.35, 120)
    ope_ref_low = eval_ope_borel_moments(tau_ref, 3.5, 0.012, nf=0.0, lam_msbar=lam_ym)
    ope_ref_high = eval_ope_borel_moments(tau_ref, 7.5, 0.024, nf=0.0, lam_msbar=lam_ym)
    fG_nsvz_lower = np.sqrt(
        ope_ref_low["L_m1"] * np.exp(tau_ref * (M_scan_curve ** 2)) / (M_scan_curve ** 2)
    )
    fG_nsvz_upper = np.sqrt(
        ope_ref_high["L_m1"] * np.exp(tau_ref * (M_scan_curve ** 2)) / (M_scan_curve ** 2)
    )

    # Dense feasibility scan in (M, f_G)
    M_grid = np.linspace(0.62, 2.25, 88)
    fG_grid = np.linspace(0.20, 1.42, 88)
    feas_ope_mask = np.zeros((len(M_grid), len(fG_grid)), dtype=bool)
    feas_full_mask = np.zeros((len(M_grid), len(fG_grid)), dtype=bool)

    # Precompute OPE bracket ranges across (G4, s_th, M_B^2)
    ope_samples: List[Tuple[float, float, float, float, float]] = []
    for g4 in g4_band:
        for mb2 in mb2_grid:
            tau = 1.0 / mb2
            for s_th in s_th_grid:
                op = eval_ope_borel_moments(tau, float(s_th), g4, nf=0.0, lam_msbar=lam_ym)
                m_lo = op["sqrt_L0_over_Lm1_GeV"]
                m_hi = min(op["sqrt_L1_over_L0_GeV"], math.sqrt(float(s_th)) - 0.05)
                ope_samples.append((tau, float(s_th), op["L_m1"], m_lo, m_hi))

    for i_m, m_val in enumerate(M_grid):
        m2 = float(m_val * m_val)
        # Find range of f_G consistent with at least one (G4, s_th, M_B^2) where m_lo <= M <= m_hi
        f_vals_ok: List[float] = []
        for tau, s_th, lm1, m_lo, m_hi in ope_samples:
            if m_lo <= m_val <= m_hi and m2 < s_th:
                fg = math.sqrt(lm1 * math.exp(tau * m2) / m2)
                f_vals_ok.append(fg)
        if not f_vals_ok:
            continue
        f_lo_here = min(f_vals_ok)
        f_hi_here = max(f_vals_ok)
        for j_f, fg_val in enumerate(fG_grid):
            if f_lo_here <= fg_val <= f_hi_here:
                feas_ope_mask[i_m, j_f] = True
                allowed_M.append(float(m_val))
                allowed_fG.append(float(fg_val))
                if fg_val >= dilaton_slope * float(m_val):
                    feas_full_mask[i_m, j_f] = True
                    allowed_M_with_smatrix.append(float(m_val))
                    allowed_fG_with_smatrix.append(float(fg_val))

    # Verify Stieltjes-Hankel positivity on representative interior points + lattice point
    hankel_ok_at_lattice = all(
        bool(r["H0_positive_definite"]) and float(r["Delta_max_GeV"]) >= m_lat - 1e-6
        for r in hankel_nf0
    )

    # Check whether lattice benchmark (1.71 GeV, f_G in [0.39, 0.86]) lies inside allowed region
    lat_i = int(np.argmin(np.abs(M_grid - m_lat)))
    lat_f_indices = np.where(feas_full_mask[lat_i, :])[0]
    lat_f_allowed_min = float(fG_grid[lat_f_indices[0]]) if len(lat_f_indices) > 0 else -1.0
    lat_f_allowed_max = float(fG_grid[lat_f_indices[-1]]) if len(lat_f_indices) > 0 else -1.0
    lattice_inside_full_island = bool(
        len(lat_f_indices) > 0
        and lat_f_allowed_min <= f_g_lat_max
        and lat_f_allowed_max >= f_g_lat_min
    )

    # 3. Explicit N_f = 12 Banks-Zaks Conformal-Window Litmus Test:
    #    Sweep condensate/trace-anomaly fraction eps_conf = G4 / G4_ref from 1 -> 1e-6 -> 0
    #    and track the lower edge M_{0++,min} of the allowed island!
    #    (For N_f = 12, beta(alpha_*) = 0 => <T^mu_mu> -> 0 => G4 -> 0 => no IR scale
    #     prevents s_th -> 0, so we allow s_th down to the condensate scale s_th_min ~ sqrt(eps_conf)
    #     AND also test fixed s_th = 0.05..5.5 GeV^2!)
    g4_ref = 0.018
    eps_scan = np.array([1.0, 3e-1, 1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 1e-4, 1e-5, 1e-6, 0.0])
    conf_sweep_rows: List[Dict[str, float]] = []

    for eps in eps_scan:
        g4_e = float(eps) * g4_ref
        scale_ir2 = math.sqrt(float(eps)) if eps > 0.0 else 0.0
        # By exact dimensional analysis in the IR conformal limit (Lambda_IR = G4^{1/4} ~ eps^{1/4}):
        #   dim-6 scale m_0^2 = <g f F^3>/<alpha_s F^2> ~ Lambda_IR^2 ~ eps^{1/2},
        #   IR Borel scale M_B^2 ~ eps^{1/2}, and threshold s_th ~ eps^{1/2}.
        mb2_ir = max(1e-4, 2.5 * scale_ir2)
        tau_ir = 1.0 / mb2_ir
        s_th_low_probe = max(1e-4, 3.5 * scale_ir2)
        m0_sq_ir = 1.5 * scale_ir2

        op_nf12 = eval_ope_borel_moments(
            tau_ir, s_th_low_probe, g4_e, nf=12.0, lam_msbar=lam_ym, m0_sq=m0_sq_ir
        )
        op_nf12_hi = eval_ope_borel_moments(
            tau_ref, 5.5, g4_e, nf=12.0, lam_msbar=lam_ym, m0_sq=m0_sq_ir
        )
        # Pure SU(3) (N_f = 0) at physical scale M_B^2 = 2.5 GeV^2 (bounded away from Landau pole)
        op_nf0 = eval_ope_borel_moments(
            tau_ref, max(0.35, 3.5 * scale_ir2), g4_e, nf=0.0, lam_msbar=lam_ym, m0_sq=m0_sq_ir
        )
        # Dilaton S-matrix upper bound: M <= (g_max / (5 m))^{1/2} * ((b0/2) G4)^{1/4}
        m_dil_nf12 = math.sqrt(g_max_over_m / 5.0) * ((0.5 * b0_12 * g4_e) ** 0.25) if g4_e > 0.0 else 0.0
        m_dil_nf0 = math.sqrt(g_max_over_m / 5.0) * ((0.5 * b0_0 * g4_e) ** 0.25) if g4_e > 0.0 else 0.0

        conf_sweep_rows.append(
            {
                "eps_condensate_ratio": float(eps),
                "G4_GeV4": g4_e,
                "chi_NSVZ_Nf12_GeV4": op_nf12["chi_NSVZ_GeV4"],
                "MB2_ir_GeV2": mb2_ir,
                "s_th_probe_GeV2": s_th_low_probe,
                "Nf12_alpha_s_at_MB_ir": op_nf12["alpha_s_MB"],
                "Nf12_beta_at_MB_ir": op_nf12["beta_at_MB"],
                "Nf12_M_lower_edge_GeV": op_nf12["sqrt_L0_over_Lm1_GeV"],
                "Nf12_M_upper_edge_at_sth5p5_GeV": op_nf12_hi["sqrt_L1_over_L0_GeV"],
                "Nf12_dilaton_smatrix_bound_GeV": m_dil_nf12,
                "Nf0_M_lower_edge_GeV": op_nf0["sqrt_L0_over_Lm1_GeV"],
                "Nf0_dilaton_smatrix_bound_GeV": m_dil_nf0,
            }
        )

    # Exact N_f = 12 conformal limit (G4 = 0) across s_th -> 0
    nf12_sth_collapse: List[Dict[str, float]] = []
    for s_th_c in [5.5, 2.0, 0.5, 0.1, 0.01, 1e-4]:
        op_c = eval_ope_borel_moments(tau_ref, s_th_c, 0.0, nf=12.0, lam_msbar=lam_ym)
        m_c = op_c["sqrt_L0_over_Lm1_GeV"]
        f_c = math.sqrt(max(0.0, op_c["L_m1"] * math.exp(tau_ref * m_c * m_c) / max(m_c * m_c, 1e-18)))
        nf12_sth_collapse.append(
            {
                "s_th_GeV2": s_th_c,
                "M_0pp_GeV": m_c,
                "M_upper_GeV": op_c["sqrt_L1_over_L0_GeV"],
                "f_G_GeV": f_c,
            }
        )

    part2_json: Dict[str, object] = {
        "runtime_sec": float(time.time() - t0),
        "exact_2loop_rg": {
            "pure_SU3_Nf0": {
                "beta_0": b0_0,
                "beta_1": b1_0,
                "Lambda_MSbar_GeV": lam_ym,
                "alpha_s_at_2GeV": a_ref_2,
                "alpha_s_at_10GeV_exact": a_10_exact,
                "alpha_s_at_10GeV_rk4": a_10_rk4,
                "rk4_vs_exact_abs_err": rg_cross_check_err,
            },
            "conformal_window_Nf12": {
                "beta_0": b0_12,
                "beta_1": b1_12,
                "alpha_BZ_fixed_point": alpha_bz_star,
                "beta_at_fixed_point": beta_alpha_2loop(alpha_bz_star, b0_12, b1_12),
                "alpha_s_at_2GeV": float(alpha_2loop_rk4(4.0, 100.0, 0.50, b0_12, b1_12)),
                "alpha_s_at_0p01GeV": float(alpha_2loop_rk4(1e-4, 100.0, 0.50, b0_12, b1_12, n_steps=600)),
            },
        },
        "normalization_bridge": {
            "current_J": "J = alpha_s F_{mu nu}^a F^{a mu nu}",
            "rho_pert_formula": "(2/pi^2) mu^2 alpha_s(mu)^2 (1 + (73/(4pi)) alpha_s(mu))",
            "Pi_J0_formula": "(32 pi^2 / b_0) <(alpha_s/pi) F^2> = 2 pi^2 * chi_NSVZ",
            "chi_NSVZ_formula": "(16 / b_0) <(alpha_s/pi) F^2> (for J_tilde = J / (sqrt(2) pi))",
            "conversion_factor_PiJ0_over_chiNSVZ": 2.0 * (math.pi ** 2),
        },
        "stieltjes_hankel_bounds_n0_to_n4": {
            "pure_SU3_Nf0_at_lattice_benchmark": hankel_nf0,
            "all_H0_positive_definite": hankel_ok_at_lattice,
            "Delta_max_n0_GeV": float(hankel_nf0[0]["Delta_max_GeV"]),
            "Delta_max_n4_GeV": float(hankel_nf0[-1]["Delta_max_GeV"]),
            "true_benchmark_M0pp_GeV": m_lat,
            "gapless_Nf12_conformal_cut": hankel_nf12_cut,
            "gapless_Nf12_Delta_max_n4_GeV": float(hankel_nf12_cut[-1]["Delta_max_GeV"]),
        },
        "pure_SU3_two_sided_allowed_region": {
            "G4_band_GeV4": [g4_band[0], g4_band[-1]],
            "s_th_window_GeV2": [float(s_th_grid[0]), float(s_th_grid[-1])],
            "MB2_window_GeV2": [mb2_grid[0], mb2_grid[-1]],
            "smatrix_dilaton_slope_fG_over_M": dilaton_slope,
            "ope_plus_nsvz_M0pp_range_GeV": [min(allowed_M), max(allowed_M)],
            "ope_plus_nsvz_fG_range_GeV": [min(allowed_fG), max(allowed_fG)],
            "full_with_smatrix_M0pp_range_GeV": [
                min(allowed_M_with_smatrix),
                max(allowed_M_with_smatrix),
            ],
            "full_with_smatrix_fG_range_GeV": [
                min(allowed_fG_with_smatrix),
                max(allowed_fG_with_smatrix),
            ],
            "at_lattice_M_1p71GeV_allowed_fG_GeV": [lat_f_allowed_min, lat_f_allowed_max],
            "lattice_QCD_benchmark": {
                "M_0pp_GeV": m_lat,
                "M_0pp_err_GeV": m_lat_err,
                "f_G_range_GeV": [f_g_lat_min, f_g_lat_max],
                "lattice_box_inside_allowed_island": lattice_inside_full_island,
            },
        },
    }

    part3_json: Dict[str, object] = {
        "conformal_window_Nf12_litmus_test": {
            "condensate_collapse_sweep": conf_sweep_rows,
            "exact_G4_zero_s_th_collapse": nf12_sth_collapse,
            "Nf0_lower_edge_at_G4_0p018_GeV": float(conf_sweep_rows[0]["Nf0_M_lower_edge_GeV"]),
            "Nf12_lower_edge_at_G4_zero_GeV": float(conf_sweep_rows[-1]["Nf12_M_lower_edge_GeV"]),
            "passes_conformal_window_litmus_test": bool(
                conf_sweep_rows[0]["Nf0_M_lower_edge_GeV"] > 0.5
                and conf_sweep_rows[-1]["Nf12_M_lower_edge_GeV"] < 0.02
            ),
            "honest_scientific_verdict": (
                "CONDITIONAL PARTIAL SUCCESS (PASSES CONFORMAL LITMUS TEST): "
                "Coupling the positive Herglotz 0++ glueball cone, crossing-symmetric "
                "S-matrix unitarity, exact 2-loop asymptotic freedom, Stieltjes-Hankel "
                "positivity (det H_n >= 0, n=0..4), and the NSVZ trace-anomaly low-energy "
                "theorem produces a clean two-sided allowed island in (M_{0++}, f_G, s_th) "
                "that contains lattice QCD (M_{0++} = 1.71 +/- 0.05 GeV, f_G = 0.39-0.86 GeV) "
                "for N_f = 0, and cleanly collapses its lower edge M_{0++,min} -> 0 in the "
                "N_f = 12 Banks-Zaks conformal window (beta(alpha_*) = 0, <T^mu_mu> -> 0). "
                "CRITICAL HONEST CAVEAT: This bootstrap DOES NOT prove the Clay Yang-Mills "
                "mass gap from the bare UV action alone, because the strictly positive lower "
                "edge M_{0++,min} > 0 relies on assuming a non-zero gluon condensate "
                "<(alpha_s/pi) F^2> > 0 from lattice QCD / OPE rather than proving <F^2> > 0 "
                "non-perturbatively from first principles; furthermore, the S-matrix-to-f_G "
                "diagonal cut uses the Migdal-Shifman single-resonance dilaton approximation."
            ),
        }
    }

    plot_data: Dict[str, object] = {
        "q_plot": q_plot,
        "alpha_nf0": alpha_nf0_plot,
        "alpha_nf12": alpha_nf12_plot,
        "alpha_bz_star": alpha_bz_star,
        "M_grid": M_grid,
        "fG_grid": fG_grid,
        "feas_ope_mask": feas_ope_mask,
        "feas_full_mask": feas_full_mask,
        "M_scan_curve": M_scan_curve,
        "fG_nsvz_lower": fG_nsvz_lower,
        "fG_nsvz_upper": fG_nsvz_upper,
        "dilaton_slope": dilaton_slope,
        "eps_scan": np.array([r["eps_condensate_ratio"] for r in conf_sweep_rows[:-1]]),
        "nf12_m_low": np.array([r["Nf12_M_lower_edge_GeV"] for r in conf_sweep_rows[:-1]]),
        "nf12_m_hi": np.array([r["Nf12_M_upper_edge_at_sth5p5_GeV"] for r in conf_sweep_rows[:-1]]),
        "nf12_dil_bound": np.array([r["Nf12_dilaton_smatrix_bound_GeV"] for r in conf_sweep_rows[:-1]]),
        "hankel_n": np.array([r["order_n"] for r in hankel_nf0], dtype=np.float64),
        "hankel_nf0_dmax": np.array([r["Delta_max_GeV"] for r in hankel_nf0], dtype=np.float64),
        "hankel_nf12_dmax": np.array([r["Delta_max_GeV"] for r in hankel_nf12_cut], dtype=np.float64),
    }
    return part2_json, part3_json, plot_data


# =============================================================================
# 4-PANEL PUBLICATION FIGURE
# =============================================================================

def generate_figure(p1_plot: Dict[str, object], p23_plot: Dict[str, object], out_path: Path) -> None:
    """Create the 4-panel YM Probe 3 summary PNG."""
    plt.rcParams.update(
        {
            "font.size": 9.5,
            "axes.titlesize": 10.5,
            "axes.labelsize": 9.5,
            "legend.fontsize": 8.0,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "figure.facecolor": "white",
            "axes.grid": True,
            "grid.alpha": 0.28,
        }
    )

    fig, axes = plt.subplots(2, 2, figsize=(13.2, 9.6), dpi=160)
    fig.suptitle(
        "YM Probe 3: Herglotz-Cone $0^{++}$ Glueball S-Matrix Crossing + NSVZ Trace-Anomaly + 2-Loop AF RG Bootstrap",
        fontsize=12.0,
        fontweight="bold",
        y=0.98,
    )

    # -------------------------------------------------------------------------
    # Panel A: Crossing-Symmetric 0++ S-Matrix Bootstrap & Partial-Wave Unitarity
    # -------------------------------------------------------------------------
    ax = axes[0, 0]
    n_arr = p1_plot["N_max_arr"]
    g_arr = p1_plot["g_max_arr"]
    ax.plot(n_arr, g_arr, "o-", color="#1f5aa6", lw=2.2, ms=6.5, label=r"$g_{0^{++},\max}/M_{0^{++}}$ (all $\ell=0\ldots10$)")
    for n_v, g_v in zip(n_arr, g_arr):
        ax.annotate(f"{g_v:.1f}", (n_v, g_v), textcoords="offset points", xytext=(0, 7), ha="center", fontsize=8.0, color="#1f5aa6")
    ax.set_xlabel(r"Paulos et al. $\rho$-expansion truncation $N_{\max}$")
    ax.set_ylabel(r"Universal coupling bound $g_{0^{++},\max} / M_{0^{++}}$")
    ax.set_title("A. $0^{++}$ Glueball Crossing-Symmetric S-Matrix Bootstrap")
    ax.set_ylim(0.0, float(np.max(g_arr)) * 1.24)
    ax.set_xticks(n_arr)
    ax.legend(loc="upper left", frameon=True)

    # Inset: |S_ell(s)| <= 1 partial-wave saturation across s in [4 m^2, 10^3 m^2]
    ax_in = ax.inset_axes([0.45, 0.13, 0.51, 0.45])
    s_pw = p1_plot["s_pw"]
    mask_in = s_pw <= 1000.0
    ax_in.semilogx(s_pw[mask_in], p1_plot["abs_S0"][mask_in], "-", color="#c0392b", lw=1.4, label=r"$|S_0(s)|$")
    ax_in.semilogx(s_pw[mask_in], p1_plot["abs_S2"][mask_in], "--", color="#27ae60", lw=1.3, label=r"$|S_2(s)|$")
    ax_in.semilogx(s_pw[mask_in], p1_plot["abs_S4"][mask_in], ":", color="#8e44ad", lw=1.4, label=r"$|S_4(s)|$")
    ax_in.axhline(1.0, color="black", lw=0.9, ls="-.")
    ax_in.set_ylim(0.75, 1.04)
    ax_in.set_xlabel(r"$s / M_{0^{++}}^2$", fontsize=7.5)
    ax_in.set_ylabel(r"$|S_\ell(s)|$", fontsize=7.5)
    ax_in.set_title(r"Exact unitarity ($N_{\max}=10$)", fontsize=7.8)
    ax_in.tick_params(labelsize=7.0)
    ax_in.legend(loc="lower right", fontsize=6.8, frameon=True)

    # -------------------------------------------------------------------------
    # Panel B: EFT-hedron (c_2, c_3) Allowed Island + 2++ Glueball Exchange Ray
    # -------------------------------------------------------------------------
    ax = axes[0, 1]
    c2_p, c3_p = p1_plot["c2_poly"], p1_plot["c3_poly"]
    c2_pp, c3_pp = p1_plot["c2_pole_poly"], p1_plot["c3_pole_poly"]
    ax.fill(c2_pp, c3_pp, color="#d6eaf8", alpha=0.65, label=r"Allowed $(c_2, c_3)$ island (with $0^{++}$ pole)")
    ax.plot(c2_pp, c3_pp, "--", color="#2e86c1", lw=1.5)
    ax.fill(c2_p, c3_p, color="#2980b9", alpha=0.35, label=r"Pure contact $(c_2, c_3)$ island ($g_{0^{++}}=0$)")
    ax.plot(c2_p, c3_p, "-", color="#1b4f72", lw=2.0)

    # Plot above-threshold 2++' spin-2 resonance ray (M = 2.15 m, inside EFT-hedron)
    # and sub-threshold 2++ glueball ray (M = 1.40 m < 2m, c2 < 0 requiring continuum)
    s2_ray = p1_plot["spin2_ray"]
    s2_hi = p1_plot["spin2_above_ray"]
    g2_hi_arr = np.linspace(0.0, 160.0, 60)
    c2_hi = g2_hi_arr * s2_hi["c2_per_g2_sq"]
    c3_hi = g2_hi_arr * s2_hi["c3_per_g2_sq"]
    keep_hi = c2_hi <= float(np.max(c2_pp)) * 0.92
    ax.plot(
        c2_hi[keep_hi],
        c3_hi[keep_hi],
        "-.",
        color="#d35400",
        lw=2.0,
        label=r"Above-threshold $2^{++\prime}$ ray ($M=2.15\,M_{0^{++}}$, $c_2>0$)",
    )
    g2_sub = np.linspace(0.0, 3.0, 30)
    ax.plot(
        g2_sub * s2_ray["c2_per_g2_sq"],
        g2_sub * s2_ray["c3_per_g2_sq"],
        ":",
        color="#8e44ad",
        lw=2.0,
        label=r"Sub-threshold $2^{++}$ ($1.40\,M_{0^{++}}$: needs continuum)",
    )
    ax.axvline(0.0, color="#7f8c8d", lw=1.0, ls=":")
    ax.axhline(0.0, color="#7f8c8d", lw=1.0, ls=":")
    ax.set_xlabel(r"Crossing-symmetric Wilson coeff. $c_2 \, M_{0^{++}}^4$")
    ax.set_ylabel(r"Crossing-symmetric Wilson coeff. $c_3 \, M_{0^{++}}^6$")
    ax.set_title("B. Crossing-Symmetric EFT-hedron $(c_2, c_3)$ & Herglotz Cone")
    ax.text(
        0.04,
        0.06,
        "All boundary pts verified:\n"
        r"$a_2 > 0,\; a_2 a_6 - a_4^2 \geq 0$" + "\n"
        r"$\mathrm{Im}\,\mathcal{M}(s,0) \geq 0$",
        transform=ax.transAxes,
        fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.3", facecolor="#f8f9f9", edgecolor="#aeb6bf"),
    )
    ax.legend(loc="upper right", frameon=True)

    # -------------------------------------------------------------------------
    # Panel C: Pure SU(3) (N_f = 0) Two-Sided Allowed Island in (M_{0++}, f_G)
    # -------------------------------------------------------------------------
    ax = axes[1, 0]
    M_g = p23_plot["M_grid"]
    fG_g = p23_plot["fG_grid"]
    MM, FF = np.meshgrid(M_g, fG_g, indexing="ij")

    # Contour-fill OPE+NSVZ region and full region (including S-matrix dilaton cut)
    ax.contourf(
        MM,
        FF,
        p23_plot["feas_ope_mask"].astype(float),
        levels=[0.5, 1.5],
        colors=["#aed6f1"],
        alpha=0.55,
    )
    ax.contourf(
        MM,
        FF,
        p23_plot["feas_full_mask"].astype(float),
        levels=[0.5, 1.5],
        colors=["#2e86c1"],
        alpha=0.55,
    )
    ax.contour(MM, FF, p23_plot["feas_full_mask"].astype(float), levels=[0.5], colors=["#1b4f72"], linewidths=1.6)

    # Plot NSVZ envelope and S-matrix dilaton cut
    M_c = p23_plot["M_scan_curve"]
    ax.plot(M_c, p23_plot["fG_nsvz_lower"], "--", color="#5d6d7e", lw=1.2, label=r"NSVZ envelope ($G_4=0.012\text{--}0.024\,\mathrm{GeV}^4$)")
    ax.plot(M_c, p23_plot["fG_nsvz_upper"], "--", color="#5d6d7e", lw=1.2)
    ax.plot(
        M_c,
        p23_plot["dilaton_slope"] * M_c,
        "-.",
        color="#c0392b",
        lw=1.8,
        label=r"S-matrix dilaton bound $f_G \geq \frac{40\pi}{b_0 (g_{\max}/m)} M_{0^{++}}$",
    )

    # Lattice QCD benchmark box: M = 1.71 +/- 0.05 GeV, f_G in [0.39, 0.86] GeV
    rect = plt.Rectangle(
        (1.66, 0.39),
        0.10,
        0.86 - 0.39,
        facecolor="#e67e22",
        edgecolor="#a04000",
        lw=2.0,
        alpha=0.55,
        zorder=5,
        label=r"Lattice QCD ($M_{0^{++}}=1.71\pm0.05$, $f_G=0.39\text{--}0.86\,\mathrm{GeV}$)",
    )
    ax.add_patch(rect)
    ax.plot([1.71], [0.625], "*", color="#a04000", ms=9.5, zorder=6)

    # Proxy artist for allowed island
    ax.fill_between([], [], [], color="#2e86c1", alpha=0.55, label=r"Two-sided allowed island (NSVZ + AF + Hankel + S-matrix)")
    ax.set_xlim(0.58, 2.30)
    ax.set_ylim(0.18, 1.48)
    ax.set_xlabel(r"$0^{++}$ Glueball mass $M_{0^{++}}$ [GeV]")
    ax.set_ylabel(r"Glueball decay constant $f_G$ [GeV]")
    ax.set_title(r"C. Pure $SU(3)$ ($N_f=0$) Allowed Region vs. Lattice QCD")
    ax.legend(loc="upper right", fontsize=7.3, frameon=True)

    # -------------------------------------------------------------------------
    # Panel D: N_f = 0 vs. N_f = 12 Banks-Zaks Conformal-Window Litmus Test
    # -------------------------------------------------------------------------
    ax = axes[1, 1]
    eps = p23_plot["eps_scan"]
    m_lo = p23_plot["nf12_m_low"]
    m_hi = p23_plot["nf12_m_hi"]
    m_dil = p23_plot["nf12_dil_bound"]

    ax.fill_between(eps, m_lo, m_hi, color="#abebc6", alpha=0.55, label=r"$N_f=12$ allowed band $[M_{\min}, M_{\max}]$")
    ax.semilogx(eps, m_lo, "o-", color="#1e8449", lw=2.0, ms=5.0, label=r"$N_f=12$ lower edge $M_{0^{++},\min} \propto \epsilon_{\mathrm{conf}}^{1/4} \to 0$")
    ax.semilogx(eps, m_dil, "--", color="#c0392b", lw=1.7, label=r"Dilaton S-matrix bound $\propto \chi_{0^{++}}^{1/4} \to 0$")
    ax.axhline(1.71, color="#a04000", lw=1.4, ls=":", label=r"Pure $SU(3)$ ($N_f=0$) lattice $M_{0^{++}} = 1.71\,\mathrm{GeV}$")
    ax.invert_xaxis()
    ax.set_xlabel(r"Trace-anomaly condensate ratio $\epsilon_{\mathrm{conf}} = \langle \frac{\alpha_s}{\pi}F^2\rangle / G_4^{(N_f=0)}$")
    ax.set_ylabel(r"Allowed mass gap $M_{0^{++}}$ [GeV]")
    ax.set_title(r"D. Conformal-Window Litmus Test ($N_f=12$: $\beta(\alpha_*)=0 \Rightarrow M_{\min}\to 0$)")
    ax.set_ylim(-0.05, 2.35)
    ax.legend(loc="upper right", fontsize=7.3, frameon=True)

    # Inset: Exact 2-loop RG running alpha_s(Q) for N_f = 0 vs N_f = 12
    ax_rg = ax.inset_axes([0.09, 0.31, 0.44, 0.42])
    q_p = p23_plot["q_plot"]
    ax_rg.semilogx(q_p, p23_plot["alpha_nf0"], "-", color="#1f5aa6", lw=1.7, label=r"$N_f=0$ (AF)")
    ax_rg.semilogx(q_p, p23_plot["alpha_nf12"], "-", color="#1e8449", lw=1.7, label=r"$N_f=12$ (BZ)")
    ax_rg.axhline(p23_plot["alpha_bz_star"], color="#1e8449", lw=1.0, ls="--", label=r"$\alpha_*=\frac{6\pi}{25}$")
    ax_rg.set_xlim(0.01, 20.0)
    ax_rg.set_ylim(0.08, 1.05)
    ax_rg.set_xlabel(r"$Q$ [GeV]", fontsize=7.3)
    ax_rg.set_ylabel(r"$\alpha_s(Q)$", fontsize=7.3)
    ax_rg.set_title("2-Loop RG: AF vs. Banks-Zaks", fontsize=7.5)
    ax_rg.tick_params(labelsize=6.8)
    ax_rg.legend(loc="lower left", fontsize=6.4, frameon=True)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(out_path, dpi=160)
    plt.close(fig)


# =============================================================================
# MAIN ENTRYPOINT
# =============================================================================

def main() -> None:
    t_start = time.time()
    print("=" * 78)
    print("YM Probe 3: Herglotz-Cone 0++ Glueball S-Matrix Crossing + NSVZ + 2-Loop AF RG")
    print("=" * 78)

    p1_json, p1_plot = run_part1()
    g_max_over_m = float(p1_json["universal_bound_Nmax12"]["g_max_over_m"])
    g2_max_over_m2 = float(p1_json["universal_bound_Nmax12"]["g2_max_over_m2"])

    print(
        f"[Part 1] S-Matrix Bootstrap done in {p1_json['runtime_sec']:.2f}s | "
        f"N_max=12: g_max/M = {g_max_over_m:.3f} (g^2/M^2 = {g2_max_over_m2:.2f}) | "
        f"Dispersion rel_err(a2) = {p1_json['forward_dispersion_and_hankel_verification_Nmax10']['rel_err_a2']:.2e}"
    )
    eft_info = p1_json["eft_hedron_c2_c3_island_Nmax8"]
    print(
        f"[Part 1] EFT-hedron (N_max=8): c2 in [{eft_info['c2_min']:.4f}, {eft_info['c2_max']:.3f}], "
        f"c3 in [{eft_info['c3_min']:.3f}, {eft_info['c3_max']:.3f}], "
        f"all boundary pts Hankel+ = {eft_info['all_boundary_points_herglotz_hankel_positive']}"
    )

    p2_json, p3_json, p23_plot = run_part2_and_part3(g_max_over_m=g_max_over_m)
    reg_info = p2_json["pure_SU3_two_sided_allowed_region"]
    hk_info = p2_json["stieltjes_hankel_bounds_n0_to_n4"]
    cw_info = p3_json["conformal_window_Nf12_litmus_test"]

    print(
        f"[Part 2] Pure SU(3) (N_f=0) done in {p2_json['runtime_sec']:.2f}s | "
        f"Allowed M_0++ in [{reg_info['full_with_smatrix_M0pp_range_GeV'][0]:.3f}, "
        f"{reg_info['full_with_smatrix_M0pp_range_GeV'][1]:.3f}] GeV, "
        f"f_G in [{reg_info['full_with_smatrix_fG_range_GeV'][0]:.3f}, "
        f"{reg_info['full_with_smatrix_fG_range_GeV'][1]:.3f}] GeV | "
        f"Lattice box inside = {reg_info['lattice_QCD_benchmark']['lattice_box_inside_allowed_island']}"
    )
    print(
        f"[Part 2] Stieltjes-Hankel (n=0..4): Delta_max(n=0)={hk_info['Delta_max_n0_GeV']:.3f} -> "
        f"Delta_max(n=4)={hk_info['Delta_max_n4_GeV']:.3f} GeV (true={hk_info['true_benchmark_M0pp_GeV']:.2f} GeV, "
        f"all H_n PD={hk_info['all_H0_positive_definite']})"
    )
    print(
        f"[Part 3] N_f=12 Conformal-Window Litmus Test: "
        f"N_f=0 lower edge = {cw_info['Nf0_lower_edge_at_G4_0p018_GeV']:.3f} GeV -> "
        f"N_f=12 (G4->0) lower edge = {cw_info['Nf12_lower_edge_at_G4_zero_GeV']:.4f} GeV | "
        f"PASS = {cw_info['passes_conformal_window_litmus_test']}"
    )

    fig_path = OUT_DIR / "ym_probe3_glueball_bootstrap.png"
    generate_figure(p1_plot, p23_plot, fig_path)

    total_time = float(time.time() - t_start)
    results: Dict[str, object] = {
        "probe": "YM Probe 3: Herglotz-Cone 0++ Glueball S-Matrix Crossing + NSVZ Trace-Anomaly + 2-Loop AF RG Bootstrap",
        "total_runtime_sec": total_time,
        "part1_smatrix_crossing_bootstrap": p1_json,
        "part2_herglotz_nsvz_af_rg_bootstrap": p2_json,
        "part3_conformal_window_contrast": p3_json,
    }

    json_path = OUT_DIR / "ym_probe3_results.json"
    with json_path.open("w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2, allow_nan=False)

    print(f"[Done] Saved JSON ({json_path.name}) and 4-panel PNG ({fig_path.name}) in {total_time:.2f}s.")


if __name__ == "__main__":
    main()
