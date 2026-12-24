# YangMills

**Constructive Spectral Closures, Infinite-Operator $\ell^1$-EGZ Contraction, and Multi-Scale RG Audits for 4D $SU(N)$ Yang–Mills**

[![Lean 4](https://img.shields.io/badge/Lean%204-6%2F6%20Verified-1B365D.svg)](#machine-checked-lean-4-theorems-leanyangmillsymmassgapclosureslean-971-lines)
[![Sorry](https://img.shields.io/badge/sorry-0-0F766E.svg)](#verify-locally)
[![Numerics](https://img.shields.io/badge/Audits-9%20Scripts-475569.svg)](#numerical-audits-numerics-results-figures)
[![Toolchain](https://img.shields.io/badge/Toolchain-v4.37.1-2B6CB0.svg)](lean/lean-toolchain)
[![License](https://img.shields.io/badge/Code-PolyForm%20NC%201.0.0-6D3B8E.svg)](LICENSE)

`6 / 6` Lean 4 theorems verified · `0` errors · `0` warnings · `0` `sorry` · `9` pure-NumPy 4D studies · axioms: `[propext, Classical.choice, Quot.sound]`

> **Status & Honesty:** Active open research program (pre-arXiv). This repository does **not** claim an unconditional proof of the 4D Yang–Mills mass gap. It machine-checks six structural theorems (`YMMassGapClosures.lean`) and isolates the remaining open analytic problem: proving an un-truncated RG crossover bridge across $\beta \in [2.5, 1.0]$ into the infinite-operator $\ell^1$-EGZ Dobrushin ball (Theorem 5).

**Author:** Aaron Trowbridge (Independent Researcher, Brooklyn, NY) · **Suite:** [`CausalSpectralClosures`](https://github.com/aarontrowbridge/CausalSpectralClosures) · [`ImpurityComplexity`](https://github.com/aarontrowbridge/ImpurityComplexity) ([arXiv:2612.39674](https://arxiv.org/abs/2612.39674)) · [`QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity)

---

## Core Geometric Contrast

$$
\mathrm{Ric}_{SU(N)}^{\mathrm{can}} = +\frac{N}{2} > 0, \qquad \mathrm{Ric}_{U(1)} = 0, \qquad \mathrm{Ric}_{SL(4,\mathbb{R})/SO(4)}^{\mathrm{norm}} = -1 < 0.
$$

Single-scale Bakry–Émery curvature fails in 4D $SU(N)$ as $\beta \to \infty$ because non-Abelian plaquette commutators drive $`\lambda_{\min}(\mathrm{Hess} S_W) \sim -\sqrt{\beta} \to -\infty`$. This program dismantles five intermediate walls — global $L^2$ volume explosion, Gribov/MCG Jacobians, unphysical dim-2 renormalon artifacts, single-step blocking, and finite-operator truncation — while requiring every mechanism to pass **two mandatory gapless litmus tests**: 4D $U(1)$ Coulomb ($\beta > 1.011$) and $SU(3)$ $N_f = 12$ Banks–Zaks ($\Delta = 0$).

---

## Machine-Checked Lean 4 Theorems (`lean/YangMills/YMMassGapClosures.lean`, 971 lines)

| # | Theorem (`namespace YMMassGapClosures`) | Proved Content |
| :---: | :--- | :--- |
| 1 | `egz_l1_dobrushin_volume_independent_contraction` | Strict concavity of $f(r) = 1 - e^{-c r}$ and volume-independent exponential contraction $D(t) \le D(0)e^{-\mathrm{Dob}_m t}$ for any finite link set $E$ (eliminates the $O(L^4)$ global $L^2$ barrier). |
| 2 | `tomboulis_so3_z2_exact_factorization_and_thooft_cocycle` | Exact $J \equiv 1$ $`SU(2) = SO(3) \times \mathbb{Z}_2`$ factorization, exact 3-cube $`\mathbb{Z}_2`$-monopole gauge invariance, and co-closed 't Hooft twist 2-cocycle. |
| 3 | `herglotz_u2_zero_dim2_sign_flip_and_conformal_window_boundary` | Exact $u=2$ operator $`\frac{d}{d Q^2}(Q^2 A(Q^2))`$ annihilates $c_2/Q^2$ and flips dim-4 to $+M_{12}/Q^4 > 0$; exact $N_f = 12$ fixed point $\alpha_* = 6\pi/25 < \pi/4$; exact GGK boundary $`N_f^* = (123 - \sqrt{7101})/4 \in (9, 10)`$. |
| 4 | `rg_dobrushin_handoff_implies_continuum_mass_gap` | **Conditional reduction:** uniform blocked Dobrushin margin $\mathrm{Dob}_m^{(k_n)} \ge m_0 > 0$ at $2^{k_n} a_n = \Lambda_{\mathrm{YM}}^{-1}$ yields $\Delta_{\mathrm{phys}} = m_0 \Lambda_{\mathrm{YM}} > 0$; ruled out for power-law gapless correlators ($U(1)$, $N_f = 12$). |
| 5 | `infinite_operator_polymer_tail_egz_dobrushin_contraction` | **Un-truncated infinite-operator upgrade:** exact Mathlib `HasSum` arithmetico-geometric tail $`\kappa_{\mathrm{tail}} \le C_{\mathrm{poly}}/(1-r)^2 < \mathrm{Dob}_m^{\mathrm{loc}}`$ chains into Theorem 1 to prove volume-independent contraction without finite-operator truncation. |
| 6 | `tomboulis_su2_heat_kernel_convolution_ivt_and_polchinski_lsi_riccati` | Exact $SU(2)$ spin $j$ heat-kernel character semigroup convolution + `Filter.Tendsto` gap decay, exact Tomboulis `intermediate_value_Icc` partition-function matching $\alpha^* \in [0, 1]$, and exact `HasDerivAt` Bauerschmidt–Bodineau Polchinski Log-Sobolev Riccati bound $\gamma_{\mathrm{LSI}}(t) \ge 1/M_{\mathrm{IR}} > 0$. |

---

## Numerical Audits (`numerics/`, `results/`, `figures/`)

| Study | Script | Headline Quantitative Result | Gapless Litmus ($U(1)$ / $N_f=12$) |
| :--- | :--- | :--- | :---: |
| **Baseline** | `ym_polchinski_bakry_emery_and_herglotz_glueball.py` | Ricci trichotomy ($< 10^{-15}$), Otto–Reznikoff $g_{\mathrm{crit}}^{\mathrm{OR}} = 5.657$, Hankel $0^{++}$ convergence to 1.71 GeV, $-\sqrt{\beta}$ plaquette instability. | PASS |
| **Probe 1** | `ym_probe1_reflection_coupling_gauge_orbits.py` | Global Eberle + Landau alignment beats pointwise BE through $\beta \le 1.5$; exposes $O(L^4)$ barrier ($\lambda_{\max} = +0.53 > 0$ below $r_0 \approx 0.83$). | PASS |
| **Probe 2** | `ym_probe2_dual_center_vortex_handoff.py` | 4D $SU(2)$ MCG center vortices obey 2-loop scaling ($\mathrm{CV} = 0.113$) and carry 65–98% of confining $\chi(2,2)$; exposes thin-vortex frustration & MCG Jacobian wall. | PASS |
| **Probe 3** | `ym_probe3_herglotz_glueball_crossing_bootstrap.py` | 2-to-2 crossing S-matrix ($N_{\max} \le 12$, $g_{\max}/m \le 34.46$) + NSVZ Stieltjes–Hankel bounds bracket $M_{0^{++}} \in [0.620, 2.081]$ GeV. | PASS |
| **WB 1** | `ym_wallbreaker1_egz_l1_multiscale_coupling.py` | $\ell^1$-concave monotone gauge alignment unlocks 70% link coalescence, removes the $O(L^4)$ barrier ($L=3 \leftrightarrow 4$ collapse to $\beta_{\mathrm{crit}}^{\mathrm{Dob}} \approx 1.04$), and Wilson flow suppresses UV Lyapunov chaos ($+0.83 \to -0.08$). | PASS |
| **WB 2** | `ym_wallbreaker2_tomboulis_so3_z2_thooft_flow.py` | Exact $J \equiv 1$ Tomboulis $`SO(3)\times\mathbb{Z}_2`$ + gauge-invariant 't Hooft $F_{\mathrm{vortex}}(\beta, L)$ + RK3 Wilson flow (mean plaquette BE $> 0$ by $t_* \in [0.06, 0.08]$). | PASS |
| **WB 3** | `ym_wallbreaker3_herglotz_renormalon_condensate.py` | Zero-lattice-input $u=2$ Herglotz closure derives $`G_4^{\mathrm{Herg}} = 1.427 \Lambda_{\overline{\mathrm{MS}}}^4 > 0`$, bracketing $M_{0^{++}} \in [0.596, 1.972]$ GeV; vanishes identically for $N_f \ge 10$ & $U(1)$. | PASS |
| **WB 4** | `ym_wallbreaker4_multistep_rg_multiop_egz_handoff.py` | 3-step Schwinger–Dyson MCRG ($c_s = 0.25$) carries 4D $SU(2)$ from $\beta_0 = 2.50$ into volume-independent $\mathrm{Dob}_m = +0.605$ ($k=2$) and $+1.218$ ($k=3$); $U(1)$ Coulomb locks at $\mathrm{Dob}_m \in [-1.78, -0.82]$. | PASS |
| **WB 5** | `ym_wallbreaker5_6op_polymer_tail_and_tomboulis_ivt.py` | 6-operator SD MCRG confirms $SU(2)$ perimeter decay $r \in [0.24, 0.27]$ and strictly positive **infinite-operator margin** $`\mathrm{Dob}_m^{\mathrm{loc}} - \kappa_{\mathrm{tail}} = +0.475`$ ($k=2$) and $+1.162$ ($k=3$); $U(1)$ stays at $r \approx 0.55$, $\mathrm{Dob}_m \in [-2.30, -1.06]$; Tomboulis heat-kernel IVT keeps $SU(2)$ at $\alpha^* \in [0.38, 0.75] < 1$ ($\to 0$) while $U(1)$ crosses $\alpha^* = 1.11 > 1$ ($\to \infty$). | PASS |

![6-operator polymer tail and Tomboulis heat-kernel IVT](figures/ym_wallbreaker5_6op_tomboulis.png)

![Multi-step MCRG to l1-EGZ Dobrushin handoff](figures/ym_wallbreaker4_rg_egz_handoff.png)

---

## Remaining Open Problem

Turning Wall-Breaker 5's 6-operator polymer-tail handoff ($\mathrm{Dob}_m^{\mathrm{loc}} - \kappa_{\mathrm{tail}} = +0.475$ at $k=2$, $+1.162$ at $k=3$) and Tomboulis decimation ($\alpha^* < 1$) into a **rigorous analytic or interval-arithmetic enclosure** of the exact un-truncated RG flow across the $g \sim O(1)$ crossover ($\beta \in [2.5, 1.0]$) connecting Balaban UV stability ($\beta \gg 1$) to Theorem 5's infinite-operator $\ell^1$-EGZ Dobrushin ball ($\beta \lesssim 1.0$) uniformly in $V, a \to 0$ is the remaining open problem.

---

## Verify Locally

```bash
make verify
```

Runs path hygiene (`0` hardcoded paths), `py_compile` (`9/9`), strict JSON audit (`9/9`), `0 sorry` scan, and `lake build && lake env lean Audit.lean` (`6/6` theorems).

---

## Citation & License

- **Cite:** [`CITATION.cff`](CITATION.cff)
- **License:** **PolyForm Noncommercial License 1.0.0** ([`LICENSE`](LICENSE)) — free for academic, educational, and noncommercial research; commercial use requires a separate license.
