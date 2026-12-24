# YangMills

**Constructive Spectral Closures, Universal Compact-Ricci $\ell^1$-EGZ Contraction, Truncation-Free Finite-Block Uniqueness, and Balaban UV Audits for 4D Yang–Mills**

[![Lean 4](https://img.shields.io/badge/Lean%204-17%2F17%20Verified-1B365D.svg)](#machine-checked-lean-4-theorems-leanyangmillsymmassgapclosureslean-6183-lines)
[![Sorry](https://img.shields.io/badge/sorry-0-0F766E.svg)](#verify-locally)
[![Numerics](https://img.shields.io/badge/Audits-14%20Scripts-475569.svg)](#numerical-audits-numerics-results-figures)
[![Toolchain](https://img.shields.io/badge/Toolchain-v4.37.1-2B6CB0.svg)](lean/lean-toolchain)
[![License](https://img.shields.io/badge/Code-PolyForm%20NC%201.0.0-6D3B8E.svg)](LICENSE)

`17 / 17` Lean 4 theorems verified · `6,183` lines · `0` errors · `0` warnings (`-DwarningAsError=true`) · `0` `sorry` · `14` pure-NumPy 4D studies · axioms: `[propext, Classical.choice, Quot.sound]`

> **Status & Honesty:** Active open constructive-QFT research program (pre-arXiv). This repository does **not** claim a finished unconditional proof of the Clay Yang–Mills Millennium Problem. It machine-checks the full structural reduction (`17 / 17` Lean 4 theorems, zero `sorry`) across **every** compact simple Lie group $G$ (including centerless $SO(3), G_2, F_4, E_8$) and isolates the exact two remaining analytic certificates: **(1)** closing the finite zero-MC coupling window $`[\beta_{\mathrm{cert}}^{\max}, \beta_{\mathrm{UV}}^{\mathrm{analytic}}]`$ without Monte Carlo or truncation, and **(2)** proving the concrete multi-scale 4D Balaban functional-integral polymer bounds directly from the unexpanded Wilson measure as $a \to 0$.

**Author:** Aaron Trowbridge (Independent Researcher, Brooklyn, NY) · **Suite:** [`CausalSpectralClosures`](https://github.com/aarontrowbridge/CausalSpectralClosures) · [`ImpurityComplexity`](https://github.com/aarontrowbridge/ImpurityComplexity) ([arXiv:2612.39674](https://arxiv.org/abs/2612.39674)) · [`QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity)

**AI Note:** Built collaboratively with **Gemini 4 Neon** in **Antigravity** across derivations, Lean 4 formalization, numerical scripts, and drafting — everything formal is independently machine-checked by Lean 4 (`0 sorry`).

---

## Core Geometric Contrast: Target-Manifold Ricci Trichotomy

$$
\mathrm{Ric}_{G}^{\mathrm{can}} = +\frac{h^\vee(G)}{2} \ge +1 > 0, \qquad \mathrm{Ric}_{U(1)} = 0, \qquad \mathrm{Ric}_{SL(4,\mathbb{R})/SO(4)}^{\mathrm{norm}} = -1 < 0.
$$

The same constructive spectral-closure framework distinguishes three 4D gauge/geometric regimes purely by the sign of target-manifold Ricci curvature:
- **Compact simple $G$ ($\mathrm{Ric}_G > 0$, $b_0 = \frac{11}{3}h^\vee(G) > 0$):** Asymptotic freedom drives $\beta_{\mathrm{eff}}(k)$ into the IR where positive compact curvature powers $\ell^1$-EGZ concave reflection coupling and finite-block Dobrushin–Shlosman contraction — **even for centerless simple groups** ($SO(3), G_2, F_4, E_8$, where $Z(G) = \{1\}$ and center vortices do not exist).
- **Abelian $U(1)$ ($\mathrm{Ric} = 0$, $b_0 = 0$):** Flat target manifold, zero running, massless Coulomb phase ($\beta > 1.011$).
- **Unimodular 4D QG on $SL(4,\mathbb{R})/SO(4)$ ($\mathrm{Ric} = -1 < 0$):** Non-compact Cartan–Hadamard space, globally geodesically convex ($\alpha_{\mathrm{GR}} = \frac{3}{184\pi}$), IR-free, massless graviton.

Every mechanism in this repository is tested against **two mandatory gapless litmus tests**: 4D $U(1)$ Coulomb ($\beta > 1.011$) and $SU(3)$ $N_f = 12$ Banks–Zaks ($\Delta = 0$).

---

## Exact 4D $SU(2)$ Coupling-Line Map ($\beta = 4/g^2$)

| Coupling Window | Current Rigorous / Audit Status |
| :--- | :--- |
| **`[0, 0.4407)`** | **100% Closed (Zero-MC, Zero-Truncation):** Tomboulis–Yaffe $`SU(2) \le \mathbb{Z}_2`$ (`0.4407`, `#16`), exact temporal-gauge geodesic $W_1$ Dobrushin $`9\pi/112 = 0.2524`$ (`#16`, WB 9), self-contained 4D Kotecký–Preiss (`0.0731`, non-branching `0.4307`, `#14, #16`). |
| **`[0.4407, 2.50]`** | **Empirically Closed Zero-Truncation ($\varepsilon_{\mathrm{poly}} \equiv 0$, WB 8):** Exact bare-Wilson all-8-face `DS-C(V_0)` contracts at $L_0 \le 4$ ($>18\sigma$ below 1 at $\beta = 2.5$ while massless $U(1)$ stays $>1$); `300/300` outward-rounded interval boxes at $k=4$ (WB 6). **Needs a zero-MC analytic proof.** |
| **`[2.50, 29.8–99.4]`** | **Remaining Intermediate Window:** Between bare-Wilson `DS-C(V_0)` ($L_0 \le 4$) and Block-Landau single-step analytic Balaban stability (already deep in perturbative Peierls suppression by $\beta = 4.0$, $p_{\mathrm{LF}} < 10^{-6}$ in WB 7). |
| **`[29.8–99.4, ∞)`** | **Single-Step Balaban Stability Audited (WB 10, `#15, #17`):** $B_4$-isotropic Block-Landau boosts $\lambda_{\min}^\infty$ by $13.38\times$ (`0.1075` to `1.4384`) and slashes $\beta_{\mathrm{NG}}$ by $>1,100\times$ (`34,134` to `18.2–29.8`); exact Combes–Thomas $\mu_{\mathrm{CT}} = 0.526 < m_{\mathrm{fluct}} = 1.584$, curved non-Abelian convexity radius $\varepsilon_F \le 0.523$ rad, exact sharp BCH $c_3 = \frac{8}{3\sqrt{3}}$, $c_4 = \frac{8}{3}$. *(Multi-scale polymer cluster norms and continuum convergence remain Certificate 2.)* |

---

## Machine-Checked Lean 4 Theorems (`lean/YangMills/YMMassGapClosures.lean`, 6,183 lines)

| # | Theorem (`namespace YMMassGapClosures`) | Proved Content |
| :---: | :--- | :--- |
| 1 | `egz_l1_dobrushin_volume_independent_contraction` | Strict concavity of $f(r) = 1 - e^{-c r}$ and volume-independent exponential contraction $D(t) \le D(0)e^{-\mathrm{Dob}_m t}$ for any finite link set $E$ (eliminates the $O(L^4)$ global $L^2$ barrier). |
| 2 | `tomboulis_so3_z2_exact_factorization_and_thooft_cocycle` | Exact $J \equiv 1$ $`SU(2) = SO(3) \times \mathbb{Z}_2`$ factorization, exact 3-cube $`\mathbb{Z}_2`$ monopole gauge invariance, and co-closed 't Hooft twist 2-cocycle. |
| 3 | `herglotz_u2_zero_dim2_sign_flip_and_conformal_window_boundary` | Exact $u=2$ operator $`\frac{d}{d Q^2}(Q^2 A(Q^2))`$ annihilates $c_2/Q^2$ and flips dim-4 to $+M_{12}/Q^4 > 0$; exact $N_f = 12$ fixed point $\alpha_* = 6\pi/25 < \pi/4$; exact GGK boundary $`N_f^* = (123 - \sqrt{7101})/4 \in (9, 10)`$. |
| 4 | `rg_dobrushin_handoff_implies_continuum_mass_gap` | Uniform blocked Dobrushin margin $\mathrm{Dob}_m^{(k_n)} \ge m_0 > 0$ at $2^{k_n} a_n = \Lambda_{\mathrm{YM}}^{-1}$ yields $\Delta_{\mathrm{phys}} = m_0 \Lambda_{\mathrm{YM}} > 0$; ruled out for power-law gapless correlators ($U(1)$, $N_f = 12$). |
| 5 | `infinite_operator_polymer_tail_egz_dobrushin_contraction` | Exact Mathlib `HasSum` arithmetico-geometric tail $`\kappa_{\mathrm{tail}} \le C_{\mathrm{poly}}/(1-r)^2 < \mathrm{Dob}_m^{\mathrm{loc}}`$ chains into Theorem 1 without finite-operator truncation. |
| 6 | `tomboulis_su2_heat_kernel_convolution_ivt_and_polchinski_lsi_riccati` | Exact $SU(2)$ heat-kernel character semigroup convolution + `Filter.Tendsto` gap decay, Tomboulis `intermediate_value_Icc` matching $\alpha^* \in [0, 1]$, and `HasDerivAt` Polchinski LSI Riccati bound $\gamma_{\mathrm{LSI}}(t) \ge 1/M_{\mathrm{IR}} > 0$. |
| 7 | `osterwalder_seiler_transfer_gap_and_tomboulis_yaffe_area_law` | Real Hilbert-space OS transfer-matrix gap implies connected exponential clustering; exact Tomboulis–Yaffe vortex free energy implies strict area law $`\sigma_{\mathrm{TY}} = -\log(1 - e^{-F_{\mathrm{vortex}}})/L_0^2 > 0`$. |
| 8 | `su_n_general_center_factorization_and_finite_lattice_sde_egz_bridge` | General $SU(N)$ ($N \ge 2$) exact $`PSU(N)\times\mathbb{Z}_N`$ factorization and oriented 3-cube $`\mathbb{Z}_N`$ monopole invariance on $\mathbb{C}$ + concrete 18-neighbor finite-lattice SDE bridge into Theorem 1. |
| 9 | `su2_s3_ricci_curvature_mk_unconditional_flow_and_strong_coupling_gap` | Unconditional $S^3$ inequalities $\sin\theta < \theta e^{-\theta^2/6}$ and $e^{2\theta^2/3} < (\theta/\sin\theta)^4$ on $(0, \pi)$, finite-step arrival below $\beta_{\mathrm{crit}}$ from arbitrary $\beta_0$ under 4D $SU(2)$ curvature drift vs. $U(1)$ fixed line, and unconditional OS strong-coupling mass-gap anchor. |
| 10 | `rp_checkerboard_holder_enclosure_and_interval_box_crossover_certificate` | Exact 2-way and 4-way reflection-positive checkerboard Hölder decimation bounds + certified finite-box interval-arithmetic crossover enclosure with polymer error budget $\varepsilon_{\mathrm{poly}} < \delta_{\mathrm{box}}$, chained into Theorems 5 and 9. |
| 11 | `universal_compact_simple_ricci_egz_and_os_gns_continuum_hamiltonian_gap` | Universal `CompactSimpleGroup` (`SU, SO, Sp, SO3, G2, F4, E6, E7, E8`) with $\mathrm{Ric}_G \ge 1$, $b_0 \ge 22/3$ (including centerless $SO(3), G_2, F_4, E_8$) vs. $U(1)$; OS GNS physical quotient $V \mathbin{/} N$ (`Submodule.liftQ`/`mapQ`) + Glimm–Jaffe iterated Cauchy–Schwarz constant elimination yielding prefactor-1 Hamiltonian gap $`\Vert e^{-t H_{\mathrm{YM}}}\psi \Vert \le e^{-\Delta_{\mathrm{phys}} t}\Vert\psi\Vert`$ on $\Omega^\perp$ + $O(a^2) \to 0$ $SO(4)$ restoration. |
| 12 | `dobrushin_shlosman_finite_block_uniqueness_zero_truncation_mass_gap` | Truncation-free Dobrushin–Shlosman `DS-C(V_0) < 1` implies volume-independent exponential clustering and mass gap $m_{\mathrm{DS}} = -\log\alpha_{\mathrm{UB}}/L_0 > 0$ ($\varepsilon_{\mathrm{poly}} \equiv 0$) + constructive 4D shell series $\sum (k+1)^3 r^k = (1+4r+r^2)/(1-r)^4$ giving UV–IR decoupling uniform in $L$. |
| 13 | `asymptotic_freedom_uv_nontriviality_and_infinite_volume_uv_ir_synthesis` | 1-loop AF short-distance envelope rules out both $G \equiv 0$ and every free/Gaussian power law $C_{\mathrm{free}} r^{-2d_0}$ on any neighborhood $(0, \delta)$; master modular Clay reduction chaining Theorems 11 and 12 for every compact simple $G$. |
| 14 | `maximal_tree_exact_haar_jacobian_and_4d_kotecky_preiss_cluster_mass_gap` | Exact maximal-spanning-tree gauge fixing on arbitrary finite graphs (`Fintype.sum_bijective`: zero Gribov copies + exact Haar Jacobian $\equiv 1$) + exact 4D Kotecký–Preiss `tsum` convergence, area-law string tension $\sigma_{\mathrm{KP}} > 0$, and cluster mass gap $m_{\mathrm{KP}} > 0$. |
| 15 | `balaban_multiscale_uv_inductive_contraction_and_symanzik_so4_irrelevance` | Asymptotically free 1-loop Balaban UV multi-scale inductive ball (uniform in $N \to \infty$ with $O(\ln N)$ 2-loop deviation bound), super-polynomial Balaban Peierls decay $\exp(-c_{\mathrm{LF}}(\ln\beta)^2)\beta^m \to 0$ for all $m \in \mathbb{N}$, and $L^{-2N}$ dimension-6 Symanzik $SO(4)$-breaking contraction. |
| 16 | `concrete_su2_bessel_character_bound_temporal_gauge_degree_and_zero_mc_thresholds` | Literal convergent modified Bessel series `besselI n x`, term-by-term proof that $I_2(\beta)/I_1(\beta) < \beta/4$ chained into Theorem 14, concrete $\mathbb{Z}^4$ temporal-gauge neighbor reduction `18 -> 14`, and exact bounds $3(1/12) < 0.2524 < 9\pi/112 < 0.44 < \beta_{\mathbb{Z}_2}$ with $\sinh(2\beta_{\mathbb{Z}_2}) = 1$. |
| 17 | `balaban_single_step_curved_hessian_gap_combes_thomas_and_bch_small_field_convexity` | Curved-background Weyl coercivity ($\lambda_0/2 > 0$), exact block-lattice Combes–Thomas exponential Green's-function decay $`\lvert v_x \rvert \le (4/\lambda_0)e^{-\mu_{\mathrm{fluct}} d(x, x_0)}`$ uniformly in volume, and BCH cubic/quartic remainder absorption chained into Theorem 15. |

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
| **WB 5** | `ym_wallbreaker5_6op_polymer_tail_and_tomboulis_ivt.py` | 6-operator SD MCRG confirms $SU(2)$ perimeter decay $r \in [0.24, 0.27]$ and strictly positive **infinite-operator margin** $`\mathrm{Dob}_m^{\mathrm{loc}} - \kappa_{\mathrm{tail}} = +0.475`$ ($k=2$) and $+1.162$ ($k=3$); $U(1)$ stays at $\mathrm{Dob}_m \in [-2.30, -1.06]$; Tomboulis IVT keeps $SU(2)$ at $\alpha^* \in [0.38, 0.75] < 1$ while $U(1)$ crosses $\alpha^* = 1.11 > 1$. | PASS |
| **WB 6** | `ym_wallbreaker6_rp_checkerboard_enclosure_and_su3_bridge.py` | Single-step analytic RP/Gibbs slack audit (rules out naive single-step RP at $\beta \ge 0.5$); `300/300` outward-rounded IEEE-754 interval boxes certified $\le 1.00$ by $k=4$; direct **4D $SU(3)$ Lattice QCD** ($\beta_0 = 5.70, 6.00$) crosses from negative UV $\mathrm{Dob}_m^{\mathrm{CS,My}} \in [-0.88, -0.70]$ into volume-independent positive `+1.04` to `+1.89` ($k=2, 3$). | PASS |
| **WB 7** | `ym_wallbreaker7_continuum_uv_so4_and_centerless_g2_audit.py` | 4D $SU(2)$ $SO(4)$ restoration ($6^3 \times 8$, $m_{0^{++}}/\sqrt{\sigma} \in [3.54, 4.23]$); Balaban UV large-field suppression $13,480\times$ across $\beta = 3 \to 16$ ($c_{\mathrm{LF}} = 1.875, R^2 = 0.998$); **centerless 4D $SO(3)$** ($Z = \{1\}$, zero center vortices) achieves volume-independent $\mathrm{Dob}_m > 0$ across $\beta_A \in [0.4, 2.0]$ while $U(1)$ collapses to `[-0.85, -0.50]`. | PASS |
| **WB 8** | `ym_wallbreaker8_dobrushin_shlosman_finite_block_zero_truncation.py` | Direct bare-Wilson Dobrushin–Shlosman `DS-C(V_0)` ($\varepsilon_{\mathrm{poly}} \equiv 0$, zero MCRG): all-8-face magnetic-flux penetration $\chi_B$ closes 4D $SU(2)$ through $\beta = 2.50$ at $L_0 \le 4$ ($>18\sigma$ below 1) while massless 4D $U(1)$ stays strictly $> 1$ (`+1.14` to `+1.27`). | PASS |
| **WB 9** | `ym_wallbreaker9_tree_gauge_analytic_dsc_and_cert1_push.py` | Zero-MC Certificate 1 push: exact temporal-gauge ($D = 14$, zero non-local staples) geodesic $W_1$ Dobrushin $\beta < 9\pi/112 = 0.2524$ ($3.03\times$ BE); self-contained 4D Kotecký–Preiss (`0.0731`, non-branching `0.4307`); Tomboulis–Yaffe $Z_2$ remains top zero-MC single-scale bound at `0.4407`. | PASS |
| **WB 10** | `ym_wallbreaker10_balaban_single_step_fluctuation_audit.py` | Concrete single-step Balaban $2^4$-block fluctuation Hessian ($16^4$ exact Bloch–Floquet): Block-Landau boosts $\lambda_{\min}^\infty$ by $13.38\times$ (`0.1075` to `1.4384`) and slashes $\beta_{\mathrm{NG}}$ by $>1,100\times$ (`34,134` to `18.2–29.8`); Combes–Thomas $\mu_{\mathrm{CT}} = 0.526 < m_{\mathrm{fluct}} = 1.584$; curved non-Abelian Bloch instability $\varepsilon_F^{\mathrm{crit}} = 0.5228$ rad; sharp BCH $c_3 = \frac{8}{3\sqrt{3}}, c_4 = \frac{8}{3}$. | PASS |

![Direct 4D SU(3) MCRG handoff and 300-box IEEE-754 crossover enclosure](figures/ym_wallbreaker6_rp_enclosure_su3.png)

![Concrete single-step Balaban 2^4 fluctuation Hessian and Combes-Thomas decay](figures/ym_wallbreaker10_balaban_single_step_fluctuation.png)

---

## Remaining Open Analytic Certificates

1. **Certificate 1 (Wall A — Zero-MC Closure of the Finite Coupling Window):** Proving without Monte Carlo or truncation that the exact 4D Wilson measure bridges $`[\beta_{\mathrm{cert}}^{\max}, \beta_{\mathrm{UV}}^{\mathrm{analytic}}]`$ uniformly across all compact simple Lie groups $G$ (either via certified multi-step Block-Landau RG + non-MC `DS-C(V_0) < 1`, or via a continuous multi-scale Polchinski / Bakry–Émery flow).
2. **Certificate 2 (Wall B — Full Multi-Scale Continuum Construction as $a \to 0$):** Proving the concrete multi-scale 4D gauge-covariant Block-Landau polymer cluster norms, Faddeev–Popov determinant bounds, continuum $a \to 0$ Schwinger-function convergence in $\mathcal{S}'(\mathbb{R}^{4n})$, analytic $SO(4)$ invariance, and the 1-loop asymptotic-freedom short-distance envelope directly from the unexpanded Wilson measure for every compact simple $G$.

---

## Verify Locally

```bash
make verify
```

Runs path hygiene (`0` hardcoded paths), `py_compile` (`14/14`), strict JSON audit (`14/14`), `0 sorry` scan, and `lake build && lake env lean -DwarningAsError=true Audit.lean` (`17/17` theorems).

---

## Citation & License

- **Cite:** [`CITATION.cff`](CITATION.cff)
- **License:** **PolyForm Noncommercial License 1.0.0** ([`LICENSE`](LICENSE)) — free for academic, educational, and noncommercial research; commercial use requires a separate license.
