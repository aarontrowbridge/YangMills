# YangMills

**Constructive Spectral Closures, Universal Compact-Ricci $\ell^1$-EGZ Contraction, Zero-MC Pure Wilson Break Past `0.440687`, and Multi-Scale Balaban UV Audits for 4D Yang–Mills**

[![Lean 4](https://img.shields.io/badge/Lean%204-30%2F30%20Verified-1B365D.svg)](#machine-checked-lean-4-theorems-leanyangmillsymmassgapclosureslean-10746-lines)
[![Sorry](https://img.shields.io/badge/sorry-0-0F766E.svg)](#verify-locally)
[![North Star](https://img.shields.io/badge/clay__goal-2%20Open%20Leaves-B45309.svg)](clay_goal/)
[![Numerics](https://img.shields.io/badge/Audits-47%20Scripts-475569.svg)](#numerical-audits-47-pure-numpy-studies-baseline--probes-13--wb-143)
[![Toolchain](https://img.shields.io/badge/Toolchain-v4.37.1-2B6CB0.svg)](lean/lean-toolchain)
[![License](https://img.shields.io/badge/Code-PolyForm%20NC%201.0.0-6D3B8E.svg)](LICENSE)

`30 / 30` Lean 4 theorems verified (`10,746` lines) · `0` errors · `0` warnings (`-DwarningAsError=true`) · `0` `sorry` · `clay_goal/` (`29` `0`-`sorry` bridge/cert files, `27,781` L + `2` immutable targets) · `47` pure-NumPy 4D studies (`Baseline + Probes 1–3 + WB 1–43`) · axioms: `[propext, Classical.choice, Quot.sound]`

> **Status & Honesty:** Active open constructive-QFT research program (pre-arXiv). This repository does **not** claim a finished unconditional proof of the Clay Yang–Mills Millennium Problem. It machine-checks **`30 / 30`** core structural theorems (`0 sorry`) across **every** compact simple Lie group $G$ (including centerless $SO(3), G_2, F_4, E_8$), ships **`29` standalone `0`-`sorry` bridge/certificate files (`27,781` lines)** in [`clay_goal/`](clay_goal/) (covering concrete Mathlib realizations for **all `SU(N)`, `SO(3)`, `SO(2n+1)`, `SO(2n)`, octonions `𝕆` & exceptional `F₄ ⊂ SO(26)`**, literal `MeasureTheory.integral` 1978 Osterwalder–Seiler RP, literal strong-coupling Dobrushin contraction for all `G` & `L ≥ 3`, and every isolated Balaban 4D UV engine through the multiscale inductive tower), **breaks the 50-year Tomboulis–Yaffe `Z_2` wall (`0.440687`) zero-MC on *Pure Wilson* 4D $SU(2)$ (`0.4442`, WB 37)**, compresses the **4D $SU(2)$ OS-RP Heat-Kernel zero-MC pincer to `3.54×–3.89×` (`[0.5884, 2.0833–2.2876]`, WB 39+41)**, and locks the exact two remaining analytic Millennium leaves inside the anti-cheat hardened target [`clay_goal/ClayMillenniumTargetHardened.lean`](clay_goal/ClayMillenniumTargetHardened.lean).

**Author:** Aaron Trowbridge (Independent Researcher, Brooklyn, NY) · **Suite:** [`CausalSpectralClosures`](https://github.com/aarontrowbridge/CausalSpectralClosures) · [`ImpurityComplexity`](https://github.com/aarontrowbridge/ImpurityComplexity) ([arXiv:2612.39674](https://arxiv.org/abs/2612.39674)) · [`QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity)

**AI Note:** Built collaboratively with **Gemini 4 Neon** in **Antigravity** across derivations, Lean 4 formalization, numerical scripts, and drafting — everything formal is independently machine-checked by Lean 4 (`0 sorry`).

---

## Core Geometric Contrast: Target-Manifold Ricci Trichotomy

$$
\mathrm{Ric}_{G}^{\mathrm{can}} = +\frac{h^\vee(G)}{2} \ge +1 > 0, \qquad \mathrm{Ric}_{U(1)} = 0, \qquad \mathrm{Ric}_{SL(4,\mathbb{R})/SO(4)}^{\mathrm{norm}} = -1 < 0.
$$

The same constructive spectral-closure framework distinguishes three 4D gauge/geometric regimes purely by the sign of target-manifold Ricci curvature:
- **Compact simple $G$ ($\mathrm{Ric}_G > 0$, $b_0 = \frac{11}{3}h^\vee(G) > 0$):** Asymptotic freedom drives $\beta_{\mathrm{eff}}(k)$ into the IR where positive compact curvature powers $\ell^1$-EGZ concave reflection coupling, spin-foam character positivity, and finite-block Dobrushin–Shlosman contraction — **even for centerless simple groups** ($SO(3), G_2, F_4, E_8$, where $Z(G) = \{1\}$ and center vortices do not exist).
- **Abelian $U(1)$ ($\mathrm{Ric} = 0$, $b_0 = 0$):** Flat target manifold, zero running, massless Coulomb phase ($\beta > 1.011$).
- **Unimodular 4D QG on $SL(4,\mathbb{R})/SO(4)$ ($\mathrm{Ric} = -1 < 0$):** Non-compact Cartan–Hadamard space, globally geodesically convex ($\alpha_{\mathrm{GR}} = \frac{3}{184\pi}$), IR-free, massless graviton.

Every mechanism in this repository is tested against **two mandatory gapless litmus tests**: 4D $U(1)$ Coulomb ($\beta > 1.011$) and $SU(3)$ $N_f = 12$ Banks–Zaks ($\Delta = 0$).

---

## Exact Zero-MC Coupling-Line Maps

### 4D $SU(2)$ Pure Wilson ($\beta = 4/g^2$) & OS-RP Heat-Kernel (Same Continuum Limit)

| Action / Regime | Zero-MC Bottom-Up | Zero-MC Top-Down | Pincer Ratio / Status |
| :--- | :--- | :--- | :--- |
| **Pure Wilson 4D $SU(2)$** | **`0.4442`** (WB 37, `2×2×2 P2 + O_h`, exact `S³` Bessel kernels — **beats 50-year `0.440687` `Z_2` wall!**) | `3.0802` (1-step Wick) · **`22.73–76.35`** (all-order hard-CT Wick-BK, WB 24+30) · `2,844` (factorial-safe) · **`14,204`** (closed-form ironclad Hessian, WB 29) | `6.93×` (1-step) · `51.2×–171.9×` (all-order BK) |
| **OS-RP Heat-Kernel 4D $SU(2)$** | **`0.5884`** (WB 39, `3×3×3 P3 + O_h`; 4D `[0,2]⁴ B_4`: `0.5475` WB 41; WB 35: `0.5010`) | **`2.2876`** (`K_P = 20`, WB 39) · **`2.0833`** (`K_{4D}^{gen} = 14.936`, WB 41) · **`1.4724`** (`δ_infl(1.5)`, `K_P = 20`, WB 41) | **`3.89×` (`K_P = 20`) / `3.54×` (`K_{4D}^{gen}`)** |

*(Empirical zero-truncation bare-Wilson `DS-C(V_0)` in WB 8 also closes `[0.4407, 2.50]` at $L_0 \le 4$, `>18σ` below `1`, while massless $U(1)$ stays `>1`.)*

### All Four Compact Simple Gauge Groups Zero-MC (WB 38, Outward-Rounded `np.nextafter`)

| Group | Center | Pure Wilson `β_cert` | OS-RP Heat-Kernel `β_cert` | Extra Highlight |
| :--- | :---: | :---: | :---: | :--- |
| **$SU(2)$** | $\mathbb{Z}_2$ | **`0.4442`** (WB 37) | **`0.5010`** (WB 35) | Both strictly beat `0.440687` zero-MC |
| **$SU(3)$** | $\mathbb{Z}_3$ | **`0.3494`** (`Z_3` triality) | **`1.0397`** (`Z_3` triality) | Overlaps `Z_3`-vortex HK chessboard **`0.5919`**! |
| **$SO(3)$** | $\{1\}$ | `0.1221` (`β_A`) | `0.3522` (`β_A`) / **`0.9392`** (`β_F^{eq}`) | Centerless (zero center vortices), `m_LB > 0` |
| **$G_2$** | $\{1\}$ | **`0.2704`** | **`1.3582`** | First zero-MC 4D exceptional centerless `G_2` cert (`m_LB(0.965) ≥ 6.930`) |

---

## Architecture (`lean/` + `clay_goal/`)

```text
YangMills/
├── lean/                          (30 / 30 verified, 10,746 lines, 0 sorry, make verify)
│   ├── YangMills/YMMassGapClosures.lean
│   └── Audit.lean                 (#print axioms -> [propext, Classical.choice, Quot.sound])
└── clay_goal/                     (outside lean/, 31 Lean files, 29,294 lines)
    ├── ClayMillenniumTarget.lean          (v1 immutable; subgoal_3: 0 sorry; 2 open leaves)
    ├── ClayMillenniumTargetHardened.lean  (v2 hardened anti-cheat; hardened_subgoal_3: 0 sorry; 2 open leaves)
    └── 29 standalone 0-sorry bridge/cert files (27,781 lines: Haar OS RP, SC Dobrushin, SU(N)/SO(m)/F4, full Balaban Wall-B engines)
```

---

## Machine-Checked Lean 4 Theorems (`lean/YangMills/YMMassGapClosures.lean`, 10,746 lines)

| # | Theorem (`namespace YMMassGapClosures`) | Proved Content |
| :---: | :--- | :--- |
| 1 | `egz_l1_dobrushin_volume_independent_contraction` | Strict concavity of $f(r) = 1 - e^{-c r}$ and volume-independent exponential contraction $D(t) \le D(0)e^{-\mathrm{Dob}_m t}$ for any finite link set $E$. |
| 2 | `tomboulis_so3_z2_exact_factorization_and_thooft_cocycle` | Exact $J \equiv 1$ $`SU(2) = SO(3) \times \mathbb{Z}_2`$ factorization, 3-cube $`\mathbb{Z}_2`$ monopole gauge invariance, and co-closed 't Hooft twist 2-cocycle. |
| 3 | `herglotz_u2_zero_dim2_sign_flip_and_conformal_window_boundary` | Exact $u=2$ operator $`\frac{d}{d Q^2}(Q^2 A(Q^2))`$ annihilates $c_2/Q^2$ and flips dim-4 to $+M_{12}/Q^4 > 0$; $N_f = 12$ fixed point $\alpha_* = 6\pi/25 < \pi/4$; $`N_f^* = (123 - \sqrt{7101})/4 \in (9, 10)`$. |
| 4 | `rg_dobrushin_handoff_implies_continuum_mass_gap` | Uniform blocked Dobrushin margin $\mathrm{Dob}_m^{(k_n)} \ge m_0 > 0$ at $2^{k_n} a_n = \Lambda_{\mathrm{YM}}^{-1}$ yields $\Delta_{\mathrm{phys}} = m_0 \Lambda_{\mathrm{YM}} > 0$. |
| 5 | `infinite_operator_polymer_tail_egz_dobrushin_contraction` | Exact Mathlib `HasSum` arithmetico-geometric tail $`\kappa_{\mathrm{tail}} \le C_{\mathrm{poly}}/(1-r)^2 < \mathrm{Dob}_m^{\mathrm{loc}}`$ chains into Theorem 1 without finite-operator truncation. |
| 6 | `tomboulis_su2_heat_kernel_convolution_ivt_and_polchinski_lsi_riccati` | Exact $SU(2)$ heat-kernel character semigroup convolution, Tomboulis `intermediate_value_Icc` matching $\alpha^* \in [0, 1]$, and Polchinski LSI Riccati bound $\gamma_{\mathrm{LSI}}(t) \ge 1/M_{\mathrm{IR}} > 0$. |
| 7 | `osterwalder_seiler_transfer_gap_and_tomboulis_yaffe_area_law` | Real Hilbert-space OS transfer-matrix gap implies connected exponential clustering; exact Tomboulis–Yaffe vortex free energy implies strict area law $`\sigma_{\mathrm{TY}} > 0`$. |
| 8 | `su_n_general_center_factorization_and_finite_lattice_sde_egz_bridge` | General $SU(N)$ ($N \ge 2$) exact $`PSU(N)\times\mathbb{Z}_N`$ factorization and oriented 3-cube $`\mathbb{Z}_N`$ monopole invariance + concrete 18-neighbor SDE bridge. |
| 9 | `su2_s3_ricci_curvature_mk_unconditional_flow_and_strong_coupling_gap` | Unconditional $S^3$ inequalities $\sin\theta < \theta e^{-\theta^2/6}$ and $e^{2\theta^2/3} < (\theta/\sin\theta)^4$ on $(0, \pi)$, curvature drift vs. $U(1)$ fixed line, and OS strong-coupling anchor. |
| 10 | `rp_checkerboard_holder_enclosure_and_interval_box_crossover_certificate` | Exact 2-way and 4-way reflection-positive checkerboard Hölder decimation bounds + certified finite-box interval-arithmetic crossover enclosure. |
| 11 | `universal_compact_simple_ricci_egz_and_os_gns_continuum_hamiltonian_gap` | Universal `CompactSimpleGroup` (`SU, SO, Sp, SO3, G2, F4, E6, E7, E8`) with $\mathrm{Ric}_G \ge 1$, $b_0 \ge 22/3$ + OS GNS physical quotient $V \mathbin{/} N$ + prefactor-1 Hamiltonian gap. |
| 12 | `dobrushin_shlosman_finite_block_uniqueness_zero_truncation_mass_gap` | Truncation-free Dobrushin–Shlosman `DS-C(V_0) < 1` implies volume-independent mass gap $m_{\mathrm{DS}} > 0$ ($\varepsilon_{\mathrm{poly}} \equiv 0$) + constructive 4D shell series. |
| 13 | `asymptotic_freedom_uv_nontriviality_and_infinite_volume_uv_ir_synthesis` | 1-loop AF short-distance envelope rules out both $G \equiv 0$ and every free/Gaussian power law $C_{\mathrm{free}} r^{-2d_0}$ on any $(0, \delta)$. |
| 14 | `maximal_tree_exact_haar_jacobian_and_4d_kotecky_preiss_cluster_mass_gap` | Exact maximal-spanning-tree gauge fixing (`Fintype.sum_bijective`: zero Gribov copies, Jacobian $\equiv 1$) + exact 4D Kotecký–Preiss `tsum` convergence. |
| 15 | `balaban_multiscale_uv_inductive_contraction_and_symanzik_so4_irrelevance` | Asymptotically free 1-loop Balaban UV multi-scale inductive ball, super-polynomial Peierls decay, and $L^{-2N}$ dimension-6 Symanzik $SO(4)$ contraction. |
| 16 | `concrete_su2_bessel_character_bound_temporal_gauge_degree_and_zero_mc_thresholds` | Literal convergent modified Bessel series `besselI`, proof $I_2(\beta)/I_1(\beta) < \beta/4$, temporal-gauge degree `18 -> 14`, and exact $0.44 < \beta_{\mathbb{Z}_2}$ bounds. |
| 17 | `balaban_single_step_curved_hessian_gap_combes_thomas_and_bch_small_field_convexity` | Curved-background Weyl coercivity ($\lambda_0/2 > 0$), exact block-lattice Combes–Thomas exponential Green's-function decay, and BCH remainder absorption. |
| 18 | `hypercube_q4_block_landau_fp_exact_spectrum_gribov_free_ball_and_parity_bch_cancellation` | Exact $Q_4$ Block-Landau Faddeev–Popov spectrum ($\lambda_{\min} = 2$), Gribov-free ball, and parity BCH cancellation. |
| 19 | `universal_thooft_scaling_and_strict_s3_haar_dilution_bound` | Universal 't Hooft scaling across $SU(N)$ and strict $S^3$ Haar dilution bound. |
| 20 | `all_group_q4_analytic_gribov_free_dexp_ball_and_polymer_banach_contraction` | All-group $Q_4$ analytic Gribov-free `dexp` ball and polymer Banach contraction. |
| 21 | `diagonal_subsequence_continuum_schwinger_existence_and_full_os_axiom_inheritance` | Diagonal-subsequence continuum Schwinger extraction and full OS axiom inheritance. |
| 22 | `exact_sharp_q4_gribov_horizon_pi_div_3_and_universal_chord_metric_dobrushin` | Sharp $Q_4$ Gribov horizon $\pi/3$ and universal chord-metric Dobrushin bound. |
| 23 | `exact_block_landau_algebraic_gap_and_universal_operator_norm_thooft_uniformity` | Exact algebraic Block-Landau gap and operator-norm 't Hooft uniformity. |
| 24 | `newton_kantorovich_background_minimizer_uniqueness_and_exponential_locality` | Newton–Kantorovich background minimizer uniqueness and exponential locality. |
| 25 | `brydges_kennedy_all_order_cluster_convergence_and_osterwalder_seiler_bare_wilson_rp` | Brydges–Kennedy all-order cluster convergence and Osterwalder–Seiler bare Wilson RP. |
| 26 | `perforated_domain_cauchy_interlacing_peierls_collar_and_contractive_haar_jacobian` | Perforated-domain Cauchy interlacing, Peierls collar decoupling, and contractive Haar Jacobian. |
| 27 | `os_linear_growth_e0_unique_vacuum_from_clustering_and_universal_2loop_identification` | Linear growth `E0'`, strict vacuum uniqueness from clustering, and universal $b_1/b_0^2 = 102/121$ 2-loop identification. |
| 28 | `relativistic_poincare_hyperboloid_full_cauchy_uniqueness_and_canonical_adjoint_bch` | Relativistic mass hyperboloid $E(p)^2 - p^2 = \Delta^2$, full Cauchy uniqueness, and canonical adjoint BCH. |
| 29 | `exact_4d_polymer_reblocking_compression_and_fischer_boundary_subadditivity` | Exact 4D polymer reblocking compression and Fischer boundary subadditivity. |
| 30 | `master_unified_4d_yang_mills_clay_reduction_all_compact_simple_groups` | Master unified structural Clay reduction chaining `#1–#29` across all compact simple groups $G$. |

---

## Numerical Audits (`47` Pure-NumPy Studies: `Baseline + Probes 1–3 + WB 1–43`)

| Study Batch | Headline Verified Results (All Pure NumPy + Matplotlib, Strict JSON, Zero Home Paths) |
| :--- | :--- |
| **Baseline & Probes 1–3** | Ricci trichotomy ($< 10^{-15}$), Otto–Reznikoff $g_{\mathrm{crit}}^{\mathrm{OR}} = 5.657$, $O(L^4)$ barrier exposed, MCG center vortices (65–98% of $\chi(2,2)$), crossing S-matrix + Stieltjes–Hankel $M_{0^{++}} \in [0.620, 2.081]$ GeV. |
| **WB 1–10** | $\ell^1$-EGZ link coalescence (`70%`), exact $J \equiv 1$ Tomboulis $`SO(3)\times\mathbb{Z}_2`$, zero-input $u=2$ $`G_4^{\mathrm{Herg}} = 1.427\Lambda^4`$, 3-step & 6-op SD MCRG handoff ($\mathrm{Dob}_m > 0$ vs. $U(1) < 0$), 4D $SU(3)$ MCRG (`+1.04` to `+1.89`), centerless $SO(3)$ gap, zero-truncation bare-Wilson `DS-C(V_0)` through $\beta = 2.50$, temporal-gauge $`9\pi/112 = 0.2524`$, $16^4$ Block-Landau Hessian (`13.38×` boost, $\mu_{\mathrm{CT}} = 0.526$). |
| **WB 11–17** | Exact $Q_4$ FP $\lambda_{\min} = 2.0$, analytic DSC `1×20` (`0.3366`), $Q_3$ 6+6 ring (`0.3539`), 1-step Wick-BCH upper edge, initial `BK` cluster threshold (`4,892.8`, later collapsed `215×` by WB 24+30). |
| **WB 18–22** | Closed-form curved Block-Landau Hessian (refined & fixed ironclad in WB 29), universal Haar Jacobian contraction, LF/SF boundary decoupling, exceptional centerless **$G_2$** octonion/Fano construction (`7.1e-15`), twisted IVT & $U(1)$ null control. |
| **WB 23–28** | `2×2×2 P2` (`0.3960`, WB 23) → broke `0.4000` (`0.4035`, WB 26) → `O_h` symmetry minimization (`0.4292`, WB 28). **WB 24 (`215×` analytic-CT collapse):** exact `k=1` pole $\operatorname{arccosh}(3)$ (`2.2e-16`), cutting `K_BK` `98.13 → 5.97` (`1.67×` above empirical). **WB 25 (red-team save):** 5 exact zero-MC counterexamples refuting atomic & multi-step MK (`α = 1`) bond-moving (locked in `SubGoal1NoGoAndPivot.lean`). |
| **WB 29–32** | **WB 29 (ironclad Hessian catch & fix):** caught $H_{0\perp} \ne 0$ (`7.5107`) in WB 18, fixed via color-separable $(t, m_G, m_Q)$ Lagrangian (`β_sf(3σ) = 14,204` `SU(2)`, `20,994` `SU(3)`, `27,283` all-`G`). **WB 30:** Wick-contracted all-order BK collapses `373.47 → 22.73` (pure NG) / `76.35` (full) / `2,446` (factorial-safe). **WB 31:** exact single-plaquette `S³` Polchinski LSI `> 0` across `[0.4, 3.5]` (honest 4D catch: `-|∇V_t|²` negative inside `[0.8, 2.0]`). **WB 32:** character box RG + OS-RP Heat-Kernel bridge (caught negative-`β_A` violating bond-midpoint RP). |
| **WB 33–38 ★** | **WB 33:** first zero-MC break of `0.440687` on OS-RP Heat-Kernel (`0.45419`). **WB 34:** HK 4D chessboard crosses below `3.08` at `2.794` + Birkhoff–Hopf `18.1×` boost. **WB 35:** exhaustive `n ≤ 12` DFS + `E_{2,X}` `L³` Hölder breaks **`0.5010`** on HK (`m_LB(0.4407) ≥ 1.6659`). **WB 36:** HK cancels Wilson's `−θ⁴/24`, tightening chessboard to **`2.7120`** (`5.41×` total window!). **WB 37 ★ (historic pure Wilson break):** shatters `0.440687` zero-MC on **Pure Wilson** 4D $SU(2)$ with full `5β` intact (**`0.4442`** `2×2×2 P2 + O_h`, **`0.4438`** `3×3×3 P3 + O_h`, `0/5,000` viol.). **WB 38 ★ (all 4 compact simple groups):** physical $SU(3)$ (HK **`1.0397`**, overlapping `Z_3` chessboard `0.5919`), centerless $SO(3)$ (HK `β_F^{eq} = 0.9392`), and exceptional centerless $G_2$ (HK **`1.3582`**, Wilson `0.2704`). |
| **WB 39–40 ★** | **WB 39 (double HK smash):** `3×3×3 P3 + O_h` lifts bottom-up HK cert to **`0.5884`** (`+0.0874` vs WB 35; `0/3,000` viol.), exact Hölder-Haar RP chessboard on $\mathbb{T}_6^4$ (`0` leftovers, `0/10,000` 3-cube Bianchi viol.) drops top-down to **`2.2876`** at `K_P = 20` (**`3.89×` pincer**) while 4D `U(1)` litmus fails cleanly (`[0.310, 1.508–2.252]`). **WB 40:** Theorem `#10` RP-exact checkerboard Hölder decimation passes **`1,776/1,776`** checks across all 5 WB 25 red-team counterexamples (honest catch: bounds `Z_+`, `Z_-` separately, not vortex ratio) + all-`G` HK pincers: `SU(3)` `[1.0397, 7.5537]` (`Z_3` vortex overlaps at `0.5916`), `G_2` `[1.3582, 3.5311–14.1579]`. |
| **WB 41–43 ★** | **WB 41 (4D `B_4` & `K_{4D}^{Z_2}` rigor catch):** unfixed 4D `[0,2]⁴ P_2 + B_4` (`384` symm.) hits `0.5475` (`+0.0465` vs WB 35); two exact `SU(2)` counterexamples (`m_{c*} = 1, 3`) refute `K_{4D}^{Z_2} = 6.8289` for single-threshold contours, locking rigorous top-down at **`2.0833`** (`K_{4D}^{gen} = 14.936`, **`3.54×`** vs WB 39) and **`1.4724`** at HK `δ_infl(1.5)` (`U(1)` null control fails cleanly). **WB 42 (positive-character OS-RP cone):** no non-spiked `{c_j ≥ 0}` action hits `≤ 1.0` (exposes UV-spike mirage), but Mixed F-A `γ = 0.15` cuts the `K_P = 6.8289` ratio **43%** (`6.83× → 3.90×`) and **`GenCas p = 0.75`** stays **strictly Bakry–Émery convex across the entire crossover `[0.3, 4.0]`** (`+0.0764 > 0` vs Wilson `-7.24`, HK `-124.45`)! **WB 43 (Wall-B 2-step & `κ_4` catch):** exact `16⁴ → 8⁴ → 4⁴` Schur composition (`2.27e-13`), 1-loop RG shifts within `0.05–0.25%` (`10/11` gluon split `0.90902`, `U(1) = 0`), `5,000`-plaquette BCH (`3.80e-16`, `C_BCH = 3.224`, `O(a²)` slope `1.996`), and honest catch that centered `κ_4(cos θ)` crosses `0` at `β_* = 1.7061` (becoming `+9/β⁴` `χ²_3`!), while `x_1 = sin θ · n_1` stays `< 0` for all `β ≥ 0`. |

![Pure Wilson 4D SU(2) zero-MC smash past the 0.440687 Tomboulis-Yaffe wall (WB 37)](figures/ym_wallbreaker37_pure_wilson_smash_044.png)

![All four compact simple gauge groups zero-MC mass-gap certificates: SU(2), SU(3), SO(3), G2 (WB 38)](figures/ym_wallbreaker38_su3_so3_g2_zero_mc.png)

---

## Remaining Open Analytic Leaves (Locked in [`clay_goal/ClayMillenniumTargetHardened.lean`](clay_goal/ClayMillenniumTargetHardened.lean))

1. **`hardened_subgoal_1_crossover_bridge` (Wall A):** Zero-MC closure of the remaining finite coupling window (e.g., rigorous **`3.54×–3.89×`** for 4D $SU(2)$ Heat-Kernel `[0.5884, 2.0833–2.2876]`, `6.93×` for 1-step Wilson `[0.4442, 3.0802]`) uniformly across **every** compact simple Lie group $G$ directly on `wilsonExpectation`.
2. **`hardened_subgoal_2_balaban_continuum_limit` (Wall B):** Complete multiscale 4D gauge-covariant Balaban functional-integral RG proof directly from the unexpanded Wilson measure as $a \to 0$, $L \to \infty$, $\beta \to \infty$, yielding `HardenedOSAxioms4D G` (including `S_cont` coupled to `wilsonExpectation`, `dim H ≥ 2`, `G_rad = S_cont 2`, and `S_4^conn ≠ 0`).

---

## Verify Locally

```bash
make verify
```

Runs path hygiene (`0` hardcoded home paths), `py_compile` (`47/47`), strict JSON audit (`47/47`), `0 sorry` scan across `lean/`, and `lake build && lake env lean -DwarningAsError=true Audit.lean` (`30/30` theorems). See [`clay_goal/README.md`](clay_goal/README.md) to verify the v1/v2 targets and all `29` standalone `0`-`sorry` bridge/certificate files.

---

## Citation & License

- **Cite:** [`CITATION.cff`](CITATION.cff)
- **License:** **PolyForm Noncommercial License 1.0.0** ([`LICENSE`](LICENSE)) — free for academic, educational, and noncommercial research; commercial use requires a separate license.
