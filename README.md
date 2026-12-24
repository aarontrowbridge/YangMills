# 4D $SU(N)$ Yang–Mills Mass Gap: Constructive Spectral Closures & Multi-Scale $\ell^1$-EGZ Handoff

**Author:** Aaron Trowbridge (Independent Researcher, Brooklyn, NY)

> **Scientific Honesty Notice:** This repository documents a rigorous constructive/spectral closure and numerical research program attacking the 4D $SU(N)$ Yang–Mills Mass Gap problem. It does **not** claim an unconditional proof of the Clay Millennium Problem. Every machine-verified Lean 4 theorem (`4/4`, `0 sorry`) is stated with its exact hypotheses, and the single remaining open analytic step — a rigorous, un-truncated renormalization-group (RG) crossover bridge across $\beta \in [2.5, 1.0]$ into the infinite-operator $\ell^1$-EGZ Dobrushin ball — is isolated explicitly below.

---

## 1. Overview & Relationship to `CausalSpectralClosures` and `QuantumGravity`

This program applies the spectral-closure and geometric-contraction machinery developed for [`CausalSpectralClosures`](https://github.com/aarontrowbridge/CausalSpectralClosures) and [`QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity) to the mirror-image infrared (IR) confinement problem of 4D pure $SU(N)$ Yang–Mills theory.

The organizing geometric principle is the **target-manifold Ricci trichotomy** (verified to machine precision $< 10^{-15}$ in `numerics/ym_polchinski_bakry_emery_and_herglotz_glueball.py`):

$$
\mathrm{Ric}_{SU(N)}^{\text{can}} = +\frac{N}{2} > 0 \quad \text{(compact non-Abelian)}, \qquad \mathrm{Ric}_{U(1)} = 0 \quad \text{(flat Abelian)}, \qquad \mathrm{Ric}_{SL(4,\mathbb{R})/SO(4)}^{\text{norm}} = -1 < 0 \quad \text{(non-compact gravity)}
$$

- **Quantum Gravity (UV problem):** The metric-space target manifold has negative Ricci curvature, while the physical graviton sector requires UV suppression without complex ghosts inside the positive Herglotz–Stieltjes cone.
- **4D $SU(N)$ Yang–Mills (IR problem):** The theory is asymptotically free in the UV ($g(a) \to 0$ as $a \to 0$), and its link variables take values in a positively curved compact Lie group ($\mathrm{Ric}_{SU(2)}^{\text{can}} = +1$, $\mathrm{Ric}_{SU(3)}^{\text{can}} = +3/2$). In the gauge-fixed gluon channel, Oehme–Zimmermann superconvergence forces a sign-indefinite spectral density ($\eta_{\text{gluon}} = -13/22 < 0$), whereas gauge-invariant scalar glueball correlators $O_{0^{++}} = \mathrm{Tr}(F_{\mu\nu} F^{\mu\nu})$ lie strictly inside the positive Herglotz–Stieltjes cone.

Single-scale Bakry–Émery curvature fails in the continuum limit ($\beta = 2N/g_0^2 \to \infty$) because non-Abelian plaquette commutators drive $\lambda_{\min}(\mathrm{Hess}\, S_W) \sim -\sqrt{\beta} \to -\infty$. This repository systematically dismantles the intermediate walls (global $L^2$ volume scaling, Gribov/Jacobian obstructions, dim-2 renormalon artifacts, and single-step blocking truncation) and reduces the continuum mass gap to a single conditional handoff theorem.

---

## 2. Machine-Verified Lean 4 Core (`4/4` Theorems, `0 sorry`)

The standalone formalization [`lean/YangMills/YMMassGapClosures.lean`](lean/YangMills/YMMassGapClosures.lean) (`652` lines, Lean `v4.37.1` + Mathlib `v4.37.1`) machine-checks all four core mathematical theorems with zero `sorry` and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

| # | Lean 4 Theorem (`namespace YMMassGapClosures`) | Wall-Breaker | Rigorous Content Verified |
|---|---|---|---|
| 1 | `egz_l1_dobrushin_volume_independent_contraction` | WB 1 & WB 4 | Exact strict concavity of the Eberle–Guillin–Zimmer link metric $f(r) = 1 - e^{-c r}$ and volume-independent exponential contraction $D(t) \le D(0) e^{-\mathrm{Dob}_m t}$ of the additive $\ell^1$ total distance for any finite link set $E$ (eliminating the $O(L^4)$ global-$L^2$ barrier). |
| 2 | `tomboulis_so3_z2_exact_factorization_and_thooft_cocycle` | WB 2 | Exact algebraic $SU(2) \to SO(3) \times \mathbb{Z}_2$ link involution ($\sigma_e U_e = \bar{U}_e$, $\lvert \sigma_e \rvert = 1$), exact plaquette factorization $P_p = \eta_p \sigma_p \lvert P_p \rvert$, exact 3-cube edge incidence and $\mathbb{Z}_2$-monopole gauge invariance, and exact co-closedness of single-stack 't Hooft twist 2-cocycles. |
| 3 | `herglotz_u2_zero_dim2_sign_flip_and_conformal_window_boundary` | WB 3 | Exact annihilation of the unphysical $c_2 / Q^2$ artifact and sign flip to $+M_{12} / Q^4 > 0$ under $D_{u=2}[A](Q^2) = \frac{d}{d Q^2}(Q^2 A(Q^2))$; exact 2-loop $SU(3)$ Banks–Zaks fixed point $\alpha_* = 6\pi/25 < \pi/4$ at $N_f = 12$; and exact Gardi–Grunberg–Karliner boundary $N_f^* = (123 - \sqrt{7101})/4 \in (9, 10)$. |
| 4 | `rg_dobrushin_handoff_implies_continuum_mass_gap` | Conditional Reduction | **Explicitly conditional:** if blocked lattice measures at scale $2^{k_n} a_n = \Lambda_{\text{YM}}^{-1}$ enter the $\ell^1$-EGZ Dobrushin ball with uniform margin $\mathrm{Dob}_m^{(k_n)} \ge m_0 > 0$, exact scale cancellation yields a uniform-in-$a_n$ physical mass gap $\Delta_{\text{phys}} = m_0 \Lambda_{\text{YM}} > 0$ inherited by any pointwise continuum limit; sharply contrasted with gapless fixed-line theories ($U(1)$ / $N_f = 12$), where no power-law correlator admits a positive exponential mass gap. |

---

## 3. Summary of All 8 Numerical Studies & Mandatory Gapless Litmus Tests

All 8 scripts in [`numerics/`](numerics/) are pure `numpy` + `matplotlib` implementations with archived outputs in [`results/`](results/) (strict RFC-8259 JSON, zero `NaN`/`Infinity`) and [`figures/`](figures/). Every route is tested against **two mandatory gapless litmus tests** where $\Delta = 0$ is physically required: (i) **4D $U(1)$ Coulomb phase** ($\beta > \beta_c \approx 1.011$), and (ii) **4D $SU(3)$ $N_f = 12$ Banks–Zaks conformal window**.

| Study | Script (`numerics/`) | Core Method & Quantitative Finding | Mandatory Gapless Litmus Tests ($U(1)$ Coulomb & $SU(3)$ $N_f = 12$) |
|---|---|---|---|
| **Baseline** | `ym_polchinski_bakry_emery_and_herglotz_glueball.py` | Verifies Ricci trichotomy ($< 10^{-15}$), Otto–Reznikoff thresholds ($g_{\text{crit}}^{\text{OR}} = 5.657$ for $SU(3)$), Oehme–Zimmermann superconvergence, Stieltjes–Hankel upper bounds converging to $1.71\,\text{GeV}$, and the exact $\lambda_{\min}(\mathrm{Hess}\, S_W) \sim -\sqrt{\beta}$ non-Abelian instability on 4D $L=4$ Monte Carlo ensembles. | **PASS:** $\mathrm{Ric}_{U(1)} = 0$ leaves $U(1)$ unprotected at $\beta_c \approx 1.011$; $g_{\text{crit}}^{\text{OR}}$ cleanly separates $N_f = 12$ from confining $N_f \le 8$. |
| **Probe 1** | `ym_probe1_reflection_coupling_gauge_orbits.py` | Landau/DeTurck gauge alignment + global Eberle reflection extends contraction through $\beta = 1.5$ (where pointwise BE is $-1.96$) and reveals positive large-separation curvature $\kappa(r) \in [+1.5, +2.5]$ at $\beta = 2.3, 2.6$, while exposing the $O(L^4)$ global-$L^2$ barrier from soft-mode chaos ($\lambda_{\max} > 0$). | **PASS:** 4D $U(1)$ Coulomb shows no Ricci protection and loses contraction across the deconfinement transition. |
| **Probe 2** | `ym_probe2_dual_center_vortex_handoff.py` | 4D $SU(2)$ ($4^4$) Kennedy–Pendleton heatbath + over-relaxation + maximal center gauge confirms center-vortex asymptotic scaling across $\beta \in [2.10, 2.40]$ ($\mathrm{CV}(\rho_{\text{vortex}}/a^2) = 0.113$), strong-coupling center dominance, and vortex-removal deconfinement; exposes gauge-fixing/Gribov Jacobian limitations. | **PASS:** Dual magnetic-Higgs / $N_f$ screening flow reproduces conformal-window weakening as $N_f$ increases toward $N_f = 12$. |
| **Probe 3** | `ym_probe3_herglotz_glueball_crossing_bootstrap.py` | Combines 2-to-2 crossing-symmetric S-matrix bootstrap ($N_{\max}$ up to $12$) with exact 2-loop NSVZ Herglotz–Stieltjes–Hankel bounds ($n = 0\ldots 4$): $\Delta_{\max,n}$ tightens monotonically from $1.8142\,\text{GeV}$ ($n=0$) to $1.7113\,\text{GeV}$ ($n=4$). | **PASS:** As the gluon condensate collapses in the $N_f = 12$ Banks–Zaks window, both the lower spectral edge and dilaton S-matrix bound collapse smoothly toward $0$. |
| **Wall-Breaker 1** | `ym_wallbreaker1_egz_l1_multiscale_coupling.py` | Replaces global $L^2$ reflection with additive per-link $\ell^1$-EGZ coupling ($f(r) = 1 - e^{-0.8 r}$), eliminating the $L^4$ scaling wall: $L=3$ and $L=4$ contraction rates $\kappa_\rho$ and Dobrushin margins $\mathrm{Dob}_m$ match closely across $\beta \in [0.5, 2.6]$ (e.g., $\mathrm{Dob}_m = +0.424$ at $L=3$ vs $+0.440$ at $L=4$ for $\beta = 0.5$), while bare $\beta \ge 1.5$ remains outside the single-scale Dobrushin ball. | **PASS:** 4D $U(1)$ at $\beta = 0.8, 1.3, 1.8$ stays strictly negative ($\mathrm{Dob}_m \in [-1.18, -0.49]$) volume-independently. |
| **Wall-Breaker 2** | `ym_wallbreaker2_tomboulis_so3_z2_thooft_flow.py` | Exact gauge-fixing-free Tomboulis $SU(2) = SO(3) \times \mathbb{Z}_2$ link factorization ($J \equiv 1$, err $< 10^{-14}$), gauge-invariant 't Hooft vortex free energy $F_{\text{vortex}}(\beta, L)$, and exact 4D Lüscher RK3 Wilson gradient flow (flipping mean plaquette BE positive by $t_* \approx 0.06$ to $0.09$). | **PASS:** $F_{\text{vortex}}$ drops with $L$ in confining $SU(2)$, whereas 4D $U(1)$ Coulomb locks at $F_{\text{vortex}} \approx 3$ to $7.5$ independent of $L$, and $N_f = 12$ saturates at $F_* \sim c/g_*^2 > 0$. |
| **Wall-Breaker 3** | `ym_wallbreaker3_herglotz_renormalon_condensate.py` | Exact $u=2$ Herglotz operator eliminates the naive APT $c_2 / Q^2$ artifact and flips the dim-4 condensate strictly positive ($G_4^{\text{Herg, F2-BLM}} = 1.427\,\Lambda^4 = 0.00558\,\text{GeV}^4$), feeding Probe 3's bootstrap with **zero lattice input** to bracket $M_{0^{++}} \in [2.39, 7.89]\,\Lambda_{\overline{\text{MS}}}$ ($[0.596, 1.972]\,\text{GeV}$, bracketing $1.71\,\text{GeV}$). | **PASS:** $G_4^{\text{Herg}} = 0.000000$ to $< 10^{-13}$ identically for $N_f \in \{10, 11, 12, 16\}$ (above $N_f^* = 9.6833$) and for IR-free $U(1)$ QED. |
| **Wall-Breaker 4** | `ym_wallbreaker4_multistep_rg_multiop_egz_handoff.py` | Multi-step Schwinger–Dyson MCRG blocking ($k = 0 \to 3$, 3-operator action $(\beta_F, \beta_A, \beta_R)$ with smeared staple blocking $c_s = 0.25$) handed off into the multi-operator $\ell^1$-EGZ Dobrushin audit: 4D $SU(2)$ starting at weak coupling $\beta_0 = 2.50$ ($\mathrm{Dob}_m = -0.270$) flows cleanly into the positive Dobrushin ball by $k = 2$ ($\mathrm{Dob}_m = +0.631$ at $L=3$, $+0.605$ at $L=4$) and deepens at $k = 3$ ($+1.226$ / $+1.218$). | **PASS:** Under identical $c_s = 0.25$ blocking, 4D $U(1)$ Coulomb ($\beta_0 = 1.40, 1.80$) locks onto the massless Gaussian fixed line with $\mathrm{Dob}_m < -0.81$ at all $k$, while confining $U(1)$ ($\beta_0 = 0.80$) enters $\mathrm{Dob}_m = +0.703$ at $k=3$. |

---

## 4. Key Figures

### Multi-Step RG-to-$\ell^1$-EGZ Dobrushin Handoff (Wall-Breaker 4)

![Wall-Breaker 4: Multi-step MCRG blocking and multi-operator l1-EGZ Dobrushin handoff](figures/ym_wallbreaker4_rg_egz_handoff.png)

### Zero-Lattice-Input $u = 2$ Herglotz Renormalon Condensate & Glueball Bootstrap (Wall-Breaker 3)

![Wall-Breaker 3: Zero-dim-2 Herglotz condensate sign flip and zero-lattice-input glueball bootstrap](figures/ym_wallbreaker3_renormalon_bootstrap.png)

---

## 5. Candid Statement of the Single Remaining Clay Millennium Theorem

Theorem 4 (`rg_dobrushin_handoff_implies_continuum_mass_gap`) establishes a clean, machine-verified **conditional reduction**: once a sequence of RG-blocked 4D $SU(N)$ lattice measures at physical blocking scale $2^{k_n} a_n = \Lambda_{\text{YM}}^{-1}$ enters the volume-independent $\ell^1$-EGZ Dobrushin ball with uniform margin $\mathrm{Dob}_m^{(k_n)} \ge m_0 > 0$, a strictly positive physical continuum mass gap $\Delta_{\text{phys}} = m_0 \Lambda_{\text{YM}} > 0$ follows automatically.

What remains **unproved** — and constitutes the single remaining analytic theorem required for an unconditional Clay Millennium proof — is the **un-truncated $g \sim O(1)$ crossover bridge**:

- **Controlled UV regime ($\beta \gg 1$, $g \ll 1$):** Balaban's multi-scale phase-cell / small-field–large-field renormalization group controls the RG flow from $a \to 0$ down to a fixed intermediate coupling $\beta_{\text{UV}} \sim O(10)$.
- **Controlled IR regime ($\beta \lesssim 1.0$):** Theorem 1 (`egz_l1_dobrushin_volume_independent_contraction`) and strong-coupling / Dobrushin uniqueness establish volume-independent exponential decay once the effective blocked measure sits inside the $\ell^1$-EGZ Dobrushin ball.
- **Open Analytic Bridge ($\beta \in [2.5, 1.0]$):** Wall-Breaker 4 demonstrates numerically on a 3-operator Schwinger–Dyson MCRG truncation $(\beta_F, \beta_A, \beta_R)$ that smeared $c_s = 0.25$ blocking carries 4D $SU(2)$ cleanly from $\beta = 2.50$ into $\mathrm{Dob}_m > +0.60$ in two steps while rejecting the massless $U(1)$ Coulomb phase. Turning this finite-operator numerical handoff into an **exact, un-truncated, infinite-operator Banach-space RG bound** across the non-perturbative crossover window $\beta \in [2.5, 1.0]$ (controlling all higher Wilson loops and large-field / center-vortex remainders uniformly in $V$ and $a \to 0$) is the exact open mathematical problem.

---

## 6. Reproducibility & Verification

### Quick Verification (`make verify`)

Run the full local verification suite (hardcoded path check, Python syntax check across all 8 scripts, strict JSON validation across all 8 result archives, `0 sorry` scan, and Lean 4 build + `4/4` axiom audit):

```bash
make verify
```

### Lean 4 Proof Build Only

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.37.1`):

```bash
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

### Running Individual Numerical Probes

Requires Python 3.10+ with `numpy` and `matplotlib`:

```bash
python3 numerics/ym_wallbreaker4_multistep_rg_multiop_egz_handoff.py
python3 numerics/ym_wallbreaker3_herglotz_renormalon_condensate.py
```

---

## Citation & Licensing

- **Citation:** See [`CITATION.cff`](CITATION.cff).
- **License:** Licensed under the **PolyForm Noncommercial License 1.0.0** — see [`LICENSE`](LICENSE) (`Required Notice: Copyright (c) 2026 Aaron Trowbridge`).
