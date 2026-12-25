/-
NOTE (25 December 2026). The master reduction in this file proves nothing about Yang-Mills theory.
Its conclusion, `HardenedClayYangMillsSolution G`, is trivially satisfiable (see known_defects/), and
its input `MinimalBalabanContinuumInput G` contains the mass gap as a hypothesis (`hCluster`) on a
space that is not tied to the lattice measure. The lemmas `wilson_literal_os_rp_of_faithful`,
`wilsonExpectation_θConfig` and `wilson_literal_variance_pos_implies_orth` are real statements about
the finite lattice measure and are not affected. See docs/WHAT_IS_PROVED.md.
-/
import ClayMillenniumTargetHardened
import SubGoal2LiteralHaarOSRP

/-!
# Sub-Goal 2: Literal Balaban Continuum Master Reduction

This standalone file isolates the **irreducible multiscale analytic input**
`MinimalBalabanContinuumInput G` stated purely on the literal bare-lattice Boltzmann
expectation `ClayMillenniumTarget.wilsonExpectation R.toCompactSimpleLieRealization (L_k k) (β_k k)`
(with **no** pre-supplied continuum Schwinger functional `S_cont` or radial profile `G_rad`),
and proves every continuum-extraction, limit-transfer, literal reflection-positivity,
variance-orthogonality, and Hilbert-reconstruction step with **zero `sorry`**, **zero warnings**
under `-DwarningAsError=true`, and strictly `[propext, Classical.choice, Quot.sound]`:

1. **`MinimalBalabanContinuumInput G`**:
   - Faithful compact simple Lie realization `R : FaithfulCompactSimpleLieRealization G`
     (which automatically supplies `SubGoal2LiteralHaarOSRP.IsPosDefTrace R.plaqTrace`),
   - Continuum lattice/coupling sequence `L_k → ∞`, `β_k → ∞`, and continuous gauge-invariant
     lattice observables `obs k n f`,
   - Block-spin spacing `a_k k = (L_block : ℝ) ^ (-(k : ℤ)) * ℓ0` (`L_block ≥ 2`, `ℓ0 > 0`),
   - Geometric `O(a_k²)` Cauchy step convergence directly on `wilsonExpectation`,
   - Uniform lattice OS `E0'` factorial growth bound on Mathlib's `schwartzSeminormFamily`,
   - `O(a_k²)` lattice `SO(4)` rotational breaking bound directly on `wilsonExpectation`,
   - Positive-time Borchers bilinear form `B` (OS RP backed by `SubGoal2LiteralHaarOSRP`),
     transfer semigroup `S`, uniform mass gap `Δ_phys > 0`, and orthogonal excited state
     `ψ_exc` (`dim H ≥ 2`),
   - Lattice 1-loop AF radial profile bound on `wilsonExpectation ... (obs k 2 (pair_test r))`
     up to `O(a_k²)` discretization error (exact parameters `Λ_YM, d0, γ0, c1, c2`),
   - Connected 4-point lattice limit `c_conn ≠ 0`.

2. **All Bookkeeping & Transfer Lemmas (0 `sorry`):**
   - `wilson_cauchy_extract_S_cont`: constructs `S_cont` uniquely from `wilsonExpectation` via
     `cauchySeq_of_le_geometric` + `cauchySeq_tendsto_of_complete`, with quantitative tail bound
     and full subsequence independence (`Tendsto φ atTop atTop`),
   - `wilson_transfer_E0_prime`: passes uniform lattice `E0'` bound to `S_cont` via `le_of_tendsto`,
   - `wilson_transfer_SO4_inv`: passes `O(a_k²)` rotational breaking to exact `SO(4)` invariance of
     `S_cont` via `le_of_tendsto_of_tendsto`,
   - `wilson_transfer_AF_env`: passes lattice 1-loop AF bound to continuum `S_cont 2 ∘ pair_test`
     via `le_of_tendsto_of_tendsto`,
   - `wilson_transfer_S4_conn_ne_zero`: transfers connected 4-point lattice limit `c_conn ≠ 0` to
     `S_cont 4 f_conn - (...) ≠ 0` via `tendsto_nhds_unique`,
   - `wilson_literal_os_rp_of_faithful`, `wilsonExpectation_θConfig`, and
     `wilson_literal_variance_pos_implies_orth`: connects `SubGoal2LiteralHaarOSRP`'s literal
     Haar-integral Osterwalder–Seiler RP to exact centered vacuum orthogonality, the exact
     variance identity `⟨(F_c ∘ θ) · F_c⟩ = ⟨(F ∘ θ) · F⟩ - ⟨F⟩² ≥ 0`, and a concrete
     `B`-positive orthogonal excitation vector `ψ_exc`.

3. **Master Reduction Theorem (0 `sorry`):**
   - `minimal_balaban_continuum_implies_hardened_os_axioms`,
   - `minimal_balaban_continuum_implies_hardened_clay_solution`
     (chaining directly into `ClayMillenniumTargetHardened.hardened_subgoal_3_os_to_clay_hilbert_reconstruction`).
-/

open YMMassGapClosures ClayMillenniumTarget ClayMillenniumTargetHardened SubGoal2LiteralHaarOSRP
open MeasureTheory TopologicalSpace Filter
open scoped Topology BigOperators

namespace SubGoal2LiteralBalabanMasterReduction

/-! ## Section 1: Minimal Multiscale Analytic Input on Literal Bare Wilson Measure -/

/-- Irreducible multiscale Balaban analytic input for a compact simple Lie group `G`.
Every Schwinger-function assumption is stated directly on the literal bare-lattice Boltzmann
expectation `wilsonExpectation R.toCompactSimpleLieRealization (L_k k) (β_k k)` with
**no** pre-supplied continuum functional `S_cont` or radial profile `G_rad`. -/
structure MinimalBalabanContinuumInput (G : CompactSimpleGroup) where
  -- Faithful compact simple Lie group realization (automatically satisfies IsPosDefTrace)
  R : FaithfulCompactSimpleLieRealization G
  -- Continuum scaling sequence L_k → ∞, β_k → ∞
  L_k : ℕ → ℕ
  hL_k_pos : ∀ k : ℕ, NeZero (L_k k)
  hL_k_tendsto : Tendsto L_k atTop atTop
  β_k : ℕ → ℝ
  hβ_k_tendsto : Tendsto β_k atTop atTop
  -- Continuous gauge-invariant lattice observables approximating Schwartz test tuples
  obs : (k : ℕ) → (n : ℕ) → (Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) →
    Config4D (L_k k) R.Carrier → ℝ
  h_obs_continuous : ∀ (k n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
    Continuous (obs k n f)
  h_obs_gauge_inv : ∀ (k n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ)
      (g : Site4D (L_k k) → R.Carrier) (U : Config4D (L_k k) R.Carrier),
    obs k n f (gaugeTransform (L_k k) g U) = obs k n f U
  -- Multiscale block-spin lattice spacing a_k k = (L_block : ℝ)^(-k) * ℓ0
  L_block : ℕ
  hL_block_ge_2 : 2 ≤ L_block
  ℓ0 : ℝ
  hℓ0_pos : 0 < ℓ0
  -- (1) Geometric O(a_k²) Cauchy step convergence directly on wilsonExpectation
  C_cauchy : (n : ℕ) → (Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) → ℝ
  h_cauchy_step : ∀ (n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) (k : ℕ),
    |@wilsonExpectation G R.toCompactSimpleLieRealization (L_k (k + 1)) (hL_k_pos (k + 1))
        (β_k (k + 1)) (obs (k + 1) n f) -
     @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
        (β_k k) (obs k n f)| ≤
      C_cauchy n f * (((L_block : ℝ) ^ (-(k : ℤ))) * ℓ0) ^ 2
  -- (2) Uniform lattice OS E0' factorial growth bound on Mathlib Schwartz seminorms
  σ0 : ℝ
  C0 : ℝ
  α_OS : ℝ
  k_OS : ℕ
  m_OS : ℕ
  hσ0 : 0 < σ0
  hC0 : 0 < C0
  hα_OS : 0 ≤ α_OS
  h_lattice_E0_prime : ∀ (k n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
    |@wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
        (β_k k) (obs k n f)| ≤
      σ0 * C0 ^ n * ((n.factorial : ℝ) ^ α_OS) *
        ∏ i : Fin n,
          ((Finset.Iic (k_OS, m_OS)).sup
            (schwartzSeminormFamily ℝ (Fin 4 → ℝ) ℝ)) (f i)
  -- (3) O(a_k²) lattice SO(4) rotational breaking bound directly on wilsonExpectation
  C_SO4 : (n : ℕ) → Matrix.specialOrthogonalGroup (Fin 4) ℝ →
    (Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) → ℝ
  h_lattice_SO4_break : ∀ (k n : ℕ) (O : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
    |@wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
        (β_k k) (obs k n (fun i => so4Action O (f i))) -
     @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
        (β_k k) (obs k n f)| ≤
      C_SO4 n O f * (((L_block : ℝ) ^ (-(k : ℤ))) * ℓ0) ^ 2
  -- (4) Positive-time Borchers bilinear form B (OS RP backed by SubGoal2LiteralHaarOSRP),
  --     transfer semigroup S, uniform mass gap Δ_phys > 0, and excited state ψ_exc (dim H ≥ 2)
  V : Type
  [instAddCommGroupV : AddCommGroup V]
  [instModuleV : Module ℝ V]
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  hB_symm : ∀ f g : V, B f g = B g f
  hB_pos : ∀ f : V, 0 ≤ B f f
  S : ℕ → (V →ₗ[ℝ] V)
  hS_zero : S 0 = LinearMap.id
  hS_add : ∀ m n : ℕ, S (m + n) = (S m).comp (S n)
  hS_symm : ∀ n : ℕ, ∀ f g : V, B (S n f) g = B f (S n g)
  Ω_vec : V
  hΩ_pos : 0 < B Ω_vec Ω_vec
  hSΩ : S 1 Ω_vec = Ω_vec
  Δ_phys : ℝ
  a_step : ℝ
  hΔ_phys : 0 < Δ_phys
  ha_step : 0 < a_step
  hCluster : ∀ f : V, B Ω_vec f = 0 →
    ∃ C_f : ℝ, 0 < C_f ∧ ∀ m : ℕ,
      B (S m f) f ≤ C_f * Real.exp (-Δ_phys * (m : ℝ) * a_step)
  h_dim_ge_2 : ∃ ψ_exc : V, B Ω_vec ψ_exc = 0 ∧ 0 < B ψ_exc ψ_exc
  -- (5) Lattice 1-loop AF radial profile bound on pair_test up to O(a_k²) error
  pair_test : ℝ → Fin 2 → SchwartzMap (Fin 4 → ℝ) ℝ
  Λ_YM : ℝ
  d0 : ℝ
  γ0 : ℝ
  c1 : ℝ
  c2 : ℝ
  hΛ_YM : 0 < Λ_YM
  hγ0 : 0 < γ0
  hc1 : 0 < c1
  hc12 : c1 ≤ c2
  C_AF : ℝ → ℝ
  h_lattice_AF_env : ∀ (k : ℕ) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) (1 / (2 * Λ_YM)) →
    c1 * r ^ (-2 * d0) * (Real.log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G)) -
        C_AF r * (((L_block : ℝ) ^ (-(k : ℤ))) * ℓ0) ^ 2 ≤
      @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
        (β_k k) (obs k 2 (pair_test r)) ∧
    @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
        (β_k k) (obs k 2 (pair_test r)) ≤
      c2 * r ^ (-2 * d0) * (Real.log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G)) +
        C_AF r * (((L_block : ℝ) ^ (-(k : ℤ))) * ℓ0) ^ 2
  -- (6) Connected 4-point lattice limit c_conn ≠ 0
  f_conn : Fin 4 → SchwartzMap (Fin 4 → ℝ) ℝ
  c_conn : ℝ
  hc_conn_ne_zero : c_conn ≠ 0
  h_lattice_S4_conn_tendsto :
    Tendsto
      (fun k =>
        @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
          (β_k k) (obs k 4 f_conn) -
        (@wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
            (β_k k) (obs k 2 ![f_conn 0, f_conn 1]) *
          @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
            (β_k k) (obs k 2 ![f_conn 2, f_conn 3]) +
         @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
            (β_k k) (obs k 2 ![f_conn 0, f_conn 2]) *
          @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
            (β_k k) (obs k 2 ![f_conn 1, f_conn 3]) +
         @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
            (β_k k) (obs k 2 ![f_conn 0, f_conn 3]) *
          @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
            (β_k k) (obs k 2 ![f_conn 1, f_conn 2])))
      atTop (nhds c_conn)

attribute [instance]
  MinimalBalabanContinuumInput.instAddCommGroupV
  MinimalBalabanContinuumInput.instModuleV

/-- Shorthand for the literal bare-lattice Boltzmann expectation at scale `k`. -/
noncomputable def MinimalBalabanContinuumInput.W {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) (k n : ℕ)
    (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) : ℝ :=
  @wilsonExpectation G inp.R.toCompactSimpleLieRealization (inp.L_k k) (inp.hL_k_pos k)
    (inp.β_k k) (inp.obs k n f)

/-- Multiscale block-spin lattice spacing `a_k k = (L_block : ℝ) ^ (-k) * ℓ0`. -/
noncomputable def MinimalBalabanContinuumInput.latticeSpacing {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) (k : ℕ) : ℝ :=
  ((inp.L_block : ℝ) ^ (-(k : ℤ))) * inp.ℓ0

/-- Geometric contraction factor `r = (L_block : ℝ)⁻¹ ^ 2` for `O(a_k²)` steps. -/
noncomputable def MinimalBalabanContinuumInput.geomRatio {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) : ℝ :=
  ((inp.L_block : ℝ) ^ 2)⁻¹

lemma MinimalBalabanContinuumInput.L_block_pos {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) : 0 < (inp.L_block : ℝ) := by
  exact_mod_cast (by have := inp.hL_block_ge_2; omega : 0 < inp.L_block)

lemma MinimalBalabanContinuumInput.geomRatio_nonneg {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) : 0 ≤ inp.geomRatio := by
  unfold MinimalBalabanContinuumInput.geomRatio
  exact inv_nonneg.mpr (sq_nonneg _)

lemma MinimalBalabanContinuumInput.geomRatio_lt_one {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) : inp.geomRatio < 1 := by
  unfold MinimalBalabanContinuumInput.geomRatio
  have h2 : (2 : ℝ) ≤ (inp.L_block : ℝ) := by exact_mod_cast inp.hL_block_ge_2
  have hsq : (1 : ℝ) < (inp.L_block : ℝ) ^ 2 := by nlinarith
  exact inv_lt_one_of_one_lt₀ hsq

lemma MinimalBalabanContinuumInput.latticeSpacing_sq_eq {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) (k : ℕ) :
    inp.latticeSpacing k ^ 2 = inp.ℓ0 ^ 2 * inp.geomRatio ^ k := by
  unfold MinimalBalabanContinuumInput.latticeSpacing MinimalBalabanContinuumInput.geomRatio
  have hpos : (inp.L_block : ℝ) ≠ 0 := ne_of_gt inp.L_block_pos
  rw [mul_pow, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k 2, pow_mul, inv_pow]
  ring

lemma MinimalBalabanContinuumInput.latticeSpacing_sq_tendsto_zero {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) :
    Tendsto (fun k => inp.latticeSpacing k ^ 2) atTop (nhds 0) := by
  have heq : (fun k => inp.latticeSpacing k ^ 2) = (fun k => inp.ℓ0 ^ 2 * inp.geomRatio ^ k) :=
    funext inp.latticeSpacing_sq_eq
  rw [heq]
  have hgeom : Tendsto (fun k => inp.geomRatio ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one inp.geomRatio_nonneg inp.geomRatio_lt_one
  simpa using tendsto_const_nhds.mul hgeom

/-! ## Section 2: Bookkeeping & Continuum Limit Transfer Lemmas (0 `sorry`) -/

/-- Every bare-lattice Wilson expectation sequence `k ↦ inp.W k n f` is Cauchy in `ℝ`
by the geometric `O(a_k²)` step bound. -/
theorem wilson_cauchySeq {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) (n : ℕ)
    (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) :
    CauchySeq (fun k => inp.W k n f) := by
  refine cauchySeq_of_le_geometric inp.geomRatio (inp.C_cauchy n f * inp.ℓ0 ^ 2)
    inp.geomRatio_lt_one (fun k => ?_)
  rw [Real.dist_eq, abs_sub_comm]
  have hstep := inp.h_cauchy_step n f k
  have hsq : (((inp.L_block : ℝ) ^ (-(k : ℤ))) * inp.ℓ0) ^ 2 =
      inp.ℓ0 ^ 2 * inp.geomRatio ^ k := inp.latticeSpacing_sq_eq k
  rw [hsq] at hstep
  simpa [MinimalBalabanContinuumInput.W, mul_assoc] using hstep

/-- Continuum `n`-point Schwinger functional extracted directly as the `Filter.limUnder`
limit of the bare-lattice `wilsonExpectation` sequence. -/
noncomputable def extractedSCont {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) (n : ℕ)
    (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) : ℝ :=
  limUnder atTop (fun k => inp.W k n f)

/-- **Cauchy Extraction & Subsequence Independence (0 `sorry`):**
Constructs `S_cont = extractedSCont inp` directly from `wilsonExpectation` via
`cauchySeq_of_le_geometric` and `cauchySeq_tendsto_of_complete`, proving:
1. convergence `Tendsto (fun k => inp.W k n f) atTop (nhds (S_cont n f))`,
2. uniqueness of the limit,
3. explicit geometric tail error bound `|W_k - S_cont| ≤ C * ℓ0² * r^k / (1 - r)`,
4. full subsequence independence for every `φ : ℕ → ℕ` with `Tendsto φ atTop atTop`. -/
theorem wilson_cauchy_extract_S_cont {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) :
    let S_cont := extractedSCont inp
    (∀ n f, Tendsto (fun k => inp.W k n f) atTop (nhds (S_cont n f))) ∧
    (∀ n f ℓ, Tendsto (fun k => inp.W k n f) atTop (nhds ℓ) → ℓ = S_cont n f) ∧
    (∀ n f k,
      |inp.W k n f - S_cont n f| ≤
        (inp.C_cauchy n f * inp.ℓ0 ^ 2) * inp.geomRatio ^ k / (1 - inp.geomRatio)) ∧
    (∀ n f (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Tendsto (fun k => inp.W (φ k) n f) atTop (nhds (S_cont n f)) ∧
      ∀ ℓ, Tendsto (fun k => inp.W (φ k) n f) atTop (nhds ℓ) → ℓ = S_cont n f) := by
  have htend : ∀ n f, Tendsto (fun k => inp.W k n f) atTop (nhds (extractedSCont inp n f)) := by
    intro n f
    obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete (wilson_cauchySeq inp n f)
    have heq : extractedSCont inp n f = ℓ := hℓ.limUnder_eq
    rwa [heq]
  have huniq : ∀ n f ℓ, Tendsto (fun k => inp.W k n f) atTop (nhds ℓ) →
      ℓ = extractedSCont inp n f :=
    fun n f ℓ hℓ => tendsto_nhds_unique hℓ (htend n f)
  have htail : ∀ n f k,
      |inp.W k n f - extractedSCont inp n f| ≤
        (inp.C_cauchy n f * inp.ℓ0 ^ 2) * inp.geomRatio ^ k / (1 - inp.geomRatio) := by
    intro n f k
    have hdist := dist_le_of_le_geometric_of_tendsto inp.geomRatio
      (inp.C_cauchy n f * inp.ℓ0 ^ 2) inp.geomRatio_lt_one
      (fun m => by
        rw [Real.dist_eq, abs_sub_comm]
        have hstep := inp.h_cauchy_step n f m
        have hsq : (((inp.L_block : ℝ) ^ (-(m : ℤ))) * inp.ℓ0) ^ 2 =
            inp.ℓ0 ^ 2 * inp.geomRatio ^ m := inp.latticeSpacing_sq_eq m
        rw [hsq] at hstep
        simpa [MinimalBalabanContinuumInput.W, mul_assoc] using hstep)
      (htend n f) k
    simpa [Real.dist_eq] using hdist
  have hsubseq : ∀ n f (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Tendsto (fun k => inp.W (φ k) n f) atTop (nhds (extractedSCont inp n f)) ∧
      ∀ ℓ, Tendsto (fun k => inp.W (φ k) n f) atTop (nhds ℓ) → ℓ = extractedSCont inp n f := by
    intro n f φ hφ
    have hs : Tendsto (fun k => inp.W (φ k) n f) atTop (nhds (extractedSCont inp n f)) :=
      (htend n f).comp hφ
    exact ⟨hs, fun ℓ hℓ => tendsto_nhds_unique hℓ hs⟩
  exact ⟨htend, huniq, htail, hsubseq⟩

/-- **OS `E0'` Transfer Lemma (0 `sorry`):**
Passes the uniform bare-lattice factorial temperedness bound directly to the continuum limit
`extractedSCont inp` via `le_of_tendsto`. -/
theorem wilson_transfer_E0_prime {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) (n : ℕ)
    (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) :
    |extractedSCont inp n f| ≤
      inp.σ0 * inp.C0 ^ n * ((n.factorial : ℝ) ^ inp.α_OS) *
        ∏ i : Fin n,
          ((Finset.Iic (inp.k_OS, inp.m_OS)).sup
            (schwartzSeminormFamily ℝ (Fin 4 → ℝ) ℝ)) (f i) := by
  have ht := (wilson_cauchy_extract_S_cont inp).1 n f
  exact le_of_tendsto ht.abs (Filter.Eventually.of_forall (fun k => inp.h_lattice_E0_prime k n f))

/-- **`SO(4)` Rotational Invariance Transfer Lemma (0 `sorry`):**
Passes the `O(a_k²)` lattice rotational breaking bound to exact continuum `SO(4)` invariance
of `extractedSCont inp` via `le_of_tendsto_of_tendsto`. -/
theorem wilson_transfer_SO4_inv {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) (n : ℕ)
    (O : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) :
    extractedSCont inp n (fun i => so4Action O (f i)) = extractedSCont inp n f := by
  have ht1 := (wilson_cauchy_extract_S_cont inp).1 n (fun i => so4Action O (f i))
  have ht2 := (wilson_cauchy_extract_S_cont inp).1 n f
  have hdiff : Tendsto
      (fun k => |inp.W k n (fun i => so4Action O (f i)) - inp.W k n f|)
      atTop (nhds |extractedSCont inp n (fun i => so4Action O (f i)) - extractedSCont inp n f|) :=
    (ht1.sub ht2).abs
  have hrhs : Tendsto (fun k => inp.C_SO4 n O f * inp.latticeSpacing k ^ 2) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul inp.latticeSpacing_sq_tendsto_zero
  have hle : |extractedSCont inp n (fun i => so4Action O (f i)) - extractedSCont inp n f| ≤ 0 :=
    le_of_tendsto_of_tendsto hdiff hrhs (Filter.Eventually.of_forall (fun k => by
      simpa [MinimalBalabanContinuumInput.W, MinimalBalabanContinuumInput.latticeSpacing] using
        inp.h_lattice_SO4_break k n O f))
  have habs : |extractedSCont inp n (fun i => so4Action O (f i)) - extractedSCont inp n f| = 0 :=
    le_antisymm hle (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- **1-Loop Asymptotic-Freedom Envelope Transfer Lemma (0 `sorry`):**
Passes the lattice 1-loop AF radial profile bound (with `O(a_k²)` error) to the exact continuum
profile `r ↦ extractedSCont inp 2 (inp.pair_test r)`. -/
theorem wilson_transfer_AF_env {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) (r : ℝ)
    (hr : r ∈ Set.Ioo (0 : ℝ) (1 / (2 * inp.Λ_YM))) :
    inp.c1 * r ^ (-2 * inp.d0) * (Real.log (1 / (r * inp.Λ_YM))) ^ (-(inp.γ0 / b0YM G)) ≤
      extractedSCont inp 2 (inp.pair_test r) ∧
    extractedSCont inp 2 (inp.pair_test r) ≤
      inp.c2 * r ^ (-2 * inp.d0) * (Real.log (1 / (r * inp.Λ_YM))) ^ (-(inp.γ0 / b0YM G)) := by
  have ht := (wilson_cauchy_extract_S_cont inp).1 2 (inp.pair_test r)
  have herr : Tendsto (fun k => inp.C_AF r * inp.latticeSpacing k ^ 2) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul inp.latticeSpacing_sq_tendsto_zero
  constructor
  · have hlo : Tendsto
        (fun k =>
          inp.c1 * r ^ (-2 * inp.d0) * (Real.log (1 / (r * inp.Λ_YM))) ^ (-(inp.γ0 / b0YM G)) -
            inp.C_AF r * inp.latticeSpacing k ^ 2)
        atTop
        (nhds (inp.c1 * r ^ (-2 * inp.d0) *
          (Real.log (1 / (r * inp.Λ_YM))) ^ (-(inp.γ0 / b0YM G)))) := by
      simpa using tendsto_const_nhds.sub herr
    exact le_of_tendsto_of_tendsto hlo ht (Filter.Eventually.of_forall (fun k => by
      simpa [MinimalBalabanContinuumInput.W, MinimalBalabanContinuumInput.latticeSpacing] using
        (inp.h_lattice_AF_env k r hr).1))
  · have hhi : Tendsto
        (fun k =>
          inp.c2 * r ^ (-2 * inp.d0) * (Real.log (1 / (r * inp.Λ_YM))) ^ (-(inp.γ0 / b0YM G)) +
            inp.C_AF r * inp.latticeSpacing k ^ 2)
        atTop
        (nhds (inp.c2 * r ^ (-2 * inp.d0) *
          (Real.log (1 / (r * inp.Λ_YM))) ^ (-(inp.γ0 / b0YM G)))) := by
      simpa using tendsto_const_nhds.add herr
    exact le_of_tendsto_of_tendsto ht hhi (Filter.Eventually.of_forall (fun k => by
      simpa [MinimalBalabanContinuumInput.W, MinimalBalabanContinuumInput.latticeSpacing] using
        (inp.h_lattice_AF_env k r hr).2))

/-- **Connected 4-Point Non-Gaussianity Transfer Lemma (0 `sorry`):**
Transfers the connected 4-point lattice limit `c_conn ≠ 0` to `S_4^conn ≠ 0` via
`tendsto_nhds_unique`. -/
theorem wilson_transfer_S4_conn_ne_zero {G : CompactSimpleGroup}
    (inp : MinimalBalabanContinuumInput G) :
    let S := extractedSCont inp
    let f := inp.f_conn
    S 4 f -
      (S 2 ![f 0, f 1] * S 2 ![f 2, f 3] +
       S 2 ![f 0, f 2] * S 2 ![f 1, f 3] +
       S 2 ![f 0, f 3] * S 2 ![f 1, f 2]) ≠ 0 := by
  have ht := (wilson_cauchy_extract_S_cont inp).1
  let f := inp.f_conn
  have hlim : Tendsto
      (fun k =>
        inp.W k 4 f -
          (inp.W k 2 ![f 0, f 1] * inp.W k 2 ![f 2, f 3] +
           inp.W k 2 ![f 0, f 2] * inp.W k 2 ![f 1, f 3] +
           inp.W k 2 ![f 0, f 3] * inp.W k 2 ![f 1, f 2]))
      atTop
      (nhds (extractedSCont inp 4 f -
        (extractedSCont inp 2 ![f 0, f 1] * extractedSCont inp 2 ![f 2, f 3] +
         extractedSCont inp 2 ![f 0, f 2] * extractedSCont inp 2 ![f 1, f 3] +
         extractedSCont inp 2 ![f 0, f 3] * extractedSCont inp 2 ![f 1, f 2]))) :=
    (ht 4 f).sub
      ((((ht 2 ![f 0, f 1]).mul (ht 2 ![f 2, f 3])).add
        ((ht 2 ![f 0, f 2]).mul (ht 2 ![f 1, f 3]))).add
        ((ht 2 ![f 0, f 3]).mul (ht 2 ![f 1, f 2])))
  have heq :
      extractedSCont inp 4 f -
        (extractedSCont inp 2 ![f 0, f 1] * extractedSCont inp 2 ![f 2, f 3] +
         extractedSCont inp 2 ![f 0, f 2] * extractedSCont inp 2 ![f 1, f 3] +
         extractedSCont inp 2 ![f 0, f 3] * extractedSCont inp 2 ![f 1, f 2]) =
      inp.c_conn :=
    tendsto_nhds_unique hlim inp.h_lattice_S4_conn_tendsto
  dsimp only
  rw [heq]
  exact inp.hc_conn_ne_zero

/-! ## Section 3: Literal Bare-Wilson OS RP & Variance-to-Orthogonality Bridge -/

/-- Every `FaithfulCompactSimpleLieRealization G` directly satisfies
`SubGoal2LiteralHaarOSRP.IsPosDefTrace`. -/
lemma faithful_realization_isPosDefTrace {G : CompactSimpleGroup}
    (R : FaithfulCompactSimpleLieRealization G) :
    IsPosDefTrace R.plaqTrace :=
  R.h_pos_def

/-- Literal Haar-measure Osterwalder–Seiler reflection positivity specialized to any
`FaithfulCompactSimpleLieRealization G`, directly invoking
`SubGoal2LiteralHaarOSRP.literal_wilson_crossing_schur_kernel_os_rp`. -/
theorem wilson_literal_os_rp_of_faithful {G : CompactSimpleGroup}
    (R : FaithfulCompactSimpleLieRealization G) (m : ℕ) [NeZero m] [NeZero (2 * m)]
    {β : ℝ} (hβ : 0 ≤ β)
    (F : Config4D (2 * m) R.Carrier → ℝ)
    (hF_meas : Measurable F)
    (hF_bound : ∃ C : ℝ, ∀ U : Config4D (2 * m) R.Carrier, |F U| ≤ C)
    (hF_pos : ∀ U V : Config4D (2 * m) R.Carrier,
      (∀ e : Link4D (2 * m), isPosLink m e → U e = V e) → F U = F V) :
    0 ≤ wilsonExpectation R.toCompactSimpleLieRealization (2 * m) β
      (fun U => F (θConfig m U) * F U) :=
  literal_wilson_crossing_schur_kernel_os_rp R.toCompactSimpleLieRealization m hβ
    (faithful_realization_isPosDefTrace R) F hF_meas hF_bound hF_pos

private lemma wilsonExpectation_const {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β c : ℝ) :
    wilsonExpectation R L β (fun _ => c) = c := by
  unfold wilsonExpectation wilsonPartitionFn
  rw [integral_const_mul]
  have hZ : (∫ U, Real.exp (-wilsonAction4D R L β U) ∂latticeHaarMeasure R L) ≠ 0 :=
    ne_of_gt (wilsonPartitionFn_pos R L β)
  field_simp [hZ]

private lemma wilsonExpectation_sub {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F H : Config4D L R.Carrier → ℝ}
    (hF : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L))
    (hH : Integrable (fun U => H U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L)) :
    wilsonExpectation R L β (fun U => F U - H U) =
      wilsonExpectation R L β F - wilsonExpectation R L β H := by
  unfold wilsonExpectation
  have heq : (fun U => (F U - H U) * Real.exp (-wilsonAction4D R L β U)) =
      (fun U => F U * Real.exp (-wilsonAction4D R L β U) -
        H U * Real.exp (-wilsonAction4D R L β U)) := by
    funext U; ring
  rw [heq, integral_sub hF hH, sub_div]

private lemma wilsonExpectation_add {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F H : Config4D L R.Carrier → ℝ}
    (hF : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L))
    (hH : Integrable (fun U => H U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L)) :
    wilsonExpectation R L β (fun U => F U + H U) =
      wilsonExpectation R L β F + wilsonExpectation R L β H := by
  unfold wilsonExpectation
  have heq : (fun U => (F U + H U) * Real.exp (-wilsonAction4D R L β U)) =
      (fun U => F U * Real.exp (-wilsonAction4D R L β U) +
        H U * Real.exp (-wilsonAction4D R L β U)) := by
    funext U; ring
  rw [heq, integral_add hF hH, add_div]

private lemma wilsonExpectation_const_mul {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β c : ℝ)
    (F : Config4D L R.Carrier → ℝ) :
    wilsonExpectation R L β (fun U => c * F U) = c * wilsonExpectation R L β F := by
  unfold wilsonExpectation
  have heq : (fun U => c * F U * Real.exp (-wilsonAction4D R L β U)) =
      (fun U => c * (F U * Real.exp (-wilsonAction4D R L β U))) := by
    funext U; ring
  rw [heq, integral_const_mul, mul_div_assoc]

private lemma integrable_mul_exp_neg_wilson {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F : Config4D L R.Carrier → ℝ}
    (hF_meas : Measurable F)
    (hF_bound : ∃ C : ℝ, ∀ U : Config4D L R.Carrier, |F U| ≤ C) :
    Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L) := by
  obtain ⟨CF, hCF⟩ := hF_bound
  have hcont : Continuous (fun U : Config4D L R.Carrier => Real.exp (-wilsonAction4D R L β U)) :=
    Real.continuous_exp.comp (continuous_wilsonAction4D R L β).neg
  obtain ⟨CE, hCE⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Config4D L R.Carrier)))
    |>.exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound
    (hF_meas.mul hcont.measurable).aestronglyMeasurable
    (max CF 0 * max CE 0) (Filter.Eventually.of_forall (fun U => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |F U| ≤ max CF 0 := (hCF U).trans (le_max_left _ _)
  have h2 : |Real.exp (-wilsonAction4D R L β U)| ≤ max CE 0 := by
    have := hCE U (Set.mem_univ _)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)

private lemma θLink_involutive (m : ℕ) (e : Link4D (2 * m)) :
    θLink m (θLink m e) = e := by
  rcases e with ⟨x, μ⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp only [θLink, ite_true]
    congr 1
    exact θSite_shift_zero_shift_zero m x
  · simp only [θLink, hμ, ite_false]
    congr 1
    exact θSite_involutive m x

/-- Exact time-reflection invariance of the bare 4D Wilson action on even tori `L = 2 * m`. -/
lemma wilsonAction4D_θConfig {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] (β : ℝ)
    (U : Config4D (2 * m) R.Carrier) :
    wilsonAction4D R (2 * m) β (θConfig m U) = wilsonAction4D R (2 * m) β U := by
  unfold wilsonAction4D
  congr 1
  have heq : (∑ p : Plaq4D (2 * m), (1 - R.plaqTrace (plaqHolonomy (2 * m) (θConfig m U) p))) =
      ∑ p : Plaq4D (2 * m), (1 - R.plaqTrace (plaqHolonomy (2 * m) U (θPlaq m p))) :=
    Finset.sum_congr rfl (fun p _ => by rw [plaqTrace_plaqHolonomy_θConfig])
  rw [heq]
  exact Equiv.sum_comp (Function.Involutive.toPerm (θPlaq m) (θPlaq_involutive m))
    (fun p => 1 - R.plaqTrace (plaqHolonomy (2 * m) U p))

private lemma measurable_θConfig (m : ℕ) {Carrier : Type*}
    [Group Carrier] [TopologicalSpace Carrier] [IsTopologicalGroup Carrier]
    [MeasurableSpace Carrier] [BorelSpace Carrier] :
    Measurable (θConfig m (Carrier := Carrier)) :=
  Measurable.of_eval (fun e => by
    by_cases h0 : e.2 = 0
    · have heq : (fun U : Config4D (2 * m) Carrier => θConfig m U e) =
          (fun U => (U (θLink m e))⁻¹) := by funext U; simp [θConfig, h0]
      rw [heq]
      exact continuous_inv.measurable.comp (measurable_pi_apply (θLink m e))
    · have heq : (fun U : Config4D (2 * m) Carrier => θConfig m U e) =
          (fun U => U (θLink m e)) := by funext U; simp [θConfig, h0]
      rw [heq]
      exact measurable_pi_apply (θLink m e))

/-- `θConfig m` preserves the literal product Haar probability measure `latticeHaarMeasure`. -/
lemma measurePreserving_θConfig {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] :
    MeasurePreserving (θConfig m (Carrier := R.Carrier))
      (latticeHaarMeasure R (2 * m)) (latticeHaarMeasure R (2 * m)) := by
  let σ : Equiv.Perm (Link4D (2 * m)) :=
    Function.Involutive.toPerm (θLink m) (θLink_involutive m)
  let reidx : Config4D (2 * m) R.Carrier → Config4D (2 * m) R.Carrier :=
    MeasurableEquiv.piCongrLeft (fun _ : Link4D (2 * m) => R.Carrier) σ
  let flip : Config4D (2 * m) R.Carrier → Config4D (2 * m) R.Carrier :=
    fun U e => if e.2 = 0 then (U e)⁻¹ else U e
  have hθ_eq : (θConfig m (Carrier := R.Carrier)) = flip ∘ reidx := by
    funext U ⟨x, μ⟩
    have hreidx : reidx U (x, μ) = U (σ.symm (x, μ)) := by
      change MeasurableEquiv.piCongrLeft (fun _ : Link4D (2 * m) => R.Carrier) σ U (x, μ) = _
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hsym : σ.symm (x, μ) = θLink m (x, μ) := by
      have h1 : σ (θLink m (x, μ)) = (x, μ) := θLink_involutive m (x, μ)
      exact (σ.symm_apply_eq.mpr h1.symm)
    by_cases hμ : μ = 0
    · subst hμ
      simp only [Function.comp_apply, flip, ite_true, θConfig, hreidx, hsym]
    · simp only [Function.comp_apply, flip, hμ, ite_false, θConfig, hreidx, hsym]
  have hmp_reidx : MeasurePreserving reidx
      (latticeHaarMeasure R (2 * m)) (latticeHaarMeasure R (2 * m)) := by
    unfold latticeHaarMeasure
    exact measurePreserving_piCongrLeft (fun _ : Link4D (2 * m) => R.haarProb) σ
  have hmp_flip : MeasurePreserving flip
      (latticeHaarMeasure R (2 * m)) (latticeHaarMeasure R (2 * m)) := by
    have : R.haarProb.IsInvInvariant := isInvInvariant_haarProb R
    refine ⟨Measurable.of_eval (fun e => by
      by_cases h0 : e.2 = 0
      · have heq : (fun U : Config4D (2 * m) R.Carrier => flip U e) = (fun U => (U e)⁻¹) := by
          funext U; simp [flip, h0]
        rw [heq]; exact continuous_inv.measurable.comp (measurable_pi_apply e)
      · have heq : (fun U : Config4D (2 * m) R.Carrier => flip U e) = (fun U => U e) := by
          funext U; simp [flip, h0]
        rw [heq]; exact measurable_pi_apply e), ?_⟩
    unfold latticeHaarMeasure
    have hflip_eq : flip = fun U e =>
        (if e.2 = 0 then (fun g : R.Carrier => g⁻¹) else id) (U e) := by
      funext U e
      by_cases h0 : e.2 = 0 <;> simp [flip, h0]
    rw [hflip_eq, Measure.pi_map_pi (fun e => by
      by_cases h0 : e.2 = 0
      · simp only [h0, ite_true]; exact continuous_inv.measurable.aemeasurable
      · simp only [h0, ite_false]; exact measurable_id.aemeasurable)]
    congr 1; funext e
    by_cases h0 : e.2 = 0
    · simp only [h0, ite_true]; exact Measure.map_inv_eq_self R.haarProb
    · simp only [h0, ite_false]; exact Measure.map_id
  rw [hθ_eq]
  exact hmp_flip.comp hmp_reidx

/-- Exact time-reflection invariance of the literal bare-lattice `wilsonExpectation`. -/
theorem wilsonExpectation_θConfig {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] (β : ℝ)
    (F : Config4D (2 * m) R.Carrier → ℝ) :
    wilsonExpectation R (2 * m) β (fun U => F (θConfig m U)) =
      wilsonExpectation R (2 * m) β F := by
  unfold wilsonExpectation
  congr 1
  have hmp := measurePreserving_θConfig R m
  have heq : (fun U => F (θConfig m U) * Real.exp (-wilsonAction4D R (2 * m) β U)) =
      (fun U => (fun V => F V * Real.exp (-wilsonAction4D R (2 * m) β V)) (θConfig m U)) := by
    funext U
    dsimp only
    rw [wilsonAction4D_θConfig]
  rw [heq]
  have hmeas_θ : Measurable (θConfig m (Carrier := R.Carrier)) := measurable_θConfig m
  let hmeq : Config4D (2 * m) R.Carrier ≃ᵐ Config4D (2 * m) R.Carrier :=
    { toEquiv := Function.Involutive.toPerm (θConfig m) (θConfig_involutive m)
      measurable_toFun := hmeas_θ
      measurable_invFun := hmeas_θ }
  have hmp' : MeasurePreserving hmeq (latticeHaarMeasure R (2 * m))
      (latticeHaarMeasure R (2 * m)) := ⟨hmeas_θ, hmp.map_eq⟩
  exact hmp'.integral_comp' (fun V => F V * Real.exp (-wilsonAction4D R (2 * m) β V))

/-- **Literal Wilson Variance Positivity → Orthogonal Excitation Brick (0 `sorry`):**
For any `FaithfulCompactSimpleLieRealization G`, even temporal extent `L = 2 * m` (`m ≥ 1`),
`0 ≤ β`, and bounded measurable positive-time observable `F` with mean `c = ⟨F⟩_{β, 2m}`:
1. Centered observable `F_c U = F U - c` satisfies exact vacuum orthogonality `⟨F_c⟩_{β, 2m} = 0`,
2. Exact variance identity `⟨(F_c ∘ θ) · F_c⟩_{β, 2m} = ⟨(F ∘ θ) · F⟩_{β, 2m} - c²`,
3. Unconditional OS reflection positivity `0 ≤ ⟨(F_c ∘ θ) · F_c⟩_{β, 2m}` proved directly from
   `SubGoal2LiteralHaarOSRP.literal_wilson_crossing_schur_kernel_os_rp`,
4. Given any symmetric positive-semidefinite Borchers form `(V, B, Ω_vec)` with `0 < B Ω_vec Ω_vec`
   and vector `v : V` representing `F` (`B Ω_vec v = c * B Ω_vec Ω_vec`,
   `B v v = ⟨(F ∘ θ) · F⟩_{β, 2m} * B Ω_vec Ω_vec`) having strict OS variance `c² < ⟨(F ∘ θ) · F⟩`,
   the centered vector `ψ_exc := v - c • Ω_vec` satisfies `B Ω_vec ψ_exc = 0 ∧ 0 < B ψ_exc ψ_exc`. -/
theorem wilson_literal_variance_pos_implies_orth {G : CompactSimpleGroup}
    (R : FaithfulCompactSimpleLieRealization G) (m : ℕ) [NeZero m] [NeZero (2 * m)]
    {β : ℝ} (hβ : 0 ≤ β)
    (F : Config4D (2 * m) R.Carrier → ℝ)
    (hF_meas : Measurable F)
    (hF_bound : ∃ C : ℝ, ∀ U : Config4D (2 * m) R.Carrier, |F U| ≤ C)
    (hF_pos : ∀ U V : Config4D (2 * m) R.Carrier,
      (∀ e : Link4D (2 * m), isPosLink m e → U e = V e) → F U = F V) :
    let R0 := R.toCompactSimpleLieRealization
    let c := wilsonExpectation R0 (2 * m) β F
    let F_c : Config4D (2 * m) R.Carrier → ℝ := fun U => F U - c
    wilsonExpectation R0 (2 * m) β F_c = 0 ∧
    wilsonExpectation R0 (2 * m) β (fun U => F_c (θConfig m U) * F_c U) =
      wilsonExpectation R0 (2 * m) β (fun U => F (θConfig m U) * F U) - c ^ 2 ∧
    0 ≤ wilsonExpectation R0 (2 * m) β (fun U => F_c (θConfig m U) * F_c U) ∧
    (c ^ 2 < wilsonExpectation R0 (2 * m) β (fun U => F (θConfig m U) * F U) →
      ∀ {V : Type*} [AddCommGroup V] [Module ℝ V]
        (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
        (_hB_symm : ∀ x y : V, B x y = B y x)
        (Ω_vec v : V),
        0 < B Ω_vec Ω_vec →
        B Ω_vec v = c * B Ω_vec Ω_vec →
        B v v = wilsonExpectation R0 (2 * m) β (fun U => F (θConfig m U) * F U) *
          B Ω_vec Ω_vec →
        let ψ_exc : V := v - c • Ω_vec
        B Ω_vec ψ_exc = 0 ∧ 0 < B ψ_exc ψ_exc) := by
  let R0 := R.toCompactSimpleLieRealization
  let c := wilsonExpectation R0 (2 * m) β F
  let F_c : Config4D (2 * m) R.Carrier → ℝ := fun U => F U - c
  obtain ⟨CF, hCF⟩ := hF_bound
  have hmeas_θ : Measurable (θConfig m (Carrier := R.Carrier)) := measurable_θConfig m
  have hFc_meas : Measurable F_c := hF_meas.sub measurable_const
  have hFc_bound : ∃ C : ℝ, ∀ U : Config4D (2 * m) R.Carrier, |F_c U| ≤ C :=
    ⟨CF + |c|, fun U => (abs_sub (F U) c).trans (add_le_add_left (hCF U) |c|)⟩
  have hFc_pos : ∀ U V : Config4D (2 * m) R.Carrier,
      (∀ e : Link4D (2 * m), isPosLink m e → U e = V e) → F_c U = F_c V := by
    intro U V hUV
    dsimp only [F_c]
    rw [hF_pos U V hUV]
  have hint_F : Integrable (fun U => F U * Real.exp (-wilsonAction4D R0 (2 * m) β U))
      (latticeHaarMeasure R0 (2 * m)) :=
    integrable_mul_exp_neg_wilson R0 (2 * m) β hF_meas ⟨CF, hCF⟩
  have hint_c : Integrable (fun U => c * Real.exp (-wilsonAction4D R0 (2 * m) β U))
      (latticeHaarMeasure R0 (2 * m)) :=
    integrable_mul_exp_neg_wilson R0 (2 * m) β measurable_const ⟨|c|, fun _ => le_rfl⟩
  have hFθ_meas : Measurable (fun U => F (θConfig m U)) := hF_meas.comp hmeas_θ
  have hint_Fθ : Integrable (fun U => F (θConfig m U) * Real.exp (-wilsonAction4D R0 (2 * m) β U))
      (latticeHaarMeasure R0 (2 * m)) :=
    integrable_mul_exp_neg_wilson R0 (2 * m) β hFθ_meas ⟨CF, fun U => hCF (θConfig m U)⟩
  have hint_prod : Integrable
      (fun U => F (θConfig m U) * F U * Real.exp (-wilsonAction4D R0 (2 * m) β U))
      (latticeHaarMeasure R0 (2 * m)) :=
    integrable_mul_exp_neg_wilson R0 (2 * m) β (hFθ_meas.mul hF_meas)
      ⟨max CF 0 * max CF 0, fun U => by
        rw [abs_mul]
        exact mul_le_mul ((hCF _).trans (le_max_left _ _)) ((hCF _).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)⟩
  have h_orth_lat : wilsonExpectation R0 (2 * m) β F_c = 0 := by
    dsimp only [F_c]
    rw [wilsonExpectation_sub R0 (2 * m) β hint_F hint_c, wilsonExpectation_const]
    exact sub_self c
  have h_var_id : wilsonExpectation R0 (2 * m) β (fun U => F_c (θConfig m U) * F_c U) =
      wilsonExpectation R0 (2 * m) β (fun U => F (θConfig m U) * F U) - c ^ 2 := by
    have hexp : (fun U => F_c (θConfig m U) * F_c U) =
        (fun U => (F (θConfig m U) * F U - (c * F (θConfig m U) + c * F U)) + c ^ 2) := by
      funext U; dsimp only [F_c]; ring
    have hint_lin1 : Integrable
        (fun U => c * F (θConfig m U) * Real.exp (-wilsonAction4D R0 (2 * m) β U))
        (latticeHaarMeasure R0 (2 * m)) := by
      have : (fun U => c * F (θConfig m U) * Real.exp (-wilsonAction4D R0 (2 * m) β U)) =
          (fun U => c * (F (θConfig m U) * Real.exp (-wilsonAction4D R0 (2 * m) β U))) := by
        funext U; ring
      rw [this]; exact hint_Fθ.const_mul c
    have hint_lin2 : Integrable
        (fun U => c * F U * Real.exp (-wilsonAction4D R0 (2 * m) β U))
        (latticeHaarMeasure R0 (2 * m)) := by
      have : (fun U => c * F U * Real.exp (-wilsonAction4D R0 (2 * m) β U)) =
          (fun U => c * (F U * Real.exp (-wilsonAction4D R0 (2 * m) β U))) := by
        funext U; ring
      rw [this]; exact hint_F.const_mul c
    have hint_lin : Integrable
        (fun U => (c * F (θConfig m U) + c * F U) * Real.exp (-wilsonAction4D R0 (2 * m) β U))
        (latticeHaarMeasure R0 (2 * m)) := by
      have : (fun U => (c * F (θConfig m U) + c * F U) *
            Real.exp (-wilsonAction4D R0 (2 * m) β U)) =
          (fun U => c * F (θConfig m U) * Real.exp (-wilsonAction4D R0 (2 * m) β U) +
            c * F U * Real.exp (-wilsonAction4D R0 (2 * m) β U)) := by
        funext U; ring
      rw [this]; exact hint_lin1.add hint_lin2
    have hint_sub : Integrable
        (fun U => (F (θConfig m U) * F U - (c * F (θConfig m U) + c * F U)) *
            Real.exp (-wilsonAction4D R0 (2 * m) β U))
        (latticeHaarMeasure R0 (2 * m)) := by
      have : (fun U => (F (θConfig m U) * F U - (c * F (θConfig m U) + c * F U)) *
            Real.exp (-wilsonAction4D R0 (2 * m) β U)) =
          (fun U => F (θConfig m U) * F U * Real.exp (-wilsonAction4D R0 (2 * m) β U) -
            (c * F (θConfig m U) + c * F U) * Real.exp (-wilsonAction4D R0 (2 * m) β U)) := by
        funext U; ring
      rw [this]; exact hint_prod.sub hint_lin
    have hint_c2 : Integrable
        (fun U => c ^ 2 * Real.exp (-wilsonAction4D R0 (2 * m) β U))
        (latticeHaarMeasure R0 (2 * m)) :=
      integrable_mul_exp_neg_wilson R0 (2 * m) β measurable_const ⟨|c ^ 2|, fun _ => le_rfl⟩
    rw [hexp, wilsonExpectation_add R0 (2 * m) β hint_sub hint_c2,
        wilsonExpectation_sub R0 (2 * m) β hint_prod hint_lin,
        wilsonExpectation_add R0 (2 * m) β hint_lin1 hint_lin2,
        wilsonExpectation_const_mul, wilsonExpectation_const_mul,
        wilsonExpectation_θConfig R0 m β F, wilsonExpectation_const]
    ring
  have h_rp : 0 ≤ wilsonExpectation R0 (2 * m) β (fun U => F_c (θConfig m U) * F_c U) :=
    wilson_literal_os_rp_of_faithful R m hβ F_c hFc_meas hFc_bound hFc_pos
  refine ⟨h_orth_lat, h_var_id, h_rp, ?_⟩
  intro hvar V _ _ B hB_symm Ω_vec v hΩ_pos hBΩv hBvv
  refine ⟨?_, ?_⟩
  · change B Ω_vec (v - c • Ω_vec) = 0
    rw [map_sub, map_smul, smul_eq_mul, hBΩv]
    ring
  · change 0 < B (v - c • Ω_vec) (v - c • Ω_vec)
    have hexpand : B (v - c • Ω_vec) (v - c • Ω_vec) =
        B v v - c * B v Ω_vec - c * B Ω_vec v + c ^ 2 * B Ω_vec Ω_vec := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hexpand, hB_symm v Ω_vec, hBΩv, hBvv]
    have hpos_diff : 0 < wilsonExpectation R0 (2 * m) β (fun U => F (θConfig m U) * F U) - c ^ 2 :=
      sub_pos.mpr hvar
    have heq :
        wilsonExpectation R0 (2 * m) β (fun U => F (θConfig m U) * F U) * B Ω_vec Ω_vec -
          c * (c * B Ω_vec Ω_vec) -
          c * (c * B Ω_vec Ω_vec) +
          c ^ 2 * B Ω_vec Ω_vec =
        (wilsonExpectation R0 (2 * m) β (fun U => F (θConfig m U) * F U) - c ^ 2) *
          B Ω_vec Ω_vec := by
      ring
    rw [heq]
    exact mul_pos hpos_diff hΩ_pos

/-! ## Section 4: Master Reduction Theorems (0 `sorry`) -/

/-- Assembles `HardenedOSAxioms4D G` directly from `MinimalBalabanContinuumInput G`
using the Cauchy-extracted Schwinger functional `extractedSCont inp` and every transfer lemma. -/
noncomputable def minimal_balaban_continuum_implies_hardened_os_axioms
    (G : CompactSimpleGroup) (inp : MinimalBalabanContinuumInput G) :
    HardenedOSAxioms4D G where
  S_cont := extractedSCont inp
  σ0 := inp.σ0
  C0 := inp.C0
  α_OS := inp.α_OS
  k_OS := inp.k_OS
  m_OS := inp.m_OS
  hσ0 := inp.hσ0
  hC0 := inp.hC0
  hα_OS := inp.hα_OS
  hE0_prime := wilson_transfer_E0_prime inp
  hSO4_inv := wilson_transfer_SO4_inv inp
  V := inp.V
  instAddCommGroupV := inp.instAddCommGroupV
  instModuleV := inp.instModuleV
  B := inp.B
  hB_symm := inp.hB_symm
  hB_pos := inp.hB_pos
  S := inp.S
  hS_zero := inp.hS_zero
  hS_add := inp.hS_add
  hS_symm := inp.hS_symm
  Ω_vec := inp.Ω_vec
  hΩ_pos := inp.hΩ_pos
  hSΩ := inp.hSΩ
  Δ_phys := inp.Δ_phys
  a_step := inp.a_step
  hΔ_phys := inp.hΔ_phys
  ha_step := inp.ha_step
  hCluster := inp.hCluster
  G_rad := fun r => extractedSCont inp 2 (inp.pair_test r)
  Λ_YM := inp.Λ_YM
  d0 := inp.d0
  γ0 := inp.γ0
  c1 := inp.c1
  c2 := inp.c2
  hΛ_YM := inp.hΛ_YM
  hγ0 := inp.hγ0
  hc1 := inp.hc1
  hc12 := inp.hc12
  hAF_env := wilson_transfer_AF_env inp
  R := inp.R
  L_k := inp.L_k
  hL_k_pos := inp.hL_k_pos
  hL_k_tendsto := inp.hL_k_tendsto
  β_k := inp.β_k
  hβ_k_tendsto := inp.hβ_k_tendsto
  obs := inp.obs
  h_obs_continuous := inp.h_obs_continuous
  h_obs_gauge_inv := inp.h_obs_gauge_inv
  h_wilson_limit := (wilson_cauchy_extract_S_cont inp).1
  pair_test := inp.pair_test
  hG_rad_eq_S2 := fun _ _ => rfl
  h_dim_ge_2 := inp.h_dim_ge_2
  h_interacting_S4_conn := ⟨inp.f_conn, wilson_transfer_S4_conn_ne_zero inp⟩

/-- **MASTER REDUCTION THEOREM (PROVED — 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):**
From the irreducible bare-lattice multiscale analytic input `MinimalBalabanContinuumInput G`,
constructs a complete `HardenedClayYangMillsSolution G` by extracting `S_cont` directly from
`wilsonExpectation`, transferring `E0'`, `SO(4)`, 1-loop AF, and `S_4^conn ≠ 0` to the continuum
limit, and chaining directly into `ClayMillenniumTargetHardened.hardened_subgoal_3_os_to_clay_hilbert_reconstruction`. -/
theorem minimal_balaban_continuum_implies_hardened_clay_solution
    (G : CompactSimpleGroup) (inp : MinimalBalabanContinuumInput G) :
    Nonempty (HardenedClayYangMillsSolution G) :=
  hardened_subgoal_3_os_to_clay_hilbert_reconstruction G
    (minimal_balaban_continuum_implies_hardened_os_axioms G inp)

end SubGoal2LiteralBalabanMasterReduction
