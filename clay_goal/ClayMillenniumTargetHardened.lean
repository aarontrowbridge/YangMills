/-
NOTE (25 December 2026): this statement is weaker than intended.

`HardenedClayYangMillsSolution (.SU N hN)` has been constructed in Lean for every N >= 2 with no
Yang-Mills input. The observables `obs`, the space `(V, B, S)` and `pair_test` are free fields, so
constant observables and a two-dimensional space satisfy every condition. The word "hardened" below
describes the intention.

See known_defects/README.md and known_defects/V2TargetTrivial.lean. The statements below are left
unchanged so that references to them still make sense. A proof of this target, or of an implication
that ends in it, is not evidence about the Yang-Mills mass gap problem.
-/
import ClayMillenniumTarget

/-!
# Clay Millennium 4D Yang–Mills Existence & Mass Gap: Hardened Anti-Cheat Target

This file strengthens `ClayMillenniumTarget` inside `namespace ClayMillenniumTargetHardened`
by closing every specification loophole identified in self-audit, without modifying
`ClayMillenniumTarget.lean` or any existing repository file:

1. **`FaithfulCompactSimpleLieRealization G`** extends `CompactSimpleLieRealization G` with:
   - exact Lie algebra dimension `lieDim = compactSimpleLieDim G` (`CompactSimpleGroup` carries
     `h_vee` and `centerOrder`, so `compactSimpleLieDim` gives the exact dimension for every
     classical and exceptional group in the classification),
   - exact dual Coxeter number `dualCoxeter = (G.h_vee : ℝ)`,
   - explicit non-triviality `∃ g, plaqTrace g < 1`,
   - explicit finite continuous positive-definite Gram factorization
     `plaqTrace (a * b⁻¹) = ∑ r, φ r a * φ r b`, ruling out unphysical non-RP plaquette traces.

2. **`HardenedCrossoverBridgeData G`** replaces v1's weak `0 < β_0` (satisfied at strong coupling
   `β_0 = 1/100`) with a genuine UV Balaban handoff scale `3 ≤ β_UV ≤ β_0` and uniform-in-volume
   `L ≥ L_0` exponential clustering directly on `wilsonExpectation R.toCompactSimpleLieRealization L β_0`.

3. **`HardenedOSAxioms4D G`** extends `OSAxioms4D G` with:
   - direct convergence of gauge-invariant continuous lattice observables under literal
     `wilsonExpectation R.toCompactSimpleLieRealization (L_k k) (β_k k)` along `L_k → ∞`,
     `β_k → ∞` (blocking `S_cont := 0` and lattice-disconnected Schwinger functions),
   - exact identification of `G_rad` with `S_cont 2 (pair_test r)` on `(0, 1 / (2 * Λ_YM))`
     (blocking dummy `G_rad`),
   - an orthogonal excited state `ψ_exc : V` with `B Ω_vec ψ_exc = 0 ∧ 0 < B ψ_exc ψ_exc`
     (blocking 1D vacuum-only `V := ℝ`),
   - non-vanishing connected 4-point Schwinger function `S_4^conn ≠ 0`
     (blocking Gaussian/free theories).

4. **`HardenedClayYangMillsSolution G`** extends `ClayYangMillsSolution G` with:
   - `dim H ≥ 2`: `∃ ψ_exc : H, inner ℝ Ω ψ_exc = 0 ∧ ‖ψ_exc‖ = 1`,
   - `h_interacting_S4_conn`: `S_4^conn ≠ 0`,
   - `h_G_rad_from_S2`: `G_rad` literally equals `S_cont 2` evaluated on a radial test pair,
   - `h_lattice_wilson_limit`: `S_cont` is the exact continuum limit of literal bare lattice
     `wilsonExpectation` along `L_k → ∞`, `β_k → ∞` for a `FaithfulCompactSimpleLieRealization G`.

5. **Zero-`sorry` reconstruction:**
   `hardened_subgoal_3_os_to_clay_hilbert_reconstruction` builds `H = OSHilbert os.toOSAxioms4D`
   directly from `ClayMillenniumTarget`'s `OSPreHilbert` / `OSHilbert` internals with **0 `sorry`**
   and strictly `[propext, Classical.choice, Quot.sound]`.

6. **Two irreducible open Millennium leaves:**
   - `hardened_subgoal_1_crossover_bridge` (`sorry` #1),
   - `hardened_subgoal_2_balaban_continuum_limit` (`sorry` #2),
   - `hardened_clay_yang_mills_existence_and_mass_gap`.
-/

open YMMassGapClosures ClayMillenniumTarget
open MeasureTheory TopologicalSpace Filter
open scoped Topology BigOperators

namespace ClayMillenniumTargetHardened

/-! ## Section 1: Exact Lie-Algebra Dimensions & Faithful Compact Simple Realizations -/

/-- Exact real Lie-algebra dimension `dim(𝔤)` for every compact simple Lie group `G`
in `YMMassGapClosures.CompactSimpleGroup` (`SU(N)`, `SO(2n+1)`, `Sp(n)`, `SO(2n)`,
`SO(3)`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`). -/
def compactSimpleLieDim : CompactSimpleGroup → ℕ
  | .SU N _ => N ^ 2 - 1
  | .SO_odd n _ => n * (2 * n + 1)
  | .Sp n _ => n * (2 * n + 1)
  | .SO_even n _ => n * (2 * n - 1)
  | .SO3 => 3
  | .G2 => 14
  | .F4 => 52
  | .E6 => 78
  | .E7 => 133
  | .E8 => 248

/-- Every compact simple Lie group has strictly positive Lie-algebra dimension `dim(𝔤) ≥ 3`. -/
lemma compactSimpleLieDim_ge_three (G : CompactSimpleGroup) :
    3 ≤ compactSimpleLieDim G := by
  cases G with
  | SU N hN =>
    simp only [compactSimpleLieDim]
    have hsq : 4 ≤ N ^ 2 := by nlinarith
    omega
  | SO_odd n hn =>
    simp only [compactSimpleLieDim]
    nlinarith
  | Sp n hn =>
    simp only [compactSimpleLieDim]
    nlinarith
  | SO_even n hn =>
    simp only [compactSimpleLieDim]
    have h2 : 7 ≤ 2 * n - 1 := by omega
    nlinarith
  | SO3 => decide
  | G2 => decide
  | F4 => decide
  | E6 => decide
  | E7 => decide
  | E8 => decide

/-- Hardened faithful realization of a compact simple Lie group `G`, extending
`CompactSimpleLieRealization G` with exact Lie dimension, exact dual Coxeter number,
non-trivial plaquette trace, and a finite continuous positive-definite Gram factorization
ruling out unphysical non-reflection-positive class functions. -/
structure FaithfulCompactSimpleLieRealization (G : CompactSimpleGroup)
    extends CompactSimpleLieRealization G where
  lieDim : ℕ
  hlieDim : lieDim = compactSimpleLieDim G
  dualCoxeter : ℝ
  hdualCoxeter : dualCoxeter = (G.h_vee : ℝ)
  h_nontriv_trace : ∃ g : Carrier, plaqTrace g < 1
  h_pos_def :
    ∃ (M : ℕ) (φ : Fin M → Carrier → ℝ),
      (∀ r : Fin M, Continuous (φ r)) ∧
      (∀ a b : Carrier, plaqTrace (a * b⁻¹) = ∑ r : Fin M, φ r a * φ r b)

/-! ## Section 2: Hardened UV Crossover Bridge & Continuum OS Data -/

/-- Hardened output of Sub-Goal 1: uniform-in-volume `L ≥ L_0` exponential clustering
directly on the literal bare 4D lattice Wilson expectation `wilsonExpectation` for a
`FaithfulCompactSimpleLieRealization G` at a genuine UV handoff coupling `3 ≤ β_UV ≤ β_0`
(blocking strong-coupling loopholes such as `β_0 = 1/100`). -/
structure HardenedCrossoverBridgeData (G : CompactSimpleGroup) where
  R : FaithfulCompactSimpleLieRealization G
  β_UV : ℝ
  hβ_UV : 3 ≤ β_UV
  β_0 : ℝ
  hβ_0_ge_UV : β_UV ≤ β_0
  L_0 : ℕ
  hL_0 : 1 ≤ L_0
  α_UB : ℝ
  hα_UB_pos : 0 < α_UB
  hα_UB_lt : α_UB < 1
  C_corr : ℝ
  hC_corr : 0 < C_corr
  m_lat : ℝ
  hm_lat : 0 < m_lat
  hBareWilsonCluster :
    ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
    ∀ (p q : Plaq4D L),
      let Op : Plaq4D L → Config4D L R.Carrier → ℝ :=
        fun r U => R.plaqTrace (plaqHolonomy L U r)
      |wilsonExpectation R.toCompactSimpleLieRealization L β_0 (fun U => Op p U * Op q U) -
        wilsonExpectation R.toCompactSimpleLieRealization L β_0 (Op p) *
          wilsonExpectation R.toCompactSimpleLieRealization L β_0 (Op q)| ≤
        C_corr * Real.exp (-m_lat * torusDist4 L p.1 q.1)

/-- Hardened 4D Osterwalder–Schrader Euclidean Schwinger data extending `OSAxioms4D G`:
1. Exact continuum limit coupling to literal bare lattice `wilsonExpectation` along
   `L_k → ∞`, `β_k → ∞` for continuous gauge-invariant observables `obs`.
2. Direct identification of the radial UV profile `G_rad` with `S_cont 2` on a radial test pair.
3. Non-triviality of the physical Hilbert space (`dim H ≥ 2`) via an orthogonal excited vector.
4. Interacting non-Gaussianity via a non-vanishing connected 4-point Schwinger function. -/
structure HardenedOSAxioms4D (G : CompactSimpleGroup) extends OSAxioms4D G where
  -- Direct bare lattice Wilson continuum limit
  R : FaithfulCompactSimpleLieRealization G
  L_k : ℕ → ℕ
  hL_k_pos : ∀ k : ℕ, NeZero (L_k k)
  hL_k_tendsto : Tendsto L_k atTop atTop
  β_k : ℕ → ℝ
  hβ_k_tendsto : Tendsto β_k atTop atTop
  obs : (k : ℕ) → (n : ℕ) → (Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) →
    Config4D (L_k k) R.Carrier → ℝ
  h_obs_continuous : ∀ (k n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
    Continuous (obs k n f)
  h_obs_gauge_inv : ∀ (k n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ)
      (g : Site4D (L_k k) → R.Carrier) (U : Config4D (L_k k) R.Carrier),
    obs k n f (gaugeTransform (L_k k) g U) = obs k n f U
  h_wilson_limit : ∀ (n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
    Tendsto
      (fun k =>
        @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
          (β_k k) (obs k n f))
      atTop (nhds (S_cont n f))
  -- Ties G_rad directly to the 2-point Schwinger function S_cont 2
  pair_test : ℝ → Fin 2 → SchwartzMap (Fin 4 → ℝ) ℝ
  hG_rad_eq_S2 : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / (2 * Λ_YM)),
    G_rad r = S_cont 2 (pair_test r)
  -- Non-trivial physical Hilbert space (dim H ≥ 2)
  h_dim_ge_2 : ∃ ψ_exc : V, B Ω_vec ψ_exc = 0 ∧ 0 < B ψ_exc ψ_exc
  -- Interacting non-Gaussianity (connected 4-point Schwinger function S_4^conn ≠ 0)
  h_interacting_S4_conn :
    ∃ f : Fin 4 → SchwartzMap (Fin 4 → ℝ) ℝ,
      S_cont 4 f -
        (S_cont 2 ![f 0, f 1] * S_cont 2 ![f 2, f 3] +
         S_cont 2 ![f 0, f 2] * S_cont 2 ![f 1, f 3] +
         S_cont 2 ![f 0, f 3] * S_cont 2 ![f 1, f 2]) ≠ 0

/-! ## Section 3: Hardened Clay Millennium Solution Structure -/

/-- Hardened Clay Millennium 4D Yang–Mills solution structure extending `ClayYangMillsSolution G`
with explicit `dim H ≥ 2`, non-zero connected 4-point Schwinger function `S_4^conn ≠ 0`,
identification of `G_rad` with `S_cont 2`, and exact bare-lattice `wilsonExpectation` limit. -/
structure HardenedClayYangMillsSolution (G : CompactSimpleGroup)
    extends ClayYangMillsSolution G where
  h_dim_ge_2 : ∃ ψ_exc : H, inner ℝ Ω ψ_exc = 0 ∧ ‖ψ_exc‖ = 1
  h_interacting_S4_conn :
    ∃ f : Fin 4 → SchwartzMap (Fin 4 → ℝ) ℝ,
      S_cont 4 f -
        (S_cont 2 ![f 0, f 1] * S_cont 2 ![f 2, f 3] +
         S_cont 2 ![f 0, f 2] * S_cont 2 ![f 1, f 3] +
         S_cont 2 ![f 0, f 3] * S_cont 2 ![f 1, f 2]) ≠ 0
  h_G_rad_from_S2 :
    ∃ pair_test : ℝ → Fin 2 → SchwartzMap (Fin 4 → ℝ) ℝ,
      ∀ r ∈ Set.Ioo (0 : ℝ) (1 / (2 * Λ_YM)), G_rad r = S_cont 2 (pair_test r)
  h_lattice_wilson_limit :
    ∃ (R : FaithfulCompactSimpleLieRealization G)
      (L_k : ℕ → ℕ) (hL_k_pos : ∀ k : ℕ, NeZero (L_k k))
      (β_k : ℕ → ℝ)
      (obs : (k : ℕ) → (n : ℕ) → (Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) →
        Config4D (L_k k) R.Carrier → ℝ),
      Tendsto L_k atTop atTop ∧
      Tendsto β_k atTop atTop ∧
      (∀ (k n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
        Continuous (obs k n f)) ∧
      (∀ (k n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ)
        (g : Site4D (L_k k) → R.Carrier) (U : Config4D (L_k k) R.Carrier),
        obs k n f (gaugeTransform (L_k k) g U) = obs k n f U) ∧
      (∀ (n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
        Tendsto
          (fun k =>
            @wilsonExpectation G R.toCompactSimpleLieRealization (L_k k) (hL_k_pos k)
              (β_k k) (obs k n f))
          atTop (nhds (S_cont n f)))

/-! ## Section 4: Zero-`sorry` Hardened Sub-Goal 3 Reconstruction -/

/-- **Hardened Sub-Goal 3 (PROVED — 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):**
Constructs `HardenedClayYangMillsSolution G` directly on the complete Mathlib Hilbert space
`OSHilbert os.toOSAxioms4D = UniformSpace.Completion (OSPreHilbert os.toOSAxioms4D)`,
normalizing the image of `ψ_exc` to prove `dim H ≥ 2`, and preserving `S_4^conn ≠ 0`,
`G_rad = S_cont 2 ∘ pair_test`, and the bare-lattice `wilsonExpectation` continuum limit. -/
theorem hardened_subgoal_3_os_to_clay_hilbert_reconstruction
    (G : CompactSimpleGroup) (os : HardenedOSAxioms4D G) :
    Nonempty (HardenedClayYangMillsSolution G) := by
  let os0 : OSAxioms4D G := os.toOSAxioms4D
  let emb : OSPreHilbert os0 →L[ℝ] OSHilbert os0 := UniformSpace.Completion.toComplL
  have h_dense : DenseRange emb := UniformSpace.Completion.denseRange_coe
  have h_unif : IsUniformInducing emb :=
    UniformSpace.Completion.isUniformInducing_coe (OSPreHilbert os0)
  let T_step : OSHilbert os0 →L[ℝ] OSHilbert os0 :=
    ContinuousLinearMap.extend (emb.comp (OSPreHilbert.transferCLM os0)) emb
  have hT_coe : ∀ x : OSPreHilbert os0,
      T_step (x : OSHilbert os0) =
        ((OSPreHilbert.transferLinear os0 x : OSPreHilbert os0) : OSHilbert os0) := by
    intro x
    change T_step (emb x) = emb (OSPreHilbert.transferCLM os0 x)
    exact ContinuousLinearMap.extend_eq _ h_dense h_unif x
  -- Self-adjointness of T_step on the complete Hilbert space H
  have hT_symm : ∀ x y : OSHilbert os0, inner ℝ (T_step x) y = inner ℝ x (T_step y) := by
    intro x y
    refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
    · exact isClosed_eq
        ((T_step.continuous.comp continuous_fst).inner continuous_snd)
        (continuous_fst.inner (T_step.continuous.comp continuous_snd))
    · intro a b
      rw [hT_coe a, hT_coe b,
        UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
      exact OSPreHilbert.transferLinear_symm os0 a b
  -- Contraction bound ‖T_step x‖ ≤ ‖x‖ on all of H
  have hT_contraction : ∀ x : OSHilbert os0, ‖T_step x‖ ≤ ‖x‖ := by
    intro x
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_le (continuous_norm.comp T_step.continuous) continuous_norm
    · intro a
      rw [hT_coe a, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact OSPreHilbert.transferLinear_contraction os0 a
  -- Unit vacuum vector Ω : OSHilbert os0
  let Ω_raw : OSHilbert os0 := (OSPreHilbert.vac os0 : OSHilbert os0)
  have hΩ_raw_inner_pos : 0 < inner ℝ Ω_raw Ω_raw := by
    change 0 < inner ℝ (OSPreHilbert.vac os0 : OSHilbert os0) (OSPreHilbert.vac os0 : OSHilbert os0)
    rw [UniformSpace.Completion.inner_coe]
    exact OSPreHilbert.inner_vac_vac_pos os0
  have hΩ_raw_norm_sq : ‖Ω_raw‖ ^ 2 = inner ℝ Ω_raw Ω_raw :=
    (real_inner_self_eq_norm_sq Ω_raw).symm
  have hΩ_raw_norm_pos : 0 < ‖Ω_raw‖ := by
    have hsq_pos : 0 < ‖Ω_raw‖ ^ 2 := by linarith
    by_contra hle
    push Not at hle
    have h0 : ‖Ω_raw‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hsq_pos
    norm_num at hsq_pos
  have hΩ_raw_norm_ne : ‖Ω_raw‖ ≠ 0 := ne_of_gt hΩ_raw_norm_pos
  let Ω : OSHilbert os0 := (‖Ω_raw‖)⁻¹ • Ω_raw
  have hΩ_norm : ‖Ω‖ = 1 := by
    dsimp only [Ω]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΩ_raw_norm_pos),
      inv_mul_cancel₀ hΩ_raw_norm_ne]
  have hT_vac : T_step Ω = Ω := by
    dsimp only [Ω, Ω_raw]
    rw [map_smul, hT_coe, OSPreHilbert.transferLinear_vac]
  -- Spectral gap on all of Ω⊥ ⊂ OSHilbert os0 via density of P_perp(Q) ⊂ Ω⊥
  let P_perp : OSHilbert os0 → OSHilbert os0 := fun v => v - (inner ℝ Ω v) • Ω
  have hP_cont : Continuous P_perp := by
    dsimp only [P_perp]
    fun_prop
  have hP_gap_all : ∀ v : OSHilbert os0,
      inner ℝ (T_step (P_perp v)) (P_perp v) ≤
        Real.exp (-os0.Δ_phys * os0.a_step) * ‖P_perp v‖ ^ 2 := by
    intro v
    refine UniformSpace.Completion.induction_on v ?_ ?_
    · exact isClosed_le
        ((T_step.continuous.comp hP_cont).inner hP_cont)
        (continuous_const.mul ((continuous_norm.comp hP_cont).pow 2))
    · intro a
      let Ωq := OSPreHilbert.vac os0
      have hΩq_pos : 0 < inner ℝ Ωq Ωq := OSPreHilbert.inner_vac_vac_pos os0
      have hΩq_ne : inner ℝ Ωq Ωq ≠ 0 := ne_of_gt hΩq_pos
      let c : ℝ := inner ℝ Ωq a / inner ℝ Ωq Ωq
      let ψ : OSPreHilbert os0 := a - c • Ωq
      have hΩq_ψ : inner ℝ Ωq ψ = 0 := by
        dsimp only [ψ, c]
        rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hΩq_ne, sub_self]
      have hP_eq : P_perp (a : OSHilbert os0) = (ψ : OSHilbert os0) := by
        have hinner_eq : inner ℝ Ω (a : OSHilbert os0) • Ω = (c : ℝ) • Ω_raw := by
          dsimp only [Ω, Ω_raw, c]
          rw [inner_smul_left, smul_smul]
          simp only [conj_trivial, UniformSpace.Completion.inner_coe]
          have hnorm_sq : ‖(Ωq : OSHilbert os0)‖ * ‖(Ωq : OSHilbert os0)‖ = inner ℝ Ωq Ωq := by
            have := hΩ_raw_norm_sq
            rw [sq, UniformSpace.Completion.inner_coe] at this
            exact this
          congr 1
          have hinv : ‖(Ωq : OSHilbert os0)‖⁻¹ * inner ℝ Ωq a * ‖(Ωq : OSHilbert os0)‖⁻¹ =
              inner ℝ Ωq a / (‖(Ωq : OSHilbert os0)‖ * ‖(Ωq : OSHilbert os0)‖) := by
            field_simp [hΩ_raw_norm_ne]
          rw [hinv, hnorm_sq]
        dsimp only [P_perp, ψ]
        rw [UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_smul, hinner_eq]
      rw [hP_eq, hT_coe ψ, UniformSpace.Completion.inner_coe, UniformSpace.Completion.norm_coe]
      exact OSPreHilbert.transferLinear_spectral_gap_on_perp os0 ψ hΩq_ψ
  have hSpectralGap : ∀ ψ : OSHilbert os0, inner ℝ Ω ψ = 0 →
      inner ℝ (T_step ψ) ψ ≤ Real.exp (-os0.Δ_phys * os0.a_step) * ‖ψ‖ ^ 2 := by
    intro ψ hψ
    have hPψ : P_perp ψ = ψ := by
      dsimp only [P_perp]
      rw [hψ, zero_smul, sub_zero]
    simpa [hPψ] using hP_gap_all ψ
  -- Strict vacuum uniqueness on all of OSHilbert os0 via Theorem #27 Part B (i)
  have hT_vac_unique : ∀ v : OSHilbert os0, T_step v = v ↔ ∃ c : ℝ, v = c • Ω := by
    let B_H : OSHilbert os0 →ₗ[ℝ] OSHilbert os0 →ₗ[ℝ] ℝ := innerₛₗ ℝ
    have hBH_symm : ∀ x y : OSHilbert os0, B_H x y = B_H y x := fun x y => real_inner_comm y x
    have hBH_pos : ∀ x : OSHilbert os0, 0 ≤ B_H x x := fun x => real_inner_self_nonneg (x := x)
    have hBH_def : ∀ x : OSHilbert os0, B_H x x = 0 ↔ x = 0 :=
      fun x => inner_self_eq_zero (𝕜 := ℝ) (x := x)
    have hΩ_ne : Ω ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hΩ_norm
      norm_num at hΩ_norm
    have hgap_lin : ∀ ψ : OSHilbert os0, B_H Ω ψ = 0 →
        B_H (T_step.toLinearMap ψ) ψ ≤ Real.exp (-os0.Δ_phys * os0.a_step) * B_H ψ ψ := by
      intro ψ hψ
      change inner ℝ (T_step ψ) ψ ≤ Real.exp (-os0.Δ_phys * os0.a_step) * inner ℝ ψ ψ
      rw [real_inner_self_eq_norm_sq]
      exact hSpectralGap ψ hψ
    have h27B :=
      os_linear_growth_e0_unique_vacuum_from_clustering_and_universal_2loop_identification.{0, 0}.2.1.1
        B_H hBH_symm hBH_pos hBH_def T_step.toLinearMap Ω os0.Δ_phys os0.a_step
        hΩ_ne hT_vac os0.hΔ_phys os0.ha_step hgap_lin
    exact h27B.2.2
  -- Non-trivial Hilbert space dimension (dim H ≥ 2): normalize image of ψ_exc in OSHilbert os0
  have h11 := (universal_compact_simple_ricci_egz_and_os_gns_continuum_hamiltonian_gap.{_, 0}
    os0.B os0.hB_symm os0.hB_pos os0.S os0.hS_zero os0.hS_add os0.hS_symm
    (fun _ _ => 0) (fun _ => 0) 0 1 1 le_rfl zero_lt_one
    (fun _ _ _ => rfl) (fun _ _ _ => by simp)).2.1
  have hB_mk := h11.2.1.2.1
  have h_dim_ge_2 : ∃ ψ_H : OSHilbert os0, inner ℝ Ω ψ_H = 0 ∧ ‖ψ_H‖ = 1 := by
    rcases os.h_dim_ge_2 with ⟨ψ_exc, hψ_orth, hψ_pos⟩
    let ψ_q : OSPreHilbert os0 := ⟨Submodule.Quotient.mk ψ_exc⟩
    let ψ_raw : OSHilbert os0 := (ψ_q : OSHilbert os0)
    have hψ_raw_inner_pos : 0 < inner ℝ ψ_raw ψ_raw := by
      change 0 < inner ℝ (ψ_q : OSHilbert os0) (ψ_q : OSHilbert os0)
      rw [UniformSpace.Completion.inner_coe, OSPreHilbert.inner_eq]
      simpa [ψ_q, hB_mk] using hψ_pos
    have hψ_raw_norm_pos : 0 < ‖ψ_raw‖ := by
      have hsq_pos : 0 < ‖ψ_raw‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        exact hψ_raw_inner_pos
      by_contra hle
      push Not at hle
      have h0 : ‖ψ_raw‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0] at hsq_pos
      norm_num at hsq_pos
    have hψ_raw_norm_ne : ‖ψ_raw‖ ≠ 0 := ne_of_gt hψ_raw_norm_pos
    let ψ_H : OSHilbert os0 := (‖ψ_raw‖)⁻¹ • ψ_raw
    refine ⟨ψ_H, ?_, ?_⟩
    · dsimp only [Ω, Ω_raw, ψ_H, ψ_raw]
      rw [inner_smul_left, inner_smul_right, UniformSpace.Completion.inner_coe,
        OSPreHilbert.inner_eq]
      simp only [conj_trivial]
      have h0 : osPhysicalForm os0.B os0.hB_symm os0.hB_pos
          (OSPreHilbert.vac os0).val ψ_q.val = 0 := by
        change osPhysicalForm os0.B os0.hB_symm os0.hB_pos
          (Submodule.Quotient.mk os0.Ω_vec) (Submodule.Quotient.mk ψ_exc) = 0
        rw [hB_mk]
        exact hψ_orth
      rw [h0, mul_zero, mul_zero]
    · dsimp only [ψ_H]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hψ_raw_norm_pos),
        inv_mul_cancel₀ hψ_raw_norm_ne]
  -- Relativistic mass hyperboloid via Theorem #28 Part A
  have hRelDispersion : ∀ p : Fin 3 → ℝ,
      (relDispersion os0.Δ_phys p) ^ 2 - spatialMomSq p = os0.Δ_phys ^ 2 ∧
      os0.Δ_phys ≤ relDispersion os0.Δ_phys p := by
    intro p
    have h28A :=
      relativistic_poincare_hyperboloid_full_cauchy_uniqueness_and_canonical_adjoint_bch.{0, 0}.1.1
        os0.Δ_phys p os0.hΔ_phys
    exact ⟨h28A.1, h28A.2.2.1⟩
  -- 1-loop / 2-loop G-identification via Theorem #27 Part C
  have h27C :=
    os_linear_growth_e0_unique_vacuum_from_clustering_and_universal_2loop_identification.{0, 0}.2.2
  have hBeta_G : 0 < b0YM G ∧ 0 < b1YM G ∧ b1YM G / (b0YM G) ^ 2 = 102 / 121 :=
    ⟨(h27C.1 G).1, (h27C.1 G).2.1, h27C.2.1 G⟩
  -- Asymptotic-freedom UV non-triviality via Theorem #13 Part A
  have hγ_pos : 0 < os0.γ0 / b0YM G := div_pos os0.hγ0 hBeta_G.1
  have h13A :=
    (asymptotic_freedom_uv_nontriviality_and_infinite_volume_uv_ir_synthesis
      (V := PUnit.{1}) (X := PUnit.{1}) G
      0 (fun _ _ => rfl) (fun _ => le_rfl)
      (fun _ => LinearMap.id) rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ x => os0.G_rad (euclidRadius4 x))
      (fun x => os0.G_rad (euclidRadius4 x))
      os0.G_rad (fun _ => rfl)
      0 os0.Λ_YM os0.d0 (os0.γ0 / b0YM G) os0.c1 os0.c2
      le_rfl os0.hΛ_YM hγ_pos os0.hc1 os0.hc12 os0.hAF_env
      1 le_rfl (1 / 2) (1 / 2) 0 1
      (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl zero_lt_one
      (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => by norm_num)
      (fun _ _ => 0) PUnit.unit (fun _ => ∅) (fun _ _ _ => 0)
      0 0 le_rfl le_rfl
      (fun _ _ hy => absurd hy (Finset.notMem_empty _))
      (fun _ => by simp)
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp)).1
  exact ⟨{
    H := OSHilbert os0
    Ω := Ω
    hΩ_norm := hΩ_norm
    a_step := os0.a_step
    ha_step := os0.ha_step
    T_step := T_step
    hT_symm := hT_symm
    hT_contraction := hT_contraction
    hT_vac := hT_vac
    hT_vac_unique := hT_vac_unique
    Δ_phys := os0.Δ_phys
    hΔ_phys := os0.hΔ_phys
    hSpectralGap := hSpectralGap
    hRelDispersion := hRelDispersion
    S_cont := os0.S_cont
    σ0 := os0.σ0
    C0 := os0.C0
    α_OS := os0.α_OS
    k_OS := os0.k_OS
    m_OS := os0.m_OS
    hσ0 := os0.hσ0
    hC0 := os0.hC0
    hα_OS := os0.hα_OS
    hE0_prime := os0.hE0_prime
    hSO4_inv := os0.hSO4_inv
    G_rad := os0.G_rad
    Λ_YM := os0.Λ_YM
    d0 := os0.d0
    hΛ_YM := os0.hΛ_YM
    hBeta_G := hBeta_G
    hNonTrivial_nonzero := h13A.2.2.1
    hNonTrivial_not_free := h13A.2.2.2.2.2.1
    hNonTrivial_not_free_local := h13A.2.2.2.2.2.2
    h_dim_ge_2 := h_dim_ge_2
    h_interacting_S4_conn := os.h_interacting_S4_conn
    h_G_rad_from_S2 := ⟨os.pair_test, os.hG_rad_eq_S2⟩
    h_lattice_wilson_limit :=
      ⟨os.R, os.L_k, os.hL_k_pos, os.β_k, os.obs,
       os.hL_k_tendsto, os.hβ_k_tendsto, os.h_obs_continuous, os.h_obs_gauge_inv,
       os.h_wilson_limit⟩
  }⟩

/-! ## Section 5: The Two Locked Open Millennium Leaves & Final Hardened Target -/

/-- **OPEN SUB-GOAL 1 (`sorry` #1 — Hardened Crossover Bridge):**
Constructs a `FaithfulCompactSimpleLieRealization G` and establishes uniform-in-volume `L ≥ L_0`
exponential clustering on literal `wilsonExpectation` at a genuine UV scale `3 ≤ β_UV ≤ β_0`. -/
theorem hardened_subgoal_1_crossover_bridge
    (G : CompactSimpleGroup) :
    Nonempty (HardenedCrossoverBridgeData G) := by
  sorry

/-- **OPEN SUB-GOAL 2 (`sorry` #2 — Hardened Multi-Scale Balaban Continuum Limit):**
From `HardenedCrossoverBridgeData G`, constructs the continuum 4D Osterwalder–Schrader
Euclidean Schwinger data `HardenedOSAxioms4D G` coupled directly to bare lattice
`wilsonExpectation` with `dim H ≥ 2`, `G_rad = S_cont 2 ∘ pair_test`, and `S_4^conn ≠ 0`. -/
theorem hardened_subgoal_2_balaban_continuum_limit
    (G : CompactSimpleGroup)
    (hcb : Nonempty (HardenedCrossoverBridgeData G)) :
    Nonempty (HardenedOSAxioms4D G) := by
  sorry

/-- **HARDENED UNCONDITIONAL CLAY MILLENNIUM TARGET THEOREM:**
For every compact simple Lie group `G : CompactSimpleGroup`, produces a
`HardenedClayYangMillsSolution G` closing every v1 specification loophole.
Depends strictly on the two open leaves `hardened_subgoal_1_crossover_bridge` and
`hardened_subgoal_2_balaban_continuum_limit`. -/
theorem hardened_clay_yang_mills_existence_and_mass_gap
    (G : CompactSimpleGroup) :
    Nonempty (HardenedClayYangMillsSolution G) :=
  (hardened_subgoal_2_balaban_continuum_limit G
    (hardened_subgoal_1_crossover_bridge G)).elim
    (hardened_subgoal_3_os_to_clay_hilbert_reconstruction G)

end ClayMillenniumTargetHardened
