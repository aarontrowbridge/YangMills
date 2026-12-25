import ClayMillenniumTargetHardened
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sub-Goal 2: Coupled 1-Loop Gluon + Ghost Determinant Running & Continuum `S_4^conn ≠ 0`

This standalone Lean 4 file proves two zero-`sorry`, zero-warning (`-DwarningAsError=true`)
renormalization-group and continuum non-Gaussianity theorems directly on top of
`ClayMillenniumTargetHardened` (and `YMMassGapClosures`), strictly using axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Universal 1-Loop Gluon + Ghost Determinant Running & AF Envelope
   (`one_loop_gluon_ghost_det_running_and_af_envelope`):**
   - Exact `10/11` gluon + `1/11` Faddeev–Popov ghost decomposition of `b0YM G = (11 / 3) * G.h_vee`
     for every `G : CompactSimpleGroup`:
     - `b0Gluon G := (10 / 3) * G.h_vee` (gauge-loop `2 × 5/3`),
     - `b0Ghost G := (1 / 3) * G.h_vee` (Faddeev–Popov ghost determinant `2 × 1/6`),
     - `0 < b0YM G`, `0 < b0Gluon G`, `0 < b0Ghost G`, `b0YM G = b0Gluon G + b0Ghost G`,
     - `b0Gluon G / b0YM G = 10 / 11`, `b0Ghost G / b0YM G = 1 / 11`,
     - compatibility with `G.b0` and the universal 2-loop ratio `b1YM G / (b0YM G) ^ 2 = 102 / 121`.
   - Linear-in-`k` UV RG divergence `β k ≥ β 0 + k * δ_step` and
     `Filter.Tendsto β Filter.atTop Filter.atTop` for every trajectory obeying the 2-loop RG
     inequality `β (k + 1) ≥ β k + (b0YM G / (2 * π²)) * log 2 - c_2 / β k` once `β 0 > β_min`,
     where `δ_step := (1 / 2) * (b0YM G / (2 * π²)) * log 2` and
     `β_min := max 1 (c_2 / δ_step)` (so `0 < β_min` and `c_2 / β_min ≤ δ_step`).
   - Exact running-coupling decay `g_sq k := 1 / (α * β k) → 0` (with `0 < g_sq k` and explicit
     `1 / (k)`-type upper bound `g_sq k ≤ 1 / (α * (β 0 + k * δ_step))`) for any `α > 0`.
   - Positivity, exact identity with `c * r ^ (-2 * d0) * (log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G))`,
     strict monotonicity of the log anomalous-dimension factor, and strict antitonicity of the
     full continuum 1-loop AF radial envelope `afRadialEnvelope` on `(0, 1 / (2 * Λ_YM))`
     (whenever `γ0 / b0YM G ≤ 2 * d0 * log 2` and `0 < d0`).

2. **Continuum Physical-Scale `S_4^conn ≠ 0` Preservation & Asymptotic Freedom
   (`asymptotic_freedom_preserves_nonzero_continuum_s4_conn`):**
   - For any sequence `S4_lat` satisfying
     `|S4_lat k - (-c_4 * g_sq k)| ≤ C_rem * (g_sq k) ^ 2 + C_a * (a_k k) ^ 2` with
     `g_sq k → g_phys_sq > 0`, `a_k k → 0`, `c_4 > 0`, `C_rem ≥ 0`, `C_a ≥ 0`, and
     `C_rem * g_phys_sq < c_4 / 2`, every continuum limit `S4_cont` satisfies
     `|S4_cont - (-c_4 * g_phys_sq)| ≤ C_rem * g_phys_sq ^ 2` and
     `S4_cont ≤ -(c_4 / 2) * g_phys_sq < 0`, hence `S4_cont ≠ 0`.
   - Mandatory free-theory null control: when `g_phys_sq = 0` (`g_sq k → 0`), `S4_cont = 0`.
   - Physical running-coupling extraction
     `gPhysSq G Λ_YM r := 1 / ((b0YM G / (8 * π²)) * log (1 / (r * Λ_YM)))`:
     strictly positive and strictly increasing in `r` on `(0, 1 / (2 * Λ_YM))`,
     vanishing as `r → 0⁺`, yielding `S4_cont r ≤ -(c_4 / 2) * gPhysSq G Λ_YM r < 0`
     (`S4_cont r ≠ 0`) at every fixed physical separation in the perturbative UV window
     `(0, r_UV)` (and more generally whenever `C_rem * gPhysSq G Λ_YM r < c_4 / 2`), while
     `S4_cont r → 0` as `r → 0⁺`.
-/

open YMMassGapClosures ClayMillenniumTarget ClayMillenniumTargetHardened
open Filter Topology
open scoped Topology

namespace SubGoal2CoupledOneLoopAFAndContinuumS4

/-! ## Section 1: Exact 1-Loop Gluon + Ghost Decomposition & Universal AF Envelope -/

/-- Exact 1-loop pure 4D Yang–Mills gluon contribution `b₀^gluon(G) = (10 / 3) h^∨(G)`
(`10 / 11` of `b0YM G = (11 / 3) h^∨(G)`). -/
noncomputable def b0Gluon (G : CompactSimpleGroup) : ℝ :=
  (10 / 3 : ℝ) * (G.h_vee : ℝ)

/-- Exact 1-loop pure 4D Yang–Mills Faddeev–Popov ghost determinant contribution
`b₀^ghost(G) = (1 / 3) h^∨(G)` (`1 / 11` of `b0YM G = (11 / 3) h^∨(G)`). -/
noncomputable def b0Ghost (G : CompactSimpleGroup) : ℝ :=
  (1 / 3 : ℝ) * (G.h_vee : ℝ)

/-- Every compact simple Lie group has dual Coxeter number `h^∨(G) ≥ 2`. -/
lemma compactSimpleGroup_h_vee_ge_two (G : CompactSimpleGroup) :
    2 ≤ G.h_vee := by
  cases G with
  | SU N hN => simpa [CompactSimpleGroup.h_vee] using hN
  | SO_odd n hn => simp [CompactSimpleGroup.h_vee]; omega
  | Sp n hn => simp [CompactSimpleGroup.h_vee]; omega
  | SO_even n hn => simp [CompactSimpleGroup.h_vee]; omega
  | SO3 => decide
  | G2 => decide
  | F4 => decide
  | E6 => decide
  | E7 => decide
  | E8 => decide

/-- Strict positivity of `h^∨(G)` in `ℝ` for every `G : CompactSimpleGroup`. -/
lemma compactSimpleGroup_h_vee_pos_real (G : CompactSimpleGroup) :
    0 < (G.h_vee : ℝ) := by
  have h : 2 ≤ G.h_vee := compactSimpleGroup_h_vee_ge_two G
  exact_mod_cast (show 0 < G.h_vee by omega)

/-- Strict positivity of `b0YM G`, `b0Gluon G`, and `b0Ghost G`, plus exact `10/11 + 1/11`
decomposition and universal 2-loop Casimir ratio `b1YM G / (b0YM G) ^ 2 = 102 / 121`. -/
lemma b0YM_gluon_ghost_decomposition (G : CompactSimpleGroup) :
    0 < b0YM G ∧
    0 < b0Gluon G ∧
    0 < b0Ghost G ∧
    b0YM G = G.b0 ∧
    b0YM G = b0Gluon G + b0Ghost G ∧
    b0Gluon G / b0YM G = 10 / 11 ∧
    b0Ghost G / b0YM G = 1 / 11 ∧
    b1YM G / (b0YM G) ^ 2 = 102 / 121 := by
  have hh : 0 < (G.h_vee : ℝ) := compactSimpleGroup_h_vee_pos_real G
  have hh_ne : (G.h_vee : ℝ) ≠ 0 := ne_of_gt hh
  unfold b0YM b1YM b0Gluon b0Ghost CompactSimpleGroup.b0
  refine ⟨by positivity, by positivity, by positivity, by ring, by ring, ?_, ?_, ?_⟩
  · field_simp [hh_ne]
  · field_simp [hh_ne]
  · field_simp [hh_ne]
    ring

/-- Continuum 1-loop asymptotically-free radial envelope
`c / (r ^ (2 * d0) * (log (1 / (r * Λ_YM))) ^ (γ0 / b0YM G))`. -/
noncomputable def afRadialEnvelope
    (G : CompactSimpleGroup) (Λ_YM d0 γ0 c r : ℝ) : ℝ :=
  c / (r ^ (2 * d0) * (Real.log (1 / (r * Λ_YM))) ^ (γ0 / b0YM G))

/-- Equivalence of `afRadialEnvelope` with the negative-exponent form used in
`ClayMillenniumTarget`. -/
lemma afRadialEnvelope_eq_neg_rpow
    (G : CompactSimpleGroup) (Λ_YM d0 γ0 c r : ℝ) (hr : 0 < r) (hΛ : 0 < Λ_YM)
    (hr_ub : r < 1 / (2 * Λ_YM)) :
    afRadialEnvelope G Λ_YM d0 γ0 c r =
      c * r ^ (-2 * d0) * (Real.log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G)) := by
  have hprod_pos : 0 < r * Λ_YM := mul_pos hr hΛ
  have htwo_lt : 2 < 1 / (r * Λ_YM) := by
    rw [lt_div_iff₀ hprod_pos]
    have h1 : r * (2 * Λ_YM) < 1 := (lt_div_iff₀ (by positivity : 0 < 2 * Λ_YM)).mp hr_ub
    linarith
  have hlog_pos : 0 < Real.log (1 / (r * Λ_YM)) :=
    Real.log_pos (by linarith)
  have h1 : r ^ (-2 * d0) = (r ^ (2 * d0))⁻¹ := by
    rw [show -2 * d0 = -(2 * d0) by ring, Real.rpow_neg hr.le]
  have h2 : (Real.log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G)) =
      ((Real.log (1 / (r * Λ_YM))) ^ (γ0 / b0YM G))⁻¹ :=
    Real.rpow_neg hlog_pos.le _
  unfold afRadialEnvelope
  rw [h1, h2, div_eq_mul_inv, mul_inv]
  ring

/-- Helper: on `0 < r < 1 / (2 * Λ_YM)`, `log 2 < log (1 / (r * Λ_YM))`. -/
private lemma log_two_lt_log_inv_mul
    {Λ_YM r : ℝ} (hΛ : 0 < Λ_YM) (hr : 0 < r) (hr_ub : r < 1 / (2 * Λ_YM)) :
    Real.log 2 < Real.log (1 / (r * Λ_YM)) := by
  have hprod_pos : 0 < r * Λ_YM := mul_pos hr hΛ
  have htwo_lt : 2 < 1 / (r * Λ_YM) := by
    rw [lt_div_iff₀ hprod_pos]
    have h1 : r * (2 * Λ_YM) < 1 := (lt_div_iff₀ (by positivity : 0 < 2 * Λ_YM)).mp hr_ub
    linarith
  exact Real.log_lt_log (by norm_num) htwo_lt

/-- Positivity and monotonicity properties of the continuum 1-loop AF radial envelope
on `0 < r < 1 / (2 * Λ_YM)`. -/
lemma afRadialEnvelope_pos_and_monotone
    (G : CompactSimpleGroup) (Λ_YM d0 γ0 c : ℝ)
    (hΛ : 0 < Λ_YM) (hγ0 : 0 < γ0) (hc : 0 < c) :
    (∀ r : ℝ, 0 < r → r < 1 / (2 * Λ_YM) →
      Real.log 2 < Real.log (1 / (r * Λ_YM)) ∧
      0 < afRadialEnvelope G Λ_YM d0 γ0 c r ∧
      afRadialEnvelope G Λ_YM d0 γ0 c r =
        c * r ^ (-2 * d0) * (Real.log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G))) ∧
    StrictMonoOn (fun r => (Real.log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G)))
      (Set.Ioo 0 (1 / (2 * Λ_YM))) ∧
    (0 < d0 → γ0 / b0YM G ≤ 2 * d0 * Real.log 2 →
      StrictAntiOn (afRadialEnvelope G Λ_YM d0 γ0 c) (Set.Ioo 0 (1 / (2 * Λ_YM)))) := by
  have hb0_pos : 0 < b0YM G := (b0YM_gluon_ghost_decomposition G).1
  have hp_pos : 0 < γ0 / b0YM G := div_pos hγ0 hb0_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hr_ub
    have hlog_gt : Real.log 2 < Real.log (1 / (r * Λ_YM)) :=
      log_two_lt_log_inv_mul hΛ hr hr_ub
    have hlog_pos : 0 < Real.log (1 / (r * Λ_YM)) := lt_trans hlog2_pos hlog_gt
    refine ⟨hlog_gt, ?_, afRadialEnvelope_eq_neg_rpow G Λ_YM d0 γ0 c r hr hΛ hr_ub⟩
    unfold afRadialEnvelope
    exact div_pos hc (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hlog_pos _))
  · intro r₁ hr₁ r₂ hr₂ hlt
    have hlog₁ : 0 < Real.log (1 / (r₁ * Λ_YM)) :=
      lt_trans hlog2_pos (log_two_lt_log_inv_mul hΛ hr₁.1 hr₁.2)
    have hlog₂ : 0 < Real.log (1 / (r₂ * Λ_YM)) :=
      lt_trans hlog2_pos (log_two_lt_log_inv_mul hΛ hr₂.1 hr₂.2)
    have hdiv_lt : 1 / (r₂ * Λ_YM) < 1 / (r₁ * Λ_YM) := by
      exact one_div_lt_one_div_of_lt (mul_pos hr₁.1 hΛ) (mul_lt_mul_of_pos_right hlt hΛ)
    have hlog_lt : Real.log (1 / (r₂ * Λ_YM)) < Real.log (1 / (r₁ * Λ_YM)) :=
      Real.log_lt_log (one_div_pos.mpr (mul_pos hr₂.1 hΛ)) hdiv_lt
    have hpow_lt :
        (Real.log (1 / (r₂ * Λ_YM))) ^ (γ0 / b0YM G) <
          (Real.log (1 / (r₁ * Λ_YM))) ^ (γ0 / b0YM G) :=
      Real.rpow_lt_rpow hlog₂.le hlog_lt hp_pos
    dsimp only
    rw [Real.rpow_neg hlog₁.le, Real.rpow_neg hlog₂.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hlog₂ _) hpow_lt
  · intro hd0 hdom
    let a : ℝ := 2 * d0
    let p : ℝ := γ0 / b0YM G
    let L : ℝ → ℝ := fun r => Real.log (1 / (r * Λ_YM))
    let D : ℝ → ℝ := fun r => r ^ a * (L r) ^ p
    have hD_pos : ∀ r ∈ Set.Ioo 0 (1 / (2 * Λ_YM)), 0 < D r := by
      intro r hr
      have hlog_pos : 0 < L r := lt_trans hlog2_pos (log_two_lt_log_inv_mul hΛ hr.1 hr.2)
      exact mul_pos (Real.rpow_pos_of_pos hr.1 a) (Real.rpow_pos_of_pos hlog_pos p)
    have hD_deriv : ∀ r ∈ Set.Ioo 0 (1 / (2 * Λ_YM)),
        HasDerivAt D (r ^ (a - 1) * (L r) ^ (p - 1) * (a * L r - p)) r := by
      intro r hr
      have hlog_gt : Real.log 2 < L r := log_two_lt_log_inv_mul hΛ hr.1 hr.2
      have hlog_pos : 0 < L r := lt_trans hlog2_pos hlog_gt
      have hr_ne : r ≠ 0 := ne_of_gt hr.1
      have hL_deriv : HasDerivAt L (-r⁻¹) r := by
        have h1 : HasDerivAt (fun t : ℝ => -(Real.log t + Real.log Λ_YM)) (-r⁻¹) r :=
          ((Real.hasDerivAt_log hr_ne).add_const (Real.log Λ_YM)).neg
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [eventually_ne_nhds hr_ne] with t ht
        simp only [L, one_div, Real.log_inv, Real.log_mul ht (ne_of_gt hΛ)]
      have h1_deriv : HasDerivAt (fun t : ℝ => t ^ a) (a * r ^ (a - 1)) r :=
        Real.hasDerivAt_rpow_const (Or.inl hr_ne)
      have h2_deriv : HasDerivAt (fun t : ℝ => (L t) ^ p) (p * (L r) ^ (p - 1) * (-r⁻¹)) r := by
        have hpow : HasDerivAt (fun u : ℝ => u ^ p) (p * (L r) ^ (p - 1)) (L r) :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hlog_pos))
        exact hpow.comp r hL_deriv
      have hprod := h1_deriv.mul h2_deriv
      convert hprod using 1
      have hr_pow : r ^ a = r ^ (a - 1) * r := by
        rw [← Real.rpow_add_one hr_ne]; ring_nf
      have hL_pow : (L r) ^ p = (L r) ^ (p - 1) * L r := by
        rw [← Real.rpow_add_one (ne_of_gt hlog_pos)]; ring_nf
      rw [hr_pow, hL_pow]
      field_simp [hr_ne]
      ring
    have hD_mono : StrictMonoOn D (Set.Ioo 0 (1 / (2 * Λ_YM))) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (1 / (2 * Λ_YM))) ?_ ?_
      · intro r hr
        exact (hD_deriv r hr).continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Ioo] at hr
        rw [(hD_deriv r hr).deriv]
        have hlog_gt : Real.log 2 < L r := log_two_lt_log_inv_mul hΛ hr.1 hr.2
        have hlog_pos : 0 < L r := lt_trans hlog2_pos hlog_gt
        have ha_pos : 0 < a := by dsimp [a]; linarith
        have hfactor_pos : 0 < a * L r - p := by
          have : p ≤ a * Real.log 2 := hdom
          nlinarith
        exact mul_pos
          (mul_pos (Real.rpow_pos_of_pos hr.1 (a - 1))
            (Real.rpow_pos_of_pos hlog_pos (p - 1)))
          hfactor_pos
    intro r₁ hr₁ r₂ hr₂ hlt
    have hD_lt : D r₁ < D r₂ := hD_mono hr₁ hr₂ hlt
    have h1_pos : 0 < D r₁ := hD_pos r₁ hr₁
    unfold afRadialEnvelope
    change c / D r₂ < c / D r₁
    exact div_lt_div_of_pos_left hc h1_pos hD_lt

/-- **Mandatory Theorem 1 (Universal 1-Loop Gluon + Ghost Determinant Running & AF Envelope):**
For every compact simple Lie group `G : CompactSimpleGroup`:
1. Exact `10/11` gluon + `1/11` Faddeev–Popov ghost decomposition of `b0YM G`, positivity,
   compatibility with `G.b0`, and universal 2-loop ratio `b1YM G / (b0YM G) ^ 2 = 102 / 121`.
2. Linear-in-`k` UV divergence `β k ≥ β 0 + k * δ_step` and `Tendsto β atTop atTop` for every
   2-loop UV RG trajectory `β : ℕ → ℝ` obeying
   `β (k + 1) ≥ β k + (b0YM G / (2 * π²)) * log 2 - c_2 / β k` once `β 0 > β_min`, where
   `δ_step := (1 / 2) * (b0YM G / (2 * π²)) * log 2` and `β_min := max 1 (c_2 / δ_step)`.
3. Exact running-coupling decay `g_sq k := 1 / (α * β k) → 0` (with positivity and explicit
   `1 / (α * (β 0 + k * δ_step))` upper bound) for every `α > 0`.
4. Positivity, equivalence to `ClayMillenniumTarget`'s negative-exponent form, strict
   monotonicity of the log anomalous-dimension factor, and strict antitonicity (when
   `γ0 / b0YM G ≤ 2 * d0 * log 2`, `0 < d0`) of `afRadialEnvelope` on `(0, 1 / (2 * Λ_YM))`. -/
theorem one_loop_gluon_ghost_det_running_and_af_envelope (G : CompactSimpleGroup) :
    -- Part 1: exact 10/11 gluon + 1/11 Faddeev-Popov ghost decomposition
    (0 < b0YM G ∧
     0 < b0Gluon G ∧
     0 < b0Ghost G ∧
     b0YM G = G.b0 ∧
     b0YM G = b0Gluon G + b0Ghost G ∧
     b0Gluon G / b0YM G = 10 / 11 ∧
     b0Ghost G / b0YM G = 1 / 11 ∧
     b1YM G / (b0YM G) ^ 2 = 102 / 121) ∧
    -- Part 2 & 3: linear-in-k UV divergence β → +∞ and running coupling g² → 0
    (∀ (c_2 : ℝ), 0 ≤ c_2 →
      let δ_step : ℝ := (1 / 2 : ℝ) * (b0YM G / (2 * Real.pi ^ 2)) * Real.log 2
      let β_min : ℝ := max 1 (c_2 / δ_step)
      0 < δ_step ∧
      0 < β_min ∧
      c_2 / β_min ≤ δ_step ∧
      ∀ (β : ℕ → ℝ),
        β_min < β 0 →
        (∀ k : ℕ, β (k + 1) ≥ β k + (b0YM G / (2 * Real.pi ^ 2)) * Real.log 2 - c_2 / β k) →
        (∀ k : ℕ, β k ≥ β 0 + (k : ℝ) * δ_step) ∧
        Tendsto β atTop atTop ∧
        (∀ (α : ℝ), 0 < α →
          (∀ k : ℕ, 0 < 1 / (α * β k)) ∧
          (∀ k : ℕ, 1 / (α * β k) ≤ 1 / (α * (β 0 + (k : ℝ) * δ_step))) ∧
          Tendsto (fun k : ℕ => 1 / (α * β k)) atTop (nhds 0))) ∧
    -- Part 4: continuum 1-loop AF radial envelope positivity & monotonicity
    (∀ (Λ_YM d0 γ0 c : ℝ), 0 < Λ_YM → 0 < γ0 → 0 < c →
      (∀ r : ℝ, 0 < r → r < 1 / (2 * Λ_YM) →
        Real.log 2 < Real.log (1 / (r * Λ_YM)) ∧
        0 < afRadialEnvelope G Λ_YM d0 γ0 c r ∧
        afRadialEnvelope G Λ_YM d0 γ0 c r =
          c * r ^ (-2 * d0) * (Real.log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G))) ∧
      StrictMonoOn (fun r => (Real.log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G)))
        (Set.Ioo 0 (1 / (2 * Λ_YM))) ∧
      (0 < d0 → γ0 / b0YM G ≤ 2 * d0 * Real.log 2 →
        StrictAntiOn (afRadialEnvelope G Λ_YM d0 γ0 c) (Set.Ioo 0 (1 / (2 * Λ_YM))))) := by
  have hdec := b0YM_gluon_ghost_decomposition G
  refine ⟨hdec, ?_, ?_⟩
  · intro c_2 hc2
    dsimp only
    have hb0_pos : 0 < b0YM G := hdec.1
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let δ_step : ℝ := (1 / 2 : ℝ) * (b0YM G / (2 * Real.pi ^ 2)) * Real.log 2
    let β_min : ℝ := max 1 (c_2 / δ_step)
    have hδ_pos : 0 < δ_step := by dsimp [δ_step]; positivity
    have hβmin_pos : 0 < β_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hc2_div_le : c_2 / β_min ≤ δ_step := by
      have hge : c_2 / δ_step ≤ β_min := le_max_right _ _
      rw [div_le_iff₀ hβmin_pos]
      have := (div_le_iff₀ hδ_pos).mp hge
      linarith
    refine ⟨hδ_pos, hβmin_pos, hc2_div_le, ?_⟩
    intro β hβ0 hstep
    have hlin : ∀ k : ℕ, β k ≥ β 0 + (k : ℝ) * δ_step := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hβk_ge_min : β_min ≤ β k := by
          have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * δ_step := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
          linarith
        have hβk_pos : 0 < β k := lt_of_lt_of_le hβmin_pos hβk_ge_min
        have hrem_le : c_2 / β k ≤ δ_step := by
          calc
            c_2 / β k ≤ c_2 / β_min := div_le_div_of_nonneg_left hc2 hβmin_pos hβk_ge_min
            _ ≤ δ_step := hc2_div_le
        have hstepk : β (k + 1) ≥ β k + 2 * δ_step - c_2 / β k := by
          have hs := hstep k
          have h2 : (b0YM G / (2 * Real.pi ^ 2)) * Real.log 2 = 2 * δ_step := by
            dsimp [δ_step]; ring
          linarith
        push_cast
        linarith
    have hβ_tendsto : Tendsto β atTop atTop := by
      have haux : Tendsto (fun k : ℕ => β 0 + (k : ℝ) * δ_step) atTop atTop :=
        tendsto_atTop_add_const_left atTop (β 0)
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hδ_pos)
      exact tendsto_atTop_mono hlin haux
    refine ⟨hlin, hβ_tendsto, ?_⟩
    intro α hα
    have hβ0_pos : 0 < β 0 := lt_trans hβmin_pos hβ0
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * δ_step := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
      have hβk_pos : 0 < β k := by linarith [hlin k]
      exact div_pos one_pos (mul_pos hα hβk_pos)
    · intro k
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * δ_step := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
      have hden_pos : 0 < α * (β 0 + (k : ℝ) * δ_step) := by positivity
      exact one_div_le_one_div_of_le hden_pos (mul_le_mul_of_nonneg_left (hlin k) hα.le)
    · have hden_tendsto : Tendsto (fun k : ℕ => α * β k) atTop atTop :=
        hβ_tendsto.const_mul_atTop hα
      have hinv := tendsto_inv_atTop_zero.comp hden_tendsto
      simpa only [Function.comp_def, one_div] using hinv
  · intro Λ_YM d0 γ0 c hΛ hγ0 hc
    exact afRadialEnvelope_pos_and_monotone G Λ_YM d0 γ0 c hΛ hγ0 hc

/-! ## Section 2: Continuum Physical-Scale `S_4^conn ≠ 0` Preservation & Running Extraction -/

/-- Physical 1-loop running coupling squared
`g_phys²(r) := 1 / ((b0YM G / (8 * π²)) * log (1 / (r * Λ_YM)))`. -/
noncomputable def gPhysSq (G : CompactSimpleGroup) (Λ_YM r : ℝ) : ℝ :=
  1 / ((b0YM G / (8 * Real.pi ^ 2)) * Real.log (1 / (r * Λ_YM)))

/-- Exact positivity, strict monotonicity, and asymptotic-freedom limit `gPhysSq → 0⁺`
as `r → 0⁺` for every compact simple Lie group `G`. -/
lemma gPhysSq_pos_strictMono_and_tendsto_zero
    (G : CompactSimpleGroup) (Λ_YM : ℝ) (hΛ : 0 < Λ_YM) :
    (∀ r : ℝ, 0 < r → r < 1 / (2 * Λ_YM) → 0 < gPhysSq G Λ_YM r) ∧
    StrictMonoOn (gPhysSq G Λ_YM) (Set.Ioo 0 (1 / (2 * Λ_YM))) ∧
    Tendsto (gPhysSq G Λ_YM) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hb0_pos : 0 < b0YM G := (b0YM_gluon_ghost_decomposition G).1
  have hpref_pos : 0 < b0YM G / (8 * Real.pi ^ 2) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hr_ub
    have hlog_pos : 0 < Real.log (1 / (r * Λ_YM)) :=
      lt_trans hlog2_pos (log_two_lt_log_inv_mul hΛ hr hr_ub)
    unfold gPhysSq
    exact div_pos one_pos (mul_pos hpref_pos hlog_pos)
  · intro r₁ hr₁ r₂ hr₂ hlt
    have hlog₂_pos : 0 < Real.log (1 / (r₂ * Λ_YM)) :=
      lt_trans hlog2_pos (log_two_lt_log_inv_mul hΛ hr₂.1 hr₂.2)
    have hdiv_lt : 1 / (r₂ * Λ_YM) < 1 / (r₁ * Λ_YM) :=
      one_div_lt_one_div_of_lt (mul_pos hr₁.1 hΛ) (mul_lt_mul_of_pos_right hlt hΛ)
    have hlog_lt : Real.log (1 / (r₂ * Λ_YM)) < Real.log (1 / (r₁ * Λ_YM)) :=
      Real.log_lt_log (one_div_pos.mpr (mul_pos hr₂.1 hΛ)) hdiv_lt
    unfold gPhysSq
    exact one_div_lt_one_div_of_lt (mul_pos hpref_pos hlog₂_pos)
      (mul_lt_mul_of_pos_left hlog_lt hpref_pos)
  · have hmul_tendsto : Tendsto (fun r : ℝ => r * Λ_YM) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (continuous_id.mul continuous_const : Continuous fun r : ℝ => r * Λ_YM).tendsto 0
        change Tendsto (fun r : ℝ => r * Λ_YM) (nhds 0) (nhds (0 * Λ_YM)) at h
        rw [zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos hr hΛ
    have hinv_tendsto : Tendsto (fun r : ℝ => 1 / (r * Λ_YM)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hmul_tendsto
    have hlog_tendsto :
        Tendsto (fun r : ℝ => Real.log (1 / (r * Λ_YM))) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Real.tendsto_log_atTop.comp hinv_tendsto
    have hden_tendsto :
        Tendsto (fun r : ℝ => (b0YM G / (8 * Real.pi ^ 2)) * Real.log (1 / (r * Λ_YM)))
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      hlog_tendsto.const_mul_atTop hpref_pos
    have hres := tendsto_inv_atTop_zero.comp hden_tendsto
    refine hres.congr fun r => ?_
    simp [gPhysSq, one_div]

/-- Core limit preservation of the 1-loop connected 4-point cumulant bound:
`|S4_cont - (-c_4 * g_phys_sq)| ≤ C_rem * g_phys_sq ^ 2`. -/
lemma continuum_s4_conn_limit_bound
    {S4_lat g_sq a_k : ℕ → ℝ} {c_4 C_rem C_a g_phys_sq S4_cont : ℝ}
    (h_bound : ∀ k : ℕ, |S4_lat k - (-c_4 * g_sq k)| ≤ C_rem * (g_sq k) ^ 2 + C_a * (a_k k) ^ 2)
    (hg_tendsto : Tendsto g_sq atTop (nhds g_phys_sq))
    (ha_tendsto : Tendsto a_k atTop (nhds 0))
    (hS4_tendsto : Tendsto S4_lat atTop (nhds S4_cont)) :
    |S4_cont - (-c_4 * g_phys_sq)| ≤ C_rem * g_phys_sq ^ 2 := by
  have hlhs : Tendsto (fun k : ℕ => |S4_lat k - (-c_4 * g_sq k)|) atTop
      (nhds |S4_cont - (-c_4 * g_phys_sq)|) :=
    (hS4_tendsto.sub (hg_tendsto.const_mul (-c_4))).abs
  have hrhs : Tendsto (fun k : ℕ => C_rem * (g_sq k) ^ 2 + C_a * (a_k k) ^ 2) atTop
      (nhds (C_rem * g_phys_sq ^ 2)) := by
    have h1 : Tendsto (fun k : ℕ => C_rem * (g_sq k) ^ 2) atTop
        (nhds (C_rem * g_phys_sq ^ 2)) :=
      (hg_tendsto.pow 2).const_mul C_rem
    have h2 : Tendsto (fun k : ℕ => C_a * (a_k k) ^ 2) atTop (nhds 0) := by
      simpa using (ha_tendsto.pow 2).const_mul C_a
    simpa using h1.add h2
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall h_bound)

/-- Free-theory null control: when `g_sq k → 0` and `a_k k → 0`, the continuum limit
vanishes identically (`S4_cont = 0`). -/
theorem asymptotic_freedom_free_theory_null_control
    {S4_lat g_sq a_k : ℕ → ℝ} {c_4 C_rem C_a S4_cont : ℝ}
    (h_bound : ∀ k : ℕ, |S4_lat k - (-c_4 * g_sq k)| ≤ C_rem * (g_sq k) ^ 2 + C_a * (a_k k) ^ 2)
    (hg_tendsto : Tendsto g_sq atTop (nhds 0))
    (ha_tendsto : Tendsto a_k atTop (nhds 0))
    (hS4_tendsto : Tendsto S4_lat atTop (nhds S4_cont)) :
    S4_cont = 0 := by
  have hlim := continuum_s4_conn_limit_bound h_bound hg_tendsto ha_tendsto hS4_tendsto
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hlim
  exact abs_nonpos_iff.mp hlim

/-- **Mandatory Theorem 2 (Continuum Physical-Scale `S_4^conn ≠ 0` Preservation):**
1. **Nonzero continuum limit at fixed physical coupling `g_phys_sq > 0`:**
   Whenever `|S4_lat k - (-c_4 * g_sq k)| ≤ C_rem * (g_sq k) ^ 2 + C_a * (a_k k) ^ 2`,
   `g_sq → g_phys_sq > 0`, `a_k → 0`, `0 < c_4`, `0 ≤ C_rem`, `0 ≤ C_a`,
   `C_rem * g_phys_sq < c_4 / 2`, and `S4_lat → S4_cont`, we have
   `|S4_cont - (-c_4 * g_phys_sq)| ≤ C_rem * g_phys_sq ^ 2` and
   `S4_cont ≤ -(c_4 / 2) * g_phys_sq < 0`, hence **`S4_cont ≠ 0`**.
2. **Free-theory null control:** when `g_sq → 0` and `a_k → 0`, **`S4_cont = 0`**.
3. **Physical running-coupling extraction (`gPhysSq G Λ_YM r`):**
   for every compact simple Lie group `G` and `0 < Λ_YM`, `gPhysSq G Λ_YM r > 0` on
   `(0, 1 / (2 * Λ_YM))`, `gPhysSq G Λ_YM` is strictly increasing in `r` and vanishes as `r → 0⁺`,
   and for any continuum family `S4_cont r` realized as a lattice limit along `g_sq r k → gPhysSq G Λ_YM r`
   and `a_k k → 0`:
   - at every `r ∈ (0, 1 / (2 * Λ_YM))` with `C_rem * gPhysSq G Λ_YM r < c_4 / 2`,
     `S4_cont r ≤ -(c_4 / 2) * gPhysSq G Λ_YM r < 0` (`S4_cont r ≠ 0`);
   - there exists an explicit UV scale `r_UV ∈ (0, 1 / (2 * Λ_YM)]` such that
     `∀ r ∈ Set.Ioo 0 r_UV, S4_cont r ≤ -(c_4 / 2) * gPhysSq G Λ_YM r ∧ S4_cont r < 0 ∧ S4_cont r ≠ 0`;
   - `Tendsto S4_cont (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)` (asymptotic freedom of `S_4^conn`). -/
theorem asymptotic_freedom_preserves_nonzero_continuum_s4_conn :
    -- Part 1: fixed physical coupling g_phys_sq > 0 ⇒ S4_cont ≠ 0
    (∀ (S4_lat g_sq a_k : ℕ → ℝ) (c_4 C_rem C_a g_phys_sq S4_cont : ℝ),
      (∀ k : ℕ, |S4_lat k - (-c_4 * g_sq k)| ≤ C_rem * (g_sq k) ^ 2 + C_a * (a_k k) ^ 2) →
      Tendsto g_sq atTop (nhds g_phys_sq) →
      0 < g_phys_sq →
      Tendsto a_k atTop (nhds 0) →
      0 < c_4 →
      0 ≤ C_rem →
      0 ≤ C_a →
      C_rem * g_phys_sq < c_4 / 2 →
      Tendsto S4_lat atTop (nhds S4_cont) →
      |S4_cont - (-c_4 * g_phys_sq)| ≤ C_rem * g_phys_sq ^ 2 ∧
      S4_cont ≤ -(c_4 / 2) * g_phys_sq ∧
      S4_cont < 0 ∧
      S4_cont ≠ 0) ∧
    -- Part 2: free-theory null control (g_phys_sq = 0 ⇒ S4_cont = 0)
    (∀ (S4_lat g_sq a_k : ℕ → ℝ) (c_4 C_rem C_a S4_cont : ℝ),
      (∀ k : ℕ, |S4_lat k - (-c_4 * g_sq k)| ≤ C_rem * (g_sq k) ^ 2 + C_a * (a_k k) ^ 2) →
      Tendsto g_sq atTop (nhds 0) →
      Tendsto a_k atTop (nhds 0) →
      Tendsto S4_lat atTop (nhds S4_cont) →
      S4_cont = 0) ∧
    -- Part 3: physical running-coupling extraction and S_4^conn(r) ≠ 0 with S_4^conn(r) → 0⁺
    (∀ (G : CompactSimpleGroup) (Λ_YM c_4 C_rem C_a : ℝ),
      0 < Λ_YM → 0 < c_4 → 0 ≤ C_rem → 0 ≤ C_a →
      (∀ r : ℝ, 0 < r → r < 1 / (2 * Λ_YM) → 0 < gPhysSq G Λ_YM r) ∧
      StrictMonoOn (gPhysSq G Λ_YM) (Set.Ioo 0 (1 / (2 * Λ_YM))) ∧
      Tendsto (gPhysSq G Λ_YM) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ (S4_lat g_sq : ℝ → ℕ → ℝ) (a_k : ℕ → ℝ) (S4_cont : ℝ → ℝ),
        Tendsto a_k atTop (nhds 0) →
        (∀ r : ℝ, 0 < r → r < 1 / (2 * Λ_YM) →
          (∀ k : ℕ, |S4_lat r k - (-c_4 * g_sq r k)| ≤
            C_rem * (g_sq r k) ^ 2 + C_a * (a_k k) ^ 2) ∧
          Tendsto (g_sq r) atTop (nhds (gPhysSq G Λ_YM r)) ∧
          Tendsto (S4_lat r) atTop (nhds (S4_cont r))) →
        (∀ r : ℝ, 0 < r → r < 1 / (2 * Λ_YM) → C_rem * gPhysSq G Λ_YM r < c_4 / 2 →
          S4_cont r ≤ -(c_4 / 2) * gPhysSq G Λ_YM r ∧ S4_cont r < 0 ∧ S4_cont r ≠ 0) ∧
        (∃ r_UV : ℝ, 0 < r_UV ∧ r_UV ≤ 1 / (2 * Λ_YM) ∧
          ∀ r : ℝ, 0 < r → r < r_UV →
            S4_cont r ≤ -(c_4 / 2) * gPhysSq G Λ_YM r ∧ S4_cont r < 0 ∧ S4_cont r ≠ 0) ∧
        Tendsto S4_cont (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) := by
  have hpart1 :
      ∀ (S4_lat g_sq a_k : ℕ → ℝ) (c_4 C_rem C_a g_phys_sq S4_cont : ℝ),
        (∀ k : ℕ, |S4_lat k - (-c_4 * g_sq k)| ≤ C_rem * (g_sq k) ^ 2 + C_a * (a_k k) ^ 2) →
        Tendsto g_sq atTop (nhds g_phys_sq) →
        0 < g_phys_sq →
        Tendsto a_k atTop (nhds 0) →
        0 < c_4 →
        0 ≤ C_rem →
        0 ≤ C_a →
        C_rem * g_phys_sq < c_4 / 2 →
        Tendsto S4_lat atTop (nhds S4_cont) →
        |S4_cont - (-c_4 * g_phys_sq)| ≤ C_rem * g_phys_sq ^ 2 ∧
        S4_cont ≤ -(c_4 / 2) * g_phys_sq ∧
        S4_cont < 0 ∧
        S4_cont ≠ 0 := by
    intro S4_lat g_sq a_k c_4 C_rem C_a g_phys_sq S4_cont h_bound hg_t hg_pos ha_t hc4 _ _ hsmall hS4_t
    have hlim := continuum_s4_conn_limit_bound h_bound hg_t ha_t hS4_t
    have hupper : S4_cont ≤ -c_4 * g_phys_sq + C_rem * g_phys_sq ^ 2 := by
      linarith [(abs_le.mp hlim).2]
    have hle : S4_cont ≤ -(c_4 / 2) * g_phys_sq := by nlinarith
    have hlt : S4_cont < 0 := by nlinarith
    exact ⟨hlim, hle, hlt, ne_of_lt hlt⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro S4_lat g_sq a_k c_4 C_rem C_a S4_cont h_bound hg_t ha_t hS4_t
    exact asymptotic_freedom_free_theory_null_control h_bound hg_t ha_t hS4_t
  · intro G Λ_YM c_4 C_rem C_a hΛ hc4 hCrem hCa
    have hg_props := gPhysSq_pos_strictMono_and_tendsto_zero G Λ_YM hΛ
    have hb0_pos : 0 < b0YM G := (b0YM_gluon_ghost_decomposition G).1
    refine ⟨hg_props.1, hg_props.2.1, hg_props.2.2, ?_⟩
    intro S4_lat g_sq a_k S4_cont ha_t hfam
    have hpt :
        ∀ r : ℝ, 0 < r → r < 1 / (2 * Λ_YM) → C_rem * gPhysSq G Λ_YM r < c_4 / 2 →
          S4_cont r ≤ -(c_4 / 2) * gPhysSq G Λ_YM r ∧ S4_cont r < 0 ∧ S4_cont r ≠ 0 := by
      intro r hr hr_ub hsmall
      have hr_data := hfam r hr hr_ub
      have hres := hpart1 (S4_lat r) (g_sq r) a_k c_4 C_rem C_a (gPhysSq G Λ_YM r) (S4_cont r)
        hr_data.1 hr_data.2.1 (hg_props.1 r hr hr_ub) ha_t hc4 hCrem hCa hsmall hr_data.2.2
      exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩
    let r_UV : ℝ :=
      min (1 / (2 * Λ_YM)) (1 / (Λ_YM * Real.exp (16 * Real.pi ^ 2 * C_rem / (b0YM G * c_4))))
    have hr_UV_pos : 0 < r_UV := lt_min (by positivity) (by positivity)
    have hr_UV_le : r_UV ≤ 1 / (2 * Λ_YM) := min_le_left _ _
    have hUV :
        ∀ r : ℝ, 0 < r → r < r_UV →
          S4_cont r ≤ -(c_4 / 2) * gPhysSq G Λ_YM r ∧ S4_cont r < 0 ∧ S4_cont r ≠ 0 := by
      intro r hr hr_lt
      have hr_ub : r < 1 / (2 * Λ_YM) := lt_of_lt_of_le hr_lt hr_UV_le
      have hr_exp : r < 1 / (Λ_YM * Real.exp (16 * Real.pi ^ 2 * C_rem / (b0YM G * c_4))) :=
        lt_of_lt_of_le hr_lt (min_le_right _ _)
      have hsmall : C_rem * gPhysSq G Λ_YM r < c_4 / 2 := by
        have hprod_pos : 0 < r * Λ_YM := mul_pos hr hΛ
        have hexp_lt :
            Real.exp (16 * Real.pi ^ 2 * C_rem / (b0YM G * c_4)) < 1 / (r * Λ_YM) := by
          rw [lt_div_iff₀ hprod_pos]
          have h1 := (lt_div_iff₀ (by positivity :
            0 < Λ_YM * Real.exp (16 * Real.pi ^ 2 * C_rem / (b0YM G * c_4)))).mp hr_exp
          linarith
        have hlog_gt :
            16 * Real.pi ^ 2 * C_rem / (b0YM G * c_4) < Real.log (1 / (r * Λ_YM)) := by
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
        have hden_gt :
            2 * C_rem / c_4 < (b0YM G / (8 * Real.pi ^ 2)) * Real.log (1 / (r * Λ_YM)) := by
          have hmul := mul_lt_mul_of_pos_left hlog_gt
            (by positivity : 0 < b0YM G / (8 * Real.pi ^ 2))
          have hsimp : (b0YM G / (8 * Real.pi ^ 2)) *
              (16 * Real.pi ^ 2 * C_rem / (b0YM G * c_4)) = 2 * C_rem / c_4 := by
            field_simp [ne_of_gt hb0_pos, ne_of_gt Real.pi_pos, ne_of_gt hc4]
            ring
          linarith
        have hden_pos : 0 < (b0YM G / (8 * Real.pi ^ 2)) * Real.log (1 / (r * Λ_YM)) :=
          lt_of_le_of_lt (by positivity) hden_gt
        have hbound_g : C_rem * gPhysSq G Λ_YM r < c_4 / 2 := by
          unfold gPhysSq
          have hmul_den : 2 * C_rem < c_4 * ((b0YM G / (8 * Real.pi ^ 2)) * Real.log (1 / (r * Λ_YM))) := by
            have := (div_lt_iff₀ hc4).mp hden_gt
            linarith
          rw [mul_one_div, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        exact hbound_g
      exact hpt r hr hr_ub hsmall
    have hS4_af : Tendsto S4_cont (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hupper_t : Tendsto (fun r : ℝ =>
          c_4 * gPhysSq G Λ_YM r + C_rem * (gPhysSq G Λ_YM r) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (hg_props.2.2.const_mul c_4).add ((hg_props.2.2.pow 2).const_mul C_rem)
      have hev_le : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0),
          |S4_cont r| ≤ c_4 * gPhysSq G Λ_YM r + C_rem * (gPhysSq G Λ_YM r) ^ 2 := by
        have hmem_Ioo : Set.Ioo (0 : ℝ) (1 / (2 * Λ_YM)) ∈ nhdsWithin 0 (Set.Ioi 0) := by
          rw [mem_nhdsWithin]
          refine ⟨Set.Iio (1 / (2 * Λ_YM)), isOpen_Iio, by show (0 : ℝ) < 1 / (2 * Λ_YM); positivity, ?_⟩
          intro r hr
          exact ⟨hr.2, hr.1⟩
        filter_upwards [hmem_Ioo] with r hr
        have hr_data := hfam r hr.1 hr.2
        have hlim := continuum_s4_conn_limit_bound hr_data.1 hr_data.2.1 ha_t hr_data.2.2
        have hg_pos := hg_props.1 r hr.1 hr.2
        have htri : |S4_cont r| ≤ |S4_cont r - (-c_4 * gPhysSq G Λ_YM r)| + |-c_4 * gPhysSq G Λ_YM r| := by
          simpa [sub_add_cancel] using abs_add_le (S4_cont r - (-c_4 * gPhysSq G Λ_YM r)) (-c_4 * gPhysSq G Λ_YM r)
        have habs_lead : |-c_4 * gPhysSq G Λ_YM r| = c_4 * gPhysSq G Λ_YM r := by
          rw [abs_mul, abs_neg, abs_of_pos hc4, abs_of_pos hg_pos]
        linarith
      exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (Eventually.of_forall fun r => abs_nonneg (S4_cont r)) hev_le hupper_t
    exact ⟨hpt, ⟨r_UV, hr_UV_pos, hr_UV_le, hUV⟩, hS4_af⟩

#print axioms one_loop_gluon_ghost_det_running_and_af_envelope
#print axioms asymptotic_freedom_preserves_nonzero_continuum_s4_conn
#print axioms asymptotic_freedom_free_theory_null_control

end SubGoal2CoupledOneLoopAFAndContinuumS4
