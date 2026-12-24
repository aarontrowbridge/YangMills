import Mathlib

/-!
# Sub-Goal 2: Wick-BK / `'t Hooft` Scaling & Heat-Kernel / Birkhoff–Hopf Contraction

Standalone, zero-`sorry`, zero-warning, axiom-clean Lean 4 formalization of the core
analytic inequalities from **YM Wall-Breaker 30** (Wick-BK / `'t Hooft` scaling) and
**YM Wall-Breaker 34** (Heat-Kernel chessboard dominance & Birkhoff–Hopf iterated
projective contraction).

## Main Results (`namespace SubGoal2WickBKAndBirkhoff`)

1. **`kotecky_preiss_exp_div_global_min_at_one` (WB 30):**
   For all `a > 0`, `Real.exp 1 ≤ Real.exp a / a`, with equality iff `a = 1`.
2. **`heat_kernel_strictly_dominates_wilson_defect_suppression` (WB 34):**
   For all `θ ∈ (0, π]` and `β > 0`, `1 - Real.cos θ < θ ^ 2 / 2` and
   `Real.exp (-β * θ ^ 2 / 2) < Real.exp (-β * (1 - Real.cos θ))`, together with
   the explicit vortex (`θ = π / 2`) exponent ratio `123 / 100 < (π / 2)^2 / 2 / (1 - cos (π / 2))`.
3. **`birkhoff_hopf_projective_contraction_and_iterated_gap_monotone` (WB 34):**
   For `Δ > 0`, `0 < tanh (Δ / 4) < 1`, `0 < -log (tanh (Δ / 4))`, the exact identity
   `tanh (Δ / 4) = (1 - exp (-Δ / 2)) / (1 + exp (-Δ / 2))`, monotone and strictly monotone
   gap tightening in `Δ`, and asymptotic decay `-log (tanh (Δ / 4)) → 0` as `Δ → +∞`.
4. **`thooft_sun_bk_scaling_invariance` (WB 30):**
   For `thooftPeierlsCutoff β N = √(2 N² / β) * log (β / N²)`, exact `'t Hooft` invariance
   under `β = N² / lam_t` for all `N₁, N₂ ≥ 1` and `lam_t > 0`, with common value
   `√(2 * lam_t) * log (1 / lam_t)`.
-/

namespace SubGoal2WickBKAndBirkhoff

/-! ## Section 1: Kotecký–Preiss Global Minimum (WB 30) -/

/-- The Kotecký–Preiss ratio `exp a / a` on `(0, ∞)` attains its unique global minimum
`exp 1` at `a = 1`. -/
theorem kotecky_preiss_exp_div_global_min_at_one (a : ℝ) (ha : 0 < a) :
    Real.exp 1 ≤ Real.exp a / a ∧ (Real.exp a / a = Real.exp 1 ↔ a = 1) := by
  have hexp_eq : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by
    rw [← Real.exp_add]
    ring_nf
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hle : a ≤ Real.exp (a - 1) := by
    linarith [Real.add_one_le_exp (a - 1)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ ha, hexp_eq]
    nlinarith
  · constructor
    · intro heq
      rw [div_eq_iff (ne_of_gt ha), hexp_eq] at heq
      have hsub : Real.exp (a - 1) = a := by nlinarith
      by_contra hne
      have hne0 : a - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hlt : (a - 1) + 1 < Real.exp (a - 1) := Real.add_one_lt_exp hne0
      linarith
    · rintro rfl
      simp

/-! ## Section 2: Heat-Kernel vs. Wilson Defect Suppression (WB 34) -/

/-- On `(0, π]`, the heat-kernel quadratic exponent strictly exceeds the Wilson cosine
defect, giving strictly stronger defect suppression for all `β > 0`. At the vortex angle
`θ = π / 2`, the exponent ratio satisfies `π² / 8 > 123 / 100`. -/
theorem heat_kernel_strictly_dominates_wilson_defect_suppression :
    (∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
      1 - Real.cos θ < θ ^ 2 / 2 ∧
      ∀ β : ℝ, 0 < β →
        Real.exp (-β * θ ^ 2 / 2) < Real.exp (-β * (1 - Real.cos θ))) ∧
    (123 / 100 : ℝ) < (Real.pi / 2) ^ 2 / 2 / (1 - Real.cos (Real.pi / 2)) := by
  refine ⟨?_, ?_⟩
  · intro θ hθ
    have hpos : 0 < θ / 2 := by linarith [hθ.1]
    have hsin_lt : Real.sin (θ / 2) < θ / 2 := Real.sin_lt hpos
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hθ.2, Real.pi_pos])
    have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith
    have hlt : 1 - Real.cos θ < θ ^ 2 / 2 := by
      rw [hcos_eq]
      nlinarith
    refine ⟨hlt, ?_⟩
    intro β hβ
    apply Real.exp_lt_exp.mpr
    nlinarith
  · rw [Real.cos_pi_div_two]
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    nlinarith

/-! ## Section 3: Birkhoff–Hopf Projective Contraction & Gap Monotonicity (WB 34) -/

/-- Exact exponential-ratio representation of `tanh (Δ / 4)`. -/
lemma tanh_quarter_eq_exp_ratio (Δ : ℝ) :
    Real.tanh (Δ / 4) = (1 - Real.exp (-Δ / 2)) / (1 + Real.exp (-Δ / 2)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (Δ / 4) := Real.exp_pos (Δ / 4)
  have h1 : Real.exp (-Δ / 2) = Real.exp (-(Δ / 4)) / Real.exp (Δ / 4) := by
    rw [← Real.exp_sub]
    ring_nf
  have hden1 : Real.exp (Δ / 4) + Real.exp (-(Δ / 4)) ≠ 0 := by
    have := Real.exp_pos (-(Δ / 4))
    linarith
  have hden2 : 1 + Real.exp (-Δ / 2) ≠ 0 := by
    have := Real.exp_pos (-Δ / 2)
    linarith
  rw [h1]
  field_simp [ne_of_gt hpos, hden1, hden2]

/-- The corresponding sigmoid identity: `1 / (1 + exp (-Δ / 2)) = (1 + tanh (Δ / 4)) / 2`. -/
lemma sigmoid_half_eq_half_one_add_tanh (Δ : ℝ) :
    1 / (1 + Real.exp (-Δ / 2)) = (1 + Real.tanh (Δ / 4)) / 2 := by
  rw [tanh_quarter_eq_exp_ratio]
  have hden : 1 + Real.exp (-Δ / 2) ≠ 0 := by
    have := Real.exp_pos (-Δ / 2)
    linarith
  field_simp [hden]
  ring

/-- Birkhoff–Hopf projective contraction factor `tanh (Δ / 4)` and associated spectral-gap
lower bound `-log (tanh (Δ / 4))`: positivity, strict `< 1` contraction, exact exponential
ratio, monotone / strictly monotone tightening with `Δ`, and decay to `0` as `Δ → +∞`. -/
theorem birkhoff_hopf_projective_contraction_and_iterated_gap_monotone :
    (∀ Δ : ℝ, 0 < Δ →
      0 < Real.tanh (Δ / 4) ∧
      Real.tanh (Δ / 4) < 1 ∧
      0 < -Real.log (Real.tanh (Δ / 4)) ∧
      Real.tanh (Δ / 4) = (1 - Real.exp (-Δ / 2)) / (1 + Real.exp (-Δ / 2))) ∧
    (∀ Δ₁ Δ₂ : ℝ, 0 < Δ₁ → Δ₁ ≤ Δ₂ →
      Real.tanh (Δ₁ / 4) ≤ Real.tanh (Δ₂ / 4) ∧
      -Real.log (Real.tanh (Δ₂ / 4)) ≤ -Real.log (Real.tanh (Δ₁ / 4))) ∧
    (∀ Δ₁ Δ₂ : ℝ, 0 < Δ₁ → Δ₁ < Δ₂ →
      Real.tanh (Δ₁ / 4) < Real.tanh (Δ₂ / 4) ∧
      -Real.log (Real.tanh (Δ₂ / 4)) < -Real.log (Real.tanh (Δ₁ / 4))) ∧
    Filter.Tendsto (fun Δ : ℝ => -Real.log (Real.tanh (Δ / 4))) Filter.atTop (nhds 0) := by
  have hbasic : ∀ Δ : ℝ, 0 < Δ →
      0 < Real.tanh (Δ / 4) ∧
      Real.tanh (Δ / 4) < 1 ∧
      0 < -Real.log (Real.tanh (Δ / 4)) ∧
      Real.tanh (Δ / 4) = (1 - Real.exp (-Δ / 2)) / (1 + Real.exp (-Δ / 2)) := by
    intro Δ hΔ
    have hratio := tanh_quarter_eq_exp_ratio Δ
    have ht_pos : 0 < Real.exp (-Δ / 2) := Real.exp_pos (-Δ / 2)
    have ht_lt1 : Real.exp (-Δ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hden_pos : 0 < 1 + Real.exp (-Δ / 2) := by linarith
    have htanh_pos : 0 < Real.tanh (Δ / 4) := by
      rw [hratio]
      exact div_pos (by linarith) hden_pos
    have htanh_lt1 : Real.tanh (Δ / 4) < 1 := by
      rw [hratio, div_lt_one hden_pos]
      linarith
    have hgap_pos : 0 < -Real.log (Real.tanh (Δ / 4)) := by
      have hlog_neg : Real.log (Real.tanh (Δ / 4)) < 0 :=
        Real.log_neg htanh_pos htanh_lt1
      linarith
    exact ⟨htanh_pos, htanh_lt1, hgap_pos, hratio⟩
  have hstrict : ∀ Δ₁ Δ₂ : ℝ, 0 < Δ₁ → Δ₁ < Δ₂ →
      Real.tanh (Δ₁ / 4) < Real.tanh (Δ₂ / 4) ∧
      -Real.log (Real.tanh (Δ₂ / 4)) < -Real.log (Real.tanh (Δ₁ / 4)) := by
    intro Δ₁ Δ₂ hΔ₁ hlt
    have h1 := hbasic Δ₁ hΔ₁
    have h2 := hbasic Δ₂ (lt_trans hΔ₁ hlt)
    have hexp_lt : Real.exp (-Δ₂ / 2) < Real.exp (-Δ₁ / 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hd1 : 0 < 1 + Real.exp (-Δ₁ / 2) := by linarith [Real.exp_pos (-Δ₁ / 2)]
    have hd2 : 0 < 1 + Real.exp (-Δ₂ / 2) := by linarith [Real.exp_pos (-Δ₂ / 2)]
    have htanh_lt : Real.tanh (Δ₁ / 4) < Real.tanh (Δ₂ / 4) := by
      rw [h1.2.2.2, h2.2.2.2, div_lt_div_iff₀ hd1 hd2]
      nlinarith
    have hlog_lt : Real.log (Real.tanh (Δ₁ / 4)) < Real.log (Real.tanh (Δ₂ / 4)) :=
      Real.log_lt_log h1.1 htanh_lt
    exact ⟨htanh_lt, by linarith⟩
  have hmono : ∀ Δ₁ Δ₂ : ℝ, 0 < Δ₁ → Δ₁ ≤ Δ₂ →
      Real.tanh (Δ₁ / 4) ≤ Real.tanh (Δ₂ / 4) ∧
      -Real.log (Real.tanh (Δ₂ / 4)) ≤ -Real.log (Real.tanh (Δ₁ / 4)) := by
    intro Δ₁ Δ₂ hΔ₁ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · have hs := hstrict Δ₁ Δ₂ hΔ₁ hlt
      exact ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have htend :
      Filter.Tendsto (fun Δ : ℝ => -Real.log (Real.tanh (Δ / 4))) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun Δ : ℝ => -Δ / 2) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun Δ : ℝ => Δ / 2) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id
      have h2 := Filter.tendsto_neg_atTop_atBot.comp h1
      exact h2.congr (fun Δ => by simp [neg_div])
    have hexp : Filter.Tendsto (fun Δ : ℝ => Real.exp (-Δ / 2)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have hnum : Filter.Tendsto (fun Δ : ℝ => 1 - Real.exp (-Δ / 2)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    have hden : Filter.Tendsto (fun Δ : ℝ => 1 + Real.exp (-Δ / 2)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hexp
    have htanh_lim : Filter.Tendsto (fun Δ : ℝ => Real.tanh (Δ / 4)) Filter.atTop (nhds 1) := by
      have hdiv :
          Filter.Tendsto (fun Δ : ℝ => (1 - Real.exp (-Δ / 2)) / (1 + Real.exp (-Δ / 2)))
            Filter.atTop (nhds ((1 - 0) / (1 + 0))) :=
        hnum.div hden (by norm_num)
      simpa only [← tanh_quarter_eq_exp_ratio, sub_zero, add_zero, div_one] using hdiv
    have hlog_lim :
        Filter.Tendsto (fun Δ : ℝ => -Real.log (Real.tanh (Δ / 4))) Filter.atTop (nhds (-Real.log 1)) :=
      ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp htanh_lim).neg
    simpa [Real.log_one] using hlog_lim
  exact ⟨hbasic, hmono, hstrict, htend⟩

/-! ## Section 4: `'t Hooft` `SU(N)` BK Scaling Invariance (WB 30) -/

/-- The `SU(N)` Peierls/BK cutoff parameter at bare coupling `β` and rank `N`. -/
noncomputable def thooftPeierlsCutoff (β : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (2 * (N : ℝ) ^ 2 / β) * Real.log (β / (N : ℝ) ^ 2)

/-- Exact `'t Hooft` reduction of `thooftPeierlsCutoff` at `β = N² / lam_t`. -/
lemma thooftPeierlsCutoff_eq_thooft (N : ℕ) (hN : 1 ≤ N) (lam_t : ℝ) (hlam : 0 < lam_t) :
    thooftPeierlsCutoff ((N : ℝ) ^ 2 / lam_t) N = Real.sqrt (2 * lam_t) * Real.log (1 / lam_t) := by
  unfold thooftPeierlsCutoff
  have hN_ne : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hN))
  have hlam_ne : lam_t ≠ 0 := ne_of_gt hlam
  have h1 : 2 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 / lam_t) = 2 * lam_t := by
    field_simp [hN_ne, hlam_ne]
  have h2 : ((N : ℝ) ^ 2 / lam_t) / (N : ℝ) ^ 2 = 1 / lam_t := by
    field_simp [hN_ne, hlam_ne]
  rw [h1, h2]

/-- Exact `'t Hooft` `SU(N)` scaling invariance: for any `N₁, N₂ ≥ 1` and `lam_t > 0`,
`thooftPeierlsCutoff (N₁² / lam_t) N₁ = thooftPeierlsCutoff (N₂² / lam_t) N₂`,
and both equal `√(2 * lam_t) * log (1 / lam_t)` identically. -/
theorem thooft_sun_bk_scaling_invariance (N₁ N₂ : ℕ) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (lam_t : ℝ) (hlam : 0 < lam_t) :
    thooftPeierlsCutoff ((N₁ : ℝ) ^ 2 / lam_t) N₁ =
      thooftPeierlsCutoff ((N₂ : ℝ) ^ 2 / lam_t) N₂ ∧
    thooftPeierlsCutoff ((N₁ : ℝ) ^ 2 / lam_t) N₁ =
      Real.sqrt (2 * lam_t) * Real.log (1 / lam_t) := by
  have h1 := thooftPeierlsCutoff_eq_thooft N₁ hN₁ lam_t hlam
  have h2 := thooftPeierlsCutoff_eq_thooft N₂ hN₂ lam_t hlam
  exact ⟨h1.trans h2.symm, h1⟩

/-! ## Section 5: Axiom Audit -/

#print axioms kotecky_preiss_exp_div_global_min_at_one
#print axioms heat_kernel_strictly_dominates_wilson_defect_suppression
#print axioms birkhoff_hopf_projective_contraction_and_iterated_gap_monotone
#print axioms thooft_sun_bk_scaling_invariance

end SubGoal2WickBKAndBirkhoff
