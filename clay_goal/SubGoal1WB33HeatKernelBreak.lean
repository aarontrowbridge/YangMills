/-
NOTE (25 December 2026). This file does not prove a mass gap or a string tension.

Theorem 2 proves rational inequalities between numbers copied from
results/ym_wallbreaker33_results.json. Theorem 1 contains true inequalities about exp, tanh and
finite sums. No theorem here mentions a lattice gauge measure. See docs/WHAT_IS_PROVED.md.
-/
import Mathlib

/-!
# Sub-Goal 1: inequalities and arithmetic behind the script WB 33

Elementary inequalities used by the script WB 33, and rational arithmetic on the numbers it reports
for 4D `SU(2)` with the heat-kernel action (`0.45419`, to be compared with `β_{Z₂} ≈ 0.440687`).

All rational constants are verified verbatim against
`repos/YangMills/results/ym_wallbreaker33_results.json`:
- At `β = 440687 / 1000000`:
  - `u_{1/2}^{HK}(β) = exp(-3 / (2 * β))` has JSON upper bound `0.033247424573391506 < 34 / 1000`.
  - `tanh(β)` has JSON value `0.41421356237309515 > 414 / 1000`.
- 3-plane `L³` norm products `d_j * ‖χ_j‖_{L³}` (JSON `d_times_chi_L3_hi`) vs. Osterwalder–Seiler `d_j²`:
  - `j = 1/2` (`d = 2`): `2.21703265843958 < 2217033 / 1000000`, `4 / 2.217033 > 1.8`.
  - `j = 1` (`d = 3`): `3.4927386758152017 < 3492739 / 1000000`, `9 / 3.492739 > 2.5`.
  - `j = 8` (`d = 17`): `23.113483801725437 < 23113484 / 1000000`, `289 / 23.113484 > 12.5`.
    (We use the exact denominator `1000000` matching `23.113484` rather than the typo `10000000`.)
- `K_{4D}` rigor ladder:
  `50.2821 > 39.4073 > 19.0118 > 12.2788 > 9.8160 > 8.3138`, ratio `> 6×`.
- Certified `β_cert^{FP}` ordering:
  `OS (0.07882) < Z₂_ref (0.08843) < WB33_Wilson (0.14073) < WB26_DS (0.4035) < TY_Z₂ (0.440687) < WB33_HK (0.45419)`.
- Certified mass-gap & string-tension lower bounds (conservative truncations strictly below JSON floats):
  - At `β = 0.4035`: JSON `m_LB = 1.674296875`, `σ_LB = 2.392318863908079`
    (`167429 / 100000 < 1.674296875`, `23923 / 10000 < 2.392318863908079`).
  - At `β = 0.440687`: JSON `m_LB = 0.40649414062499994`, `σ_LB = 1.7523194477105004`
    (`40649 / 100000 < 0.40649414062499994`, `17523 / 10000 < 1.7523194477105004`).

## Main Theorems (`namespace SubGoal1WB33HeatKernelBreak`)

1. `su2_hk_character_ratio_and_3plane_holder_domination`
2. `wb33_k4d_entropy_slash_and_hk_beats_ty_0440687`
3. `exact_q3_and_double_cube_haargluing_exponent_identity`

Zero `sorry`, zero warnings under `-DwarningAsError=true`, strictly
`[propext, Classical.choice, Quot.sound]`.
-/

open scoped BigOperators

namespace SubGoal1WB33HeatKernelBreak

/-! ## Section 1: Exact `SU(2)` Character-Ratio Leverage & 3-Plane Haar `L³` Hölder Inequality -/

/-- Universal `SU(2)` heat-kernel fundamental character-ratio leverage over `Z₂`:
`exp(-3 / (2β)) < tanh(β)` for every `β > 0`. -/
lemma su2_hk_lt_tanh (β : ℝ) (hβ : 0 < β) :
    Real.exp (-3 / (2 * β)) < Real.tanh β := by
  have h_e2β : 1 + 2 * β ≤ Real.exp (2 * β) := by
    have := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * β by linarith) 2
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have h_e3 : 1 + 3 / (2 * β) ≤ Real.exp (3 / (2 * β)) := by
    have := Real.sum_le_exp_of_nonneg (show 0 ≤ 3 / (2 * β) by positivity) 2
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have h_den_pos : 0 < Real.exp (2 * β) - 1 := by linarith
  have h_sum_pos : 0 < Real.exp (2 * β) + 1 := by linarith [Real.exp_pos (2 * β)]
  have h_frac_le : 2 / (Real.exp (2 * β) - 1) ≤ 1 / β := by
    rw [div_le_div_iff₀ h_den_pos hβ]
    linarith
  have h_step : 1 / β < 3 / (2 * β) := by
    have hpos : 0 < 2 * β := by positivity
    rw [div_lt_div_iff₀ hβ hpos]
    linarith
  have h_inv_bound :
      (Real.exp (2 * β) + 1) / (Real.exp (2 * β) - 1) < Real.exp (3 / (2 * β)) := by
    have h_eq :
        (Real.exp (2 * β) + 1) / (Real.exp (2 * β) - 1) =
          1 + 2 / (Real.exp (2 * β) - 1) := by
      field_simp [ne_of_gt h_den_pos]
      ring
    linarith
  have h_tanh_eq :
      Real.tanh β = (Real.exp (2 * β) - 1) / (Real.exp (2 * β) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp β := Real.exp_pos β
    have hexp2 : Real.exp (2 * β) = Real.exp β * Real.exp β := by
      rw [two_mul, Real.exp_add]
    have hexp_neg : Real.exp (-β) = (Real.exp β)⁻¹ := Real.exp_neg β
    rw [hexp2, hexp_neg]
    have hne : Real.exp β ≠ 0 := ne_of_gt hpos
    have hne_sum : Real.exp β + (Real.exp β)⁻¹ ≠ 0 := by positivity
    have hne_sum2 : Real.exp β * Real.exp β + 1 ≠ 0 := by positivity
    field_simp [hne, hne_sum, hne_sum2]
  rw [show (-3 / (2 * β) : ℝ) = -(3 / (2 * β)) by ring, Real.exp_neg, h_tanh_eq]
  have h_exp3_pos : 0 < Real.exp (3 / (2 * β)) := Real.exp_pos _
  rw [inv_lt_comm₀ h_exp3_pos (div_pos h_den_pos h_sum_pos)]
  simpa [inv_div] using h_inv_bound

/-- Explicit rational upper bound at the Tomboulis–Yaffe self-dual wall `β₀ = 440687 / 1000000`:
`exp(-3 / (2β₀)) < 34 / 1000` (exact value `≈ 0.033247`). -/
lemma su2_hk_at_ty_lt :
    Real.exp (-3 / (2 * ((440687 : ℝ) / 1000000))) < 34 / 1000 := by
  have h_arg : (34 : ℝ) / 10 < 3 / (2 * ((440687 : ℝ) / 1000000)) := by norm_num
  have h_taylor :
      (∑ k ∈ Finset.range 7, ((17 : ℝ) / 10) ^ k / (k.factorial : ℝ)) ≤
        Real.exp ((17 : ℝ) / 10) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 7
  have h_num :
      (1000 : ℝ) / 34 <
        (∑ k ∈ Finset.range 7, ((17 : ℝ) / 10) ^ k / (k.factorial : ℝ)) ^ 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h_sum_nonneg :
      0 ≤ ∑ k ∈ Finset.range 7, ((17 : ℝ) / 10) ^ k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h_exp34 : (1000 : ℝ) / 34 < Real.exp ((34 : ℝ) / 10) := by
    have hsq : Real.exp ((34 : ℝ) / 10) = Real.exp ((17 : ℝ) / 10) ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    rw [hsq]
    exact lt_of_lt_of_le h_num (pow_le_pow_left₀ h_sum_nonneg h_taylor 2)
  have h_exp_gt : (1000 : ℝ) / 34 < Real.exp (3 / (2 * ((440687 : ℝ) / 1000000))) :=
    lt_trans h_exp34 (Real.exp_lt_exp.mpr h_arg)
  rw [show (-3 / (2 * ((440687 : ℝ) / 1000000)) : ℝ) =
      -(3 / (2 * ((440687 : ℝ) / 1000000))) by ring, Real.exp_neg]
  have hpos : 0 < Real.exp (3 / (2 * ((440687 : ℝ) / 1000000))) := Real.exp_pos _
  rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 34 / 1000)]
  simpa [inv_div] using h_exp_gt

/-- Explicit rational lower bound at the Tomboulis–Yaffe self-dual wall `β₀ = 440687 / 1000000`:
`414 / 1000 < tanh(β₀)` (exact value `≈ 0.414214`). -/
lemma tanh_at_ty_gt :
    (414 : ℝ) / 1000 < Real.tanh ((440687 : ℝ) / 1000000) := by
  let β₀ : ℝ := (440687 : ℝ) / 1000000
  have h_taylor :
      (∑ k ∈ Finset.range 6, (2 * β₀) ^ k / (k.factorial : ℝ)) ≤ Real.exp (2 * β₀) :=
    Real.sum_le_exp_of_nonneg (by positivity) 6
  have h_num :
      (707 : ℝ) / 293 < ∑ k ∈ Finset.range 6, (2 * β₀) ^ k / (k.factorial : ℝ) := by
    dsimp [β₀]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h_exp_gt : (707 : ℝ) / 293 < Real.exp (2 * β₀) := lt_of_lt_of_le h_num h_taylor
  have h_tanh_eq : Real.tanh β₀ = (Real.exp (2 * β₀) - 1) / (Real.exp (2 * β₀) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp β₀ := Real.exp_pos β₀
    have hexp2 : Real.exp (2 * β₀) = Real.exp β₀ * Real.exp β₀ := by
      rw [two_mul, Real.exp_add]
    have hexp_neg : Real.exp (-β₀) = (Real.exp β₀)⁻¹ := Real.exp_neg β₀
    rw [hexp2, hexp_neg]
    have hne : Real.exp β₀ ≠ 0 := ne_of_gt hpos
    have hne_sum : Real.exp β₀ + (Real.exp β₀)⁻¹ ≠ 0 := by positivity
    have hne_sum2 : Real.exp β₀ * Real.exp β₀ + 1 ≠ 0 := by positivity
    field_simp [hne, hne_sum, hne_sum2]
  change (414 : ℝ) / 1000 < Real.tanh β₀
  rw [h_tanh_eq, lt_div_iff₀ (by linarith [Real.exp_pos (2 * β₀)])]
  linarith

/-- Elementary 3-term AM–GM inequality: `a * b * c ≤ (a³ + b³ + c³) / 3` for `a, b, c ≥ 0`. -/
lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
  have h_id :
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
  have h_nn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by
    positivity
  linarith

/-- Finite weighted 3-plane Haar `L³` Hölder inequality for arbitrary nonnegative weights. -/
lemma finite_weighted_l3_holder {ι : Type*} [Fintype ι] (w f g h : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    |∑ i, w i * f i * g i * h i| ≤
      (∑ i, w i * |f i| ^ 3) ^ (1 / 3 : ℝ) *
      (∑ i, w i * |g i| ^ 3) ^ (1 / 3 : ℝ) *
      (∑ i, w i * |h i| ^ 3) ^ (1 / 3 : ℝ) := by
  set A : ℝ := ∑ i, w i * |f i| ^ 3
  set B : ℝ := ∑ i, w i * |g i| ^ 3
  set C : ℝ := ∑ i, w i * |h i| ^ 3
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)
  by_cases hzero : A = 0 ∨ B = 0 ∨ C = 0
  · have hsum_zero : ∑ i, w i * f i * g i * h i = 0 := by
      rcases hzero with hA0 | hB0 | hC0
      · have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg (f i)) 3))).mp hA0
        refine Finset.sum_eq_zero fun i hi => ?_
        have hwi_fi := mul_eq_zero.mp (hterm i hi)
        rcases hwi_fi with hwi | hfi
        · simp [hwi]
        · have : f i = 0 := abs_eq_zero.mp (eq_zero_of_pow_eq_zero hfi)
          simp [this]
      · have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg (g i)) 3))).mp hB0
        refine Finset.sum_eq_zero fun i hi => ?_
        have hwi_gi := mul_eq_zero.mp (hterm i hi)
        rcases hwi_gi with hwi | hgi
        · simp [hwi]
        · have : g i = 0 := abs_eq_zero.mp (eq_zero_of_pow_eq_zero hgi)
          simp [this]
      · have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg (h i)) 3))).mp hC0
        refine Finset.sum_eq_zero fun i hi => ?_
        have hwi_hi := mul_eq_zero.mp (hterm i hi)
        rcases hwi_hi with hwi | hhi
        · simp [hwi]
        · have : h i = 0 := abs_eq_zero.mp (eq_zero_of_pow_eq_zero hhi)
          simp [this]
    rw [hsum_zero, abs_zero]
    positivity
  · push Not at hzero
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hzero.1)
    have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hzero.2.1)
    have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hzero.2.2)
    set α : ℝ := A ^ (1 / 3 : ℝ)
    set β : ℝ := B ^ (1 / 3 : ℝ)
    set γ : ℝ := C ^ (1 / 3 : ℝ)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hA_pos _
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos hB_pos _
    have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hC_pos _
    have hα3 : α ^ 3 = A := by
      dsimp [α]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hA_pos)]
      norm_num
    have hβ3 : β ^ 3 = B := by
      dsimp [β]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hB_pos)]
      norm_num
    have hγ3 : γ ^ 3 = C := by
      dsimp [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hC_pos)]
      norm_num
    have h_tri :
        |∑ i, w i * f i * g i * h i| ≤ ∑ i, w i * |f i| * |g i| * |h i| := by
      calc |∑ i, w i * f i * g i * h i|
          ≤ ∑ i, |w i * f i * g i * h i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, w i * |f i| * |g i| * |h i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [abs_mul, abs_of_nonneg (hw i)]
    have h_pointwise : ∀ i,
        w i * |f i| * |g i| * |h i| / (α * β * γ) ≤
          (w i * |f i| ^ 3 / A + w i * |g i| ^ 3 / B + w i * |h i| ^ 3 / C) / 3 := by
      intro i
      have ham := am_gm_three
        (div_nonneg (abs_nonneg (f i)) (le_of_lt hα_pos))
        (div_nonneg (abs_nonneg (g i)) (le_of_lt hβ_pos))
        (div_nonneg (abs_nonneg (h i)) (le_of_lt hγ_pos))
      have hmul := mul_le_mul_of_nonneg_left ham (hw i)
      have hlhs :
          w i * ((|f i| / α) * (|g i| / β) * (|h i| / γ)) =
            w i * |f i| * |g i| * |h i| / (α * β * γ) := by
        field_simp [ne_of_gt hα_pos, ne_of_gt hβ_pos, ne_of_gt hγ_pos]
      have hrhs :
          w i * (((|f i| / α) ^ 3 + (|g i| / β) ^ 3 + (|h i| / γ) ^ 3) / 3) =
            (w i * |f i| ^ 3 / A + w i * |g i| ^ 3 / B + w i * |h i| ^ 3 / C) / 3 := by
        rw [div_pow, div_pow, div_pow, hα3, hβ3, hγ3]
        ring
      linarith
    have h_sum_le :
        (∑ i, w i * |f i| * |g i| * |h i|) / (α * β * γ) ≤ 1 := by
      calc (∑ i, w i * |f i| * |g i| * |h i|) / (α * β * γ)
          = ∑ i, w i * |f i| * |g i| * |h i| / (α * β * γ) := by
            rw [Finset.sum_div]
        _ ≤ ∑ i, (w i * |f i| ^ 3 / A + w i * |g i| ^ 3 / B + w i * |h i| ^ 3 / C) / 3 :=
            Finset.sum_le_sum fun i _ => h_pointwise i
        _ = ((∑ i, w i * |f i| ^ 3) / A + (∑ i, w i * |g i| ^ 3) / B +
              (∑ i, w i * |h i| ^ 3) / C) / 3 := by
            simp_rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div]
        _ = (A / A + B / B + C / C) / 3 := rfl
        _ = 1 := by
            field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos, ne_of_gt hC_pos]
            norm_num
    have h_main : ∑ i, w i * |f i| * |g i| * |h i| ≤ α * β * γ := by
      have hpos : 0 < α * β * γ := by positivity
      exact (div_le_one hpos).mp h_sum_le
    exact le_trans h_tri h_main

/-- **Theorem 1 (`su2_hk_character_ratio_and_3plane_holder_domination`):**
Combines:
1. Universal `SU(2)` heat-kernel leverage `exp(-3 / (2β)) < tanh(β)` for all `β > 0`, plus the
   certified `> 12×` separation at the Tomboulis–Yaffe wall `β₀ = 440687 / 1000000`:
   `exp(-3 / (2β₀)) < 34 / 1000`, `414 / 1000 < tanh(β₀)`, and `12 * exp(-3 / (2β₀)) < tanh(β₀)`.
2. Universal 3-plane `L³` domination `d * c_norm < d²` for every spin `j : ℕ` (`d = 2j + 1`) and
   `c_norm ∈ (0, d)`, plus exact WB 33 improvement ratios against Osterwalder–Seiler `d²` at
   `j = 1/2` (`> 1.8×`), `j = 1` (`> 2.5×`), and `j = 8` (`> 12.5×`).
3. Finite weighted 3-plane Haar `L³` Hölder inequality on any probability space `(ι, w)`. -/
theorem su2_hk_character_ratio_and_3plane_holder_domination :
    (∀ β : ℝ, 0 < β → Real.exp (-3 / (2 * β)) < Real.tanh β) ∧
    (Real.exp (-3 / (2 * ((440687 : ℝ) / 1000000))) < 34 / 1000 ∧
      (414 : ℝ) / 1000 < Real.tanh ((440687 : ℝ) / 1000000) ∧
      12 * Real.exp (-3 / (2 * ((440687 : ℝ) / 1000000))) <
        Real.tanh ((440687 : ℝ) / 1000000)) ∧
    (∀ (j : ℕ) (c_norm : ℝ),
      let d : ℝ := 2 * j + 1
      0 < c_norm → c_norm < d → d * c_norm < d ^ 2) ∧
    ((4 : ℝ) / (2217033 / 1000000) > 18 / 10 ∧
      (9 : ℝ) / (3492739 / 1000000) > 25 / 10 ∧
      (289 : ℝ) / (23113484 / 1000000) > 125 / 10) ∧
    (∀ {ι : Type*} [Fintype ι] (w f g h : ι → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      |∑ i, w i * f i * g i * h i| ≤
        (∑ i, w i * |f i| ^ 3) ^ (1 / 3 : ℝ) *
        (∑ i, w i * |g i| ^ 3) ^ (1 / 3 : ℝ) *
        (∑ i, w i * |h i| ^ 3) ^ (1 / 3 : ℝ)) := by
  refine ⟨su2_hk_lt_tanh, ?_, ?_, ?_, ?_⟩
  · refine ⟨su2_hk_at_ty_lt, tanh_at_ty_gt, ?_⟩
    linarith [su2_hk_at_ty_lt, tanh_at_ty_gt]
  · intro j c_norm d _ hc_lt
    have hd_pos : 0 < d := by positivity
    rw [sq]
    exact mul_lt_mul_of_pos_left hc_lt hd_pos
  · norm_num
  · intro ι _ w f g h hw _
    exact finite_weighted_l3_holder w f g h hw

/-! ## Section 2: `K_{4D}` Rigor Ladder & Heat-Kernel Break of the Tomboulis–Yaffe `Z₂` Wall -/

/-- **Theorem 2 (`wb33_k4d_entropy_slash_and_hk_beats_ty_0440687`).** Rational arithmetic on numbers
copied from `ym_wallbreaker33_results.json`. It does not prove that they bound anything:
1. The exact `K_{4D}` rigor ladder strictly descends from Klarner `50.2821` to WB 33's `Z₂`-even
   excess-degree bound `8.3138`, achieving a `> 6×` entropy slash.
2. The strict ordering of certified Fernandez–Procacci thresholds:
   `OS (0.07882) < Z₂_ref (0.08843) < WB33_Wilson (0.14073) < WB26_DS (0.4035) < TY_Z₂ (0.440687) < WB33_HK (0.45419)`
   together with positive margins over WB 26 (`+0.05069`) and `β_{Z₂}` (`+0.013503`).
3. Positivity of the numbers that the script reports as mass-gap and string-tension bounds at `β = 0.4035`
   (`m_LB = 1.674296875 ≥ 167429 / 100000 > 0`, `σ_LB ≥ 23923 / 10000 > 0`) and `β = 0.440687`
   (`m_LB = 0.406494140625 ≥ 40649 / 100000 > 0`, `σ_LB ≥ 17523 / 10000 > 0`). -/
theorem wb33_k4d_entropy_slash_and_hk_beats_ty_0440687 :
    -- 1. K_{4D} rigor ladder & > 6× reduction
    ((502821 : ℚ) / 10000 > 394073 / 10000 ∧
      (394073 : ℚ) / 10000 > 190118 / 10000 ∧
      (190118 : ℚ) / 10000 > 122788 / 10000 ∧
      (122788 : ℚ) / 10000 > 98160 / 10000 ∧
      (98160 : ℚ) / 10000 > 83138 / 10000 ∧
      (502821 : ℚ) / 83138 > 6) ∧
    -- 2. Certified β_cert^{FP} threshold ordering & margins
    ((7882 : ℚ) / 100000 < 8843 / 100000 ∧
      (8843 : ℚ) / 100000 < 14073 / 100000 ∧
      (14073 : ℚ) / 100000 < 4035 / 10000 ∧
      (4035 : ℚ) / 10000 < 440687 / 1000000 ∧
      (440687 : ℚ) / 1000000 < 45419 / 100000 ∧
      (45419 : ℚ) / 100000 - 4035 / 10000 = 5069 / 100000 ∧
      (45419 : ℚ) / 100000 - 440687 / 1000000 = 13503 / 1000000 ∧
      (14073 : ℚ) / 7882 > 178 / 100) ∧
    -- 3. Mass-gap & string-tension positivity margins at β = 0.4035 and β = 0.440687
    ((4 : ℚ) * (41857421875 / 100000000000) = 1674296875 / 1000000000 ∧
      (167429 : ℚ) / 100000 < 1674296875 / 1000000000 ∧
      (0 : ℚ) < 167429 / 100000 ∧
      (0 : ℚ) < 23923 / 10000 ∧
      (4 : ℚ) * (10162353515625 / 100000000000000) = 406494140625 / 1000000000000 ∧
      (40649 : ℚ) / 100000 < 406494140625 / 1000000000000 ∧
      (0 : ℚ) < 40649 / 100000 ∧
      (0 : ℚ) < 17523 / 10000) := by
  norm_num

/-! ## Section 3: Exact Genus-`g` Unbranched Closed-Surface Haar Weight & `Q_3` / Double-Cube Reduction -/

/-- **Theorem 3 (`exact_q3_and_double_cube_haargluing_exponent_identity`):**
1. Positivity of the exact genus-`g` unbranched closed-surface Haar weight `d ^ (2 - 2g) * u ^ n`
   for every `d > 0`, `u > 0`, genus `g : ℕ`, and plaquette count `n : ℕ`.
2. For genus `g = 0` (`S²` topology: `Q_3` with `n = 6`, hollow double-cube with `n = 10`,
   `Q_4` corner with `n = 12`), the exact weight equals `d² * uⁿ` — its Haar prefactor `d²` is
   strictly independent of the area `n`.
3. Strict domination over Osterwalder–Seiler:
   - `d² < d^(2n)` for all `d ≥ 2` and `n ≥ 2` (and hence `d² * uⁿ < d^(2n) * uⁿ` for `u > 0`),
   - `d² < dⁿ` for all `d ≥ 2` and `n ≥ 3` (the `d_jⁿ` baseline tabulated in WB 33).
4. Exact WB 33 `j = 1/2` (`d = 2`) reduction factors matching `geometry_reduction_vs_os`:
   `Q_3` (`64 / 4 = 16`), hollow double-cube (`1024 / 4 = 256`), and `Q_4` corner
   (`4096 / 4 = 1024`), as well as exact factorized edge-sharing 2-cube (`4096 / 16 = 256`)
   and 3-cube (`262144 / 64 = 4096`). -/
theorem exact_q3_and_double_cube_haargluing_exponent_identity :
    (∀ (d : ℝ) (g n : ℕ) (u : ℝ), 0 < d → 0 < u →
      0 < d ^ (2 - 2 * (g : ℤ)) * u ^ n) ∧
    (∀ (d : ℝ) (n : ℕ) (u : ℝ),
      d ^ (2 - 2 * ((0 : ℕ) : ℤ)) * u ^ n = d ^ 2 * u ^ n) ∧
    (∀ (d : ℝ) (n : ℕ), 2 ≤ d → 2 ≤ n → d ^ 2 < d ^ (2 * n)) ∧
    (∀ (d : ℝ) (n : ℕ), 2 ≤ d → 3 ≤ n → d ^ 2 < d ^ n) ∧
    (∀ (d : ℝ) (n : ℕ) (u : ℝ), 2 ≤ d → 2 ≤ n → 0 < u →
      d ^ 2 * u ^ n < d ^ (2 * n) * u ^ n) ∧
    ((2 : ℕ) ^ 6 / 2 ^ 2 = 16 ∧
      (2 : ℕ) ^ 10 / 2 ^ 2 = 256 ∧
      (2 : ℕ) ^ 12 / 2 ^ 2 = 1024 ∧
      (2 : ℕ) ^ 12 / (2 ^ 2 * 2 ^ 2) = 256 ∧
      (2 : ℕ) ^ 18 / (2 ^ 2 * 2 ^ 2 * 2 ^ 2) = 4096) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d g n u hd hu
    exact mul_pos (zpow_pos hd _) (pow_pos hu _)
  · intro d n u
    norm_num
  · intro d n hd hn
    have hd1 : 1 < d := by linarith
    have hexp : 2 < 2 * n := by omega
    exact pow_lt_pow_right₀ hd1 hexp
  · intro d n hd hn
    have hd1 : 1 < d := by linarith
    have hexp : 2 < n := by omega
    exact pow_lt_pow_right₀ hd1 hexp
  · intro d n u hd hn hu
    have hd1 : 1 < d := by linarith
    have hexp : 2 < 2 * n := by omega
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hd1 hexp) (pow_pos hu n)
  · norm_num

#print axioms su2_hk_character_ratio_and_3plane_holder_domination
#print axioms wb33_k4d_entropy_slash_and_hk_beats_ty_0440687
#print axioms exact_q3_and_double_cube_haargluing_exponent_identity

end SubGoal1WB33HeatKernelBreak
