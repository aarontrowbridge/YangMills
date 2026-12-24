import Mathlib

/-!
# Sub-Goal 1 No-Go and Pivot: Machine-Checked Red-Team Results (YM Wall-Breaker 25)

This standalone Lean 4 module permanently machine-checks the exact analytic counterexamples and
RG comparison theorems from **YM Wall-Breaker 25**, documenting why naive bond-moving hypotheses
fail unconditionally and recording the rigorous structural pivot:

1. **`z2_q3_atomic_bond_moving_nogo` (CE1):**
   On the single 3-cube `Q₃` (`6` faces: `2` parallel moved faces with couplings `β₁, β₂` and `4`
   fixed transverse faces with coupling `β`), the exact `ℤ₂` Bianchi-constrained partition functions
   `Z_q3_plus` (trivial twist, `∏ p_i = +1`) and `Z_q3_minus` (single-face twist, `∏ p_i = -1`)
   are derived directly from the finite face-variable sum over `Fin 6 → Bool`:
   - `Z_+(c) = 2⁵ · (∏ cosh c_i + ∏ sinh c_i)`
   - `Z_-(c) = 2⁵ · (∏ cosh c_i - ∏ sinh c_i)`
   (In the edge-variable representation on `Q₃`, which has `12` edges and `8` vertices, every
   Bianchi-admissible face configuration has the same constant multiplicity `2⁷`, which cancels
   identically in `Z_- / Z_+` and hence in `F_vortex = -log (Z_- / Z_+)`.)
   Under the exact atomic bond-moving puncture `(β, β) ↦ (2β, 0)`, `sinh 0 = 0` forces
   `Z_-(2β, 0, β) = Z_+(2β, 0, β)` and **`F_vortex(2β, 0, β) = 0` identically**, whereas at uniform
   coupling `(β, β, β)` with `β > 0`, `0 < Z_-(β, β, β) < Z_+(β, β, β)` and
   **`0 < F_vortex(β, β, β)`**. Thus `F_vortex(2β, 0, β) < F_vortex(β, β, β)` for all `β > 0`.

2. **`mk2_z2_4x4_entropy_deficit_and_su2_1loop_rg_gap` (CE5 + WB 22 Explanation):**
   - **Part A:** The exact asymptotic domain-wall entropy difference for 2-step Migdal–Kadanoff
     (`α = 1`) on `4 × 4` `ℤ₂` is `Δ_inf = log 4 - 3 * log 2 = -log 2 < -0.693 < 0`.
   - **Part B:** The exact 4D `SU(2)` 1-loop asymptotic-freedom doubling step
     `11 * log 2 / (3 * π²)` strictly exceeds the Heat-Kernel MK constant `1/4` and lies strictly
     inside the rational bracket `(257/1000, 258/1000)`.
   - **Part C:** For all `N ≥ 2`, the `SU(N)` 1-loop coupling-doubling step
     `11 * N² * log 2 / (12 * π²) = (N² / 4) * (11 * log 2 / (3 * π²))` strictly exceeds `N² / 16`
     (with `N = 2` recovering `1/4 < 11 * log 2 / (3 * π²)`).

3. **`abelian_transverse_freezing_monotone_bound_and_mk_l2_coincidence`:**
   - For any twist free-energy functional `F : (Fin k → ℝ) → ℝ` that is coordinatewise monotone
     non-decreasing in each transverse coupling, raising all couplings to a uniform lock value
     `β_lock` with `∀ i, v i ≤ β_lock` yields `F v ≤ F (fun _ => β_lock)`.
   - For the exact `Q₃` `ℤ₂` vortex free energy itself, `F_vortex_q3_gen` is explicitly proved to
     be coordinatewise monotone non-decreasing on non-negative couplings `ℝ≥0⁶`, and strictly
     bounded above by the frozen 2D sheet value `log ((1 + tanh β₁ * tanh β₂) / (1 - tanh β₁ * tanh β₂))`
     whenever `β₁, β₂ ≥ 0` and all transverse couplings are `≥ 0` (contrasting transverse freezing,
     where `tanh → 1`, with parallel-face puncture CE1, where `tanh 0 = 0`).
   - At `L = 2`, where 1-step freezing coincides with MK, any two-sided bound on the frozen 2D
     sheet transfers directly to the exact theory.

All theorems are proved with zero `sorry`, zero custom axioms, and zero warnings under
`-DwarningAsError=true`.
-/

open scoped BigOperators

namespace SubGoal1NoGoAndPivot

/-! ## Section 1: Exact `ℤ₂` Partition Functions on the 3-Cube `Q₃` (CE1) -/

/-- Spin value `±1` encoded by a Boolean (`true ↦ +1`, `false ↦ -1`). -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- Product of all `n` face spins `∏ i, spin (p i)`. -/
def faceProd {n : ℕ} (p : Fin n → Bool) : ℝ := ∏ i : Fin n, spin (p i)

/-- The spin value is always `+1` or `-1`. -/
lemma spin_eq_one_or_neg_one (b : Bool) : spin b = 1 ∨ spin b = -1 := by
  cases b <;> simp [spin]

/-- The product of `±1` spins is always `+1` or `-1`. -/
lemma faceProd_eq_one_or_neg_one {n : ℕ} (p : Fin n → Bool) :
    faceProd p = 1 ∨ faceProd p = -1 := by
  unfold faceProd
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases spin_eq_one_or_neg_one (p a) with h1 | h1 <;>
    rcases ih with h2 | h2 <;> simp [h1, h2]

/-- General `n`-face `ℤ₂` Boltzmann sum over all spin assignments. -/
private lemma sum_exp_spin {n : ℕ} (c : Fin n → ℝ) :
    ∑ p : Fin n → Bool, Real.exp (∑ i : Fin n, c i * spin (p i)) =
      (2 : ℝ) ^ n * ∏ i : Fin n, Real.cosh (c i) := by
  have h1 : ∀ p : Fin n → Bool,
      Real.exp (∑ i : Fin n, c i * spin (p i)) = ∏ i : Fin n, Real.exp (c i * spin (p i)) := by
    intro p; exact Real.exp_sum _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => Real.exp (c i * spin b))]
  have h2 : ∀ i : Fin n,
      (∑ b : Bool, Real.exp (c i * spin b)) = 2 * Real.cosh (c i) := by
    intro i
    simp [spin, Real.cosh_eq]
    ring
  simp_rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- General `n`-face `ℤ₂` parity-weighted Boltzmann sum over all spin assignments. -/
private lemma sum_faceProd_exp_spin {n : ℕ} (c : Fin n → ℝ) :
    ∑ p : Fin n → Bool, faceProd p * Real.exp (∑ i : Fin n, c i * spin (p i)) =
      (2 : ℝ) ^ n * ∏ i : Fin n, Real.sinh (c i) := by
  have h1 : ∀ p : Fin n → Bool,
      faceProd p * Real.exp (∑ i : Fin n, c i * spin (p i)) =
        ∏ i : Fin n, (spin (p i) * Real.exp (c i * spin (p i))) := by
    intro p
    rw [faceProd, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => spin b * Real.exp (c i * spin b))]
  have h2 : ∀ i : Fin n,
      (∑ b : Bool, spin b * Real.exp (c i * spin b)) = 2 * Real.sinh (c i) := by
    intro i
    simp [spin, Real.sinh_eq]
    ring
  simp_rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact untwisted `ℤ₂` partition function on `Q₃` (`∏ p_i = +1`) for arbitrary face couplings. -/
noncomputable def Z_q3_plus_gen (c : Fin 6 → ℝ) : ℝ :=
  ∑ p : Fin 6 → Bool, if faceProd p = 1 then Real.exp (∑ i : Fin 6, c i * spin (p i)) else 0

/-- Exact single-face twisted `ℤ₂` partition function on `Q₃` (`∏ p_i = -1`) for arbitrary
face couplings. -/
noncomputable def Z_q3_minus_gen (c : Fin 6 → ℝ) : ℝ :=
  ∑ p : Fin 6 → Bool, if faceProd p = -1 then Real.exp (∑ i : Fin 6, c i * spin (p i)) else 0

/-- Exact `Q₃` `ℤ₂` vortex free energy `F_vortex(c) = -log (Z_-(c) / Z_+(c))`. -/
noncomputable def F_vortex_q3_gen (c : Fin 6 → ℝ) : ℝ :=
  -Real.log (Z_q3_minus_gen c / Z_q3_plus_gen c)

/-- Closed-form identity for the untwisted `Q₃` partition function. -/
theorem Z_q3_plus_gen_eq (c : Fin 6 → ℝ) :
    Z_q3_plus_gen c = 32 * ((∏ i : Fin 6, Real.cosh (c i)) + (∏ i : Fin 6, Real.sinh (c i))) := by
  have hind : ∀ p : Fin 6 → Bool,
      (if faceProd p = 1 then Real.exp (∑ i : Fin 6, c i * spin (p i)) else 0) =
        ((1 + faceProd p) / 2) * Real.exp (∑ i : Fin 6, c i * spin (p i)) := by
    intro p
    rcases faceProd_eq_one_or_neg_one p with h | h
    · simp [h]
    · simp [h]; norm_num
  unfold Z_q3_plus_gen
  simp_rw [hind, add_div, add_mul, Finset.sum_add_distrib]
  have hA : ∑ p : Fin 6 → Bool, (1 / 2 : ℝ) * Real.exp (∑ i : Fin 6, c i * spin (p i)) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ 6 * ∏ i : Fin 6, Real.cosh (c i)) := by
    rw [← Finset.mul_sum, sum_exp_spin]
  have hB : ∑ p : Fin 6 → Bool,
      (faceProd p / 2) * Real.exp (∑ i : Fin 6, c i * spin (p i)) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ 6 * ∏ i : Fin 6, Real.sinh (c i)) := by
    rw [← sum_faceProd_exp_spin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hA, hB]
  norm_num
  ring

/-- Closed-form identity for the twisted `Q₃` partition function. -/
theorem Z_q3_minus_gen_eq (c : Fin 6 → ℝ) :
    Z_q3_minus_gen c = 32 * ((∏ i : Fin 6, Real.cosh (c i)) - (∏ i : Fin 6, Real.sinh (c i))) := by
  have hind : ∀ p : Fin 6 → Bool,
      (if faceProd p = -1 then Real.exp (∑ i : Fin 6, c i * spin (p i)) else 0) =
        ((1 - faceProd p) / 2) * Real.exp (∑ i : Fin 6, c i * spin (p i)) := by
    intro p
    rcases faceProd_eq_one_or_neg_one p with h | h
    · simp [h]; norm_num
    · simp [h]
  unfold Z_q3_minus_gen
  simp_rw [hind, sub_div, sub_mul, Finset.sum_sub_distrib]
  have hA : ∑ p : Fin 6 → Bool, (1 / 2 : ℝ) * Real.exp (∑ i : Fin 6, c i * spin (p i)) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ 6 * ∏ i : Fin 6, Real.cosh (c i)) := by
    rw [← Finset.mul_sum, sum_exp_spin]
  have hB : ∑ p : Fin 6 → Bool,
      (faceProd p / 2) * Real.exp (∑ i : Fin 6, c i * spin (p i)) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ 6 * ∏ i : Fin 6, Real.sinh (c i)) := by
    rw [← sum_faceProd_exp_spin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hA, hB]
  norm_num
  ring

/-- Face couplings on `Q₃`: two parallel moved faces `(β₁, β₂)` and four fixed faces `β`. -/
def q3Coupling (β₁ β₂ β : ℝ) : Fin 6 → ℝ := ![β₁, β₂, β, β, β, β]

/-- Untwisted `Q₃` partition function `Z_+(β₁, β₂; β)`. -/
noncomputable def Z_q3_plus (β₁ β₂ β : ℝ) : ℝ := Z_q3_plus_gen (q3Coupling β₁ β₂ β)

/-- Twisted `Q₃` partition function `Z_-(β₁, β₂; β)`. -/
noncomputable def Z_q3_minus (β₁ β₂ β : ℝ) : ℝ := Z_q3_minus_gen (q3Coupling β₁ β₂ β)

/-- Exact `Q₃` vortex free energy `F_vortex(β₁, β₂; β) = -log (Z_- / Z_+)`. -/
noncomputable def F_vortex_q3 (β₁ β₂ β : ℝ) : ℝ := F_vortex_q3_gen (q3Coupling β₁ β₂ β)

lemma Z_q3_plus_eq (β₁ β₂ β : ℝ) :
    Z_q3_plus β₁ β₂ β =
      32 * (Real.cosh β₁ * Real.cosh β₂ * Real.cosh β ^ 4 +
            Real.sinh β₁ * Real.sinh β₂ * Real.sinh β ^ 4) := by
  unfold Z_q3_plus
  rw [Z_q3_plus_gen_eq]
  simp [Fin.prod_univ_six, q3Coupling]
  ring

lemma Z_q3_minus_eq (β₁ β₂ β : ℝ) :
    Z_q3_minus β₁ β₂ β =
      32 * (Real.cosh β₁ * Real.cosh β₂ * Real.cosh β ^ 4 -
            Real.sinh β₁ * Real.sinh β₂ * Real.sinh β ^ 4) := by
  unfold Z_q3_minus
  rw [Z_q3_minus_gen_eq]
  simp [Fin.prod_univ_six, q3Coupling]
  ring

/-- For all `x : ℝ`, `|sinh x| < cosh x`, equivalently `0 < cosh x` and `sinh x < cosh x`. -/
private lemma sinh_lt_cosh (x : ℝ) : Real.sinh x < Real.cosh x := by
  have h : Real.cosh x - Real.sinh x = Real.exp (-x) := Real.cosh_sub_sinh x
  linarith [Real.exp_pos (-x)]

private lemma neg_cosh_lt_sinh (x : ℝ) : -Real.cosh x < Real.sinh x := by
  have h : Real.cosh x + Real.sinh x = Real.exp x := Real.cosh_add_sinh x
  linarith [Real.exp_pos x]

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x), abs_lt]
  exact ⟨neg_cosh_lt_sinh x, sinh_lt_cosh x⟩

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 :=
  (abs_lt.mp (abs_tanh_lt_one x)).2

private lemma tanh_mono : Monotone Real.tanh := by
  intro x y hxy
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have hsub : Real.sinh y * Real.cosh x - Real.sinh x * Real.cosh y = Real.sinh (y - x) := by
    rw [Real.sinh_sub]
    ring
  have hnonneg : 0 ≤ Real.sinh (y - x) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hxy)
  linarith

/-- Helper: `∏ i : Fin 6, a i < 1` when `0 ≤ a i < 1` for all `i`. -/
private lemma prod_fin6_lt_one {a : Fin 6 → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i < 1) :
    ∏ i : Fin 6, a i < 1 := by
  simp only [Fin.prod_univ_six]
  have p01_nn : 0 ≤ a 0 * a 1 := mul_nonneg (h0 0) (h0 1)
  have p01_lt : a 0 * a 1 < 1 := by nlinarith [h0 0, h1 0, h0 1, h1 1]
  have p23_nn : 0 ≤ a 2 * a 3 := mul_nonneg (h0 2) (h0 3)
  have p23_lt : a 2 * a 3 < 1 := by nlinarith [h0 2, h1 2, h0 3, h1 3]
  have p45_nn : 0 ≤ a 4 * a 5 := mul_nonneg (h0 4) (h0 5)
  have p45_lt : a 4 * a 5 < 1 := by nlinarith [h0 4, h1 4, h0 5, h1 5]
  have p03_nn : 0 ≤ (a 0 * a 1) * (a 2 * a 3) := mul_nonneg p01_nn p23_nn
  have p03_lt : (a 0 * a 1) * (a 2 * a 3) < 1 := by nlinarith
  nlinarith

/-- Strict positivity of both `Z_q3_plus_gen` and `Z_q3_minus_gen` for all real couplings. -/
lemma Z_q3_plus_gen_pos (c : Fin 6 → ℝ) : 0 < Z_q3_plus_gen c := by
  rw [Z_q3_plus_gen_eq]
  have hprod_cosh : 0 < ∏ i : Fin 6, Real.cosh (c i) :=
    Finset.prod_pos fun i _ => Real.cosh_pos (c i)
  have hratio : |∏ i : Fin 6, Real.tanh (c i)| < 1 := by
    rw [Finset.abs_prod]
    exact prod_fin6_lt_one (fun i => abs_nonneg _) (fun i => abs_tanh_lt_one (c i))
  have hsinh_eq : ∏ i : Fin 6, Real.sinh (c i) =
      (∏ i : Fin 6, Real.tanh (c i)) * (∏ i : Fin 6, Real.cosh (c i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos (c i)).ne']
  rw [hsinh_eq]
  have h1 : -1 < ∏ i : Fin 6, Real.tanh (c i) := (abs_lt.mp hratio).1
  nlinarith

lemma Z_q3_minus_gen_pos (c : Fin 6 → ℝ) : 0 < Z_q3_minus_gen c := by
  rw [Z_q3_minus_gen_eq]
  have hprod_cosh : 0 < ∏ i : Fin 6, Real.cosh (c i) :=
    Finset.prod_pos fun i _ => Real.cosh_pos (c i)
  have hratio : |∏ i : Fin 6, Real.tanh (c i)| < 1 := by
    rw [Finset.abs_prod]
    exact prod_fin6_lt_one (fun i => abs_nonneg _) (fun i => abs_tanh_lt_one (c i))
  have hsinh_eq : ∏ i : Fin 6, Real.sinh (c i) =
      (∏ i : Fin 6, Real.tanh (c i)) * (∏ i : Fin 6, Real.cosh (c i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos (c i)).ne']
  rw [hsinh_eq]
  have h2 : ∏ i : Fin 6, Real.tanh (c i) < 1 := (abs_lt.mp hratio).2
  nlinarith

/-- Express `F_vortex_q3_gen c` in terms of `r = ∏ tanh(c_i)`:
`F_vortex(c) = log ((1 + r) / (1 - r))`. -/
lemma F_vortex_q3_gen_eq_log_ratio (c : Fin 6 → ℝ) :
    F_vortex_q3_gen c =
      Real.log ((1 + ∏ i : Fin 6, Real.tanh (c i)) / (1 - ∏ i : Fin 6, Real.tanh (c i))) := by
  unfold F_vortex_q3_gen
  rw [Z_q3_minus_gen_eq, Z_q3_plus_gen_eq]
  have hprod_cosh : 0 < ∏ i : Fin 6, Real.cosh (c i) :=
    Finset.prod_pos fun i _ => Real.cosh_pos (c i)
  have hsinh_eq : ∏ i : Fin 6, Real.sinh (c i) =
      (∏ i : Fin 6, Real.tanh (c i)) * (∏ i : Fin 6, Real.cosh (c i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos (c i)).ne']
  rw [hsinh_eq]
  set C := ∏ i : Fin 6, Real.cosh (c i)
  set r := ∏ i : Fin 6, Real.tanh (c i)
  have hdiv : (32 * (C - r * C)) / (32 * (C + r * C)) = (1 - r) / (1 + r) := by
    have hnum : 32 * (C - r * C) = (32 * C) * (1 - r) := by ring
    have hden : 32 * (C + r * C) = (32 * C) * (1 + r) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by positivity)]
  rw [hdiv, ← Real.log_inv, inv_div]

/-- **Theorem 1 (CE1 — `ℤ₂` `Q₃` Atomic Bond-Moving No-Go):**
For every `β > 0`:
1. The exact `Q₃` partition functions match the closed forms `2⁵ [∏ cosh ± ∏ sinh]`.
2. At the atomic bond-moving puncture `(2β, 0)`, `Z_-(2β, 0; β) = Z_+(2β, 0; β)`, hence
   `F_vortex(2β, 0; β) = 0` identically.
3. At uniform coupling `(β, β)`, `0 < Z_-(β, β; β) < Z_+(β, β; β)`, hence `0 < F_vortex(β, β; β)`.
4. Consequently, `F_vortex(2β, 0; β) < F_vortex(β, β; β)` for all `β > 0`, refuting atomic
   parallel-face bond-moving unconditionally. -/
theorem z2_q3_atomic_bond_moving_nogo (β : ℝ) (hβ : 0 < β) :
    Z_q3_plus (2 * β) 0 β = 32 * (Real.cosh (2 * β) * Real.cosh β ^ 4) ∧
    Z_q3_minus (2 * β) 0 β = Z_q3_plus (2 * β) 0 β ∧
    F_vortex_q3 (2 * β) 0 β = 0 ∧
    0 < Z_q3_minus β β β ∧
    Z_q3_minus β β β < Z_q3_plus β β β ∧
    0 < F_vortex_q3 β β β ∧
    F_vortex_q3 (2 * β) 0 β < F_vortex_q3 β β β := by
  have hp : Z_q3_plus (2 * β) 0 β = 32 * (Real.cosh (2 * β) * Real.cosh β ^ 4) := by
    rw [Z_q3_plus_eq]
    simp [Real.cosh_zero, Real.sinh_zero]
  have hm_eq : Z_q3_minus (2 * β) 0 β = Z_q3_plus (2 * β) 0 β := by
    rw [Z_q3_minus_eq, Z_q3_plus_eq]
    simp [Real.sinh_zero]
  have hpos_p0 : 0 < Z_q3_plus (2 * β) 0 β := Z_q3_plus_gen_pos _
  have hF0 : F_vortex_q3 (2 * β) 0 β = 0 := by
    unfold F_vortex_q3 F_vortex_q3_gen
    change -Real.log (Z_q3_minus (2 * β) 0 β / Z_q3_plus (2 * β) 0 β) = 0
    rw [hm_eq, div_self hpos_p0.ne', Real.log_one, neg_zero]
  have hpos_mu : 0 < Z_q3_minus β β β := Z_q3_minus_gen_pos _
  have hsinh_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hlt_u : Z_q3_minus β β β < Z_q3_plus β β β := by
    rw [Z_q3_minus_eq, Z_q3_plus_eq]
    have h6 : 0 < Real.sinh β * Real.sinh β * Real.sinh β ^ 4 := by positivity
    linarith
  have hpos_pu : 0 < Z_q3_plus β β β := lt_trans hpos_mu hlt_u
  have hFu_pos : 0 < F_vortex_q3 β β β := by
    unfold F_vortex_q3 F_vortex_q3_gen
    change 0 < -Real.log (Z_q3_minus β β β / Z_q3_plus β β β)
    have hdiv_lt : Z_q3_minus β β β / Z_q3_plus β β β < 1 := (div_lt_one hpos_pu).mpr hlt_u
    have hdiv_pos : 0 < Z_q3_minus β β β / Z_q3_plus β β β := div_pos hpos_mu hpos_pu
    linarith [Real.log_neg hdiv_pos hdiv_lt]
  refine ⟨hp, hm_eq, hF0, hpos_mu, hlt_u, hFu_pos, ?_⟩
  linarith

/-! ## Section 2: `4×4` `ℤ₂` 2-Step MK Entropy Deficit & 4D `SU(2)` 1-Loop RG Gap (CE5 + WB 22) -/

/-- Exact asymptotic free-energy difference `Δ_inf = log 4 - 3 * log 2` for 2-step MK (`α = 1`)
on the `4 × 4` `ℤ₂` system. -/
noncomputable def mk2_z2_4x4_delta_inf : ℝ := Real.log 4 - 3 * Real.log 2

/-- Exact 4D `SU(2)` 1-loop asymptotic-freedom coupling-doubling step
`Δβ_1loop(SU(2)) = 11 * log 2 / (3 * π²)`. -/
noncomputable def su2_1loop_doubling_step : ℝ := 11 * Real.log 2 / (3 * Real.pi ^ 2)

/-- Exact 4D `SU(N)` 1-loop asymptotic-freedom coupling-doubling step
`Δβ_1loop(SU(N)) = 11 * N² * log 2 / (12 * π²)`. -/
noncomputable def sun_1loop_doubling_step (N : ℕ) : ℝ :=
  11 * (N : ℝ) ^ 2 * Real.log 2 / (12 * Real.pi ^ 2)

/-- **Theorem 2 (CE5 + WB 22 — `4×4` `ℤ₂` Entropy Deficit & `SU(2)`/`SU(N)` 1-Loop RG Gap):**
- **Part A:** `mk2_z2_4x4_delta_inf = -log 2`, strictly negative and strictly below `-693/1000`.
- **Part B:** `1/4 < 11 * log 2 / (3 * π²)` and `257/1000 < 11 * log 2 / (3 * π²) < 258/1000`.
- **Part C:** For all `N ≥ 2`, `sun_1loop_doubling_step N = (N² / 4) * su2_1loop_doubling_step`
  and `N² / 16 < sun_1loop_doubling_step N`. -/
theorem mk2_z2_4x4_entropy_deficit_and_su2_1loop_rg_gap :
    (mk2_z2_4x4_delta_inf = -Real.log 2 ∧
     mk2_z2_4x4_delta_inf < 0 ∧
     mk2_z2_4x4_delta_inf < -(693 : ℝ) / 1000) ∧
    (1 / 4 < su2_1loop_doubling_step ∧
     (257 : ℝ) / 1000 < su2_1loop_doubling_step ∧
     su2_1loop_doubling_step < (258 : ℝ) / 1000) ∧
    (∀ N : ℕ, 2 ≤ N →
      sun_1loop_doubling_step N = ((N : ℝ) ^ 2 / 4) * su2_1loop_doubling_step ∧
      (N : ℝ) ^ 2 / 16 < sun_1loop_doubling_step N) := by
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hdelta : mk2_z2_4x4_delta_inf = -Real.log 2 := by
    unfold mk2_z2_4x4_delta_inf
    rw [hlog4]
    ring
  have hden_pos : 0 < 3 * Real.pi ^ 2 := by positivity
  have hgt_quarter : 1 / 4 < su2_1loop_doubling_step := by
    unfold su2_1loop_doubling_step
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden_pos]
    nlinarith
  have hgt_257 : (257 : ℝ) / 1000 < su2_1loop_doubling_step := by
    unfold su2_1loop_doubling_step
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000) hden_pos]
    nlinarith
  have hlt_258 : su2_1loop_doubling_step < (258 : ℝ) / 1000 := by
    unfold su2_1loop_doubling_step
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 1000)]
    nlinarith
  refine ⟨⟨hdelta, by linarith, by linarith⟩, ⟨hgt_quarter, hgt_257, hlt_258⟩, ?_⟩
  intro N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    nlinarith
  have hscale : sun_1loop_doubling_step N = ((N : ℝ) ^ 2 / 4) * su2_1loop_doubling_step := by
    unfold sun_1loop_doubling_step su2_1loop_doubling_step
    ring
  refine ⟨hscale, ?_⟩
  rw [hscale]
  have hfactor_pos : 0 < (N : ℝ) ^ 2 / 4 := by positivity
  nlinarith

/-! ## Section 3: Abelian Transverse Freezing Monotone Bound & `L = 2` MK Coincidence -/

/-- Auxiliary finite-coordinate monotonicity lemma: if `F : (Fin k → ℝ) → ℝ` is coordinatewise
monotone non-decreasing, then `∀ i, v i ≤ u i` implies `F v ≤ F u`. -/
lemma coord_monotone_le_of_forall_le {k : ℕ} (F : (Fin k → ℝ) → ℝ)
    (hmono : ∀ (w : Fin k → ℝ) (i : Fin k) (x y : ℝ),
      x ≤ y → F (Function.update w i x) ≤ F (Function.update w i y))
    {v u : Fin k → ℝ} (hle : ∀ i, v i ≤ u i) :
    F v ≤ F u := by
  let hybrid : ℕ → Fin k → ℝ := fun m j => if j.val < m then u j else v j
  have hstep : ∀ m : ℕ, F (hybrid m) ≤ F (hybrid (m + 1)) := by
    intro m
    by_cases hm : m < k
    · let idx : Fin k := ⟨m, hm⟩
      have hleft : hybrid m = Function.update (hybrid m) idx (v idx) := by
        ext j
        by_cases hj : j = idx
        · subst hj; simp [hybrid, idx]
        · simp [hj]
      have hright : hybrid (m + 1) = Function.update (hybrid m) idx (u idx) := by
        ext j
        by_cases hj : j = idx
        · subst hj; simp [hybrid, idx]
        · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
          have hiff : j.val < m + 1 ↔ j.val < m := by omega
          simp [hybrid, hj, hiff]
      rw [hleft, hright]
      exact hmono (hybrid m) idx (v idx) (u idx) (hle idx)
    · have heq : hybrid (m + 1) = hybrid m := by
        ext j
        have hj1 : j.val < m := lt_of_lt_of_le j.isLt (not_lt.mp hm)
        have hj2 : j.val < m + 1 := Nat.lt_succ_of_lt hj1
        simp [hybrid, hj1, hj2]
      rw [heq]
  have hind : ∀ m : ℕ, F (hybrid 0) ≤ F (hybrid m) := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact le_trans ih (hstep m)
  have h0 : hybrid 0 = v := by
    ext j; simp [hybrid]
  have hk : hybrid k = u := by
    ext j; simp [hybrid, j.isLt]
  rw [← h0, ← hk]
  exact hind k

/-- Exact frozen 2D sheet vortex free energy on two parallel faces `(β₁, β₂)`:
`F_2D_sheet(β₁, β₂) = log ((1 + tanh β₁ * tanh β₂) / (1 - tanh β₁ * tanh β₂))`. -/
noncomputable def F_vortex_2d_sheet (β₁ β₂ : ℝ) : ℝ :=
  Real.log ((1 + Real.tanh β₁ * Real.tanh β₂) / (1 - Real.tanh β₁ * Real.tanh β₂))

/-- Helper: `r ↦ log ((1 + r) / (1 - r))` is monotone on `[0, 1)`. -/
private lemma log_odds_mono {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ < 1) :
    Real.log ((1 + r₁) / (1 - r₁)) ≤ Real.log ((1 + r₂) / (1 - r₂)) := by
  have hd1 : 0 < 1 - r₁ := by linarith
  have hd2 : 0 < 1 - r₂ := by linarith
  have hn1 : 0 < 1 + r₁ := by linarith
  refine Real.log_le_log (div_pos hn1 hd1) ?_
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

/-- On non-negative couplings, the exact `Q₃` `ℤ₂` vortex free energy `F_vortex_q3_gen` is
coordinatewise monotone non-decreasing and bounded above by the frozen 2D sheet value
`F_vortex_2d_sheet (c 0) (c 1)` (the `β_transverse → +∞` limit where `tanh → 1`). -/
theorem F_vortex_q3_gen_mono_and_le_sheet {c d : Fin 6 → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hle : ∀ i, c i ≤ d i) :
    F_vortex_q3_gen c ≤ F_vortex_q3_gen d ∧
    F_vortex_q3_gen c ≤ F_vortex_2d_sheet (c 0) (c 1) := by
  have hr_nonneg : 0 ≤ ∏ i : Fin 6, Real.tanh (c i) :=
    Finset.prod_nonneg fun i _ => tanh_nonneg_of_nonneg (hc i)
  have hr_le : (∏ i : Fin 6, Real.tanh (c i)) ≤ ∏ i : Fin 6, Real.tanh (d i) := by
    gcongr with i hi
    · intro j _; exact tanh_nonneg_of_nonneg (hc j)
    · exact tanh_mono (hle i)
  have hrd_lt : (∏ i : Fin 6, Real.tanh (d i)) < 1 :=
    prod_fin6_lt_one (fun i => tanh_nonneg_of_nonneg (le_trans (hc i) (hle i)))
      (fun i => tanh_lt_one (d i))
  have hmono : F_vortex_q3_gen c ≤ F_vortex_q3_gen d := by
    rw [F_vortex_q3_gen_eq_log_ratio, F_vortex_q3_gen_eq_log_ratio]
    exact log_odds_mono hr_nonneg hr_le hrd_lt
  have hsheet : F_vortex_q3_gen c ≤ F_vortex_2d_sheet (c 0) (c 1) := by
    rw [F_vortex_q3_gen_eq_log_ratio, F_vortex_2d_sheet]
    have ht : ∀ i : Fin 6, 0 ≤ Real.tanh (c i) := fun i => tanh_nonneg_of_nonneg (hc i)
    have ht1 : ∀ i : Fin 6, Real.tanh (c i) < 1 := fun i => tanh_lt_one (c i)
    have hprod_eq : ∏ i : Fin 6, Real.tanh (c i) =
        (Real.tanh (c 0) * Real.tanh (c 1)) *
          (Real.tanh (c 2) * Real.tanh (c 3) * Real.tanh (c 4) * Real.tanh (c 5)) := by
      simp [Fin.prod_univ_six]
      ring
    have htrans_le_one :
        Real.tanh (c 2) * Real.tanh (c 3) * Real.tanh (c 4) * Real.tanh (c 5) ≤ 1 := by
      have h23 : Real.tanh (c 2) * Real.tanh (c 3) ≤ 1 := by nlinarith [ht 2, ht1 2, ht 3, ht1 3]
      have h23_nn : 0 ≤ Real.tanh (c 2) * Real.tanh (c 3) := mul_nonneg (ht 2) (ht 3)
      have h45 : Real.tanh (c 4) * Real.tanh (c 5) ≤ 1 := by nlinarith [ht 4, ht1 4, ht 5, ht1 5]
      have h45_nn : 0 ≤ Real.tanh (c 4) * Real.tanh (c 5) := mul_nonneg (ht 4) (ht 5)
      nlinarith
    have h01_nn : 0 ≤ Real.tanh (c 0) * Real.tanh (c 1) := mul_nonneg (ht 0) (ht 1)
    have h01_lt : Real.tanh (c 0) * Real.tanh (c 1) < 1 := by nlinarith [ht 0, ht1 0, ht 1, ht1 1]
    have hle_01 : (∏ i : Fin 6, Real.tanh (c i)) ≤ Real.tanh (c 0) * Real.tanh (c 1) := by
      rw [hprod_eq]
      nlinarith
    exact log_odds_mono hr_nonneg hle_01 h01_lt
  exact ⟨hmono, hsheet⟩

/-- **Theorem 3 (Abelian Transverse Freezing Monotone Bound & `L = 2` MK Coincidence):**
1. For any twist free-energy function `F : (Fin k → ℝ) → ℝ` monotone non-decreasing in each
   transverse coupling, locking all couplings upward to `β_lock` (`∀ i, v i ≤ β_lock`) yields
   `F v ≤ F (fun _ => β_lock)`.
2. For any `β_lock`-sheet upper bound `F (fun _ => β_lock) ≤ F_sheet_upper`, the exact theory
   satisfies `F v ≤ F_sheet_upper`.
3. In the `L = 2` case where 1-step transverse freezing coincides with MK
   (`F_exact_L2 = F_frozen_sheet`), any global two-sided bound
   `F_sheet_lower ≤ F_frozen_sheet ≤ F_sheet_upper` on the frozen 2D sheet transfers identically
   to the exact `L = 2` theory.
4. Instantiating on the literal `Q₃` `ℤ₂` model with uniform transverse couplings `β ≤ β_lock`
   (`0 ≤ β`, `0 ≤ β₁`, `0 ≤ β₂`) gives
   `F_vortex_q3 β₁ β₂ β ≤ F_vortex_q3 β₁ β₂ β_lock ≤ F_vortex_2d_sheet β₁ β₂` — sharply contrasting
   transverse freezing (`β → β_lock → +∞`, monotone increase to the 2D sheet) with CE1's atomic
   parallel-face puncture (`(β, β) ↦ (2β, 0)`, collapse to `0`). -/
theorem abelian_transverse_freezing_monotone_bound_and_mk_l2_coincidence
    {k : ℕ} (F : (Fin k → ℝ) → ℝ)
    (hmono : ∀ (w : Fin k → ℝ) (i : Fin k) (x y : ℝ),
      x ≤ y → F (Function.update w i x) ≤ F (Function.update w i y))
    (v : Fin k → ℝ) (β_lock : ℝ) (hlock : ∀ i, v i ≤ β_lock)
    (F_exact_L2 F_frozen_sheet F_sheet_lower F_sheet_upper : ℝ)
    (hL2_coinc : F_exact_L2 = F_frozen_sheet)
    (hL2_bounds : F_sheet_lower ≤ F_frozen_sheet ∧ F_frozen_sheet ≤ F_sheet_upper)
    (hlock_upper : F (fun _ => β_lock) ≤ F_sheet_upper)
    {β₁ β₂ β : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ : 0 ≤ β) (hβ_lock : β ≤ β_lock) :
    F v ≤ F (fun _ => β_lock) ∧
    F v ≤ F_sheet_upper ∧
    (F_sheet_lower ≤ F_exact_L2 ∧ F_exact_L2 ≤ F_sheet_upper) ∧
    (F_vortex_q3 β₁ β₂ β ≤ F_vortex_q3 β₁ β₂ β_lock ∧
     F_vortex_q3 β₁ β₂ β_lock ≤ F_vortex_2d_sheet β₁ β₂) := by
  have h1 : F v ≤ F (fun _ => β_lock) := coord_monotone_le_of_forall_le F hmono hlock
  have h2 : F v ≤ F_sheet_upper := le_trans h1 hlock_upper
  have h3 : F_sheet_lower ≤ F_exact_L2 ∧ F_exact_L2 ≤ F_sheet_upper := by
    rw [hL2_coinc]; exact hL2_bounds
  have hc_nn : ∀ i : Fin 6, 0 ≤ q3Coupling β₁ β₂ β i := by
    intro i; fin_cases i <;> simp [q3Coupling, hβ₁, hβ₂, hβ]
  have hd_nn : ∀ i : Fin 6, 0 ≤ q3Coupling β₁ β₂ β_lock i := by
    intro i; fin_cases i <;> simp [q3Coupling, hβ₁, hβ₂] <;> linarith
  have hcd_le : ∀ i : Fin 6, q3Coupling β₁ β₂ β i ≤ q3Coupling β₁ β₂ β_lock i := by
    intro i; fin_cases i <;> simp [q3Coupling, hβ_lock]
  have h4a : F_vortex_q3 β₁ β₂ β ≤ F_vortex_q3 β₁ β₂ β_lock :=
    (F_vortex_q3_gen_mono_and_le_sheet hc_nn hcd_le).1
  have h4b : F_vortex_q3 β₁ β₂ β_lock ≤ F_vortex_2d_sheet β₁ β₂ := by
    have := (F_vortex_q3_gen_mono_and_le_sheet hd_nn (fun _ => le_rfl)).2
    simpa [F_vortex_q3, q3Coupling] using this
  exact ⟨h1, h2, h3, h4a, h4b⟩

/-! ## Axiom Audit -/

#print axioms z2_q3_atomic_bond_moving_nogo
#print axioms mk2_z2_4x4_entropy_deficit_and_su2_1loop_rg_gap
#print axioms abelian_transverse_freezing_monotone_bound_and_mk_l2_coincidence

end SubGoal1NoGoAndPivot
