import ClayMillenniumTargetHardened
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sub-Goal 2: Literal Multivariate Gaussian Block Integration, Wick's Theorem & Chernoff Bound

This standalone Lean 4 file (`0` `sorry`, `0` warnings under `-DwarningAsError=true`,
strictly `[propext, Classical.choice, Quot.sound]`) establishes three literal
`MeasureTheory.integral` / `MeasureTheory.Measure` theorems on `Fin d → ℝ` for ANY `d : ℕ`:

1. **`multivariate_gaussian_schur_and_logdet`**:
   Exact multivariate Gaussian complete-the-square block-spin integration over
   `Measure.pi (fun _ : Fin d => (volume : Measure ℝ))` via
   `MeasureTheory.integral_fintype_prod_eq_prod` and `integral_gaussian`, together with the
   exact effective coarse action `-Real.log (∫ ...)` (Schur complement + exact log-det term).

2. **`multivariate_gaussian_wick_2_and_4`**:
   Exact normalized diagonal Gaussian expectation `gaussExp β lam F` on `Fin d → ℝ`:
   - 1-point vanishing: `gaussExp β lam (fun v => v i) = 0`,
   - 2-point propagator: `gaussExp β lam (fun v => v i * v j) = if i = j then 1 / (β * lam i) else 0`,
   - 1D 4th moment: `gaussExp β lam (fun v => (v i) ^ 4) = 3 / (β * lam i) ^ 2`,
   - general 4-point Wick factorization for any `i j k l : Fin d`,
   - multivariate 4-point Wick's theorem for any linear functional `L v = ∑ i, c i * v i`:
     `gaussExp β lam (fun v => (L v) ^ 4) = 3 * (∑ i, (c i) ^ 2 / (β * lam i)) ^ 2`,
   - exact vanishing of the connected 4-point cumulant:
     `gaussExp β lam (fun v => (L v) ^ 4) - 3 * (gaussExp β lam (fun v => (L v) ^ 2)) ^ 2 = 0`.

3. **`multivariate_gaussian_large_field_tail`**:
   Literal probability measures `gaussProb1D` and `gaussProb` on `ℝ` and `Fin d → ℝ`:
   - exact 1D Chernoff bound `(gaussProb1D β lam_i).real {x | ε ≤ |x|} ≤ 2 * exp (-(β * lam_i * ε^2) / 2)`
     via Markov's inequality on `exp (t * x)` with `t = ± β * lam_i * ε`,
   - finite-`d` union bound `(gaussProb β lam).real {v | ∃ i : Fin d, ε ≤ |v i|} ≤ 2 * d * exp (-(β * lam_0 * ε^2) / 2)`.
-/

open MeasureTheory Filter
open scoped Topology BigOperators ENNReal

namespace SubGoal2LiteralGaussianBlockIntegrationAndWick

/-! ## Section 1: Exact 1D & Multivariate Gaussian Block-Spin Integration -/

/-- 1D unnormalized centered Gaussian weight `exp (-(β / 2) * lam * x ^ 2)`. -/
noncomputable def gaussWeight1D (β lam : ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(β / 2) * lam * x ^ 2)

/-- 1D Gaussian normalization factor `√(2π / (β * lam))`. -/
noncomputable def gaussZ1D (β lam : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi / (β * lam))

/-- 1D normalized Gaussian expectation under `gaussWeight1D β lam`. -/
noncomputable def gaussExp1D (β lam : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x : ℝ, f x * gaussWeight1D β lam x) / gaussZ1D β lam

/-- Multivariate diagonal Gaussian weight on `Fin d → ℝ`. -/
noncomputable def gaussWeight {d : ℕ} (β : ℝ) (lam : Fin d → ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.exp (-(β / 2) * ∑ i : Fin d, lam i * (v i) ^ 2)

/-- Multivariate diagonal Gaussian normalization factor `∏ i, √(2π / (β * lam i))`. -/
noncomputable def gaussZ {d : ℕ} (β : ℝ) (lam : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, gaussZ1D β (lam i)

/-- Multivariate normalized Gaussian expectation with respect to `Measure.pi (fun _ => volume)`. -/
noncomputable def gaussExp {d : ℕ} (β : ℝ) (lam : Fin d → ℝ) (F : (Fin d → ℝ) → ℝ) : ℝ :=
  (∫ v : Fin d → ℝ, F v * gaussWeight β lam v ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ))) /
    gaussZ β lam

lemma gaussWeight1D_pos (β lam x : ℝ) : 0 < gaussWeight1D β lam x :=
  Real.exp_pos _

lemma gaussZ1D_pos {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) : 0 < gaussZ1D β lam := by
  unfold gaussZ1D
  exact Real.sqrt_pos.mpr (by positivity)

lemma gaussWeight_pos {d : ℕ} (β : ℝ) (lam v : Fin d → ℝ) : 0 < gaussWeight β lam v :=
  Real.exp_pos _

lemma gaussZ_pos {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) : 0 < gaussZ β lam := by
  unfold gaussZ
  exact Finset.prod_pos fun i _ => gaussZ1D_pos hβ (hlam i)

lemma gaussWeight_eq_prod {d : ℕ} (β : ℝ) (lam v : Fin d → ℝ) :
    gaussWeight β lam v = ∏ i : Fin d, gaussWeight1D β (lam i) (v i) := by
  unfold gaussWeight gaussWeight1D
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma gaussian_complete_square_eq {a b x : ℝ} (ha : a ≠ 0) :
    -(a * x ^ 2 + b * x) = -a * (x + b / (2 * a)) ^ 2 + b ^ 2 / (4 * a) := by
  field_simp [ha]
  ring

/-- Integrability of the 1D shifted Gaussian `exp (-(a * x ^ 2 + b * x))` for `a > 0`. -/
lemma integrable_gaussian_1d_source {a b : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2 + b * x))) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  have h2 : Integrable (fun x : ℝ => Real.exp (-a * (x + b / (2 * a)) ^ 2)) :=
    h1.comp_add_right (b / (2 * a))
  have h3 := h2.mul_const (Real.exp (b ^ 2 / (4 * a)))
  refine h3.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Real.exp_add, gaussian_complete_square_eq (ne_of_gt ha)]

/-- Exact 1D complete-the-square Gaussian integral. -/
theorem integral_gaussian_1d_source {a b : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, Real.exp (-(a * x ^ 2 + b * x)) =
      Real.sqrt (Real.pi / a) * Real.exp (b ^ 2 / (4 * a)) := by
  have hfun : (fun x : ℝ => Real.exp (-(a * x ^ 2 + b * x))) =
      fun x : ℝ => Real.exp (-a * (x + b / (2 * a)) ^ 2) * Real.exp (b ^ 2 / (4 * a)) := by
    funext x
    rw [← Real.exp_add, gaussian_complete_square_eq (ne_of_gt ha)]
  rw [hfun, integral_mul_const, integral_add_right_eq_self
    (fun x : ℝ => Real.exp (-a * x ^ 2)) (b / (2 * a)), integral_gaussian]

/-- Exact 1D Boltzmann-source Gaussian integral. -/
theorem integral_gaussian_1d_boltzmann_source {β lam b : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    ∫ x : ℝ, Real.exp (-β * ((1 / 2) * lam * x ^ 2 + b * x)) =
      Real.sqrt (2 * Real.pi / (β * lam)) * Real.exp ((β / 2) * (b ^ 2 / lam)) := by
  have ha : 0 < β * lam / 2 := by positivity
  have hrew : (fun x : ℝ => Real.exp (-β * ((1 / 2) * lam * x ^ 2 + b * x))) =
      fun x : ℝ => Real.exp (-((β * lam / 2) * x ^ 2 + (β * b) * x)) := by
    funext x; congr 1; ring
  rw [hrew, integral_gaussian_1d_source ha]
  congr 1
  · congr 1; field_simp
  · congr 1; field_simp; ring

/-- Integrability of the 1D Boltzmann-source Gaussian. -/
lemma integrable_gaussian_1d_boltzmann_source {β lam b : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable (fun x : ℝ => Real.exp (-β * ((1 / 2) * lam * x ^ 2 + b * x))) := by
  have ha : 0 < β * lam / 2 := by positivity
  have hrew : (fun x : ℝ => Real.exp (-β * ((1 / 2) * lam * x ^ 2 + b * x))) =
      fun x : ℝ => Real.exp (-((β * lam / 2) * x ^ 2 + (β * b) * x)) := by
    funext x; congr 1; ring
  rw [hrew]
  exact integrable_gaussian_1d_source ha

/-- Integrability of the 1D centered Gaussian weight `gaussWeight1D β lam`. -/
lemma integrable_gaussWeight1D {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable (gaussWeight1D β lam) := by
  have h := integrable_gaussian_1d_boltzmann_source (b := 0) hβ hlam
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussWeight1D]; congr 1; ring

/-- Exact 1D centered Gaussian normalization integral. -/
lemma integral_gaussWeight1D {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    ∫ x : ℝ, gaussWeight1D β lam x = gaussZ1D β lam := by
  have h := integral_gaussian_1d_boltzmann_source (b := 0) hβ hlam
  have hfun : (fun x : ℝ => gaussWeight1D β lam x) =
      fun x : ℝ => Real.exp (-β * ((1 / 2) * lam * x ^ 2 + 0 * x)) := by
    funext x; simp only [gaussWeight1D]; congr 1; ring
  rw [hfun, h]
  simp [gaussZ1D]

/-- Integrability of the multivariate Gaussian weight with linear source. -/
lemma integrable_multivariate_gaussian_source {d : ℕ} {β : ℝ} {lam b : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) :
    Integrable
      (fun v : Fin d → ℝ =>
        Real.exp (-β * ((1 / 2) * ∑ i : Fin d, lam i * (v i) ^ 2 + ∑ i : Fin d, b i * v i)))
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
  have hprod : Integrable
      (fun v : Fin d → ℝ => ∏ i : Fin d, Real.exp (-β * ((1 / 2) * lam i * (v i) ^ 2 + b i * v i)))
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
    Integrable.fintype_prod
      (f := fun (i : Fin d) (x : ℝ) => Real.exp (-β * ((1 / 2) * lam i * x ^ 2 + b i * x)))
      (fun i => integrable_gaussian_1d_boltzmann_source hβ (hlam i))
  refine hprod.congr (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← Real.exp_sum]
  congr 1
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Theorem 1: Exact Multivariate Gaussian Complete-the-Square Block-Spin Integration &
Effective Coarse Action (`Schur Complement + Log-Det`).**

For ANY `d : ℕ`, positive stiffnesses `lam : Fin d → ℝ` (`∀ i, 0 < lam i`), linear source
`b : Fin d → ℝ`, and inverse coupling `β > 0`:
1. The literal product-Lebesgue integral equals
   `(∏ i : Fin d, √(2π / (β * lam i))) * exp ((β / 2) * ∑ i, (b i)^2 / lam i)`.
2. The exact effective coarse action `-Real.log (∫ ...)` equals
   `-(β / 2) * ∑ i, (b i)^2 / lam i + (1 / 2) * ∑ i, Real.log (β * lam i / (2π))`. -/
theorem multivariate_gaussian_schur_and_logdet {d : ℕ} {β : ℝ}
    {lam b : Fin d → ℝ} (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) :
    (∫ v : Fin d → ℝ,
        Real.exp (-β * ((1 / 2) * ∑ i : Fin d, lam i * (v i) ^ 2 + ∑ i : Fin d, b i * v i))
        ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) =
      (∏ i : Fin d, Real.sqrt (2 * Real.pi / (β * lam i))) *
        Real.exp ((β / 2) * ∑ i : Fin d, (b i) ^ 2 / lam i)) ∧
    (-Real.log
        (∫ v : Fin d → ℝ,
          Real.exp (-β * ((1 / 2) * ∑ i : Fin d, lam i * (v i) ^ 2 + ∑ i : Fin d, b i * v i))
          ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ))) =
      -(β / 2) * ∑ i : Fin d, (b i) ^ 2 / lam i +
        (1 / 2) * ∑ i : Fin d, Real.log (β * lam i / (2 * Real.pi))) := by
  have hInt :
      ∫ v : Fin d → ℝ,
          Real.exp (-β * ((1 / 2) * ∑ i : Fin d, lam i * (v i) ^ 2 + ∑ i : Fin d, b i * v i))
          ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) =
        (∏ i : Fin d, Real.sqrt (2 * Real.pi / (β * lam i))) *
          Real.exp ((β / 2) * ∑ i : Fin d, (b i) ^ 2 / lam i) := by
    have hfactor :
        (fun v : Fin d → ℝ =>
            Real.exp (-β * ((1 / 2) * ∑ i : Fin d, lam i * (v i) ^ 2 + ∑ i : Fin d, b i * v i))) =
          fun v : Fin d → ℝ =>
            ∏ i : Fin d, Real.exp (-β * ((1 / 2) * lam i * (v i) ^ 2 + b i * v i)) := by
      funext v
      rw [← Real.exp_sum]
      congr 1
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hfactor]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun (i : Fin d) (x : ℝ) => Real.exp (-β * ((1 / 2) * lam i * x ^ 2 + b i * x)))]
    calc
      ∏ i : Fin d, ∫ x : ℝ, Real.exp (-β * ((1 / 2) * lam i * x ^ 2 + b i * x))
          = ∏ i : Fin d,
              (Real.sqrt (2 * Real.pi / (β * lam i)) * Real.exp ((β / 2) * ((b i) ^ 2 / lam i))) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            exact integral_gaussian_1d_boltzmann_source hβ (hlam i)
      _ = (∏ i : Fin d, Real.sqrt (2 * Real.pi / (β * lam i))) *
            ∏ i : Fin d, Real.exp ((β / 2) * ((b i) ^ 2 / lam i)) := by
            rw [Finset.prod_mul_distrib]
      _ = (∏ i : Fin d, Real.sqrt (2 * Real.pi / (β * lam i))) *
            Real.exp ((β / 2) * ∑ i : Fin d, (b i) ^ 2 / lam i) := by
            rw [← Real.exp_sum, ← Finset.mul_sum]
  refine ⟨hInt, ?_⟩
  rw [hInt]
  have hprod_pos : 0 < ∏ i : Fin d, Real.sqrt (2 * Real.pi / (β * lam i)) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (by have := hlam i; positivity)
  rw [Real.log_mul (ne_of_gt hprod_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  rw [Real.log_prod fun i _ => ne_of_gt (Real.sqrt_pos.mpr (by have := hlam i; positivity))]
  have hlog_terms :
      ∑ i : Fin d, Real.log (Real.sqrt (2 * Real.pi / (β * lam i))) =
        -(1 / 2) * ∑ i : Fin d, Real.log (β * lam i / (2 * Real.pi)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : 0 < lam i := hlam i
    have hpos_frac : 0 < 2 * Real.pi / (β * lam i) := by positivity
    rw [Real.log_sqrt hpos_frac.le, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
    ring
  rw [hlog_terms]
  ring

/-- Exact multivariate centered Gaussian partition function. -/
lemma integral_gaussWeight {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) :
    ∫ v : Fin d → ℝ, gaussWeight β lam v ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) =
      gaussZ β lam := by
  have h := (multivariate_gaussian_schur_and_logdet (b := fun _ : Fin d => (0 : ℝ)) hβ hlam).1
  have hfun : (fun v : Fin d → ℝ => gaussWeight β lam v) =
      fun v : Fin d → ℝ =>
        Real.exp (-β * ((1 / 2) * ∑ i : Fin d, lam i * (v i) ^ 2 + ∑ i : Fin d, (0 : ℝ) * v i)) := by
    funext v; simp only [gaussWeight]; congr 1; simp; ring
  rw [hfun, h]
  simp [gaussZ, gaussZ1D]

/-- Integrability of the multivariate centered Gaussian weight. -/
lemma integrable_gaussWeight {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) :
    Integrable (gaussWeight β lam) (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
  have h := integrable_multivariate_gaussian_source (b := fun _ : Fin d => (0 : ℝ)) hβ hlam
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [gaussWeight]; congr 1; simp; ring

/-! ## Section 2: 1D Gaussian Moments & Multivariate Wick's Theorem -/

/-- Integrability of `x ^ n * exp (-a * x ^ 2)` on `ℝ` for every `n : ℕ` and `a > 0`. -/
lemma integrable_pow_mul_exp_neg_mul_sq (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-a * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.rpow_natCast]

/-- Integrability of `x ^ n * gaussWeight1D β lam x` on `ℝ`. -/
lemma integrable_pow_mul_gaussWeight1D (n : ℕ) {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable (fun x : ℝ => x ^ n * gaussWeight1D β lam x) := by
  have ha : 0 < β * lam / 2 := by positivity
  have h := integrable_pow_mul_exp_neg_mul_sq n ha
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussWeight1D]; congr 2; ring

/-- Odd Gaussian moments vanish identically by reflection symmetry `x ↦ -x`. -/
lemma integral_odd_pow_mul_exp_neg_mul_sq (k : ℕ) (a : ℝ) :
    ∫ x : ℝ, x ^ (2 * k + 1) * Real.exp (-a * x ^ 2) = 0 := by
  have hneg :
      ∫ x : ℝ, (-x) ^ (2 * k + 1) * Real.exp (-a * (-x) ^ 2) =
        ∫ x : ℝ, x ^ (2 * k + 1) * Real.exp (-a * x ^ 2) :=
    integral_neg_eq_self (fun x : ℝ => x ^ (2 * k + 1) * Real.exp (-a * x ^ 2)) volume
  have hpull :
      ∫ x : ℝ, (-x) ^ (2 * k + 1) * Real.exp (-a * (-x) ^ 2) =
        -(∫ x : ℝ, x ^ (2 * k + 1) * Real.exp (-a * x ^ 2)) := by
    have hfun :
        (fun x : ℝ => (-x) ^ (2 * k + 1) * Real.exp (-a * (-x) ^ 2)) =
          fun x : ℝ => -(x ^ (2 * k + 1) * Real.exp (-a * x ^ 2)) := by
      funext x
      have hp : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
        rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]; ring
      rw [hp, neg_sq]; ring
    rw [hfun, integral_neg]
  linarith

private lemma tendsto_pow_mul_exp_neg_mul_sq_atTop (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
  have hdom : Tendsto (fun x : ℝ => x ^ m * Real.exp (-a * x)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
    have hscale : Tendsto (fun x : ℝ => a * x) atTop atTop :=
      tendsto_id.const_mul_atTop ha
    have hcomp := (h0.comp hscale).const_mul (a ^ m)⁻¹
    simp only [mul_zero] at hcomp
    refine hcomp.congr fun x => ?_
    dsimp only [Function.comp_def]
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (ne_of_gt ha)), one_mul]
    congr 2; ring
  refine squeeze_zero' (g := fun x : ℝ => x ^ m * Real.exp (-a * x)) ?_ ?_ hdom
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (pow_nonneg hx m) (Real.exp_pos _).le
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (by linarith) m)
    have hxsq : x ≤ x ^ 2 := by nlinarith
    nlinarith

private lemma tendsto_pow_mul_exp_neg_mul_sq_atBot (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-a * x ^ 2)) atBot (𝓝 0) := by
  have htop := tendsto_pow_mul_exp_neg_mul_sq_atTop m ha
  have hcomp : Tendsto (fun x : ℝ => (-x) ^ m * Real.exp (-a * (-x) ^ 2)) atBot (𝓝 0) :=
    htop.comp tendsto_neg_atBot_atTop
  have heq : (fun x : ℝ => x ^ m * Real.exp (-a * x ^ 2)) =
      fun x : ℝ => (-1 : ℝ) ^ m * ((-x) ^ m * Real.exp (-a * (-x) ^ 2)) := by
    funext x
    rw [neg_sq, neg_pow]
    ring_nf
    simp
  rw [heq]
  simpa using hcomp.const_mul ((-1 : ℝ) ^ m)

/-- Exact Gaussian integration-by-parts moment recursion:
`∫ x ^ (n + 2) * exp (-a * x ^ 2) = ((n + 1) / (2 * a)) * ∫ x ^ n * exp (-a * x ^ 2)`. -/
lemma integral_pow_add_two_mul_exp_neg_mul_sq (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ (n + 2) * Real.exp (-a * x ^ 2) =
      (((n : ℝ) + 1) / (2 * a)) * ∫ x : ℝ, x ^ n * Real.exp (-a * x ^ 2) := by
  let F : ℝ → ℝ := fun x => -(1 / (2 * a)) * (x ^ (n + 1) * Real.exp (-a * x ^ 2))
  let F' : ℝ → ℝ := fun x =>
    x ^ (n + 2) * Real.exp (-a * x ^ 2) -
      (((n : ℝ) + 1) / (2 * a)) * (x ^ n * Real.exp (-a * x ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have hpow : HasDerivAt (fun y : ℝ => y ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n + 1) x
    have hquad : HasDerivAt (fun y : ℝ => -a * y ^ 2) (-a * (2 * x)) x := by
      have hp := hasDerivAt_pow 2 x
      simpa [mul_assoc] using hp.const_mul (-a)
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-a * y ^ 2))
        (Real.exp (-a * x ^ 2) * (-a * (2 * x))) x :=
      hquad.exp
    have hmul := (hpow.mul hexp).const_mul (-(1 / (2 * a)))
    convert hmul using 1
    simp only [F', Nat.cast_add, Nat.cast_one]
    have ha' : a ≠ 0 := ne_of_gt ha
    field_simp [ha']
    ring
  have hF'_int : Integrable F' :=
    (integrable_pow_mul_exp_neg_mul_sq (n + 2) ha).sub
      ((integrable_pow_mul_exp_neg_mul_sq n ha).const_mul (((n : ℝ) + 1) / (2 * a)))
  have hbot : Tendsto F atBot (𝓝 0) := by
    simpa [F] using (tendsto_pow_mul_exp_neg_mul_sq_atBot (n + 1) ha).const_mul (-(1 / (2 * a)))
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_pow_mul_exp_neg_mul_sq_atTop (n + 1) ha).const_mul (-(1 / (2 * a)))
  have hzero : ∫ x : ℝ, F' x = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv hF'_int hbot htop
    simpa using h
  rw [show F' = fun x =>
        x ^ (n + 2) * Real.exp (-a * x ^ 2) -
          (((n : ℝ) + 1) / (2 * a)) * (x ^ n * Real.exp (-a * x ^ 2)) from rfl,
      integral_sub (integrable_pow_mul_exp_neg_mul_sq (n + 2) ha)
        ((integrable_pow_mul_exp_neg_mul_sq n ha).const_mul _),
      integral_const_mul] at hzero
  linarith

/-- Exact 1D Gaussian normalized 0th, 1st, 2nd, 3rd, and 4th moments. -/
lemma gaussExp1D_one {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    gaussExp1D β lam (fun _ => 1) = 1 := by
  unfold gaussExp1D
  simp only [one_mul]
  rw [integral_gaussWeight1D hβ hlam, div_self (ne_of_gt (gaussZ1D_pos hβ hlam))]

lemma gaussExp1D_id {β lam : ℝ} :
    gaussExp1D β lam (fun x => x) = 0 := by
  unfold gaussExp1D
  have hrew : (fun x : ℝ => x * gaussWeight1D β lam x) =
      fun x : ℝ => x ^ (2 * 0 + 1) * Real.exp (-(β * lam / 2) * x ^ 2) := by
    funext x
    simp only [gaussWeight1D, mul_zero, zero_add, pow_one]
    congr 2; ring
  rw [hrew, integral_odd_pow_mul_exp_neg_mul_sq 0 (β * lam / 2), zero_div]

lemma gaussExp1D_cube {β lam : ℝ} :
    gaussExp1D β lam (fun x => x ^ 3) = 0 := by
  unfold gaussExp1D
  have hrew : (fun x : ℝ => x ^ 3 * gaussWeight1D β lam x) =
      fun x : ℝ => x ^ (2 * 1 + 1) * Real.exp (-(β * lam / 2) * x ^ 2) := by
    funext x; simp only [gaussWeight1D]; congr 2; ring
  rw [hrew, integral_odd_pow_mul_exp_neg_mul_sq 1 (β * lam / 2), zero_div]

lemma gaussExp1D_sq {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    gaussExp1D β lam (fun x => x ^ 2) = 1 / (β * lam) := by
  unfold gaussExp1D
  have ha : 0 < β * lam / 2 := by positivity
  have hrew : (fun x : ℝ => x ^ 2 * gaussWeight1D β lam x) =
      fun x : ℝ => x ^ (0 + 2) * Real.exp (-(β * lam / 2) * x ^ 2) := by
    funext x; simp only [gaussWeight1D]; congr 2; ring
  have h0 : ∫ x : ℝ, x ^ 0 * Real.exp (-(β * lam / 2) * x ^ 2) = gaussZ1D β lam := by
    have hfun : (fun x : ℝ => x ^ 0 * Real.exp (-(β * lam / 2) * x ^ 2)) =
        gaussWeight1D β lam := by
      funext x; simp only [gaussWeight1D, pow_zero, one_mul]; congr 1; ring
    rw [hfun, integral_gaussWeight1D hβ hlam]
  rw [hrew, integral_pow_add_two_mul_exp_neg_mul_sq 0 ha, h0]
  have hZ : gaussZ1D β lam ≠ 0 := ne_of_gt (gaussZ1D_pos hβ hlam)
  have hbl : β * lam ≠ 0 := by positivity
  field_simp [hZ, hbl]
  norm_num

lemma gaussExp1D_pow4 {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    gaussExp1D β lam (fun x => x ^ 4) = 3 / (β * lam) ^ 2 := by
  unfold gaussExp1D
  have ha : 0 < β * lam / 2 := by positivity
  have hrew : (fun x : ℝ => x ^ 4 * gaussWeight1D β lam x) =
      fun x : ℝ => x ^ (2 + 2) * Real.exp (-(β * lam / 2) * x ^ 2) := by
    funext x; simp only [gaussWeight1D]; congr 2; ring
  have h2 : ∫ x : ℝ, x ^ 2 * Real.exp (-(β * lam / 2) * x ^ 2) =
      (1 / (β * lam)) * gaussZ1D β lam := by
    have hsq := gaussExp1D_sq hβ hlam
    unfold gaussExp1D at hsq
    have hZ : gaussZ1D β lam ≠ 0 := ne_of_gt (gaussZ1D_pos hβ hlam)
    have hrew2 : (fun x : ℝ => x ^ 2 * Real.exp (-(β * lam / 2) * x ^ 2)) =
        fun x : ℝ => x ^ 2 * gaussWeight1D β lam x := by
      funext x; simp only [gaussWeight1D]; congr 2; ring
    rw [hrew2]
    exact (div_eq_iff hZ).mp hsq
  rw [hrew, integral_pow_add_two_mul_exp_neg_mul_sq 2 ha, h2]
  have hZ : gaussZ1D β lam ≠ 0 := ne_of_gt (gaussZ1D_pos hβ hlam)
  have hbl : β * lam ≠ 0 := by positivity
  field_simp [hZ, hbl]
  norm_num

/-- Factorized multivariate Gaussian expectation of a product of coordinate functions. -/
lemma gaussExp_fintype_prod {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (f : Fin d → ℝ → ℝ) :
    gaussExp β lam (fun v => ∏ i : Fin d, f i (v i)) =
      ∏ i : Fin d, gaussExp1D β (lam i) (f i) := by
  unfold gaussExp gaussZ gaussExp1D
  have hfun : (fun v : Fin d → ℝ => (∏ i : Fin d, f i (v i)) * gaussWeight β lam v) =
      fun v : Fin d → ℝ => ∏ i : Fin d, (f i (v i) * gaussWeight1D β (lam i) (v i)) := by
    funext v
    rw [gaussWeight_eq_prod, Finset.prod_mul_distrib]
  rw [hfun]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (i : Fin d) (x : ℝ) => f i x * gaussWeight1D β (lam i) x)]
  rw [Finset.prod_div_distrib]

/-- Integrability of a product of coordinate monomials times `gaussWeight`. -/
lemma integrable_prod_pow_mul_gaussWeight {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (α : Fin d → ℕ) :
    Integrable
      (fun v : Fin d → ℝ => (∏ i : Fin d, (v i) ^ (α i)) * gaussWeight β lam v)
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
  have hprod := Integrable.fintype_prod fun i : Fin d =>
    integrable_pow_mul_gaussWeight1D (α i) hβ (hlam i)
  refine hprod.congr (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [gaussWeight_eq_prod, Finset.prod_mul_distrib]

private lemma integrable_coord_pow_mul_gaussWeight {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (α : Fin d → ℕ) :
    Integrable
      (fun v : Fin d → ℝ => (∏ i : Fin d, (v i) ^ (α i)) * gaussWeight β lam v)
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
  integrable_prod_pow_mul_gaussWeight hβ hlam α

/-- Helper: expectation of a coordinate monomial `∏ i, (v i) ^ (α i)`. -/
private lemma gaussExp_monomial {d : ℕ} {β : ℝ} {lam : Fin d → ℝ} (α : Fin d → ℕ) :
    gaussExp β lam (fun v => ∏ i : Fin d, (v i) ^ (α i)) =
      ∏ i : Fin d, gaussExp1D β (lam i) (fun x => x ^ (α i)) :=
  gaussExp_fintype_prod (fun i x => x ^ (α i))

/-- Exact 1-point vanishing on `Fin d → ℝ`. -/
theorem gaussExp_one_point {d : ℕ} {β : ℝ} {lam : Fin d → ℝ} (i : Fin d) :
    gaussExp β lam (fun v => v i) = 0 := by
  let α : Fin d → ℕ := fun m => if m = i then 1 else 0
  have hprod : (fun v : Fin d → ℝ => v i) = fun v => ∏ m : Fin d, (v m) ^ (α m) := by
    funext v
    rw [Finset.prod_eq_single i]
    · simp [α]
    · intro m _ hm; simp [α, hm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hprod, gaussExp_monomial]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simpa [α] using (gaussExp1D_id (β := β) (lam := lam i))

/-- Exact 2-point propagator on `Fin d → ℝ`. -/
theorem gaussExp_two_point {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (i j : Fin d) :
    gaussExp β lam (fun v => v i * v j) = if i = j then 1 / (β * lam i) else 0 := by
  let α : Fin d → ℕ := fun m => (if m = i then 1 else 0) + (if m = j then 1 else 0)
  have hprod : (fun v : Fin d → ℝ => v i * v j) = fun v => ∏ m : Fin d, (v m) ^ (α m) := by
    funext v
    have h1 : (∏ m : Fin d, (v m) ^ (if m = i then 1 else 0)) = v i := by
      rw [Finset.prod_eq_single i] <;> simp +contextual
    have h2 : (∏ m : Fin d, (v m) ^ (if m = j then 1 else 0)) = v j := by
      rw [Finset.prod_eq_single j] <;> simp +contextual
    rw [← h1, ← h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp only [α, pow_add]
  rw [hprod, gaussExp_monomial]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.prod_eq_single i]
    · simpa [α, show (1 : ℕ) + 1 = 2 by rfl] using gaussExp1D_sq hβ (hlam i)
    · intro m _ hm
      simpa [α, hm] using gaussExp1D_one hβ (hlam m)
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [ite_eq_right hij]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simpa [α, hij] using (gaussExp1D_id (β := β) (lam := lam i))

/-- Exact 1D 4th moment inside the multivariate Gaussian expectation. -/
theorem gaussExp_coord_pow4 {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (i : Fin d) :
    gaussExp β lam (fun v => (v i) ^ 4) = 3 / (β * lam i) ^ 2 := by
  let α : Fin d → ℕ := fun m => if m = i then 4 else 0
  have hprod : (fun v : Fin d → ℝ => (v i) ^ 4) = fun v => ∏ m : Fin d, (v m) ^ (α m) := by
    funext v
    rw [Finset.prod_eq_single i]
    · simp [α]
    · intro m _ hm; simp [α, hm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hprod, gaussExp_monomial, Finset.prod_eq_single i]
  · simpa [α] using gaussExp1D_pow4 hβ (hlam i)
  · intro m _ hm
    simpa [α, hm] using gaussExp1D_one hβ (hlam m)
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Exact diagonal Gaussian propagator matrix `G i j = δ_{ij} / (β * lam i)`. -/
noncomputable def gaussProp {d : ℕ} (β : ℝ) (lam : Fin d → ℝ) (i j : Fin d) : ℝ :=
  if i = j then 1 / (β * lam i) else 0

/-- Exact 4-point Wick factorization for ANY four coordinates `i, j, k, l : Fin d`. -/
theorem gaussExp_four_point_wick {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (i j k l : Fin d) :
    gaussExp β lam (fun v => v i * v j * v k * v l) =
      gaussProp β lam i j * gaussProp β lam k l +
      gaussProp β lam i k * gaussProp β lam j l +
      gaussProp β lam i l * gaussProp β lam j k := by
  let α : Fin d → ℕ := fun m =>
    (if m = i then 1 else 0) + (if m = j then 1 else 0) +
    (if m = k then 1 else 0) + (if m = l then 1 else 0)
  have hprod : (fun v : Fin d → ℝ => v i * v j * v k * v l) =
      fun v => ∏ m : Fin d, (v m) ^ (α m) := by
    funext v
    have hi : (∏ m : Fin d, (v m) ^ (if m = i then 1 else 0)) = v i := by
      rw [Finset.prod_eq_single i] <;> simp +contextual
    have hj : (∏ m : Fin d, (v m) ^ (if m = j then 1 else 0)) = v j := by
      rw [Finset.prod_eq_single j] <;> simp +contextual
    have hk : (∏ m : Fin d, (v m) ^ (if m = k then 1 else 0)) = v k := by
      rw [Finset.prod_eq_single k] <;> simp +contextual
    have hl : (∏ m : Fin d, (v m) ^ (if m = l then 1 else 0)) = v l := by
      rw [Finset.prod_eq_single l] <;> simp +contextual
    rw [← hi, ← hj, ← hk, ← hl, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp only [α, pow_add]
  have hpair : ∀ (a b : Fin d), a ≠ b →
      ∏ m : Fin d, gaussExp1D β (lam m)
          (fun x => x ^ ((if m = a then 2 else 0) + (if m = b then 2 else 0))) =
        (1 / (β * lam a)) * (1 / (β * lam b)) := by
    intro a b hab
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have ha_val : gaussExp1D β (lam a)
        (fun x => x ^ ((if a = a then 2 else 0) + (if a = b then 2 else 0))) =
          1 / (β * lam a) := by
      simpa [hab] using gaussExp1D_sq hβ (hlam a)
    rw [ha_val]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.prod_eq_single b]
    · have hb_val : gaussExp1D β (lam b)
          (fun x => x ^ ((if b = a then 2 else 0) + (if b = b then 2 else 0))) =
            1 / (β * lam b) := by
        simpa [hab.symm] using gaussExp1D_sq hβ (hlam b)
      rw [hb_val]
    · intro m hm hmb
      have hma : m ≠ a := (Finset.mem_erase.mp hm).1
      simpa [hma, hmb] using gaussExp1D_one hβ (hlam m)
    · intro hnb; exact (hnb hb_mem).elim
  have hzero_at : ∀ (u : Fin d), α u = 1 →
      ∏ m : Fin d, gaussExp1D β (lam m) (fun x => x ^ (α m)) = 0 := by
    intro u hu
    refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
    rw [hu]
    simpa using (gaussExp1D_id (β := β) (lam := lam u))
  have hfour_at : ∀ (a : Fin d), (∀ m : Fin d, α m = if m = a then 4 else 0) →
      ∏ m : Fin d, gaussExp1D β (lam m) (fun x => x ^ (α m)) = 3 / (β * lam a) ^ 2 := by
    intro a ha
    rw [Finset.prod_eq_single a]
    · rw [ha a, ite_eq_left rfl]; exact gaussExp1D_pow4 hβ (hlam a)
    · intro m _ hm; rw [ha m, ite_eq_right hm]; simpa using gaussExp1D_one hβ (hlam m)
    · intro h; exact (h (Finset.mem_univ a)).elim
  have htwo_pair : ∀ (a b : Fin d), a ≠ b →
      (∀ m : Fin d, α m = (if m = a then 2 else 0) + (if m = b then 2 else 0)) →
      ∏ m : Fin d, gaussExp1D β (lam m) (fun x => x ^ (α m)) =
        (1 / (β * lam a)) * (1 / (β * lam b)) := by
    intro a b hab hαm
    simp_rw [hαm]
    exact hpair a b hab
  rw [hprod, gaussExp_monomial]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil
        -- (i, i, i, i)
        rw [hfour_at i (fun m => by dsimp only [α]; by_cases hm : m = i <;> simp [hm])]
        simp [gaussProp]; ring
      · -- (i, i, i, l) with i ≠ l
        rw [hzero_at l (by dsimp only [α]; simp [Ne.symm hil])]
        simp [gaussProp, hil]
    · by_cases hil : i = l
      · subst hil
        -- (i, i, k, i) with i ≠ k
        rw [hzero_at k (by dsimp only [α]; simp [Ne.symm hik])]
        simp [gaussProp, hik, Ne.symm hik]
      · by_cases hkl : k = l
        · subst hkl
          -- (i, i, k, k) with i ≠ k
          rw [htwo_pair i k hik (fun m => by
            dsimp only [α]; by_cases h1 : m = i <;> by_cases h2 : m = k <;> simp [h1, h2, hik, Ne.symm hik])]
          simp [gaussProp, hik]
        · -- (i, i, k, l) with i ≠ k, i ≠ l, k ≠ l
          rw [hzero_at k (by dsimp only [α]; simp [Ne.symm hik, hkl])]
          simp [gaussProp, hik, hil, hkl]
  · by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil
        -- (i, j, i, i) with i ≠ j
        rw [hzero_at j (by dsimp only [α]; simp [Ne.symm hij])]
        simp [gaussProp, hij, Ne.symm hij]
      · by_cases hjl : j = l
        · subst hjl
          -- (i, j, i, j) with i ≠ j
          rw [htwo_pair i j hij (fun m => by
            dsimp only [α]; by_cases h1 : m = i <;> by_cases h2 : m = j <;> simp [h1, h2, hij, Ne.symm hij])]
          simp [gaussProp, hij]
        · -- (i, j, i, l) with i ≠ j, i ≠ l, j ≠ l
          rw [hzero_at j (by dsimp only [α]; simp [Ne.symm hij, hjl])]
          simp [gaussProp, hij, hil, hjl]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          -- (i, j, j, i) with i ≠ j
          rw [htwo_pair i j hij (fun m => by
            dsimp only [α]; by_cases h1 : m = i <;> by_cases h2 : m = j <;> simp [h1, h2, hij, Ne.symm hij])]
          simp [gaussProp, hij]
        · -- (i, j, k, i) with i ≠ j, i ≠ k, j ≠ k
          rw [hzero_at j (by dsimp only [α]; simp [Ne.symm hij, hjk])]
          simp [gaussProp, hij, hik, hjk]
      · by_cases hjk : j = k
        · subst hjk
          by_cases hjl : j = l
          · subst hjl
            -- (i, j, j, j) with i ≠ j
            rw [hzero_at i (by dsimp only [α]; simp [hij])]
            simp [gaussProp, hij]
          · -- (i, j, j, l) with i ≠ j, i ≠ l, j ≠ l
            rw [hzero_at i (by dsimp only [α]; simp [hij, hil])]
            simp [gaussProp, hij, hil, hjl]
        · by_cases hjl : j = l
          · subst hjl
            -- (i, j, k, j) with i ≠ j, i ≠ k, j ≠ k
            rw [hzero_at i (by dsimp only [α]; simp [hij, hik])]
            simp [gaussProp, hij, hik, hjk]
          · by_cases hkl : k = l
            · subst hkl
              -- (i, j, k, k) with i ≠ j, i ≠ k, j ≠ k
              rw [hzero_at i (by dsimp only [α]; simp [hij, hik])]
              simp [gaussProp, hij, hik, hjk]
            · -- all four distinct
              rw [hzero_at i (by dsimp only [α]; simp [hij, hik, hil])]
              simp [gaussProp, hij, hik, hil, hjk, hjl, hkl]

private lemma integrable_four_coord_mul_gaussWeight {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (i j k l : Fin d) :
    Integrable
      (fun v : Fin d → ℝ => (v i * v j * v k * v l) * gaussWeight β lam v)
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
  let α : Fin d → ℕ := fun m =>
    (if m = i then 1 else 0) + (if m = j then 1 else 0) +
    (if m = k then 1 else 0) + (if m = l then 1 else 0)
  have h := integrable_coord_pow_mul_gaussWeight hβ hlam α
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  congr 1
  have hi : (∏ m : Fin d, (v m) ^ (if m = i then 1 else 0)) = v i := by
    rw [Finset.prod_eq_single i] <;> simp +contextual
  have hj : (∏ m : Fin d, (v m) ^ (if m = j then 1 else 0)) = v j := by
    rw [Finset.prod_eq_single j] <;> simp +contextual
  have hk : (∏ m : Fin d, (v m) ^ (if m = k then 1 else 0)) = v k := by
    rw [Finset.prod_eq_single k] <;> simp +contextual
  have hl : (∏ m : Fin d, (v m) ^ (if m = l then 1 else 0)) = v l := by
    rw [Finset.prod_eq_single l] <;> simp +contextual
  rw [← hi, ← hj, ← hk, ← hl, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [α, pow_add]

private lemma integrable_two_coord_mul_gaussWeight {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (i j : Fin d) :
    Integrable
      (fun v : Fin d → ℝ => (v i * v j) * gaussWeight β lam v)
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
  let α : Fin d → ℕ := fun m => (if m = i then 1 else 0) + (if m = j then 1 else 0)
  have h := integrable_coord_pow_mul_gaussWeight hβ hlam α
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  congr 1
  have hi : (∏ m : Fin d, (v m) ^ (if m = i then 1 else 0)) = v i := by
    rw [Finset.prod_eq_single i] <;> simp +contextual
  have hj : (∏ m : Fin d, (v m) ^ (if m = j then 1 else 0)) = v j := by
    rw [Finset.prod_eq_single j] <;> simp +contextual
  rw [← hi, ← hj, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [α, pow_add]

/-- Exact variance of any linear functional `L v = ∑ i, c i * v i`. -/
theorem gaussExp_linear_sq {d : ℕ} {β : ℝ} {lam c : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) :
    gaussExp β lam (fun v => (∑ i : Fin d, c i * v i) ^ 2) =
      ∑ i : Fin d, (c i) ^ 2 / (β * lam i) := by
  have hexp :
      (fun v : Fin d → ℝ => (∑ i : Fin d, c i * v i) ^ 2 * gaussWeight β lam v) =
        fun v : Fin d → ℝ =>
          ∑ i : Fin d, ∑ j : Fin d, (c i * c j) * ((v i * v j) * gaussWeight β lam v) := by
    funext v
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold gaussExp
  rw [hexp, integral_finsetSum]
  · simp_rw [integral_finsetSum Finset.univ fun j _ =>
        (integrable_two_coord_mul_gaussWeight hβ hlam _ j).const_mul _,
      integral_const_mul, Finset.sum_div]
    calc
      ∑ i : Fin d, ∑ j : Fin d,
          (c i * c j) *
            (∫ v : Fin d → ℝ, (v i * v j) * gaussWeight β lam v
              ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ))) / gaussZ β lam
          = ∑ i : Fin d, ∑ j : Fin d,
              (c i * c j) * gaussExp β lam (fun v => v i * v j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold gaussExp; ring
      _ = ∑ i : Fin d, ∑ j : Fin d,
            (c i * c j) * (if i = j then 1 / (β * lam i) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [gaussExp_two_point hβ hlam i j]
      _ = ∑ i : Fin d, (c i) ^ 2 / (β * lam i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp; ring
            · intro j _ hji; simp [Ne.symm hji]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro i _
    exact integrable_finsetSum Finset.univ fun j _ =>
      (integrable_two_coord_mul_gaussWeight hβ hlam i j).const_mul _

/-- Exact multivariate 4-point Wick's theorem for any linear functional `L v = ∑ i, c i * v i`. -/
theorem gaussExp_linear_pow4 {d : ℕ} {β : ℝ} {lam c : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) :
    gaussExp β lam (fun v => (∑ i : Fin d, c i * v i) ^ 4) =
      3 * (∑ i : Fin d, (c i) ^ 2 / (β * lam i)) ^ 2 := by
  have hexp :
      (fun v : Fin d → ℝ => (∑ i : Fin d, c i * v i) ^ 4 * gaussWeight β lam v) =
        fun v : Fin d → ℝ =>
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (c i * c j * c k * c l) * ((v i * v j * v k * v l) * gaussWeight β lam v) := by
    funext v
    have h2 : (∑ i : Fin d, c i * v i) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (c i * v i) * (c j * v j) := by
      rw [pow_two, Finset.sum_mul_sum]
    calc
      (∑ i : Fin d, c i * v i) ^ 4 * gaussWeight β lam v
          = ((∑ i : Fin d, c i * v i) ^ 2 * (∑ k : Fin d, c k * v k) ^ 2) * gaussWeight β lam v := by
            ring
      _ = ((∑ i : Fin d, ∑ j : Fin d, (c i * v i) * (c j * v j)) *
            (∑ k : Fin d, ∑ l : Fin d, (c k * v k) * (c l * v l))) * gaussWeight β lam v := by
            rw [h2]
      _ = (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            ((c i * v i) * (c j * v j)) * ((c k * v k) * (c l * v l))) * gaussWeight β lam v := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (c i * c j * c k * c l) * ((v i * v j * v k * v l) * gaussWeight β lam v) := by
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
  unfold gaussExp
  rw [hexp]
  rw [integral_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ =>
          integrable_finsetSum Finset.univ fun k _ =>
            integrable_finsetSum Finset.univ fun l _ =>
              (integrable_four_coord_mul_gaussWeight hβ hlam i j k l).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ =>
        integrable_finsetSum Finset.univ fun l _ =>
          (integrable_four_coord_mul_gaussWeight hβ hlam _ j k l).const_mul _,
    integral_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ =>
        (integrable_four_coord_mul_gaussWeight hβ hlam _ _ k l).const_mul _,
    integral_finsetSum Finset.univ fun l _ =>
      (integrable_four_coord_mul_gaussWeight hβ hlam _ _ _ l).const_mul _,
    integral_const_mul, Finset.sum_div]
  have hsum_eq :
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (c i * c j * c k * c l) *
            (∫ v : Fin d → ℝ, (v i * v j * v k * v l) * gaussWeight β lam v
              ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ))) / gaussZ β lam =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (c i * c j * c k * c l) *
            (gaussProp β lam i j * gaussProp β lam k l +
             gaussProp β lam i k * gaussProp β lam j l +
             gaussProp β lam i l * gaussProp β lam j k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    have hwick := gaussExp_four_point_wick hβ hlam i j k l
    unfold gaussExp at hwick
    rw [← hwick]; ring
  rw [hsum_eq]
  -- Split into three equal contractions, each equaling (∑ i, (c i)^2 / (β * lam i))^2
  let S : ℝ := ∑ i : Fin d, (c i) ^ 2 / (β * lam i)
  have hterm1 :
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (c i * c j * c k * c l) * (gaussProp β lam i j * gaussProp β lam k l) = S ^ 2 := by
    have hkl : ∀ i j : Fin d,
        ∑ k : Fin d, ∑ l : Fin d,
            (c i * c j * c k * c l) * (gaussProp β lam i j * gaussProp β lam k l) =
          (c i * c j * gaussProp β lam i j) * S := by
      intro i j
      rw [show S = ∑ k : Fin d, (c k) ^ 2 / (β * lam k) from rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp [gaussProp]; ring
      · intro l _ hlk; simp [gaussProp, Ne.symm hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp_rw [hkl, ← Finset.sum_mul]
    have hij : ∑ i : Fin d, ∑ j : Fin d, c i * c j * gaussProp β lam i j = S := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [gaussProp]; ring
      · intro j _ hji; simp [gaussProp, Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hij, pow_two]
  have hterm2 :
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (c i * c j * c k * c l) * (gaussProp β lam i k * gaussProp β lam j l) = S ^ 2 := by
    have hswap :
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (c i * c j * c k * c l) * (gaussProp β lam i k * gaussProp β lam j l) =
          ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, ∑ l : Fin d,
            (c i * c k * c j * c l) * (gaussProp β lam i k * gaussProp β lam j l) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hswap, hterm1]
  have hterm3 :
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (c i * c j * c k * c l) * (gaussProp β lam i l * gaussProp β lam j k) = S ^ 2 := by
    have hswap :
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (c i * c j * c k * c l) * (gaussProp β lam i l * gaussProp β lam j k) =
          ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            (c i * c l * c j * c k) * (gaussProp β lam i l * gaussProp β lam j k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (c i * c j * c k * c l) * (gaussProp β lam i l * gaussProp β lam j k)
            = ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d,
                (c i * c j * c k * c l) * (gaussProp β lam i l * gaussProp β lam j k) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
                (c i * c j * c k * c l) * (gaussProp β lam i l * gaussProp β lam j k) :=
              Finset.sum_comm
        _ = ∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
                (c i * c l * c j * c k) * (gaussProp β lam i l * gaussProp β lam j k) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              refine Finset.sum_congr rfl fun j _ => ?_
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
    rw [hswap, hterm1]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hterm1, hterm2, hterm3]
  ring

/-- **Theorem 2: Literal Multivariate Gaussian Wick's Theorem (1-, 2-, and 4-point).**

Bundles:
1. exact 1-point vanishing `E[v i] = 0`,
2. exact 2-point propagator `E[v i * v j] = δ_{ij} / (β * lam i)`,
3. exact 1D 4th moment `E[(v i)^4] = 3 / (β * lam i)^2`,
4. exact multivariate 4-point Wick's theorem `E[(L v)^4] = 3 * (∑ i, (c i)^2 / (β * lam i))^2`,
5. exact vanishing of the connected 4-point cumulant `E[(L v)^4] - 3 * (E[(L v)^2])^2 = 0`
   (Gaussian null control). -/
theorem multivariate_gaussian_wick_2_and_4 {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) :
    (∀ i : Fin d, gaussExp β lam (fun v => v i) = 0) ∧
    (∀ i j : Fin d, gaussExp β lam (fun v => v i * v j) =
      if i = j then 1 / (β * lam i) else 0) ∧
    (∀ i : Fin d, gaussExp β lam (fun v => (v i) ^ 4) = 3 / (β * lam i) ^ 2) ∧
    (∀ c : Fin d → ℝ,
      gaussExp β lam (fun v => (∑ i : Fin d, c i * v i) ^ 4) =
        3 * (∑ i : Fin d, (c i) ^ 2 / (β * lam i)) ^ 2) ∧
    (∀ c : Fin d → ℝ,
      gaussExp β lam (fun v => (∑ i : Fin d, c i * v i) ^ 4) -
        3 * (gaussExp β lam (fun v => (∑ i : Fin d, c i * v i) ^ 2)) ^ 2 = 0) := by
  refine ⟨fun i => gaussExp_one_point i,
          fun i j => gaussExp_two_point hβ hlam i j,
          fun i => gaussExp_coord_pow4 hβ hlam i,
          fun c => gaussExp_linear_pow4 hβ hlam,
          fun c => ?_⟩
  rw [gaussExp_linear_pow4 hβ hlam, gaussExp_linear_sq hβ hlam]
  ring

/-! ## Section 3: Literal Small-Field Complement Gaussian Chernoff Bound -/

/-- Literal 1D normalized Gaussian probability measure on `ℝ`. -/
noncomputable def gaussProb1D (β lam : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (gaussWeight1D β lam x / gaussZ1D β lam))

/-- Literal multivariate diagonal Gaussian probability measure on `Fin d → ℝ`. -/
noncomputable def gaussProb {d : ℕ} (β : ℝ) (lam : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  (Measure.pi fun _ : Fin d => (volume : Measure ℝ)).withDensity
    (fun v => ENNReal.ofReal (gaussWeight β lam v / gaussZ β lam))

lemma gaussProb1D_isProbabilityMeasure {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    IsProbabilityMeasure (gaussProb1D β lam) := by
  refine ⟨?_⟩
  unfold gaussProb1D
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun x : ℝ => gaussWeight1D β lam x / gaussZ1D β lam) :=
    (integrable_gaussWeight1D hβ hlam).div_const _
  have hnn : 0 ≤ᵐ[volume] (fun x : ℝ => gaussWeight1D β lam x / gaussZ1D β lam) :=
    Filter.Eventually.of_forall fun x =>
      div_nonneg (gaussWeight1D_pos β lam x).le (gaussZ1D_pos hβ hlam).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div,
      integral_gaussWeight1D hβ hlam, div_self (ne_of_gt (gaussZ1D_pos hβ hlam)),
      ENNReal.ofReal_one]

lemma gaussProb_isProbabilityMeasure {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) :
    IsProbabilityMeasure (gaussProb β lam) := by
  refine ⟨?_⟩
  unfold gaussProb
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun v : Fin d → ℝ => gaussWeight β lam v / gaussZ β lam)
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
    (integrable_gaussWeight hβ hlam).div_const _
  have hnn : 0 ≤ᵐ[Measure.pi fun _ : Fin d => (volume : Measure ℝ)]
      (fun v : Fin d → ℝ => gaussWeight β lam v / gaussZ β lam) :=
    Filter.Eventually.of_forall fun v =>
      div_nonneg (gaussWeight_pos β lam v).le (gaussZ_pos hβ hlam).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div,
      integral_gaussWeight hβ hlam, div_self (ne_of_gt (gaussZ_pos hβ hlam)),
      ENNReal.ofReal_one]

/-- Exact 1D Gaussian moment generating function under `gaussProb1D`. -/
lemma integral_exp_gaussProb1D {β lam t : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (gaussProb1D β lam) ∧
    ∫ x : ℝ, Real.exp (t * x) ∂(gaussProb1D β lam) = Real.exp (t ^ 2 / (2 * β * lam)) := by
  have hmeas_d : Measurable (fun x : ℝ => ENNReal.ofReal (gaussWeight1D β lam x / gaussZ1D β lam)) :=
    by unfold gaussWeight1D; fun_prop
  have hZpos : 0 < gaussZ1D β lam := gaussZ1D_pos hβ hlam
  have hfun :
      (fun x : ℝ => (gaussWeight1D β lam x / gaussZ1D β lam) * Real.exp (t * x)) =
        fun x : ℝ => Real.exp (-β * ((1 / 2) * lam * x ^ 2 + (-t / β) * x)) / gaussZ1D β lam := by
    funext x
    unfold gaussWeight1D
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    field_simp [ne_of_gt hβ]
    ring
  have hprod_int : Integrable
      (fun x : ℝ => (gaussWeight1D β lam x / gaussZ1D β lam) * Real.exp (t * x)) := by
    rw [hfun]
    exact (integrable_gaussian_1d_boltzmann_source (b := -t / β) hβ hlam).div_const _
  have hint : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussProb1D β lam) := by
    unfold gaussProb1D
    rw [integrable_withDensity_iff_integrable_smul' hmeas_d
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hprod_int.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (gaussWeight1D_pos β lam x).le hZpos.le)]
  refine ⟨hint, ?_⟩
  unfold gaussProb1D
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq :
      (fun x : ℝ => (ENNReal.ofReal (gaussWeight1D β lam x / gaussZ1D β lam)).toReal • Real.exp (t * x)) =
        fun x : ℝ => Real.exp (-β * ((1 / 2) * lam * x ^ 2 + (-t / β) * x)) / gaussZ1D β lam := by
    funext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (gaussWeight1D_pos β lam x).le hZpos.le)]
    exact congrFun hfun x
  rw [heq, integral_div, integral_gaussian_1d_boltzmann_source (b := -t / β) hβ hlam]
  change (gaussZ1D β lam * Real.exp ((β / 2) * ((-t / β) ^ 2 / lam))) / gaussZ1D β lam = _
  rw [mul_div_cancel_left₀ _ (ne_of_gt hZpos)]
  congr 1
  field_simp [ne_of_gt hβ, ne_of_gt hlam]

/-- Exact 1D Gaussian two-sided Chernoff bound via Markov's inequality on `exp (± β * lam * ε * x)`. -/
theorem gaussProb1D_abs_tail_chernoff {β lam ε : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hε : 0 < ε) :
    (gaussProb1D β lam).real {x : ℝ | ε ≤ |x|} ≤
      2 * Real.exp (-(β * lam * ε ^ 2) / 2) := by
  let t : ℝ := β * lam * ε
  have ht : 0 < t := by positivity
  have hupper : (gaussProb1D β lam).real {x : ℝ | ε ≤ x} ≤
      Real.exp (-(β * lam * ε ^ 2) / 2) := by
    obtain ⟨hint, hmgf⟩ := integral_exp_gaussProb1D (β := β) (lam := lam) (t := t) hβ hlam
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x => (Real.exp_pos (t * x)).le) hint (Real.exp (t * ε))
    have hset : {x : ℝ | Real.exp (t * ε) ≤ Real.exp (t * x)} = {x : ℝ | ε ≤ x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
      exact mul_le_mul_iff_right₀ ht
    rw [hset, hmgf] at hmarkov
    have hstep : (gaussProb1D β lam).real {x : ℝ | ε ≤ x} ≤
        Real.exp (t ^ 2 / (2 * β * lam)) / Real.exp (t * ε) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
    refine hstep.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    dsimp [t]
    field_simp [ne_of_gt hβ, ne_of_gt hlam]
    ring
  have hlower : (gaussProb1D β lam).real {x : ℝ | x ≤ -ε} ≤
      Real.exp (-(β * lam * ε ^ 2) / 2) := by
    obtain ⟨hint, hmgf⟩ := integral_exp_gaussProb1D (β := β) (lam := lam) (t := -t) hβ hlam
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x => (Real.exp_pos (-t * x)).le) hint (Real.exp (t * ε))
    have hset : {x : ℝ | Real.exp (t * ε) ≤ Real.exp (-t * x)} = {x : ℝ | x ≤ -ε} := by
      ext x
      simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
      constructor <;> intro h <;> nlinarith
    rw [hset, hmgf] at hmarkov
    have hstep : (gaussProb1D β lam).real {x : ℝ | x ≤ -ε} ≤
        Real.exp ((-t) ^ 2 / (2 * β * lam)) / Real.exp (t * ε) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
    refine hstep.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    dsimp [t]
    field_simp [ne_of_gt hβ, ne_of_gt hlam]
    ring
  have hunion : {x : ℝ | ε ≤ |x|} ⊆ {x : ℝ | ε ≤ x} ∪ {x : ℝ | x ≤ -ε} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_abs.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have : IsProbabilityMeasure (gaussProb1D β lam) := gaussProb1D_isProbabilityMeasure hβ hlam
  calc
    (gaussProb1D β lam).real {x : ℝ | ε ≤ |x|}
        ≤ (gaussProb1D β lam).real ({x : ℝ | ε ≤ x} ∪ {x : ℝ | x ≤ -ε}) :=
          measureReal_mono hunion
    _ ≤ (gaussProb1D β lam).real {x : ℝ | ε ≤ x} +
          (gaussProb1D β lam).real {x : ℝ | x ≤ -ε} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-(β * lam * ε ^ 2) / 2) + Real.exp (-(β * lam * ε ^ 2) / 2) :=
          add_le_add hupper hlower
    _ = 2 * Real.exp (-(β * lam * ε ^ 2) / 2) := by ring

/-- Exact 1D coordinate marginal of `gaussProb` on `{v | ε ≤ |v i|}`. -/
lemma gaussProb_coord_marginal_real {d : ℕ} {β : ℝ} {lam : Fin d → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (i : Fin d) (ε : ℝ) :
    (gaussProb β lam).real {v : Fin d → ℝ | ε ≤ |v i|} =
      (gaussProb1D β (lam i)).real {x : ℝ | ε ≤ |x|} := by
  have : IsProbabilityMeasure (gaussProb β lam) := gaussProb_isProbabilityMeasure hβ hlam
  have : IsProbabilityMeasure (gaussProb1D β (lam i)) :=
    gaussProb1D_isProbabilityMeasure hβ (hlam i)
  let s1 : Set ℝ := {x : ℝ | ε ≤ |x|}
  have hs1 : MeasurableSet s1 := measurableSet_le measurable_const continuous_abs.measurable
  have hsd : MeasurableSet {v : Fin d → ℝ | ε ≤ |v i|} :=
    hs1.preimage (measurable_pi_apply i)
  have hLHS : (gaussProb β lam).real {v : Fin d → ℝ | ε ≤ |v i|} =
      ∫ v : Fin d → ℝ,
        (∏ j : Fin d,
          (if j = i then s1.indicator (fun _ => (1 : ℝ)) (v j) else 1) *
            (gaussWeight1D β (lam j) (v j) / gaussZ1D β (lam j)))
        ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
    have hmeas_d : Measurable
        (fun v : Fin d → ℝ => ENNReal.ofReal (gaussWeight β lam v / gaussZ β lam)) := by
      unfold gaussWeight; fun_prop
    rw [measureReal_def, gaussProb, withDensity_apply _ hsd]
    have hint : IntegrableOn (fun v : Fin d → ℝ => gaussWeight β lam v / gaussZ β lam)
        {v : Fin d → ℝ | ε ≤ |v i|} (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
      ((integrable_gaussWeight hβ hlam).div_const _).integrableOn
    have hnn : 0 ≤ᵐ[(Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict
        {v : Fin d → ℝ | ε ≤ |v i|}]
        (fun v : Fin d → ℝ => gaussWeight β lam v / gaussZ β lam) :=
      Filter.Eventually.of_forall fun v =>
        div_nonneg (gaussWeight_pos β lam v).le (gaussZ_pos hβ hlam).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        ENNReal.toReal_ofReal (integral_nonneg fun v =>
          div_nonneg (gaussWeight_pos β lam v).le (gaussZ_pos hβ hlam).le),
        ← integral_indicator hsd]
    congr 1; funext v
    have hdensity : gaussWeight β lam v / gaussZ β lam =
        ∏ j : Fin d, gaussWeight1D β (lam j) (v j) / gaussZ1D β (lam j) := by
      unfold gaussZ; rw [gaussWeight_eq_prod, Finset.prod_div_distrib]
    have hind : {v : Fin d → ℝ | ε ≤ |v i|}.indicator (fun _ => (1 : ℝ)) v =
        ∏ j : Fin d, if j = i then s1.indicator (fun _ => (1 : ℝ)) (v j) else 1 := by
      rw [Finset.prod_eq_single i]
      · simp [Set.indicator, s1]
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [Finset.prod_mul_distrib, ← hind, ← hdensity]
    by_cases hv : v ∈ {v : Fin d → ℝ | ε ≤ |v i|}
    · simp [Set.indicator_of_mem hv]
    · simp [Set.indicator_of_notMem hv]
  have hRHS : (gaussProb1D β (lam i)).real s1 =
      ∫ x : ℝ, s1.indicator (fun _ => (1 : ℝ)) x * (gaussWeight1D β (lam i) x / gaussZ1D β (lam i)) := by
    rw [measureReal_def, gaussProb1D, withDensity_apply _ hs1]
    have hint : IntegrableOn (fun x : ℝ => gaussWeight1D β (lam i) x / gaussZ1D β (lam i)) s1 :=
      ((integrable_gaussWeight1D hβ (hlam i)).div_const _).integrableOn
    have hnn : 0 ≤ᵐ[volume.restrict s1]
        (fun x : ℝ => gaussWeight1D β (lam i) x / gaussZ1D β (lam i)) :=
      Filter.Eventually.of_forall fun x =>
        div_nonneg (gaussWeight1D_pos β (lam i) x).le (gaussZ1D_pos hβ (hlam i)).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        ENNReal.toReal_ofReal (integral_nonneg fun x =>
          div_nonneg (gaussWeight1D_pos β (lam i) x).le (gaussZ1D_pos hβ (hlam i)).le),
        ← integral_indicator hs1]
    congr 1; funext x
    by_cases hx : x ∈ s1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [hLHS, MeasureTheory.integral_fintype_prod_eq_prod
    (fun (j : Fin d) (x : ℝ) =>
      (if j = i then s1.indicator (fun _ => (1 : ℝ)) x else 1) *
        (gaussWeight1D β (lam j) x / gaussZ1D β (lam j))),
    Finset.prod_eq_single i]
  · simp only [↓reduceIte]
    exact hRHS.symm
  · intro j _ hji
    simp only [ite_eq_right hji, one_mul, integral_div,
      integral_gaussWeight1D hβ (hlam j), div_self (ne_of_gt (gaussZ1D_pos hβ (hlam j)))]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Theorem 3: Literal Small-Field Complement Gaussian Chernoff Bound.**

For ANY `d : ℕ`, `ε > 0`, `β > 0`, `lam_0 > 0`, and `∀ i, lam_0 ≤ lam i`:
1. Exact 1D Chernoff bound for every coordinate `i : Fin d`:
   `(gaussProb1D β (lam i)).real {x | ε ≤ |x|} ≤ 2 * exp (-(β * lam i * ε ^ 2) / 2)`.
2. Finite-`d` union bound for the large-field complement `{v | ∃ i, ε ≤ |v i|}`:
   `(gaussProb β lam).real {v | ∃ i : Fin d, ε ≤ |v i|} ≤ 2 * d * exp (-(β * lam_0 * ε ^ 2) / 2)`. -/
theorem multivariate_gaussian_large_field_tail {d : ℕ} {β lam_0 ε : ℝ}
    {lam : Fin d → ℝ} (hβ : 0 < β) (hlam0 : 0 < lam_0) (hlam : ∀ i, lam_0 ≤ lam i)
    (hε : 0 < ε) :
    (∀ i : Fin d,
      (gaussProb1D β (lam i)).real {x : ℝ | ε ≤ |x|} ≤
        2 * Real.exp (-(β * lam i * ε ^ 2) / 2)) ∧
    (gaussProb β lam).real {v : Fin d → ℝ | ∃ i : Fin d, ε ≤ |v i|} ≤
      2 * (d : ℝ) * Real.exp (-(β * lam_0 * ε ^ 2) / 2) := by
  have hlam_pos : ∀ i, 0 < lam i := fun i => lt_of_lt_of_le hlam0 (hlam i)
  refine ⟨fun i => gaussProb1D_abs_tail_chernoff hβ (hlam_pos i) hε, ?_⟩
  have : IsProbabilityMeasure (gaussProb β lam) := gaussProb_isProbabilityMeasure hβ hlam_pos
  have hset : {v : Fin d → ℝ | ∃ i : Fin d, ε ≤ |v i|} =
      ⋃ i : Fin d, {v : Fin d → ℝ | ε ≤ |v i|} := by
    ext v; simp
  rw [hset]
  calc
    (gaussProb β lam).real (⋃ i : Fin d, {v : Fin d → ℝ | ε ≤ |v i|})
        ≤ ∑ i : Fin d, (gaussProb β lam).real {v : Fin d → ℝ | ε ≤ |v i|} :=
          measureReal_iUnion_fintype_le _
    _ = ∑ i : Fin d, (gaussProb1D β (lam i)).real {x : ℝ | ε ≤ |x|} := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact gaussProb_coord_marginal_real hβ hlam_pos i ε
    _ ≤ ∑ i : Fin d, 2 * Real.exp (-(β * lam i * ε ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact gaussProb1D_abs_tail_chernoff hβ (hlam_pos i) hε
    _ ≤ ∑ _i : Fin d, 2 * Real.exp (-(β * lam_0 * ε ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hle : lam_0 ≤ lam i := hlam i
          have hmul : β * lam_0 * ε ^ 2 ≤ β * lam i * ε ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hβ.le) (sq_nonneg ε)
          linarith
    _ = 2 * (d : ℝ) * Real.exp (-(β * lam_0 * ε ^ 2) / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

end SubGoal2LiteralGaussianBlockIntegrationAndWick
