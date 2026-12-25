import ClayMillenniumTargetHardened
import SubGoal1FaithfulSUNAndLiteralDobrushin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sub-Goal 2: Literal `S³` Lie Chart, Haar Jacobian Contraction & Gaussian Laplace Bound

This standalone Lean 4 file (`0` `sorry`, `0` warnings with `-DwarningAsError=true`,
strictly `[propext, Classical.choice, Quot.sound]`) establishes three concrete Wall-B
analytic theorems connecting `SubGoal1FaithfulSUNAndLiteralDobrushin`'s quaternion model
`SU2Quat = S³` to literal `MeasureTheory.integral` Gaussian saddle-point perturbation bounds:

1. **Concrete `SU(2) ≅ S³` Exponential Chart `expSU2 : (Fin 3 → ℝ) → SU2Quat`:**
   - `su2NormSq v = (v 0)^2 + (v 1)^2 + (v 2)^2`, `su2Norm v = √(su2NormSq v)`.
   - `su2Sinc r = if r = 0 then 1 else Real.sin r / r`, continuous everywhere.
   - `expSU2 v = cos r + sinc r · (v₀ i + v₁ j + v₂ k)` lies in `SU2Quat` (`normSq = 1`),
     with `expSU2 0 = 1`, `expSU2 (-v) = (expSU2 v)⁻¹`, `plaqTrace (expSU2 v) = cos (su2Norm v)`,
     `Continuous expSU2`, and the sharp Wilson action Taylor bound:
     `|1 - cos (su2Norm v) - (1 / 2) * su2NormSq v| ≤ (1 / 24) * (su2NormSq v) ^ 2`.

2. **Exact `S³` Haar Jacobian Contraction (`su2_haar_jacobian_contraction`):**
   - For `J_Haar r := (su2Sinc r) ^ 2` (so `J_Haar 0 = 1` and `J_Haar r = (sin r / r) ^ 2` for `r ≠ 0`):
     - `0 < J_Haar r` and `J_Haar r < exp (-(r ^ 2) / 3)` on `(0, π)` (reusing Theorem `#9`
       `su2_s3_ricci_curvature_mk_unconditional_flow_and_strong_coupling_gap`),
     - two-sided Taylor sandwich `1 - r ^ 2 / 3 ≤ J_Haar r ≤ 1` on `[0, π)` (in fact on all of `ℝ`),
     - continuity of `J_Haar` and the 3D chart density `su2HaarDensity v := J_Haar (su2Norm v)`.

3. **Literal `MeasureTheory.integral` Gaussian-Plus-Remainder Saddle-Point Bound:**
   - `laplace_perturbation_bound` (general measurable space `α`) and
     `gaussian_saddle_perturbation_bound` (on `Fin d → ℝ` for any `d : ℕ` and any measure `μ`):
     - exact two-sided unnormalized Laplace integral bounds,
     - exact two-sided normalized Gibbs ratio bounds (`exp(±2βM_R)`),
     - exact relative-error absolute bound `|E_{Q+R}[F] - E_Q[F]| ≤ (exp(2βM_R) - 1) * E_Q[F]`,
     - exact uniform error bound `|E_{Q+R}[F] - E_Q[F]| ≤ (2βM_R) * exp(2βM_R) * M_F`
       (also for signed bounded observables `|F| ≤ M_F`!).
   - Concrete 1D instantiation `wilson_1d_gaussian_saddle_instantiation` on
     `∫ x in Set.Icc (-ε) ε, ... ∂volume` with the literal Wilson remainder
     `R x = (1 - cos x) - (1 / 2) * x ^ 2`, plus variance observable `F x = x ^ 2`.
   - Concrete 3D `SU(2)` chart instantiation `su2_3d_wilson_gaussian_saddle_instantiation`
     combining Theorems 1, 2, and 3 on `B_ε = { v : Fin 3 → ℝ | su2NormSq v ≤ ε ^ 2 }`
     with the literal `S³` Haar density `su2HaarDensity`.
-/

open YMMassGapClosures ClayMillenniumTarget ClayMillenniumTargetHardened
open SubGoal1FaithfulSUNAndLiteralDobrushin
open MeasureTheory TopologicalSpace Filter Metric
open scoped Topology BigOperators ENNReal

namespace SubGoal2LiteralS3LieChartAndGaussianLaplace

/-! ## Section 0: Elementary Sharp Trigonometric Taylor Inequalities -/

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x :=
  Real.sin_le hx

private lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by
  linarith [Real.cos_le_one x]

private lemma sin_ge_sub_cube_div_six_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let g2 : ℝ → ℝ := fun t => t ^ 2 / 2 - 1 + Real.cos t
  let g3 : ℝ → ℝ := fun t => t ^ 3 / 6 - t + Real.sin t
  have hg2_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g2 t := by
    have hderiv : ∀ t : ℝ, HasDerivAt g2 (t - Real.sin t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa [mul_div_cancel_right₀] using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - 1) t t := by
        simpa using h1.sub_const (1 : ℝ)
      have h3 := h2.add (Real.hasDerivAt_cos t)
      convert h3 using 1
    have hmono : MonotoneOn g2 (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hderiv t).deriv]
          linarith [Real.sin_le (le_of_lt ht)])
    intro t ht
    have h0 : g2 0 = 0 := by simp [g2]
    rw [← h0]
    exact hmono (by simp) ht ht
  have hderiv3 : ∀ t : ℝ, HasDerivAt g3 (g2 t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      have hp := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
      convert hp using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / 6 - s) (t ^ 2 / 2 - 1) t :=
      h1.sub (hasDerivAt_id t)
    have h3 := h2.add (Real.hasDerivAt_sin t)
    convert h3 using 1
  have hmono3 : MonotoneOn g3 (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv3 t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv3 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hderiv3 t).deriv]
        exact hg2_nonneg t (le_of_lt ht))
  have h0 : g3 0 = 0 := by simp [g3]
  have hg3 : 0 ≤ g3 x := by
    rw [← h0]
    exact hmono3 (by simp) hx hx
  dsimp [g3] at hg3
  linarith

/-- Sharp two-sided Taylor sandwich for `1 - cos x` on all of `ℝ`:
`0 ≤ x ^ 2 / 2 - (1 - cos x) ≤ x ^ 4 / 24`. -/
theorem one_sub_cos_taylor_sandwich (x : ℝ) :
    0 ≤ (1 / 2) * x ^ 2 - (1 - Real.cos x) ∧
    (1 / 2) * x ^ 2 - (1 - Real.cos x) ≤ (1 / 24) * x ^ 4 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (1 / 2) * t ^ 2 - (1 - Real.cos t) ∧
      (1 / 2) * t ^ 2 - (1 - Real.cos t) ≤ (1 / 24) * t ^ 4 := by
    intro t ht
    let g2 : ℝ → ℝ := fun s => (1 / 2) * s ^ 2 - (1 - Real.cos s)
    let g3 : ℝ → ℝ := fun s => (1 / 6) * s ^ 3 - s + Real.sin s
    let g4 : ℝ → ℝ := fun s => (1 / 24) * s ^ 4 - ((1 / 2) * s ^ 2 - (1 - Real.cos s))
    have hdg2 : ∀ s : ℝ, HasDerivAt g2 (s - Real.sin s) s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ => (1 / 2) * u ^ 2) s s := by
        have hp := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
        convert hp using 1
        ring
      have h2 : HasDerivAt (fun u : ℝ => 1 - Real.cos u) (Real.sin s) s := by
        have hc := (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)
        convert hc using 1
        ring
      exact h1.sub h2
    have hg2_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ g2 s := by
      have hm : MonotoneOn g2 (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => (hdg2 s).continuousAt.continuousWithinAt)
          (fun s _ => (hdg2 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [interior_Ici] at hs
            rw [(hdg2 s).deriv]
            linarith [Real.sin_le (le_of_lt hs)])
      intro s hs
      have h0 : g2 0 = 0 := by simp [g2]
      rw [← h0]
      exact hm (by simp) hs hs
    have hdg3 : ∀ s : ℝ, HasDerivAt g3 (g2 s) s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ => (1 / 6) * u ^ 3) ((1 / 2) * s ^ 2) s := by
        have hp := (hasDerivAt_pow 3 s).const_mul (1 / 6 : ℝ)
        convert hp using 1
        ring
      have h2 : HasDerivAt (fun u : ℝ => (1 / 6) * u ^ 3 - u) ((1 / 2) * s ^ 2 - 1) s :=
        h1.sub (hasDerivAt_id s)
      have h3 := h2.add (Real.hasDerivAt_sin s)
      convert h3 using 1
      dsimp [g2]
      ring
    have hg3_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ g3 s := by
      have hm : MonotoneOn g3 (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => (hdg3 s).continuousAt.continuousWithinAt)
          (fun s _ => (hdg3 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [interior_Ici] at hs
            rw [(hdg3 s).deriv]
            exact hg2_nn s (le_of_lt hs))
      intro s hs
      have h0 : g3 0 = 0 := by simp [g3]
      rw [← h0]
      exact hm (by simp) hs hs
    have hdg4 : ∀ s : ℝ, HasDerivAt g4 (g3 s) s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ => (1 / 24) * u ^ 4) ((1 / 6) * s ^ 3) s := by
        have hp := (hasDerivAt_pow 4 s).const_mul (1 / 24 : ℝ)
        convert hp using 1
        ring
      have h2 := h1.sub (hdg2 s)
      convert h2 using 1
      dsimp [g3]
      ring
    have hg4_nn : 0 ≤ g4 t := by
      have hm : MonotoneOn g4 (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => (hdg4 s).continuousAt.continuousWithinAt)
          (fun s _ => (hdg4 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [interior_Ici] at hs
            rw [(hdg4 s).deriv]
            exact hg3_nn s (le_of_lt hs))
      have h0 : g4 0 = 0 := by simp [g4]
      rw [← h0]
      exact hm (by simp) ht ht
    exact ⟨hg2_nn t ht, by dsimp [g4] at hg4_nn; linarith⟩
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (by linarith)
    have hcos : Real.cos (-x) = Real.cos x := Real.cos_neg x
    have hsq : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    simpa [hcos, hsq, h4] using h

/-- Sharp scalar Wilson action Taylor error bound for all `x : ℝ`:
`|1 - cos x - (1 / 2) * x ^ 2| ≤ (1 / 24) * x ^ 4`. -/
theorem one_sub_cos_taylor_bound (x : ℝ) :
    |1 - Real.cos x - (1 / 2) * x ^ 2| ≤ (1 / 24) * x ^ 4 := by
  have ⟨hlo, hhi⟩ := one_sub_cos_taylor_sandwich x
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 1: Concrete `SU(2) ≅ S³` Exponential Chart `expSU2` -/

/-- Squared Euclidean norm on `𝔰𝔲(2) ≅ ℝ³`. -/
def su2NormSq (v : Fin 3 → ℝ) : ℝ :=
  (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2

/-- Euclidean norm on `𝔰𝔲(2) ≅ ℝ³`. -/
noncomputable def su2Norm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (su2NormSq v)

lemma su2NormSq_nonneg (v : Fin 3 → ℝ) : 0 ≤ su2NormSq v := by
  unfold su2NormSq
  positivity

lemma su2Norm_nonneg (v : Fin 3 → ℝ) : 0 ≤ su2Norm v :=
  Real.sqrt_nonneg _

lemma su2Norm_sq (v : Fin 3 → ℝ) : (su2Norm v) ^ 2 = su2NormSq v :=
  Real.sq_sqrt (su2NormSq_nonneg v)

lemma su2Norm_pow_four (v : Fin 3 → ℝ) : (su2Norm v) ^ 4 = (su2NormSq v) ^ 2 := by
  have h : (su2Norm v) ^ 4 = ((su2Norm v) ^ 2) ^ 2 := by ring
  rw [h, su2Norm_sq]

@[simp] lemma su2NormSq_zero : su2NormSq 0 = 0 := by
  simp [su2NormSq]

@[simp] lemma su2Norm_zero : su2Norm 0 = 0 := by
  simp [su2Norm]

@[simp] lemma su2NormSq_neg (v : Fin 3 → ℝ) : su2NormSq (-v) = su2NormSq v := by
  simp [su2NormSq]

@[simp] lemma su2Norm_neg (v : Fin 3 → ℝ) : su2Norm (-v) = su2Norm v := by
  simp [su2Norm]

lemma continuous_su2NormSq : Continuous su2NormSq := by
  unfold su2NormSq
  fun_prop

lemma continuous_su2Norm : Continuous su2Norm :=
  Real.continuous_sqrt.comp continuous_su2NormSq

/-- Unit quaternion imaginary unit `k`. -/
noncomputable def quatK : SU2Quat := ⟨⟨0, 0, 0, 1⟩, by
  rw [mem_su2Quat_iff_normSq, Quaternion.normSq_def']; norm_num⟩

/-- Analytic sinc function `r ↦ sin r / r` extended continuously by `1` at `r = 0`. -/
noncomputable def su2Sinc (r : ℝ) : ℝ :=
  if r = 0 then 1 else Real.sin r / r

@[simp] lemma su2Sinc_zero : su2Sinc 0 = 1 := by
  simp [su2Sinc]

lemma su2Sinc_of_ne_zero {r : ℝ} (hr : r ≠ 0) : su2Sinc r = Real.sin r / r := by
  simp [su2Sinc, hr]

@[simp] lemma su2Sinc_neg (r : ℝ) : su2Sinc (-r) = su2Sinc r := by
  by_cases hr : r = 0
  · simp [hr]
  · simp [su2Sinc, hr, Real.sin_neg]

lemma su2Sinc_mul_self (r : ℝ) : su2Sinc r * r = Real.sin r := by
  by_cases hr : r = 0
  · simp [hr]
  · simp [su2Sinc, hr]

lemma continuous_su2Sinc : Continuous su2Sinc := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    rw [continuousAt_iff_punctured_nhds, su2Sinc_zero]
    have hderiv : HasDerivAt Real.sin 1 0 := by
      simpa using Real.hasDerivAt_sin 0
    have hsl : Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun t => ?_
      simp [slope_def_field]
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := by simpa using ht
    exact (su2Sinc_of_ne_zero ht0).symm
  · have hcont : ContinuousAt (fun t : ℝ => Real.sin t / t) r :=
      Real.continuous_sin.continuousAt.div continuous_id.continuousAt hr
    refine hcont.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hr] with t ht
    exact (su2Sinc_of_ne_zero ht).symm

/-- Concrete `SU(2) ≅ S³` exponential Lie chart
`expSU2 v = cos ‖v‖ + sinc ‖v‖ · (v₀ i + v₁ j + v₂ k)`. -/
noncomputable def expSU2 (v : Fin 3 → ℝ) : SU2Quat :=
  let r := su2Norm v
  let s := su2Sinc r
  ⟨⟨Real.cos r, s * v 0, s * v 1, s * v 2⟩, by
    rw [mem_su2Quat_iff_normSq, Quaternion.normSq_def']
    have hsum : (s * v 0) ^ 2 + (s * v 1) ^ 2 + (s * v 2) ^ 2 = (s * r) ^ 2 := by
      calc (s * v 0) ^ 2 + (s * v 1) ^ 2 + (s * v 2) ^ 2
          = s ^ 2 * su2NormSq v := by unfold su2NormSq; ring
        _ = s ^ 2 * r ^ 2 := by rw [← su2Norm_sq v]
        _ = (s * r) ^ 2 := by ring
    calc (Real.cos r) ^ 2 + (s * v 0) ^ 2 + (s * v 1) ^ 2 + (s * v 2) ^ 2
        = (Real.cos r) ^ 2 + ((s * v 0) ^ 2 + (s * v 1) ^ 2 + (s * v 2) ^ 2) := by ring
      _ = (Real.cos r) ^ 2 + (s * r) ^ 2 := by rw [hsum]
      _ = (Real.cos r) ^ 2 + (Real.sin r) ^ 2 := by rw [su2Sinc_mul_self]
      _ = 1 := Real.cos_sq_add_sin_sq r⟩

/-- `expSU2 v` lies on the unit 3-sphere `S³` (`normSq = 1`). -/
theorem expSU2_normSq (v : Fin 3 → ℝ) : Quaternion.normSq (expSU2 v).1 = 1 :=
  su2Quat_normSq_eq_one (expSU2 v)

/-- Explicit quaternion-basis form of `expSU2 v`. -/
theorem expSU2_eq_quat_basis (v : Fin 3 → ℝ) :
    (expSU2 v).1 =
      Real.cos (su2Norm v) • (1 : Quaternion ℝ) +
      su2Sinc (su2Norm v) • (v 0 • quatI.1 + v 1 • quatJ.1 + v 2 • quatK.1) := by
  ext <;> simp [expSU2, quatI, quatJ, quatK]

/-- Normalized fundamental trace along the chart: `plaqTrace (expSU2 v) = cos ‖v‖`. -/
@[simp] theorem expSU2_plaqTrace (v : Fin 3 → ℝ) :
    faithfulSU2Realization.plaqTrace (expSU2 v) = Real.cos (su2Norm v) := rfl

/-- `expSU2 0 = 1`. -/
@[simp] theorem expSU2_zero : expSU2 0 = 1 := by
  apply Subtype.ext
  ext <;> simp [expSU2]

/-- `expSU2 (-v) = (expSU2 v)⁻¹`. -/
@[simp] theorem expSU2_neg (v : Fin 3 → ℝ) : expSU2 (-v) = (expSU2 v)⁻¹ := by
  apply Subtype.ext
  ext <;> simp [expSU2]

/-- `expSU2 : (Fin 3 → ℝ) → SU2Quat` is continuous everywhere. -/
theorem continuous_expSU2 : Continuous expSU2 := by
  apply Continuous.subtype_mk
  have hcos : Continuous (fun v : Fin 3 → ℝ => Real.cos (su2Norm v)) :=
    Real.continuous_cos.comp continuous_su2Norm
  have hsinc : Continuous (fun v : Fin 3 → ℝ => su2Sinc (su2Norm v)) :=
    continuous_su2Sinc.comp continuous_su2Norm
  have hcont_fn : Continuous (fun v : Fin 3 → ℝ =>
      Real.cos (su2Norm v) • (1 : Quaternion ℝ) +
      su2Sinc (su2Norm v) • (v 0 • quatI.1 + v 1 • quatJ.1 + v 2 • quatK.1)) := by
    have hv0 : Continuous (fun v : Fin 3 → ℝ => v 0) := continuous_apply 0
    have hv1 : Continuous (fun v : Fin 3 → ℝ => v 1) := continuous_apply 1
    have hv2 : Continuous (fun v : Fin 3 → ℝ => v 2) := continuous_apply 2
    fun_prop
  refine hcont_fn.congr ?_
  intro v
  exact (expSU2_eq_quat_basis v).symm

/-- Exact sharp Wilson action Taylor bound on the `SU(2)` chart:
`|1 - cos ‖v‖ - (1 / 2) * ‖v‖²| ≤ (1 / 24) * (‖v‖²)²` for all `v : Fin 3 → ℝ`. -/
theorem expSU2_wilson_taylor_bound (v : Fin 3 → ℝ) :
    |1 - Real.cos (su2Norm v) - (1 / 2) * su2NormSq v| ≤ (1 / 24) * (su2NormSq v) ^ 2 := by
  have h := one_sub_cos_taylor_bound (su2Norm v)
  rwa [su2Norm_sq, su2Norm_pow_four] at h

/-- Equivalent form phrased directly in terms of `faithfulSU2Realization.plaqTrace (expSU2 v)`. -/
theorem expSU2_plaqTrace_wilson_taylor_bound (v : Fin 3 → ℝ) :
    |1 - faithfulSU2Realization.plaqTrace (expSU2 v) - (1 / 2) * su2NormSq v| ≤
      (1 / 24) * (su2NormSq v) ^ 2 :=
  expSU2_wilson_taylor_bound v

/-! ## Section 2: Exact `S³` Haar Jacobian Contraction -/

/-- Exact radial `S³` Haar volume Jacobian `J_Haar r = (sin r / r)²` (with `J_Haar 0 = 1`). -/
noncomputable def J_Haar (r : ℝ) : ℝ :=
  (su2Sinc r) ^ 2

@[simp] lemma J_Haar_zero : J_Haar 0 = 1 := by
  simp [J_Haar]

lemma J_Haar_eq_div_sq {r : ℝ} (hr : r ≠ 0) : J_Haar r = (Real.sin r / r) ^ 2 := by
  simp [J_Haar, su2Sinc, hr]

lemma J_Haar_nonneg (r : ℝ) : 0 ≤ J_Haar r :=
  sq_nonneg _

lemma continuous_J_Haar : Continuous J_Haar :=
  continuous_su2Sinc.pow 2

/-- Two-sided Taylor sandwich for `J_Haar r` on ALL of `ℝ`:
`1 - r ^ 2 / 3 ≤ J_Haar r ≤ 1`. -/
theorem su2_haar_jacobian_taylor_sandwich (r : ℝ) :
    1 - r ^ 2 / 3 ≤ J_Haar r ∧ J_Haar r ≤ 1 := by
  constructor
  · have hpos_case : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 3 ≤ J_Haar t := by
      intro t ht
      by_cases h0 : t = 0
      · subst h0; norm_num
      have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
      by_cases hbig : 3 ≤ t ^ 2
      · have hle : 1 - t ^ 2 / 3 ≤ 0 := by linarith
        exact le_trans hle (J_Haar_nonneg t)
      · have hlt : t ^ 2 < 3 := lt_of_not_ge hbig
        have hlin_nn : 0 ≤ 1 - t ^ 2 / 6 := by linarith
        have hsin_lb : t - t ^ 3 / 6 ≤ Real.sin t := sin_ge_sub_cube_div_six_nonneg ht
        have hsinc_lb : 1 - t ^ 2 / 6 ≤ Real.sin t / t := by
          rw [le_div_iff₀ htpos]
          have hmul : (1 - t ^ 2 / 6) * t = t - t ^ 3 / 6 := by ring
          linarith
        have hsq : (1 - t ^ 2 / 6) ^ 2 ≤ (Real.sin t / t) ^ 2 :=
          pow_le_pow_left₀ hlin_nn hsinc_lb 2
        have hexp : 1 - t ^ 2 / 3 ≤ (1 - t ^ 2 / 6) ^ 2 := by
          nlinarith [sq_nonneg (t ^ 2)]
        rw [J_Haar_eq_div_sq h0]
        linarith
    rcases le_total 0 r with hr | hr
    · exact hpos_case r hr
    · have h := hpos_case (-r) (by linarith)
      have hev : J_Haar (-r) = J_Haar r := by simp [J_Haar]
      have hsq : (-r) ^ 2 = r ^ 2 := by ring
      simpa [hev, hsq] using h
  · by_cases hr : r = 0
    · simp [hr]
    · rw [J_Haar_eq_div_sq hr]
      have habs : |Real.sin r / r| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr hr)]
        exact Real.abs_sin_le_abs
      have hsq : |Real.sin r / r| ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hsq

/-- Exact `S³` Haar Jacobian contraction theorem (reusing Theorem `#9`
`su2_s3_ricci_curvature_mk_unconditional_flow_and_strong_coupling_gap`):
- On `(0, π)`: `0 < J_Haar r` and `J_Haar r < exp (-(r ^ 2) / 3)`.
- On `[0, π)`: `1 - r ^ 2 / 3 ≤ J_Haar r ≤ 1`. -/
theorem su2_haar_jacobian_contraction :
    (∀ r : ℝ, 0 < r → r < Real.pi →
      0 < J_Haar r ∧ J_Haar r < Real.exp (-(r ^ 2) / 3)) ∧
    (∀ r : ℝ, 0 ≤ r → r < Real.pi →
      1 - r ^ 2 / 3 ≤ J_Haar r ∧ J_Haar r ≤ 1) := by
  refine ⟨?_, fun r _ _ => su2_haar_jacobian_taylor_sandwich r⟩
  intro r hr0 hrπ
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrπ
  have hdiv_pos : 0 < Real.sin r / r := div_pos hsin_pos hr0
  have hpos : 0 < J_Haar r := by
    rw [J_Haar_eq_div_sq hr_ne]
    exact sq_pos_of_pos hdiv_pos
  -- Reuse Theorem #9: sin r < r * exp (-(r^2 / 6)) on (0, π)
  have h9 := (su2_s3_ricci_curvature_mk_unconditional_flow_and_strong_coupling_gap.1 r hr0 hrπ).1
  have hdiv_lt : Real.sin r / r < Real.exp (-(r ^ 2 / 6)) := by
    rw [div_lt_iff₀ hr0]
    linarith
  have hsq_lt : (Real.sin r / r) ^ 2 < (Real.exp (-(r ^ 2 / 6))) ^ 2 :=
    pow_lt_pow_left₀ hdiv_lt (le_of_lt hdiv_pos) (by norm_num)
  have hexp_eq : (Real.exp (-(r ^ 2 / 6))) ^ 2 = Real.exp (-(r ^ 2) / 3) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [J_Haar_eq_div_sq hr_ne] at hpos ⊢
  exact ⟨hpos, by rwa [hexp_eq] at hsq_lt⟩

/-- 3D Haar Jacobian density on the `𝔰𝔲(2) ≅ ℝ³` exponential chart. -/
noncomputable def su2HaarDensity (v : Fin 3 → ℝ) : ℝ :=
  J_Haar (su2Norm v)

lemma continuous_su2HaarDensity : Continuous su2HaarDensity :=
  continuous_J_Haar.comp continuous_su2Norm

lemma su2HaarDensity_nonneg (v : Fin 3 → ℝ) : 0 ≤ su2HaarDensity v :=
  J_Haar_nonneg (su2Norm v)

theorem su2HaarDensity_contraction {v : Fin 3 → ℝ}
    (hv0 : 0 < su2Norm v) (hvπ : su2Norm v < Real.pi) :
    0 < su2HaarDensity v ∧ su2HaarDensity v < Real.exp (-su2NormSq v / 3) := by
  have h := su2_haar_jacobian_contraction.1 (su2Norm v) hv0 hvπ
  rwa [su2Norm_sq] at h

theorem su2HaarDensity_taylor_sandwich (v : Fin 3 → ℝ) :
    1 - su2NormSq v / 3 ≤ su2HaarDensity v ∧ su2HaarDensity v ≤ 1 := by
  have h := su2_haar_jacobian_taylor_sandwich (su2Norm v)
  rwa [su2Norm_sq] at h

/-! ## Section 3: Literal `MeasureTheory.integral` Gaussian-Plus-Remainder Saddle-Point Bound -/

/-- Normalized Gibbs expectation of `F` with action `H` at inverse coupling `β`
restricted to `S` under reference measure `μ`. -/
noncomputable def gibbsExpectation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (β : ℝ) (H F : α → ℝ) : ℝ :=
  (∫ v in S, F v * Real.exp (-β * H v) ∂μ) / (∫ v in S, Real.exp (-β * H v) ∂μ)

private lemma exp_sub_one_le_mul_exp (t : ℝ) :
    Real.exp t - 1 ≤ t * Real.exp t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos t))
  have hcancel : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hcancel] at hmul
  linarith

private lemma one_sub_exp_neg_le_exp_sub_one {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤ Real.exp t - 1 := by
  have hneg : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpos : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
  have hprod : 1 - Real.exp (-t) = Real.exp (-t) * (Real.exp t - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    simp
  rw [hprod]
  calc Real.exp (-t) * (Real.exp t - 1)
      ≤ 1 * (Real.exp t - 1) := mul_le_mul_of_nonneg_right hneg hpos
    _ = Real.exp t - 1 := one_mul _

/-- Helper: integrability of `F * exp(-β (Q + R))` from integrability of `F * exp(-β Q)`
and bounded remainder `|R| ≤ M_R`. -/
lemma integrableOn_mul_exp_perturbed {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {S : Set α} (hS : MeasurableSet S) (β M_R : ℝ) (F Q R : α → ℝ)
    (hβ : 0 < β) (hR : ∀ v ∈ S, |R v| ≤ M_R)
    (hR_meas : AEStronglyMeasurable R (μ.restrict S))
    (hInt_FQ : IntegrableOn (fun v => F v * Real.exp (-β * Q v)) S μ) :
    IntegrableOn (fun v => F v * Real.exp (-β * (Q v + R v))) S μ := by
  have hexp_meas : AEStronglyMeasurable (fun v => Real.exp (-β * R v)) (μ.restrict S) :=
    Real.continuous_exp.comp_aestronglyMeasurable (hR_meas.const_mul (-β))
  have hprod_meas : AEStronglyMeasurable
      (fun v => F v * Real.exp (-β * (Q v + R v))) (μ.restrict S) := by
    refine (hInt_FQ.aestronglyMeasurable.mul hexp_meas).congr ?_
    filter_upwards with v
    change F v * Real.exp (-β * Q v) * Real.exp (-β * R v) = F v * Real.exp (-β * (Q v + R v))
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine (hInt_FQ.norm.const_mul (Real.exp (β * M_R))).mono' hprod_meas ?_
  filter_upwards [ae_restrict_mem hS] with v hv
  have hRlo : -M_R ≤ R v := (abs_le.mp (hR v hv)).1
  have hbound : Real.exp (-β * R v) ≤ Real.exp (β * M_R) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have heq : F v * Real.exp (-β * (Q v + R v)) =
      (F v * Real.exp (-β * Q v)) * Real.exp (-β * R v) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, norm_mul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), mul_comm (Real.exp (β * M_R))]
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

/-- General two-sided Laplace integral and normalized Gibbs expectation perturbation bound
on any measurable space `α` with reference measure `μ`. -/
theorem laplace_perturbation_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {S : Set α} (hS : MeasurableSet S)
    {β M_R : ℝ} (hβ : 0 < β) (hM_R : 0 ≤ M_R)
    (F Q R : α → ℝ)
    (hF_nn : ∀ v ∈ S, 0 ≤ F v)
    (hR : ∀ v ∈ S, |R v| ≤ M_R)
    (hR_meas : AEStronglyMeasurable R (μ.restrict S))
    (hInt_ZQ : IntegrableOn (fun v => Real.exp (-β * Q v)) S μ)
    (hInt_FQ : IntegrableOn (fun v => F v * Real.exp (-β * Q v)) S μ)
    (hZQ_pos : 0 < ∫ v in S, Real.exp (-β * Q v) ∂μ) :
    let Z_Q := ∫ v in S, Real.exp (-β * Q v) ∂μ
    let Z_QR := ∫ v in S, Real.exp (-β * (Q v + R v)) ∂μ
    let I_Q := ∫ v in S, F v * Real.exp (-β * Q v) ∂μ
    let I_QR := ∫ v in S, F v * Real.exp (-β * (Q v + R v)) ∂μ
    let E_Q := gibbsExpectation μ S β Q F
    let E_QR := gibbsExpectation μ S β (fun v => Q v + R v) F
    -- 1. Unnormalized partition-function sandwich
    (Real.exp (-β * M_R) * Z_Q ≤ Z_QR ∧ Z_QR ≤ Real.exp (β * M_R) * Z_Q) ∧
    -- 2. Unnormalized numerator Laplace integral sandwich
    (Real.exp (-β * M_R) * I_Q ≤ I_QR ∧ I_QR ≤ Real.exp (β * M_R) * I_Q) ∧
    -- 3. Normalized Gibbs ratio sandwich
    (Real.exp (-2 * β * M_R) * E_Q ≤ E_QR ∧ E_QR ≤ Real.exp (2 * β * M_R) * E_Q) ∧
    -- 4. Relative absolute error bound
    |E_QR - E_Q| ≤ (Real.exp (2 * β * M_R) - 1) * E_Q ∧
    -- 5. Bounded-observable uniform error bound
    (∀ M_F : ℝ, 0 ≤ M_F → (∀ v ∈ S, F v ≤ M_F) →
      |E_QR - E_Q| ≤ (2 * β * M_R) * Real.exp (2 * β * M_R) * M_F) := by
  intro Z_Q Z_QR I_Q I_QR E_Q E_QR
  have hInt_ZQR : IntegrableOn (fun v => Real.exp (-β * (Q v + R v))) S μ := by
    have h1 := integrableOn_mul_exp_perturbed μ hS β M_R (fun _ => 1) Q R hβ hR hR_meas
      (by simpa using hInt_ZQ)
    simpa using h1
  have hInt_FQR : IntegrableOn (fun v => F v * Real.exp (-β * (Q v + R v))) S μ :=
    integrableOn_mul_exp_perturbed μ hS β M_R F Q R hβ hR hR_meas hInt_FQ
  have hsandwich : ∀ G : α → ℝ, (∀ v ∈ S, 0 ≤ G v) →
      IntegrableOn (fun v => G v * Real.exp (-β * Q v)) S μ →
      IntegrableOn (fun v => G v * Real.exp (-β * (Q v + R v))) S μ →
      Real.exp (-β * M_R) * (∫ v in S, G v * Real.exp (-β * Q v) ∂μ) ≤
        (∫ v in S, G v * Real.exp (-β * (Q v + R v)) ∂μ) ∧
      (∫ v in S, G v * Real.exp (-β * (Q v + R v)) ∂μ) ≤
        Real.exp (β * M_R) * (∫ v in S, G v * Real.exp (-β * Q v) ∂μ) := by
    intro G hG_nn hInt_GQ hInt_GQR
    have hlo : ∫ v in S, Real.exp (-β * M_R) * (G v * Real.exp (-β * Q v)) ∂μ ≤
        ∫ v in S, G v * Real.exp (-β * (Q v + R v)) ∂μ := by
      refine setIntegral_mono_on (hInt_GQ.const_mul _) hInt_GQR hS fun v hv => ?_
      have hRhi : R v ≤ M_R := (abs_le.mp (hR v hv)).2
      have hexp_lo : Real.exp (-β * M_R) ≤ Real.exp (-β * R v) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hrewrite : G v * Real.exp (-β * (Q v + R v)) =
          Real.exp (-β * R v) * (G v * Real.exp (-β * Q v)) := by
        calc G v * Real.exp (-β * (Q v + R v))
            = G v * (Real.exp (-β * R v) * Real.exp (-β * Q v)) := by
                rw [← Real.exp_add]; congr 2; ring
          _ = Real.exp (-β * R v) * (G v * Real.exp (-β * Q v)) := by ring
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_right hexp_lo
        (mul_nonneg (hG_nn v hv) (le_of_lt (Real.exp_pos _)))
    have hhi : ∫ v in S, G v * Real.exp (-β * (Q v + R v)) ∂μ ≤
        ∫ v in S, Real.exp (β * M_R) * (G v * Real.exp (-β * Q v)) ∂μ := by
      refine setIntegral_mono_on hInt_GQR (hInt_GQ.const_mul _) hS fun v hv => ?_
      have hRlo : -M_R ≤ R v := (abs_le.mp (hR v hv)).1
      have hexp_hi : Real.exp (-β * R v) ≤ Real.exp (β * M_R) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hrewrite : G v * Real.exp (-β * (Q v + R v)) =
          Real.exp (-β * R v) * (G v * Real.exp (-β * Q v)) := by
        calc G v * Real.exp (-β * (Q v + R v))
            = G v * (Real.exp (-β * R v) * Real.exp (-β * Q v)) := by
                rw [← Real.exp_add]; congr 2; ring
          _ = Real.exp (-β * R v) * (G v * Real.exp (-β * Q v)) := by ring
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_right hexp_hi
        (mul_nonneg (hG_nn v hv) (le_of_lt (Real.exp_pos _)))
    rw [integral_const_mul] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hZ := hsandwich (fun _ => 1) (fun _ _ => by norm_num)
    (by simpa using hInt_ZQ) (by simpa using hInt_ZQR)
  simp only [one_mul] at hZ
  have hI := hsandwich F hF_nn hInt_FQ hInt_FQR
  have hZQR_pos : 0 < Z_QR := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZQ_pos) hZ.1
  have hIQ_nn : 0 ≤ I_Q :=
    setIntegral_nonneg hS fun v hv => mul_nonneg (hF_nn v hv) (le_of_lt (Real.exp_pos _))
  have hEQ_nn : 0 ≤ E_Q := div_nonneg hIQ_nn (le_of_lt hZQ_pos)
  have hE_lo : Real.exp (-2 * β * M_R) * E_Q ≤ E_QR := by
    change Real.exp (-2 * β * M_R) * (I_Q / Z_Q) ≤ I_QR / Z_QR
    rw [le_div_iff₀ hZQR_pos]
    have hexp_split : Real.exp (-2 * β * M_R) = Real.exp (-β * M_R) * Real.exp (-β * M_R) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstep1 : Real.exp (-2 * β * M_R) * (I_Q / Z_Q) * Z_QR ≤
        Real.exp (-2 * β * M_R) * (I_Q / Z_Q) * (Real.exp (β * M_R) * Z_Q) :=
      mul_le_mul_of_nonneg_left hZ.2
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (div_nonneg hIQ_nn (le_of_lt hZQ_pos)))
    have hcancel : Real.exp (-2 * β * M_R) * (I_Q / Z_Q) * (Real.exp (β * M_R) * Z_Q) =
        Real.exp (-β * M_R) * I_Q := by
      have hZQ_ne : Z_Q ≠ 0 := ne_of_gt hZQ_pos
      have hexp : Real.exp (-2 * β * M_R) * Real.exp (β * M_R) = Real.exp (-β * M_R) := by
        rw [← Real.exp_add]; congr 1; ring
      have halg : Real.exp (-2 * β * M_R) * (I_Q / Z_Q) * (Real.exp (β * M_R) * Z_Q) =
          (Real.exp (-2 * β * M_R) * Real.exp (β * M_R)) * I_Q := by
        field_simp [hZQ_ne]
      rw [halg, hexp]
    exact le_trans (hcancel ▸ hstep1) hI.1
  have hE_hi : E_QR ≤ Real.exp (2 * β * M_R) * E_Q := by
    change I_QR / Z_QR ≤ Real.exp (2 * β * M_R) * (I_Q / Z_Q)
    rw [div_le_iff₀ hZQR_pos]
    have hstep1 : Real.exp (2 * β * M_R) * (I_Q / Z_Q) * (Real.exp (-β * M_R) * Z_Q) ≤
        Real.exp (2 * β * M_R) * (I_Q / Z_Q) * Z_QR :=
      mul_le_mul_of_nonneg_left hZ.1
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (div_nonneg hIQ_nn (le_of_lt hZQ_pos)))
    have hcancel : Real.exp (2 * β * M_R) * (I_Q / Z_Q) * (Real.exp (-β * M_R) * Z_Q) =
        Real.exp (β * M_R) * I_Q := by
      have hZQ_ne : Z_Q ≠ 0 := ne_of_gt hZQ_pos
      have hexp : Real.exp (2 * β * M_R) * Real.exp (-β * M_R) = Real.exp (β * M_R) := by
        rw [← Real.exp_add]; congr 1; ring
      have halg : Real.exp (2 * β * M_R) * (I_Q / Z_Q) * (Real.exp (-β * M_R) * Z_Q) =
          (Real.exp (2 * β * M_R) * Real.exp (-β * M_R)) * I_Q := by
        field_simp [hZQ_ne]
      rw [halg, hexp]
    exact le_trans hI.2 (hcancel ▸ hstep1)
  have ht_nn : 0 ≤ 2 * β * M_R := by positivity
  have hrel : |E_QR - E_Q| ≤ (Real.exp (2 * β * M_R) - 1) * E_Q := by
    rw [abs_le]
    constructor
    · have h1 := one_sub_exp_neg_le_exp_sub_one ht_nn
      have h2 : (1 - Real.exp (-(2 * β * M_R))) * E_Q ≤ (Real.exp (2 * β * M_R) - 1) * E_Q :=
        mul_le_mul_of_nonneg_right h1 hEQ_nn
      have hneg : -(2 * β * M_R) = -2 * β * M_R := by ring
      rw [hneg] at h2
      linarith
    · linarith
  have hunif : ∀ M_F : ℝ, 0 ≤ M_F → (∀ v ∈ S, F v ≤ M_F) →
      |E_QR - E_Q| ≤ (2 * β * M_R) * Real.exp (2 * β * M_R) * M_F := by
    intro M_F _ hF_le
    have hIQ_le : I_Q ≤ M_F * Z_Q := by
      have h := setIntegral_mono_on hInt_FQ (hInt_ZQ.const_mul M_F) hS fun v hv =>
        mul_le_mul_of_nonneg_right (hF_le v hv) (le_of_lt (Real.exp_pos _))
      rwa [integral_const_mul] at h
    have hEQ_le : E_Q ≤ M_F := by
      change I_Q / Z_Q ≤ M_F
      rwa [div_le_iff₀ hZQ_pos]
    have h1 : (Real.exp (2 * β * M_R) - 1) * E_Q ≤ (Real.exp (2 * β * M_R) - 1) * M_F :=
      mul_le_mul_of_nonneg_left hEQ_le (by linarith [Real.one_le_exp ht_nn])
    have h2 : (Real.exp (2 * β * M_R) - 1) * M_F ≤
        (2 * β * M_R) * Real.exp (2 * β * M_R) * M_F :=
      mul_le_mul_of_nonneg_right (exp_sub_one_le_mul_exp (2 * β * M_R)) (le_trans hEQ_nn hEQ_le)
    exact le_trans hrel (le_trans h1 h2)
  exact ⟨hZ, hI, ⟨hE_lo, hE_hi⟩, hrel, hunif⟩

/-- Signed bounded-observable uniform error bound (works for any real-valued `|F| ≤ M_F`,
without requiring `F ≥ 0`!):
`|E_{Q+R}[F] - E_Q[F]| ≤ (2 * β * M_R) * exp (2 * β * M_R) * M_F`. -/
theorem laplace_perturbation_bound_signed {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {S : Set α} (hS : MeasurableSet S)
    {β M_R M_F : ℝ} (hβ : 0 < β) (hM_R : 0 ≤ M_R) (hM_F : 0 ≤ M_F)
    (F Q R : α → ℝ)
    (hF_bd : ∀ v ∈ S, |F v| ≤ M_F)
    (hR : ∀ v ∈ S, |R v| ≤ M_R)
    (hR_meas : AEStronglyMeasurable R (μ.restrict S))
    (hInt_ZQ : IntegrableOn (fun v => Real.exp (-β * Q v)) S μ)
    (hInt_FQ : IntegrableOn (fun v => F v * Real.exp (-β * Q v)) S μ)
    (hZQ_pos : 0 < ∫ v in S, Real.exp (-β * Q v) ∂μ) :
    |gibbsExpectation μ S β (fun v => Q v + R v) F - gibbsExpectation μ S β Q F| ≤
      (2 * β * M_R) * Real.exp (2 * β * M_R) * M_F := by
  let Fp : α → ℝ := fun v => max (F v) 0
  let Fm : α → ℝ := fun v => max (-F v) 0
  have hF_decomp : ∀ v, F v = Fp v - Fm v := by
    intro v; simp [Fp, Fm, max_def]; split_ifs <;> linarith
  have hF_abs : ∀ v, |F v| = Fp v + Fm v := by
    intro v
    rcases le_total 0 (F v) with h | h
    · have hm : -F v ≤ 0 := by linarith
      simp [Fp, Fm, abs_of_nonneg h, max_eq_left h, max_eq_right hm]
    · have hp : 0 ≤ -F v := by linarith
      simp [Fp, Fm, abs_of_nonpos h, max_eq_right h, max_eq_left hp]
  have hF_meas : AEStronglyMeasurable F (μ.restrict S) := by
    have hpos : ∀ v, Real.exp (-β * Q v) ≠ 0 := fun v => ne_of_gt (Real.exp_pos _)
    have hmul := hInt_FQ.aestronglyMeasurable.mul
      hInt_ZQ.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable
    refine hmul.congr ?_
    filter_upwards with v
    change F v * Real.exp (-β * Q v) * (Real.exp (-β * Q v))⁻¹ = F v
    exact mul_inv_cancel_right₀ (hpos v) (F v)
  have hFp_meas : AEStronglyMeasurable Fp (μ.restrict S) :=
    continuous_max.comp_aestronglyMeasurable (hF_meas.prodMk aestronglyMeasurable_const)
  have hFm_meas : AEStronglyMeasurable Fm (μ.restrict S) :=
    continuous_max.comp_aestronglyMeasurable (hF_meas.neg.prodMk aestronglyMeasurable_const)
  have hInt_FpQ : IntegrableOn (fun v => Fp v * Real.exp (-β * Q v)) S μ := by
    refine hInt_FQ.norm.mono' (hFp_meas.mul hInt_ZQ.aestronglyMeasurable) ?_
    filter_upwards with v
    rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)),
      norm_mul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
    exact max_le (le_abs_self (F v)) (abs_nonneg (F v))
  have hInt_FmQ : IntegrableOn (fun v => Fm v * Real.exp (-β * Q v)) S μ := by
    refine hInt_FQ.norm.mono' (hFm_meas.mul hInt_ZQ.aestronglyMeasurable) ?_
    filter_upwards with v
    rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)),
      norm_mul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
    exact max_le (neg_le_abs (F v)) (abs_nonneg (F v))
  have hInt_FpQR := integrableOn_mul_exp_perturbed μ hS β M_R Fp Q R hβ hR hR_meas hInt_FpQ
  have hInt_FmQR := integrableOn_mul_exp_perturbed μ hS β M_R Fm Q R hβ hR hR_meas hInt_FmQ
  have hp := laplace_perturbation_bound μ hS hβ hM_R Fp Q R
    (fun v _ => le_max_right _ _) hR hR_meas hInt_ZQ hInt_FpQ hZQ_pos
  have hm := laplace_perturbation_bound μ hS hβ hM_R Fm Q R
    (fun v _ => le_max_right _ _) hR hR_meas hInt_ZQ hInt_FmQ hZQ_pos
  have hlin_Q : gibbsExpectation μ S β Q F =
      gibbsExpectation μ S β Q Fp - gibbsExpectation μ S β Q Fm := by
    unfold gibbsExpectation
    have hfun : (fun v => F v * Real.exp (-β * Q v)) =
        (fun v => Fp v * Real.exp (-β * Q v) - Fm v * Real.exp (-β * Q v)) := by
      funext v; rw [hF_decomp v]; ring
    rw [hfun, integral_sub hInt_FpQ hInt_FmQ, sub_div]
  have hlin_QR : gibbsExpectation μ S β (fun v => Q v + R v) F =
      gibbsExpectation μ S β (fun v => Q v + R v) Fp -
      gibbsExpectation μ S β (fun v => Q v + R v) Fm := by
    unfold gibbsExpectation
    have hfun : (fun v => F v * Real.exp (-β * (Q v + R v))) =
        (fun v => Fp v * Real.exp (-β * (Q v + R v)) - Fm v * Real.exp (-β * (Q v + R v))) := by
      funext v; rw [hF_decomp v]; ring
    rw [hfun, integral_sub hInt_FpQR hInt_FmQR, sub_div]
  have hsum_le : gibbsExpectation μ S β Q Fp + gibbsExpectation μ S β Q Fm ≤ M_F := by
    unfold gibbsExpectation
    rw [← add_div, ← integral_add hInt_FpQ hInt_FmQ, div_le_iff₀ hZQ_pos]
    have h := setIntegral_mono_on (hInt_FpQ.add hInt_FmQ) (hInt_ZQ.const_mul M_F) hS fun v hv => by
      change Fp v * Real.exp (-β * Q v) + Fm v * Real.exp (-β * Q v) ≤ M_F * Real.exp (-β * Q v)
      have : Fp v * Real.exp (-β * Q v) + Fm v * Real.exp (-β * Q v) =
          |F v| * Real.exp (-β * Q v) := by
        rw [← add_mul, ← hF_abs v]
      rw [this]
      exact mul_le_mul_of_nonneg_right (hF_bd v hv) (le_of_lt (Real.exp_pos _))
    rwa [integral_const_mul] at h
  have ht_nn : 0 ≤ 2 * β * M_R := by positivity
  calc |gibbsExpectation μ S β (fun v => Q v + R v) F - gibbsExpectation μ S β Q F|
      = |(gibbsExpectation μ S β (fun v => Q v + R v) Fp - gibbsExpectation μ S β Q Fp) -
         (gibbsExpectation μ S β (fun v => Q v + R v) Fm - gibbsExpectation μ S β Q Fm)| := by
          rw [hlin_QR, hlin_Q]; ring_nf
    _ ≤ |gibbsExpectation μ S β (fun v => Q v + R v) Fp - gibbsExpectation μ S β Q Fp| +
        |gibbsExpectation μ S β (fun v => Q v + R v) Fm - gibbsExpectation μ S β Q Fm| :=
          abs_sub _ _
    _ ≤ (Real.exp (2 * β * M_R) - 1) * gibbsExpectation μ S β Q Fp +
        (Real.exp (2 * β * M_R) - 1) * gibbsExpectation μ S β Q Fm :=
          add_le_add hp.2.2.2.1 hm.2.2.2.1
    _ = (Real.exp (2 * β * M_R) - 1) *
        (gibbsExpectation μ S β Q Fp + gibbsExpectation μ S β Q Fm) := by ring
    _ ≤ (Real.exp (2 * β * M_R) - 1) * M_F :=
          mul_le_mul_of_nonneg_left hsum_le (by linarith [Real.one_le_exp ht_nn])
    _ ≤ (2 * β * M_R) * Real.exp (2 * β * M_R) * M_F :=
          mul_le_mul_of_nonneg_right (exp_sub_one_le_mul_exp (2 * β * M_R)) hM_F

/-- **Mandatory Theorem 3 (`gaussian_saddle_perturbation_bound`):**
On `Fin d → ℝ` for ANY dimension `d : ℕ` and ANY reference measure `μ`
(e.g., `volume.restrict B_ε` or product measure `Measure.pi`), for any measurable set `S`,
nonnegative observable `F ≥ 0`, quadratic form `Q`, remainder `R` with `∀ v ∈ S, |R v| ≤ M_R`,
and `β > 0`, establishes exact two-sided Laplace integral bounds, exact normalized ratio
bounds, relative error bound, and uniform bounded-observable error bound. -/
theorem gaussian_saddle_perturbation_bound (d : ℕ) (μ : Measure (Fin d → ℝ))
    {S : Set (Fin d → ℝ)} (hS : MeasurableSet S)
    {β M_R : ℝ} (hβ : 0 < β) (hM_R : 0 ≤ M_R)
    (F Q R : (Fin d → ℝ) → ℝ)
    (hF_nn : ∀ v ∈ S, 0 ≤ F v)
    (hR : ∀ v ∈ S, |R v| ≤ M_R)
    (hR_meas : AEStronglyMeasurable R (μ.restrict S))
    (hInt_ZQ : IntegrableOn (fun v => Real.exp (-β * Q v)) S μ)
    (hInt_FQ : IntegrableOn (fun v => F v * Real.exp (-β * Q v)) S μ)
    (hZQ_pos : 0 < ∫ v in S, Real.exp (-β * Q v) ∂μ) :
    let Z_Q := ∫ v in S, Real.exp (-β * Q v) ∂μ
    let Z_QR := ∫ v in S, Real.exp (-β * (Q v + R v)) ∂μ
    let I_Q := ∫ v in S, F v * Real.exp (-β * Q v) ∂μ
    let I_QR := ∫ v in S, F v * Real.exp (-β * (Q v + R v)) ∂μ
    let E_Q := gibbsExpectation μ S β Q F
    let E_QR := gibbsExpectation μ S β (fun v => Q v + R v) F
    (Real.exp (-β * M_R) * Z_Q ≤ Z_QR ∧ Z_QR ≤ Real.exp (β * M_R) * Z_Q) ∧
    (Real.exp (-β * M_R) * I_Q ≤ I_QR ∧ I_QR ≤ Real.exp (β * M_R) * I_Q) ∧
    (Real.exp (-2 * β * M_R) * E_Q ≤ E_QR ∧ E_QR ≤ Real.exp (2 * β * M_R) * E_Q) ∧
    |E_QR - E_Q| ≤ (Real.exp (2 * β * M_R) - 1) * E_Q ∧
    (∀ M_F : ℝ, 0 ≤ M_F → (∀ v ∈ S, F v ≤ M_F) →
      |E_QR - E_Q| ≤ (2 * β * M_R) * Real.exp (2 * β * M_R) * M_F) :=
  laplace_perturbation_bound μ hS hβ hM_R F Q R hF_nn hR hR_meas hInt_ZQ hInt_FQ hZQ_pos

/-! ## Section 4: Concrete 1D & 3D `SU(2)` Gaussian Saddle-Point Instantiations -/

/-- Concrete 1D Gaussian saddle-point instantiation on `∫ x in Set.Icc (-ε) ε, ... ∂volume`
with the literal Wilson action `1 - cos x = (1 / 2) * x ^ 2 + R x` and sharp remainder
bound `M_R = (1 / 24) * ε ^ 4`. -/
theorem wilson_1d_gaussian_saddle_instantiation {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (F : ℝ → ℝ) (hF_cont : Continuous F) (hF_nn : ∀ x ∈ Set.Icc (-ε) ε, 0 ≤ F x) :
    let S : Set ℝ := Set.Icc (-ε) ε
    let Q : ℝ → ℝ := fun x => (1 / 2) * x ^ 2
    let M_R : ℝ := (1 / 24) * ε ^ 4
    let E_Q := gibbsExpectation volume S β Q F
    let E_W := gibbsExpectation volume S β (fun x => 1 - Real.cos x) F
    (Real.exp (-β * M_R) * (∫ x in S, F x * Real.exp (-β * Q x) ∂volume) ≤
      (∫ x in S, F x * Real.exp (-β * (1 - Real.cos x)) ∂volume) ∧
     (∫ x in S, F x * Real.exp (-β * (1 - Real.cos x)) ∂volume) ≤
      Real.exp (β * M_R) * (∫ x in S, F x * Real.exp (-β * Q x) ∂volume)) ∧
    (Real.exp (-2 * β * M_R) * E_Q ≤ E_W ∧ E_W ≤ Real.exp (2 * β * M_R) * E_Q) ∧
    |E_W - E_Q| ≤ (Real.exp (2 * β * M_R) - 1) * E_Q ∧
    (∀ M_F : ℝ, 0 ≤ M_F → (∀ x ∈ S, F x ≤ M_F) →
      |E_W - E_Q| ≤ (2 * β * M_R) * Real.exp (2 * β * M_R) * M_F) := by
  intro S Q M_R E_Q E_W
  let R : ℝ → ℝ := fun x => (1 - Real.cos x) - (1 / 2) * x ^ 2
  have hS : MeasurableSet S := measurableSet_Icc
  have hcomp : IsCompact S := isCompact_Icc
  have hQR_eq : (fun x => Q x + R x) = (fun x => 1 - Real.cos x) := by
    funext x; dsimp [Q, R]; ring
  have hR_bd : ∀ x ∈ S, |R x| ≤ M_R := by
    intro x hx
    have hx_abs : |x| ≤ ε := abs_le.mpr hx
    have hpow : x ^ 4 ≤ ε ^ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg x) hx_abs 4
      have h4 : |x| ^ 4 = x ^ 4 := by
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [sq_abs]
          _ = x ^ 4 := by ring
      rwa [h4] at h
    calc |R x| = |(1 - Real.cos x) - (1 / 2) * x ^ 2| := rfl
      _ ≤ (1 / 24) * x ^ 4 := one_sub_cos_taylor_bound x
      _ ≤ (1 / 24) * ε ^ 4 := by linarith
  have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
  have hR_cont : Continuous R := by dsimp [R]; fun_prop
  have hInt_ZQ : IntegrableOn (fun x => Real.exp (-β * Q x)) S volume :=
    (Real.continuous_exp.comp (hQ_cont.const_mul (-β))).continuousOn.integrableOn_compact hcomp
  have hInt_FQ : IntegrableOn (fun x => F x * Real.exp (-β * Q x)) S volume :=
    (hF_cont.mul (Real.continuous_exp.comp (hQ_cont.const_mul (-β)))).continuousOn.integrableOn_compact hcomp
  have hZQ_pos : 0 < ∫ x in S, Real.exp (-β * Q x) ∂volume := by
    have hc_pos : 0 < Real.exp (-β * ((1 / 2) * ε ^ 2)) := Real.exp_pos _
    have hvol_eq : volume S = ENNReal.ofReal (2 * ε) := by
      rw [Real.volume_Icc]
      congr 1
      ring
    have hvol_pos : 0 < (volume S).toReal := by
      rw [hvol_eq, ENNReal.toReal_ofReal (by linarith)]
      linarith
    have hconst_int : IntegrableOn (fun _ : ℝ => Real.exp (-β * ((1 / 2) * ε ^ 2))) S volume :=
      continuousOn_const.integrableOn_compact hcomp
    have hle : ∫ _ in S, Real.exp (-β * ((1 / 2) * ε ^ 2)) ∂volume ≤
        ∫ x in S, Real.exp (-β * Q x) ∂volume := by
      refine setIntegral_mono_on hconst_int hInt_ZQ hS fun x hx => ?_
      apply Real.exp_le_exp.mpr
      have hxsq : x ^ 2 ≤ ε ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
        rwa [sq_abs] at this
      dsimp [Q]; nlinarith
    rw [setIntegral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos (by simpa [Measure.real] using hvol_pos) hc_pos) hle
  have hbound := laplace_perturbation_bound volume hS hβ (by dsimp [M_R]; positivity)
    F Q R hF_nn hR_bd hR_cont.aestronglyMeasurable hInt_ZQ hInt_FQ hZQ_pos
  rcases hbound with ⟨_, hI, hE, hrel, hunif⟩
  have hQR_pt : ∀ v, Q v + R v = 1 - Real.cos v := fun v => by dsimp [Q, R]; ring
  simp_rw [hQR_pt] at hI
  rw [hQR_eq] at hE hrel hunif
  exact ⟨hI, hE, hrel, hunif⟩

/-- Explicit 1D variance observable instantiation `F x = x ^ 2` on `Icc (-ε) ε`. -/
theorem wilson_1d_variance_saddle_bound {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    let S : Set ℝ := Set.Icc (-ε) ε
    let Q : ℝ → ℝ := fun x => (1 / 2) * x ^ 2
    let M_R : ℝ := (1 / 24) * ε ^ 4
    |gibbsExpectation volume S β (fun x => 1 - Real.cos x) (fun x => x ^ 2) -
     gibbsExpectation volume S β Q (fun x => x ^ 2)| ≤
      (2 * β * M_R) * Real.exp (2 * β * M_R) * ε ^ 2 := by
  have h := (wilson_1d_gaussian_saddle_instantiation hε hβ (fun x => x ^ 2)
    (continuous_pow 2) (fun x _ => sq_nonneg x)).2.2.2 (ε ^ 2) (sq_nonneg ε) (fun x hx => by
      have := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
      rwa [sq_abs] at this)
  exact h

/-- Concrete 3D `SU(2)` chart Wilson-action + `S³` Haar-Jacobian saddle-point bound
unifying Theorems 1, 2, and 3 on the ball `B_ε = { v : Fin 3 → ℝ | su2NormSq v ≤ ε ^ 2 }`. -/
theorem su2_3d_wilson_gaussian_saddle_instantiation {ε β : ℝ}
    (hε : 0 < ε) (hεπ : ε < Real.pi) (hβ : 0 < β)
    (F : (Fin 3 → ℝ) → ℝ) (hF_cont : Continuous F)
    (hF_nn : ∀ v, su2NormSq v ≤ ε ^ 2 → 0 ≤ F v) :
    let B : Set (Fin 3 → ℝ) := { v | su2NormSq v ≤ ε ^ 2 }
    let Q : (Fin 3 → ℝ) → ℝ := fun v => (1 / 2) * su2NormSq v
    let W : (Fin 3 → ℝ) → ℝ := fun v => 1 - faithfulSU2Realization.plaqTrace (expSU2 v)
    let μ_Haar : Measure (Fin 3 → ℝ) :=
      volume.withDensity (fun v => ENNReal.ofReal (su2HaarDensity v))
    let M_R : ℝ := (1 / 24) * ε ^ 4
    let E_Q := gibbsExpectation μ_Haar B β Q F
    let E_W := gibbsExpectation μ_Haar B β W F
    (Real.exp (-2 * β * M_R) * E_Q ≤ E_W ∧ E_W ≤ Real.exp (2 * β * M_R) * E_Q) ∧
    |E_W - E_Q| ≤ (Real.exp (2 * β * M_R) - 1) * E_Q ∧
    (∀ M_F : ℝ, 0 ≤ M_F → (∀ v ∈ B, F v ≤ M_F) →
      |E_W - E_Q| ≤ (2 * β * M_R) * Real.exp (2 * β * M_R) * M_F) := by
  intro B Q W μ_Haar M_R E_Q E_W
  have hB_closed : IsClosed B := isClosed_le continuous_su2NormSq continuous_const
  have hB_meas : MeasurableSet B := hB_closed.measurableSet
  have hB_bdd : Bornology.IsBounded B := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]
    refine ⟨ε, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_of_lt hε)]
    intro i
    have hi : (v i) ^ 2 ≤ ε ^ 2 := by
      have : (v i) ^ 2 ≤ su2NormSq v := by
        fin_cases i <;> dsimp [su2NormSq] <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact le_trans this hv
    have := abs_le_of_sq_le_sq hi (le_of_lt hε)
    simpa [Real.norm_eq_abs] using this
  have hB_comp : IsCompact B := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hB_closed, hB_bdd⟩
  let R : (Fin 3 → ℝ) → ℝ := fun v => W v - Q v
  have hQR_eq : (fun v => Q v + R v) = W := by funext v; dsimp [Q, R]; ring
  have hR_bd : ∀ v ∈ B, |R v| ≤ M_R := by
    intro v hv
    have hsq : (su2NormSq v) ^ 2 ≤ (ε ^ 2) ^ 2 :=
      pow_le_pow_left₀ (su2NormSq_nonneg v) hv 2
    have h4 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
    calc |R v| = |1 - faithfulSU2Realization.plaqTrace (expSU2 v) - (1 / 2) * su2NormSq v| := rfl
      _ ≤ (1 / 24) * (su2NormSq v) ^ 2 := expSU2_plaqTrace_wilson_taylor_bound v
      _ ≤ (1 / 24) * ε ^ 4 := by rw [h4] at hsq; linarith
  have hQ_cont : Continuous Q := continuous_su2NormSq.const_mul (1 / 2)
  have hR_cont : Continuous R := by
    have hW_cont : Continuous W :=
      continuous_const.sub (faithfulSU2Realization.plaqTrace_continuous.comp continuous_expSU2)
    exact hW_cont.sub hQ_cont
  have hdens_le_one : ∀ v, ENNReal.ofReal (su2HaarDensity v) ≤ 1 := by
    intro v
    have hle : su2HaarDensity v ≤ 1 := (su2HaarDensity_taylor_sandwich v).2
    simpa using ENNReal.ofReal_le_ofReal hle
  have hμ_le_vol : μ_Haar ≤ volume := by
    refine Measure.le_intro fun s hs _ => ?_
    rw [withDensity_apply _ hs]
    calc ∫⁻ v in s, ENNReal.ofReal (su2HaarDensity v) ∂volume
        ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume := lintegral_mono hdens_le_one
      _ = volume s := by simp
  have hInt_ZQ_vol : IntegrableOn (fun v => Real.exp (-β * Q v)) B volume :=
    (Real.continuous_exp.comp (hQ_cont.const_mul (-β))).continuousOn.integrableOn_compact hB_comp
  have hInt_FQ_vol : IntegrableOn (fun v => F v * Real.exp (-β * Q v)) B volume :=
    (hF_cont.mul (Real.continuous_exp.comp (hQ_cont.const_mul (-β)))).continuousOn.integrableOn_compact hB_comp
  have hInt_ZQ : IntegrableOn (fun v => Real.exp (-β * Q v)) B μ_Haar :=
    hInt_ZQ_vol.mono_measure hμ_le_vol
  have hInt_FQ : IntegrableOn (fun v => F v * Real.exp (-β * Q v)) B μ_Haar :=
    hInt_FQ_vol.mono_measure hμ_le_vol
  have hZQ_pos : 0 < ∫ v in B, Real.exp (-β * Q v) ∂μ_Haar := by
    let δ : ℝ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε (by norm_num)
    have hδ_le_ε : δ ≤ ε := min_le_left _ _
    have hδ_le_one : δ ≤ 1 := min_le_right _ _
    let C : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 => Set.Icc (-(δ / 2)) (δ / 2))
    have hC_meas : MeasurableSet C := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
    have hC_sub_B : C ⊆ B := by
      intro v hv
      have hcoord : ∀ i : Fin 3, (v i) ^ 2 ≤ (δ / 2) ^ 2 := by
        intro i
        have hi := hv i (Set.mem_univ i)
        have := pow_le_pow_left₀ (abs_nonneg (v i)) (abs_le.mpr hi) 2
        rwa [sq_abs] at this
      have hsum : su2NormSq v ≤ 3 * (δ / 2) ^ 2 := by
        unfold su2NormSq
        linarith [hcoord 0, hcoord 1, hcoord 2]
      have h34 : 3 * (δ / 2) ^ 2 ≤ δ ^ 2 := by nlinarith
      have hδε : δ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (le_of_lt hδ_pos) hδ_le_ε 2
      exact le_trans hsum (le_trans h34 hδε)
    have hdens_C : ∀ v ∈ C, (2 / 3 : ℝ) ≤ su2HaarDensity v := by
      intro v hv
      have hcoord : ∀ i : Fin 3, (v i) ^ 2 ≤ (δ / 2) ^ 2 := by
        intro i
        have hi := hv i (Set.mem_univ i)
        have := pow_le_pow_left₀ (abs_nonneg (v i)) (abs_le.mpr hi) 2
        rwa [sq_abs] at this
      have hsum : su2NormSq v ≤ δ ^ 2 := by
        unfold su2NormSq
        nlinarith [hcoord 0, hcoord 1, hcoord 2]
      have hδ1 : δ ^ 2 ≤ 1 := by nlinarith
      have hlb := (su2HaarDensity_taylor_sandwich v).1
      linarith
    have hvolC : volume C = ENNReal.ofReal (δ ^ 3) := by
      have h1 : volume C = ∏ _ : Fin 3, volume (Set.Icc (-(δ / 2)) (δ / 2)) :=
        Measure.pi_pi (fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ : Fin 3 => Set.Icc (-(δ / 2)) (δ / 2))
      rw [h1, Fin.prod_univ_three, Real.volume_Icc]
      have hsub : δ / 2 - -(δ / 2) = δ := by ring
      rw [hsub, ← ENNReal.ofReal_mul (le_of_lt hδ_pos), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    have hμC_pos : 0 < (μ_Haar C).toReal := by
      have hge : ENNReal.ofReal (2 / 3 : ℝ) * volume C ≤ μ_Haar C := by
        rw [withDensity_apply _ hC_meas]
        calc ENNReal.ofReal (2 / 3 : ℝ) * volume C
            = ∫⁻ _ in C, ENNReal.ofReal (2 / 3 : ℝ) ∂volume := by simp
          _ ≤ ∫⁻ v in C, ENNReal.ofReal (su2HaarDensity v) ∂volume :=
              setLIntegral_mono' hC_meas (fun v hv => ENNReal.ofReal_le_ofReal (hdens_C v hv))
      have hfin : μ_Haar C ≠ ∞ := by
        have h1 : μ_Haar C ≤ volume C := hμ_le_vol C
        rw [hvolC] at h1
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
      have hpos : 0 < μ_Haar C := by
        have hprod : 0 < ENNReal.ofReal (2 / 3 : ℝ) * volume C := by
          rw [hvolC]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
            (ENNReal.ofReal_pos.mpr (pow_pos hδ_pos 3)).ne'
        exact lt_of_lt_of_le hprod hge
      exact ENNReal.toReal_pos hpos.ne' hfin
    have hlow_pos : 0 < Real.exp (-β * ((1 / 2) * ε ^ 2)) := Real.exp_pos _
    have hInt_C : IntegrableOn (fun v => Real.exp (-β * Q v)) C μ_Haar :=
      hInt_ZQ.mono_set hC_sub_B
    have hmono_set : ∫ v in C, Real.exp (-β * Q v) ∂μ_Haar ≤
        ∫ v in B, Real.exp (-β * Q v) ∂μ_Haar :=
      setIntegral_mono_set hInt_ZQ (ae_of_all _ fun _ => le_of_lt (Real.exp_pos _))
        (Eventually.of_forall hC_sub_B)
    have hC_fin : μ_Haar C < ∞ := by
      have h1 : μ_Haar C ≤ volume C := hμ_le_vol C
      rw [hvolC] at h1
      exact lt_of_le_of_lt h1 ENNReal.ofReal_lt_top
    have hconst_int : IntegrableOn (fun _ : Fin 3 → ℝ => Real.exp (-β * ((1 / 2) * ε ^ 2))) C μ_Haar :=
      integrableOn_const (hs := hC_fin.ne)
    have hle_C : ∫ _ in C, Real.exp (-β * ((1 / 2) * ε ^ 2)) ∂μ_Haar ≤
        ∫ v in C, Real.exp (-β * Q v) ∂μ_Haar := by
      refine setIntegral_mono_on hconst_int hInt_C hC_meas fun v hv => ?_
      apply Real.exp_le_exp.mpr
      have hB : su2NormSq v ≤ ε ^ 2 := hC_sub_B hv
      dsimp [Q]; nlinarith
    rw [setIntegral_const, smul_eq_mul] at hle_C
    exact lt_of_lt_of_le (mul_pos (by simpa [Measure.real] using hμC_pos) hlow_pos)
      (le_trans hle_C hmono_set)
  have hbound := gaussian_saddle_perturbation_bound 3 μ_Haar hB_meas hβ
    (by dsimp [M_R]; positivity) F Q R hF_nn hR_bd hR_cont.aestronglyMeasurable
    hInt_ZQ hInt_FQ hZQ_pos
  have _ := hεπ
  rcases hbound with ⟨_, _, hE, hrel, hunif⟩
  rw [hQR_eq] at hE hrel hunif
  exact ⟨hE, hrel, hunif⟩

end SubGoal2LiteralS3LieChartAndGaussianLaplace

-- Axiom audits
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.expSU2_normSq
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.expSU2_plaqTrace
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.expSU2_neg
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.expSU2_zero
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.continuous_expSU2
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.expSU2_wilson_taylor_bound
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.su2_haar_jacobian_contraction
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.gaussian_saddle_perturbation_bound
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.laplace_perturbation_bound_signed
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.wilson_1d_gaussian_saddle_instantiation
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.wilson_1d_variance_saddle_bound
#print axioms SubGoal2LiteralS3LieChartAndGaussianLaplace.su2_3d_wilson_gaussian_saddle_instantiation
