import ClayMillenniumTargetHardened
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Mul

/-!
# Sub-Goal 2: Coupled 4D Newton–Kantorovich Background & Nonlinear Diffeomorphism Jacobian

This standalone Lean 4 file (`0` `sorry`, `0` warnings under `-DwarningAsError=true`,
strictly `[propext, Classical.choice, Quot.sound]`) proves two core analytical theorems
for the coupled 4D Balaban renormalization-group background-field step:

1. **Contractive Newton–Kantorovich Background Existence, Uniqueness & Combes–Thomas Locality
   (`newton_kantorovich_background_unique_and_local`):**
   - For any complete normed additive commutative group `E` (including
     `EuclideanSpace ℝ (Fin N)`), closed ball `Metric.closedBall x₀ r` (`0 ≤ r`),
     contraction constant `q : NNReal` (`(q : ℝ) < 1`), Newton map `T : E → E` with
     `LipschitzOnWith q T (Metric.closedBall x₀ r)`, and initial step bound
     `‖T x₀ - x₀‖ ≤ (1 - (q : ℝ)) * r`:
     - `∃! x_star, x_star ∈ Metric.closedBall x₀ r ∧ T x_star = x_star`,
     - quantitative step bound `‖x_star - x₀‖ ≤ (1 - (q : ℝ))⁻¹ * ‖T x₀ - x₀‖`,
     - iterate convergence `Tendsto (fun n => T^[n] x₀) atTop (nhds x_star)`,
     - if `∀ x, T x = x - H_inv (gradS x)` with `∀ v, H_inv v = 0 → v = 0`, then
       `gradS x_star = 0` (exact Euler–Lagrange background minimizer).
   - Combes–Thomas exponential background locality: for any finite index set `ι`,
     distance `d : ι → ι → ℝ`, matrix `G : Matrix ι ι ℝ` satisfying
     `∀ x y, |G x y| ≤ C_G * Real.exp (-μ * d x y)` (`0 ≤ C_G`, `0 ≤ μ`), and source
     `δf : ι → ℝ`,
     `|(G.mulVec δf) x| ≤ C_G * ∑ y : ι, Real.exp (-μ * d x y) * |δf y|`.
   - Plus `newton_map_lipschitzOn_of_deriv_bound` (MVT bridge from Hessian-inverse
     operator norm bound to `LipschitzOnWith q T (Metric.closedBall x₀ r)`) and
     `newton_kantorovich_euclidean_background` (explicit specialization to
     `EuclideanSpace ℝ (Fin N)`).

2. **Literal `MeasureTheory.integral` Nonlinear Diffeomorphism Jacobian & Block-Product
   Log-Jacobian Splitting (`diffeo_change_of_variables_and_block_log_jacobian`):**
   - Using Mathlib's `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`, for any
     `d : ℕ`, measurable set `U : Set (Fin d → ℝ)`, map `Φ : (Fin d → ℝ) → (Fin d → ℝ)`
     with `Set.InjOn Φ U`, derivative `Φ' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)`
     with `∀ x ∈ U, HasFDerivWithinAt Φ (Φ' x) U x`, positive Jacobian
     `∀ x ∈ U, 0 < (Φ' x).det`, and any integrand `f : (Fin d → ℝ) → F`:
     `∫ y in Φ '' U, f y ∂volume = ∫ x in U, (Φ' x).det • f (Φ x) ∂volume`.
   - Exact additive block-product log-Jacobian identity for positive Faddeev–Popov block
     determinants `detFP : ι_B → ℝ` (`∀ b, 0 < detFP b`) and positive link Haar Jacobians
     `jHaar : ι_E → ℝ` (`∀ e, 0 < jHaar e`):
     `Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e)) =`
     `  (∑ b : ι_B, Real.log (detFP b)) + (∑ e : ι_E, Real.log (jHaar e))`.
   - Uniform-in-volume `L` density bounds when `1 - ε_FP ≤ detFP b ≤ 1 + ε_FP` and
     `1 - ε_H ≤ jHaar e ≤ 1 + ε_H` with `0 ≤ ε_FP < 1`, `0 ≤ ε_H < 1`,
     `(Fintype.card ι_B : ℝ) ≤ c_B * (L : ℝ) ^ 4`, and
     `(Fintype.card ι_E : ℝ) ≤ c_E * (L : ℝ) ^ 4`:
     both the sharp `-Real.log (1 - ε)` bound and the rational `ε / (1 - ε)` bound,
     strictly independent of `L`.
-/

open MeasureTheory Filter
open scoped BigOperators Topology Matrix

namespace SubGoal2CoupledBackgroundAndJacobian

/-! ## Section 1: Contractive Newton–Kantorovich Background Existence & Uniqueness -/

/-- A `q`-Lipschitz map on `Metric.closedBall x₀ r` (`(q : ℝ) < 1`) with initial step bound
`‖T x₀ - x₀‖ ≤ (1 - (q : ℝ)) * r` preserves the closed ball. -/
lemma mapsTo_closedBall_of_lipschitzOn
    {E : Type*} [NormedAddCommGroup E]
    {x₀ : E} {r : ℝ} {q : NNReal} {T : E → E}
    (hr : 0 ≤ r)
    (hlip : LipschitzOnWith q T (Metric.closedBall x₀ r))
    (hstep : ‖T x₀ - x₀‖ ≤ (1 - (q : ℝ)) * r) :
    Set.MapsTo T (Metric.closedBall x₀ r) (Metric.closedBall x₀ r) := by
  intro x hx
  have hx0 : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr
  have h1 : ‖T x - T x₀‖ ≤ (q : ℝ) * ‖x - x₀‖ := by
    have := hlip.dist_le_mul x hx x₀ hx0
    simpa [dist_eq_norm] using this
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.coe_nonneg
  calc
    ‖T x - x₀‖ = ‖(T x - T x₀) + (T x₀ - x₀)‖ := by congr 1; abel
    _ ≤ ‖T x - T x₀‖ + ‖T x₀ - x₀‖ := norm_add_le _ _
    _ ≤ (q : ℝ) * ‖x - x₀‖ + (1 - (q : ℝ)) * r := add_le_add h1 hstep
    _ ≤ (q : ℝ) * r + (1 - (q : ℝ)) * r :=
      add_le_add (mul_le_mul_of_nonneg_left hx hq0) le_rfl
    _ = r := by ring

/-- Pure Banach fixed-point theorem on a closed ball: existence, uniqueness, quantitative
a priori displacement bound, and iterate convergence `T^[n] x₀ → x_star`. -/
theorem newton_kantorovich_contraction_on_closedBall
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {x₀ : E} {r : ℝ} {q : NNReal} {T : E → E}
    (hr : 0 ≤ r)
    (hq : (q : ℝ) < 1)
    (hlip : LipschitzOnWith q T (Metric.closedBall x₀ r))
    (hstep : ‖T x₀ - x₀‖ ≤ (1 - (q : ℝ)) * r) :
    ∃ x_star : E,
      x_star ∈ Metric.closedBall x₀ r ∧
      T x_star = x_star ∧
      (∀ y : E, y ∈ Metric.closedBall x₀ r → T y = y → y = x_star) ∧
      ‖x_star - x₀‖ ≤ (1 - (q : ℝ))⁻¹ * ‖T x₀ - x₀‖ ∧
      Tendsto (fun n => T^[n] x₀) atTop (nhds x_star) := by
  have hmaps : Set.MapsTo T (Metric.closedBall x₀ r) (Metric.closedBall x₀ r) :=
    mapsTo_closedBall_of_lipschitzOn hr hlip hstep
  have hcomplete : IsComplete (Metric.closedBall x₀ r) :=
    Metric.isClosed_closedBall.isComplete
  have hcontr : ContractingWith q (hmaps.restrict T _ _) := by
    refine ⟨hq, ?_⟩
    intro x y
    exact hlip x.2 y.2
  have hx0 : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr
  obtain ⟨x_star, hx_mem, hx_fix, hx_tendsto, _⟩ :=
    ContractingWith.exists_fixedPoint' hcomplete hmaps hcontr hx0 (edist_ne_top x₀ (T x₀))
  have hx_eq : T x_star = x_star := hx_fix
  have huniq : ∀ y : E, y ∈ Metric.closedBall x₀ r → T y = y → y = x_star := by
    intro y hy hy_fix
    have hdist : ‖y - x_star‖ ≤ (q : ℝ) * ‖y - x_star‖ := by
      calc
        ‖y - x_star‖ = ‖T y - T x_star‖ := by rw [hy_fix, hx_eq]
        _ ≤ (q : ℝ) * ‖y - x_star‖ := by
          simpa [dist_eq_norm] using hlip.dist_le_mul y hy x_star hx_mem
    have hle : (1 - (q : ℝ)) * ‖y - x_star‖ ≤ 0 := by linarith
    have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq
    have hnorm_zero : ‖y - x_star‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle h1q) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  have hbound : ‖x_star - x₀‖ ≤ (1 - (q : ℝ))⁻¹ * ‖T x₀ - x₀‖ := by
    have hlip_x : ‖T x_star - T x₀‖ ≤ (q : ℝ) * ‖x_star - x₀‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul x_star hx_mem x₀ hx0
    have htri : ‖x_star - x₀‖ ≤ (q : ℝ) * ‖x_star - x₀‖ + ‖T x₀ - x₀‖ := by
      calc
        ‖x_star - x₀‖ = ‖(T x_star - T x₀) + (T x₀ - x₀)‖ := by
          rw [hx_eq]; congr 1; abel
        _ ≤ ‖T x_star - T x₀‖ + ‖T x₀ - x₀‖ := norm_add_le _ _
        _ ≤ (q : ℝ) * ‖x_star - x₀‖ + ‖T x₀ - x₀‖ := add_le_add hlip_x le_rfl
    have hmul : (1 - (q : ℝ)) * ‖x_star - x₀‖ ≤ ‖T x₀ - x₀‖ := by linarith
    have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq
    calc
      ‖x_star - x₀‖ = (1 - (q : ℝ))⁻¹ * ((1 - (q : ℝ)) * ‖x_star - x₀‖) := by
        field_simp [h1q.ne']
      _ ≤ (1 - (q : ℝ))⁻¹ * ‖T x₀ - x₀‖ := by
        exact mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1q.le)
  exact ⟨x_star, hx_mem, hx_eq, huniq, hbound, hx_tendsto⟩

/-- A fixed point of the Newton map `T x = x - H_inv (gradS x)` with injective `H_inv`
is an exact Euler–Lagrange critical point `gradS x_star = 0`. -/
lemma newton_kantorovich_euler_lagrange_zero
    {E F : Type*} [AddCommGroup E] [Zero F]
    {T : E → E} {gradS : E → F} {H_inv : F → E} {x_star : E}
    (hNewton : ∀ x : E, T x = x - H_inv (gradS x))
    (hH_inj : ∀ v : F, H_inv v = 0 → v = 0)
    (hfix : T x_star = x_star) :
    gradS x_star = 0 := by
  have h0 : x_star - H_inv (gradS x_star) = x_star := by
    rw [← hNewton x_star, hfix]
  have hHv : H_inv (gradS x_star) = 0 := by
    have := congrArg (fun z => x_star - z) h0
    simpa [sub_sub_cancel] using this
  exact hH_inj _ hHv

/-- Mean-value bridge: if `T` is differentiable within `Metric.closedBall x₀ r` with
derivative operator norm bounded by `q`, then `T` is `q`-Lipschitz on the closed ball. -/
lemma newton_map_lipschitzOn_of_deriv_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {r : ℝ} {q : NNReal} {T : E → E} {T' : E → E →L[ℝ] E}
    (hderiv : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivWithinAt T (T' x) (Metric.closedBall x₀ r) x)
    (hnorm : ∀ x ∈ Metric.closedBall x₀ r, ‖T' x‖ ≤ (q : ℝ)) :
    LipschitzOnWith q T (Metric.closedBall x₀ r) := by
  refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := T') hderiv ?_
    (convex_closedBall x₀ r)
  intro x hx
  exact_mod_cast hnorm x hx

/-! ## Section 2: Combes–Thomas Exponential Background Locality -/

/-- Pointwise Combes–Thomas exponential locality bound for a matrix–vector product
`G.mulVec δf` when `|G x y| ≤ C_G * exp (-μ * d x y)`. -/
theorem combes_thomas_mulVec_bound
    {ι : Type*} [Fintype ι]
    (d : ι → ι → ℝ) (G : Matrix ι ι ℝ) (δf : ι → ℝ)
    {C_G μ : ℝ}
    (hG : ∀ x y : ι, |G x y| ≤ C_G * Real.exp (-μ * d x y))
    (x : ι) :
    |(G.mulVec δf) x| ≤ C_G * ∑ y : ι, Real.exp (-μ * d x y) * |δf y| := by
  change |∑ y : ι, G x y * δf y| ≤ _
  calc
    |∑ y : ι, G x y * δf y|
      ≤ ∑ y : ι, |G x y * δf y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : ι, |G x y| * |δf y| := by
        refine Finset.sum_congr rfl fun y _ => abs_mul _ _
    _ ≤ ∑ y : ι, (C_G * Real.exp (-μ * d x y)) * |δf y| := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_right (hG x y) (abs_nonneg _)
    _ = C_G * ∑ y : ι, Real.exp (-μ * d x y) * |δf y| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring

/-- Uniform `ℓ^∞` Combes–Thomas consequence when the exponential row sum is bounded by `K_μ`. -/
lemma combes_thomas_mulVec_sup_bound
    {ι : Type*} [Fintype ι]
    (d : ι → ι → ℝ) (G : Matrix ι ι ℝ) (δf : ι → ℝ)
    {C_G μ K_μ M_f : ℝ}
    (hCG : 0 ≤ C_G)
    (hG : ∀ x y : ι, |G x y| ≤ C_G * Real.exp (-μ * d x y))
    (hrow : ∀ x : ι, ∑ y : ι, Real.exp (-μ * d x y) ≤ K_μ)
    (hsrc : ∀ y : ι, |δf y| ≤ M_f)
    (x : ι) :
    |(G.mulVec δf) x| ≤ C_G * K_μ * M_f := by
  have h1 := combes_thomas_mulVec_bound d G δf hG x
  have hM : 0 ≤ M_f := le_trans (abs_nonneg (δf x)) (hsrc x)
  have h2 : ∑ y : ι, Real.exp (-μ * d x y) * |δf y| ≤ K_μ * M_f := by
    calc
      ∑ y : ι, Real.exp (-μ * d x y) * |δf y|
        ≤ ∑ y : ι, Real.exp (-μ * d x y) * M_f := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact mul_le_mul_of_nonneg_left (hsrc y) (Real.exp_pos _).le
      _ = (∑ y : ι, Real.exp (-μ * d x y)) * M_f := by rw [← Finset.sum_mul]
      _ ≤ K_μ * M_f := mul_le_mul_of_nonneg_right (hrow x) hM
  calc
    |(G.mulVec δf) x|
      ≤ C_G * ∑ y : ι, Real.exp (-μ * d x y) * |δf y| := h1
    _ ≤ C_G * (K_μ * M_f) := mul_le_mul_of_nonneg_left h2 hCG
    _ = C_G * K_μ * M_f := by ring

/-- **Mandatory Theorem 1 (`newton_kantorovich_background_unique_and_local`):**
Combines contractive Newton–Kantorovich existence, uniqueness on `Metric.closedBall x₀ r`,
quantitative displacement bound, iterate convergence, exact Euler–Lagrange critical-point
vanishing `gradS x_star = 0`, and Combes–Thomas exponential background locality. -/
theorem newton_kantorovich_background_unique_and_local
    {E F ι : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    [Zero F] [Fintype ι]
    {x₀ : E} {r : ℝ} {q : NNReal}
    {T : E → E} {gradS : E → F} {H_inv : F → E}
    (hr : 0 ≤ r)
    (hq : (q : ℝ) < 1)
    (hlip : LipschitzOnWith q T (Metric.closedBall x₀ r))
    (hstep : ‖T x₀ - x₀‖ ≤ (1 - (q : ℝ)) * r)
    (hNewton : ∀ x : E, T x = x - H_inv (gradS x))
    (hH_inj : ∀ v : F, H_inv v = 0 → v = 0)
    (d : ι → ι → ℝ) (G : Matrix ι ι ℝ) (δf : ι → ℝ)
    {C_G μ : ℝ}
    (_hCG : 0 ≤ C_G)
    (_hμ : 0 ≤ μ)
    (hG : ∀ x y : ι, |G x y| ≤ C_G * Real.exp (-μ * d x y)) :
    (∃! x_star : E, x_star ∈ Metric.closedBall x₀ r ∧ T x_star = x_star) ∧
    (∃ x_star ∈ Metric.closedBall x₀ r,
      T x_star = x_star ∧
      (∀ y ∈ Metric.closedBall x₀ r, T y = y → y = x_star) ∧
      ‖x_star - x₀‖ ≤ (1 - (q : ℝ))⁻¹ * ‖T x₀ - x₀‖ ∧
      Tendsto (fun n => T^[n] x₀) atTop (nhds x_star) ∧
      gradS x_star = 0) ∧
    (∀ x : ι, |(G.mulVec δf) x| ≤ C_G * ∑ y : ι, Real.exp (-μ * d x y) * |δf y|) := by
  obtain ⟨x_star, hx_mem, hx_fix, hx_uniq, hx_bound, hx_tendsto⟩ :=
    newton_kantorovich_contraction_on_closedBall hr hq hlip hstep
  have hEL : gradS x_star = 0 :=
    newton_kantorovich_euler_lagrange_zero hNewton hH_inj hx_fix
  refine ⟨⟨x_star, ⟨hx_mem, hx_fix⟩, ?_⟩, ?_, ?_⟩
  · intro y ⟨hy_mem, hy_fix⟩
    exact hx_uniq y hy_mem hy_fix
  · exact ⟨x_star, hx_mem, hx_fix, hx_uniq, hx_bound, hx_tendsto, hEL⟩
  · exact combes_thomas_mulVec_bound d G δf hG

/-- Specialization of `newton_kantorovich_background_unique_and_local` to finite-dimensional
Euclidean configuration space `EuclideanSpace ℝ (Fin N)`. -/
theorem newton_kantorovich_euclidean_background
    {N : ℕ} {ι : Type*} [Fintype ι]
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} {q : NNReal}
    {T : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradS : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H_inv : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hr : 0 ≤ r)
    (hq : (q : ℝ) < 1)
    (hlip : LipschitzOnWith q T (Metric.closedBall x₀ r))
    (hstep : ‖T x₀ - x₀‖ ≤ (1 - (q : ℝ)) * r)
    (hNewton : ∀ x, T x = x - H_inv (gradS x))
    (hH_inj : ∀ v, H_inv v = 0 → v = 0)
    (d : ι → ι → ℝ) (G : Matrix ι ι ℝ) (δf : ι → ℝ)
    {C_G μ : ℝ}
    (hCG : 0 ≤ C_G)
    (hμ : 0 ≤ μ)
    (hG : ∀ x y : ι, |G x y| ≤ C_G * Real.exp (-μ * d x y)) :
    (∃! x_star, x_star ∈ Metric.closedBall x₀ r ∧ T x_star = x_star) ∧
    (∃ x_star ∈ Metric.closedBall x₀ r,
      T x_star = x_star ∧
      (∀ y ∈ Metric.closedBall x₀ r, T y = y → y = x_star) ∧
      ‖x_star - x₀‖ ≤ (1 - (q : ℝ))⁻¹ * ‖T x₀ - x₀‖ ∧
      Tendsto (fun n => T^[n] x₀) atTop (nhds x_star) ∧
      gradS x_star = 0) ∧
    (∀ x : ι, |(G.mulVec δf) x| ≤ C_G * ∑ y : ι, Real.exp (-μ * d x y) * |δf y|) :=
  newton_kantorovich_background_unique_and_local hr hq hlip hstep hNewton hH_inj d G δf hCG hμ hG

/-! ## Section 3: Literal `MeasureTheory.integral` Nonlinear Diffeomorphism Change of Variables -/

/-- Orientation-preserving nonlinear change of variables for Lebesgue integrals on `Fin d → ℝ`,
removing `abs` from Mathlib's `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`
via strict positivity `0 < (Φ' x).det` on `U`. -/
theorem diffeo_change_of_variables_pos_det
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Fin d → ℝ)} {Φ : (Fin d → ℝ) → (Fin d → ℝ)}
    {Φ' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hU : MeasurableSet U)
    (hderiv : ∀ x ∈ U, HasFDerivWithinAt Φ (Φ' x) U x)
    (hinj : Set.InjOn Φ U)
    (hdet_pos : ∀ x ∈ U, 0 < (Φ' x).det)
    (f : (Fin d → ℝ) → F) :
    ∫ y in Φ '' U, f y ∂volume = ∫ x in U, (Φ' x).det • f (Φ x) ∂volume := by
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU hderiv hinj f]
  refine MeasureTheory.setIntegral_congr_fun hU fun x hx => ?_
  rw [abs_of_pos (hdet_pos x hx)]

/-- Scalar-valued specialization of `diffeo_change_of_variables_pos_det` for real integrands. -/
theorem diffeo_change_of_variables_pos_det_real
    {d : ℕ}
    {U : Set (Fin d → ℝ)} {Φ : (Fin d → ℝ) → (Fin d → ℝ)}
    {Φ' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hU : MeasurableSet U)
    (hderiv : ∀ x ∈ U, HasFDerivWithinAt Φ (Φ' x) U x)
    (hinj : Set.InjOn Φ U)
    (hdet_pos : ∀ x ∈ U, 0 < (Φ' x).det)
    (f : (Fin d → ℝ) → ℝ) :
    ∫ y in Φ '' U, f y ∂volume = ∫ x in U, (Φ' x).det * f (Φ x) ∂volume := by
  simpa [smul_eq_mul] using diffeo_change_of_variables_pos_det hU hderiv hinj hdet_pos f

/-! ## Section 4: Block-Product Log-Jacobian Splitting & Uniform-in-Volume Density Bounds -/

/-- Exact additive splitting of the log-Jacobian for a product of positive Faddeev–Popov
block determinants and positive link Haar Jacobians. -/
theorem block_product_log_jacobian_eq
    {ι_B ι_E : Type*} [Fintype ι_B] [Fintype ι_E]
    (detFP : ι_B → ℝ) (jHaar : ι_E → ℝ)
    (hFP : ∀ b : ι_B, 0 < detFP b)
    (hH : ∀ e : ι_E, 0 < jHaar e) :
    Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e)) =
      (∑ b : ι_B, Real.log (detFP b)) + (∑ e : ι_E, Real.log (jHaar e)) := by
  have hprodFP_pos : 0 < ∏ b : ι_B, detFP b :=
    Finset.prod_pos fun b _ => hFP b
  have hprodH_pos : 0 < ∏ e : ι_E, jHaar e :=
    Finset.prod_pos fun e _ => hH e
  rw [Real.log_mul hprodFP_pos.ne' hprodH_pos.ne']
  rw [Real.log_prod (fun b _ => (hFP b).ne'), Real.log_prod (fun e _ => (hH e).ne')]

/-- Elementary sharp two-sided and symmetric bounds on `Real.log t` for `1 - ε ≤ t ≤ 1 + ε`
with `0 ≤ ε < 1`. -/
lemma log_bounds_around_one {ε t : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : 1 - ε ≤ t) (hhi : t ≤ 1 + ε) :
    Real.log (1 - ε) ≤ Real.log t ∧
    Real.log t ≤ Real.log (1 + ε) ∧
    |Real.log t| ≤ -Real.log (1 - ε) ∧
    |Real.log t| ≤ ε / (1 - ε) := by
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have ht_pos : 0 < t := lt_of_lt_of_le h1m_pos hlo
  have h1p_pos : 0 < 1 + ε := by linarith
  have hlog_lo : Real.log (1 - ε) ≤ Real.log t :=
    Real.log_le_log h1m_pos hlo
  have hlog_hi : Real.log t ≤ Real.log (1 + ε) :=
    Real.log_le_log ht_pos hhi
  have hsym : Real.log (1 + ε) ≤ -Real.log (1 - ε) := by
    have hprod_le : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
    have hlog_prod_le : Real.log ((1 - ε) * (1 + ε)) ≤ 0 := by
      calc
        Real.log ((1 - ε) * (1 + ε)) ≤ Real.log 1 :=
          Real.log_le_log (mul_pos h1m_pos h1p_pos) hprod_le
        _ = 0 := Real.log_one
    rw [Real.log_mul h1m_pos.ne' h1p_pos.ne'] at hlog_prod_le
    linarith
  have habs_log : |Real.log t| ≤ -Real.log (1 - ε) := by
    rw [abs_le]
    exact ⟨by linarith, le_trans hlog_hi hsym⟩
  have hneg_log_le : -Real.log (1 - ε) ≤ ε / (1 - ε) := by
    have hinv_pos : 0 < (1 - ε)⁻¹ := inv_pos.mpr h1m_pos
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h1
    have hsub : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by
      field_simp [h1m_pos.ne']
      ring
    linarith
  exact ⟨hlog_lo, hlog_hi, habs_log, le_trans habs_log hneg_log_le⟩

/-- Two-sided summed bounds and uniform-in-volume density bound for the block-product
log-Jacobian over any positive volume factor `vol` with `card ι_B ≤ c_B * vol` and
`card ι_E ≤ c_E * vol`. -/
theorem block_log_jacobian_density_bound
    {ι_B ι_E : Type*} [Fintype ι_B] [Fintype ι_E]
    (detFP : ι_B → ℝ) (jHaar : ι_E → ℝ)
    {ε_FP ε_H c_B c_E vol : ℝ}
    (hεFP0 : 0 ≤ ε_FP) (hεFP1 : ε_FP < 1)
    (hεH0 : 0 ≤ ε_H) (hεH1 : ε_H < 1)
    (hFP_lo : ∀ b : ι_B, 1 - ε_FP ≤ detFP b)
    (hFP_hi : ∀ b : ι_B, detFP b ≤ 1 + ε_FP)
    (hH_lo : ∀ e : ι_E, 1 - ε_H ≤ jHaar e)
    (hH_hi : ∀ e : ι_E, jHaar e ≤ 1 + ε_H)
    (hvol : 0 < vol)
    (hcardB : (Fintype.card ι_B : ℝ) ≤ c_B * vol)
    (hcardE : (Fintype.card ι_E : ℝ) ≤ c_E * vol) :
    ((Fintype.card ι_B : ℝ) * Real.log (1 - ε_FP) +
        (Fintype.card ι_E : ℝ) * Real.log (1 - ε_H) ≤
      Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e))) ∧
    (Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e)) ≤
      (Fintype.card ι_B : ℝ) * Real.log (1 + ε_FP) +
        (Fintype.card ι_E : ℝ) * Real.log (1 + ε_H)) ∧
    (|Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e))| / vol ≤
      c_B * (-Real.log (1 - ε_FP)) + c_E * (-Real.log (1 - ε_H))) ∧
    (|Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e))| / vol ≤
      c_B * (ε_FP / (1 - ε_FP)) + c_E * (ε_H / (1 - ε_H))) := by
  have hFP_pos : ∀ b : ι_B, 0 < detFP b := fun b =>
    lt_of_lt_of_le (sub_pos.mpr hεFP1) (hFP_lo b)
  have hH_pos : ∀ e : ι_E, 0 < jHaar e := fun e =>
    lt_of_lt_of_le (sub_pos.mpr hεH1) (hH_lo e)
  have hsplit := block_product_log_jacobian_eq detFP jHaar hFP_pos hH_pos
  have hbB : ∀ b : ι_B,
      Real.log (1 - ε_FP) ≤ Real.log (detFP b) ∧
      Real.log (detFP b) ≤ Real.log (1 + ε_FP) ∧
      |Real.log (detFP b)| ≤ -Real.log (1 - ε_FP) ∧
      |Real.log (detFP b)| ≤ ε_FP / (1 - ε_FP) :=
    fun b => log_bounds_around_one hεFP0 hεFP1 (hFP_lo b) (hFP_hi b)
  have hbE : ∀ e : ι_E,
      Real.log (1 - ε_H) ≤ Real.log (jHaar e) ∧
      Real.log (jHaar e) ≤ Real.log (1 + ε_H) ∧
      |Real.log (jHaar e)| ≤ -Real.log (1 - ε_H) ∧
      |Real.log (jHaar e)| ≤ ε_H / (1 - ε_H) :=
    fun e => log_bounds_around_one hεH0 hεH1 (hH_lo e) (hH_hi e)
  have hsum_lo :
      (Fintype.card ι_B : ℝ) * Real.log (1 - ε_FP) +
        (Fintype.card ι_E : ℝ) * Real.log (1 - ε_H) ≤
      Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e)) := by
    rw [hsplit]
    have hB : (Fintype.card ι_B : ℝ) * Real.log (1 - ε_FP) ≤ ∑ b : ι_B, Real.log (detFP b) := by
      calc
        (Fintype.card ι_B : ℝ) * Real.log (1 - ε_FP)
          = ∑ _b : ι_B, Real.log (1 - ε_FP) := by simp
        _ ≤ ∑ b : ι_B, Real.log (detFP b) := Finset.sum_le_sum fun b _ => (hbB b).1
    have hE : (Fintype.card ι_E : ℝ) * Real.log (1 - ε_H) ≤ ∑ e : ι_E, Real.log (jHaar e) := by
      calc
        (Fintype.card ι_E : ℝ) * Real.log (1 - ε_H)
          = ∑ _e : ι_E, Real.log (1 - ε_H) := by simp
        _ ≤ ∑ e : ι_E, Real.log (jHaar e) := Finset.sum_le_sum fun e _ => (hbE e).1
    exact add_le_add hB hE
  have hsum_hi :
      Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e)) ≤
      (Fintype.card ι_B : ℝ) * Real.log (1 + ε_FP) +
        (Fintype.card ι_E : ℝ) * Real.log (1 + ε_H) := by
    rw [hsplit]
    have hB : ∑ b : ι_B, Real.log (detFP b) ≤ (Fintype.card ι_B : ℝ) * Real.log (1 + ε_FP) := by
      calc
        ∑ b : ι_B, Real.log (detFP b)
          ≤ ∑ _b : ι_B, Real.log (1 + ε_FP) := Finset.sum_le_sum fun b _ => (hbB b).2.1
        _ = (Fintype.card ι_B : ℝ) * Real.log (1 + ε_FP) := by simp
    have hE : ∑ e : ι_E, Real.log (jHaar e) ≤ (Fintype.card ι_E : ℝ) * Real.log (1 + ε_H) := by
      calc
        ∑ e : ι_E, Real.log (jHaar e)
          ≤ ∑ _e : ι_E, Real.log (1 + ε_H) := Finset.sum_le_sum fun e _ => (hbE e).2.1
        _ = (Fintype.card ι_E : ℝ) * Real.log (1 + ε_H) := by simp
    exact add_le_add hB hE
  have hnegFP_nonneg : 0 ≤ -Real.log (1 - ε_FP) := by
    have hle : Real.log (1 - ε_FP) ≤ 0 := by
      calc
        Real.log (1 - ε_FP) ≤ Real.log 1 :=
          Real.log_le_log (sub_pos.mpr hεFP1) (by linarith)
        _ = 0 := Real.log_one
    linarith
  have hnegH_nonneg : 0 ≤ -Real.log (1 - ε_H) := by
    have hle : Real.log (1 - ε_H) ≤ 0 := by
      calc
        Real.log (1 - ε_H) ≤ Real.log 1 :=
          Real.log_le_log (sub_pos.mpr hεH1) (by linarith)
        _ = 0 := Real.log_one
    linarith
  have habs_log_sharp :
      |Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e))| / vol ≤
      c_B * (-Real.log (1 - ε_FP)) + c_E * (-Real.log (1 - ε_H)) := by
    have habs :
        |Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e))| ≤
        (Fintype.card ι_B : ℝ) * (-Real.log (1 - ε_FP)) +
          (Fintype.card ι_E : ℝ) * (-Real.log (1 - ε_H)) := by
      rw [hsplit]
      calc
        |(∑ b : ι_B, Real.log (detFP b)) + (∑ e : ι_E, Real.log (jHaar e))|
          ≤ |∑ b : ι_B, Real.log (detFP b)| + |∑ e : ι_E, Real.log (jHaar e)| :=
            abs_add_le _ _
        _ ≤ (∑ b : ι_B, |Real.log (detFP b)|) + (∑ e : ι_E, |Real.log (jHaar e)|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (∑ _b : ι_B, (-Real.log (1 - ε_FP))) + (∑ _e : ι_E, (-Real.log (1 - ε_H))) :=
            add_le_add
              (Finset.sum_le_sum fun b _ => (hbB b).2.2.1)
              (Finset.sum_le_sum fun e _ => (hbE e).2.2.1)
        _ = (Fintype.card ι_B : ℝ) * (-Real.log (1 - ε_FP)) +
              (Fintype.card ι_E : ℝ) * (-Real.log (1 - ε_H)) := by simp
    have hmul :
        (Fintype.card ι_B : ℝ) * (-Real.log (1 - ε_FP)) +
          (Fintype.card ι_E : ℝ) * (-Real.log (1 - ε_H)) ≤
        (c_B * (-Real.log (1 - ε_FP)) + c_E * (-Real.log (1 - ε_H))) * vol := by
      calc
        (Fintype.card ι_B : ℝ) * (-Real.log (1 - ε_FP)) +
            (Fintype.card ι_E : ℝ) * (-Real.log (1 - ε_H))
          ≤ (c_B * vol) * (-Real.log (1 - ε_FP)) + (c_E * vol) * (-Real.log (1 - ε_H)) :=
            add_le_add
              (mul_le_mul_of_nonneg_right hcardB hnegFP_nonneg)
              (mul_le_mul_of_nonneg_right hcardE hnegH_nonneg)
        _ = (c_B * (-Real.log (1 - ε_FP)) + c_E * (-Real.log (1 - ε_H))) * vol := by ring
    exact (div_le_iff₀ hvol).mpr (le_trans habs hmul)
  have hcB_nonneg : 0 ≤ c_B := by
    have : 0 ≤ c_B * vol := le_trans (Nat.cast_nonneg _) hcardB
    exact nonneg_of_mul_nonneg_left this hvol
  have hcE_nonneg : 0 ≤ c_E := by
    have : 0 ≤ c_E * vol := le_trans (Nat.cast_nonneg _) hcardE
    exact nonneg_of_mul_nonneg_left this hvol
  have hFP_rat : -Real.log (1 - ε_FP) ≤ ε_FP / (1 - ε_FP) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hεFP1))
    rw [Real.log_inv] at h1
    have hsub : (1 - ε_FP)⁻¹ - 1 = ε_FP / (1 - ε_FP) := by
      have hne : 1 - ε_FP ≠ 0 := (sub_pos.mpr hεFP1).ne'
      field_simp [hne]; ring
    linarith
  have hH_rat : -Real.log (1 - ε_H) ≤ ε_H / (1 - ε_H) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hεH1))
    rw [Real.log_inv] at h1
    have hsub : (1 - ε_H)⁻¹ - 1 = ε_H / (1 - ε_H) := by
      have hne : 1 - ε_H ≠ 0 := (sub_pos.mpr hεH1).ne'
      field_simp [hne]; ring
    linarith
  have habs_log_rat :
      |Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e))| / vol ≤
      c_B * (ε_FP / (1 - ε_FP)) + c_E * (ε_H / (1 - ε_H)) :=
    le_trans habs_log_sharp (add_le_add
      (mul_le_mul_of_nonneg_left hFP_rat hcB_nonneg)
      (mul_le_mul_of_nonneg_left hH_rat hcE_nonneg))
  exact ⟨hsum_lo, hsum_hi, habs_log_sharp, habs_log_rat⟩

/-- **Mandatory Theorem 2 (`diffeo_change_of_variables_and_block_log_jacobian`):**
Combines:
1. literal `MeasureTheory.integral` orientation-preserving nonlinear diffeomorphism change
   of variables on `Fin d → ℝ` (via `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`),
2. exact additive block-product log-Jacobian identity for positive Faddeev–Popov block
   determinants and positive link Haar Jacobians, and
3. uniform-in-volume `L` density bounds (both `-Real.log (1 - ε)` and `ε / (1 - ε)`) over a
   4D lattice torus of volume `(L : ℝ) ^ 4` (`0 < L`). -/
theorem diffeo_change_of_variables_and_block_log_jacobian
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Fin d → ℝ)} {Φ : (Fin d → ℝ) → (Fin d → ℝ)}
    {Φ' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hU : MeasurableSet U)
    (hderiv : ∀ x ∈ U, HasFDerivWithinAt Φ (Φ' x) U x)
    (hinj : Set.InjOn Φ U)
    (hdet_pos : ∀ x ∈ U, 0 < (Φ' x).det)
    (f : (Fin d → ℝ) → F)
    {ι_B ι_E : Type*} [Fintype ι_B] [Fintype ι_E]
    (detFP : ι_B → ℝ) (jHaar : ι_E → ℝ)
    {L : ℕ} (hL : 0 < L)
    {ε_FP ε_H c_B c_E : ℝ}
    (hεFP0 : 0 ≤ ε_FP) (hεFP1 : ε_FP < 1)
    (hεH0 : 0 ≤ ε_H) (hεH1 : ε_H < 1)
    (hFP_lo : ∀ b : ι_B, 1 - ε_FP ≤ detFP b)
    (hFP_hi : ∀ b : ι_B, detFP b ≤ 1 + ε_FP)
    (hH_lo : ∀ e : ι_E, 1 - ε_H ≤ jHaar e)
    (hH_hi : ∀ e : ι_E, jHaar e ≤ 1 + ε_H)
    (hcardB : (Fintype.card ι_B : ℝ) ≤ c_B * (L : ℝ) ^ 4)
    (hcardE : (Fintype.card ι_E : ℝ) ≤ c_E * (L : ℝ) ^ 4) :
    (∫ y in Φ '' U, f y ∂volume = ∫ x in U, (Φ' x).det • f (Φ x) ∂volume) ∧
    (Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e)) =
      (∑ b : ι_B, Real.log (detFP b)) + (∑ e : ι_E, Real.log (jHaar e))) ∧
    ((Fintype.card ι_B : ℝ) * Real.log (1 - ε_FP) +
        (Fintype.card ι_E : ℝ) * Real.log (1 - ε_H) ≤
      Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e))) ∧
    (Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e)) ≤
      (Fintype.card ι_B : ℝ) * Real.log (1 + ε_FP) +
        (Fintype.card ι_E : ℝ) * Real.log (1 + ε_H)) ∧
    (|Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e))| / (L : ℝ) ^ 4 ≤
      c_B * (-Real.log (1 - ε_FP)) + c_E * (-Real.log (1 - ε_H))) ∧
    (|Real.log ((∏ b : ι_B, detFP b) * (∏ e : ι_E, jHaar e))| / (L : ℝ) ^ 4 ≤
      c_B * (ε_FP / (1 - ε_FP)) + c_E * (ε_H / (1 - ε_H))) := by
  have hFP_pos : ∀ b : ι_B, 0 < detFP b := fun b =>
    lt_of_lt_of_le (sub_pos.mpr hεFP1) (hFP_lo b)
  have hH_pos : ∀ e : ι_E, 0 < jHaar e := fun e =>
    lt_of_lt_of_le (sub_pos.mpr hεH1) (hH_lo e)
  have hvol_pos : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hL) 4
  have hcov := diffeo_change_of_variables_pos_det hU hderiv hinj hdet_pos f
  have hlog := block_product_log_jacobian_eq detFP jHaar hFP_pos hH_pos
  obtain ⟨hlo, hhi, hsharp, hrat⟩ :=
    block_log_jacobian_density_bound detFP jHaar hεFP0 hεFP1 hεH0 hεH1
      hFP_lo hFP_hi hH_lo hH_hi hvol_pos hcardB hcardE
  exact ⟨hcov, hlog, hlo, hhi, hsharp, hrat⟩

end SubGoal2CoupledBackgroundAndJacobian
