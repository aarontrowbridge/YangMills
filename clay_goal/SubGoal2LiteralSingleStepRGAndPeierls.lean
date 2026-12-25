import ClayMillenniumTargetHardened
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sub-Goal 2: Literal Single-Step RG Disintegration, `β`-Covariance & Peierls Suppression

This standalone Lean 4 file proves three foundational Wall-B literal `MeasureTheory.integral`
theorems directly on `ClayMillenniumTarget`'s bare 4D periodic lattice Wilson gauge theory
(`wilsonAction4D`, `wilsonPartitionFn`, `wilsonExpectation`, `latticeHaarMeasure`, `plaqHolonomy`)
for **every** `G : CompactSimpleGroup`, **every** `R : CompactSimpleLieRealization G`,
**every** `L : ℕ` (`[NeZero L]`), and **every** `β : ℝ`:

1. **Exact `β`-Differentiability, Covariance Identity & Specific-Heat Positivity:**
   Using Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on the compact Haar
   probability space `Config4D L R.Carrier`, proves:
   - `hasDerivAt_wilsonPartitionFn` (and `hasDerivAt_wilsonPartitionFn_defect`),
   - `hasDerivAt_wilsonExpectation` (`d/dβ ⟨F⟩_{L,β} = Cov_{L,β}(F, S_plaq)`),
   - `hasDerivAt_wilsonExpectation_defect` (`d/dβ ⟨F⟩_{L,β} = -Cov_{L,β}(F, S_defect)`),
   - `wilson_specific_heat_nonneg` (`0 ≤ deriv (fun b => wilsonExpectation R L b (wilsonPlaqSum R L)) β`),
   - `wilson_defect_energy_deriv_nonpos` (`deriv (fun b => wilsonExpectation R L b (wilsonDefectSum R L)) β ≤ 0`).

2. **Exact Non-Perturbative Balaban Block-Spin Effective Action Disintegration:**
   For any partition of `Link4D L` via `P : Link4D L → Prop` (`[DecidablePred P]`) into retained
   links `LinkA L P := {e // P e}` and fluctuation links `LinkB L P := {e // ¬ P e}`:
   - Defines `balabanFluctZ` and `balabanEffAction := -Real.log ∘ balabanFluctZ`,
   - Proves `balabanFluctZ_pos` (with explicit uniform lower bound `exp (-M) ≤ balabanFluctZ`),
   - Proves `continuous_balabanFluctZ`, `continuous_balabanEffAction`, and `measurable_balabanEffAction`,
   - Proves exact nested Haar-integral partition identity `wilsonPartitionFn_eq_balaban_integral`,
   - Proves exact coarse-observable expectation identity `wilsonExpectation_coarse_eq_balaban`
     (both for `Integrable` and `Continuous` observables),
   - Proves exact local gauge invariance `balabanEffAction_gauge_invariant` for **every**
     gauge transformation `g : Site4D L → R.Carrier` (via bi-invariance of Haar measure on the
     compact group `R.Carrier`), plus the specialized corollary for gauge transformations
     supported on sites whose incident links lie in `A`.

3. **Exact Small-Field / Large-Field Indicator Split & Exponential Peierls Suppression:**
   - Proves `wilsonExpectation_sf_lf_split` for any measurable set `SF : Set (Config4D L R.Carrier)`
     and any `Integrable` observable `F` (and corollary for `Continuous F`),
   - Proves `wilson_peierls_exponential_markov`: for `β ≥ 0` and `Δ ≥ 0`,
     `⟨1_{Δ ≤ S_defect}⟩_{L,β} ≤ exp(-β Δ) / Z(β, L)`,
   - Proves `latticeHaarMeasure_smallFieldNbhd_pos` and the partition lower bound
     `wilsonPartitionFn_ge_smallFieldNbhd`, yielding the sharp exponential Peierls ratio bound
     `wilson_peierls_exponential_suppression`:
     `⟨1_{Δ ≤ S_defect}⟩_{L,β} ≤ exp(-β (Δ - δ)) / μ(SF_δ)` for any `δ > 0`.
-/

open YMMassGapClosures ClayMillenniumTarget ClayMillenniumTargetHardened
open MeasureTheory TopologicalSpace Filter Set
open scoped Topology BigOperators

namespace SubGoal2LiteralSingleStepRGAndPeierls

/-! ## Section 0: Plaquette Sum, Defect Sum & Basic Properties -/

/-- Sum of literal plaquette traces `S_plaq(U) = ∑_{p ∈ Plaq4D L} plaqTrace(U_p)`. -/
noncomputable def wilsonPlaqSum {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (U : Config4D L R.Carrier) : ℝ :=
  ∑ p : Plaq4D L, R.plaqTrace (plaqHolonomy L U p)

/-- Non-negative Wilson plaquette defect sum
`S_defect(U) = ∑_{p ∈ Plaq4D L} (1 - plaqTrace(U_p))`, so `wilsonAction4D R L β U = β * S_defect(U)`. -/
noncomputable def wilsonDefectSum {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (U : Config4D L R.Carrier) : ℝ :=
  ∑ p : Plaq4D L, (1 - R.plaqTrace (plaqHolonomy L U p))

lemma wilsonAction4D_eq_mul_defectSum {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (U : Config4D L R.Carrier) :
    wilsonAction4D R L β U = β * wilsonDefectSum R L U := rfl

lemma wilsonDefectSum_eq_card_sub_plaqSum {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (U : Config4D L R.Carrier) :
    wilsonDefectSum R L U = (Fintype.card (Plaq4D L) : ℝ) - wilsonPlaqSum R L U := by
  unfold wilsonDefectSum wilsonPlaqSum
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma wilsonDefectSum_nonneg {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (U : Config4D L R.Carrier) :
    0 ≤ wilsonDefectSum R L U := by
  unfold wilsonDefectSum
  refine Finset.sum_nonneg (fun p _ => ?_)
  have h := (abs_le.mp (R.plaqTrace_abs_le_one (plaqHolonomy L U p))).2
  linarith

lemma wilsonDefectSum_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (U : Config4D L R.Carrier) :
    wilsonDefectSum R L U ≤ 2 * (Fintype.card (Plaq4D L) : ℝ) := by
  unfold wilsonDefectSum
  calc ∑ p : Plaq4D L, (1 - R.plaqTrace (plaqHolonomy L U p))
      ≤ ∑ _p : Plaq4D L, (2 : ℝ) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        have h := (abs_le.mp (R.plaqTrace_abs_le_one (plaqHolonomy L U p))).1
        linarith
    _ = 2 * (Fintype.card (Plaq4D L) : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma abs_wilsonDefectSum_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (U : Config4D L R.Carrier) :
    |wilsonDefectSum R L U| ≤ 2 * (Fintype.card (Plaq4D L) : ℝ) := by
  rw [abs_of_nonneg (wilsonDefectSum_nonneg R L U)]
  exact wilsonDefectSum_le R L U

lemma abs_wilsonPlaqSum_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (U : Config4D L R.Carrier) :
    |wilsonPlaqSum R L U| ≤ (Fintype.card (Plaq4D L) : ℝ) := by
  unfold wilsonPlaqSum
  calc |∑ p : Plaq4D L, R.plaqTrace (plaqHolonomy L U p)|
      ≤ ∑ p : Plaq4D L, |R.plaqTrace (plaqHolonomy L U p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaq4D L, (1 : ℝ) :=
        Finset.sum_le_sum (fun p _ => R.plaqTrace_abs_le_one _)
    _ = (Fintype.card (Plaq4D L) : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]

lemma wilsonDefectSum_one {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] :
    wilsonDefectSum R L (fun _ => 1) = 0 := by
  unfold wilsonDefectSum
  refine Finset.sum_eq_zero (fun p _ => ?_)
  have hp : plaqHolonomy L (fun _ => (1 : R.Carrier)) p = 1 := by
    simp [plaqHolonomy]
  rw [hp, R.plaqTrace_one, sub_self]

lemma wilsonDefectSum_gauge_invariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (g : Site4D L → R.Carrier) (U : Config4D L R.Carrier) :
    wilsonDefectSum R L (gaugeTransform L g U) = wilsonDefectSum R L U := by
  unfold wilsonDefectSum
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [plaqHolonomy_gaugeTransform, R.plaqTrace_conj]

lemma wilsonPlaqSum_gauge_invariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (g : Site4D L → R.Carrier) (U : Config4D L R.Carrier) :
    wilsonPlaqSum R L (gaugeTransform L g U) = wilsonPlaqSum R L U := by
  unfold wilsonPlaqSum
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [plaqHolonomy_gaugeTransform, R.plaqTrace_conj]

lemma continuous_plaqHolonomy {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (p : Plaq4D L) :
    Continuous (fun U : Config4D L R.Carrier => plaqHolonomy L U p) := by
  unfold plaqHolonomy
  have h1 : Continuous (fun U : Config4D L R.Carrier => U (p.1, p.2.1.1)) :=
    continuous_apply _
  have h2 : Continuous (fun U : Config4D L R.Carrier => U (shiftSite L p.1 p.2.1.1, p.2.1.2)) :=
    continuous_apply _
  have h3 : Continuous (fun U : Config4D L R.Carrier => (U (shiftSite L p.1 p.2.1.2, p.2.1.1))⁻¹) :=
    (continuous_apply _).inv
  have h4 : Continuous (fun U : Config4D L R.Carrier => (U (p.1, p.2.1.2))⁻¹) :=
    (continuous_apply _).inv
  exact ((h1.mul h2).mul h3).mul h4

lemma continuous_wilsonPlaqSum {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] :
    Continuous (wilsonPlaqSum R L) := by
  unfold wilsonPlaqSum
  have hsum : ∀ s : Finset (Plaq4D L),
      Continuous (fun U : Config4D L R.Carrier =>
        ∑ p ∈ s, R.plaqTrace (plaqHolonomy L U p)) := by
    intro s
    refine Finset.induction_on s ?_ (fun a s' ha ih => ?_)
    · simpa using (continuous_const : Continuous (fun _ : Config4D L R.Carrier => (0 : ℝ)))
    · have heq : (fun U : Config4D L R.Carrier =>
          ∑ p ∈ insert a s', R.plaqTrace (plaqHolonomy L U p)) =
          (fun U => R.plaqTrace (plaqHolonomy L U a) +
            ∑ p ∈ s', R.plaqTrace (plaqHolonomy L U p)) := by
        funext U; exact Finset.sum_insert ha
      rw [heq]
      exact (R.plaqTrace_continuous.comp (continuous_plaqHolonomy R L a)).add ih
  exact hsum Finset.univ

lemma continuous_wilsonDefectSum {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] :
    Continuous (wilsonDefectSum R L) := by
  have heq : wilsonDefectSum R L = fun U => (Fintype.card (Plaq4D L) : ℝ) - wilsonPlaqSum R L U :=
    funext (wilsonDefectSum_eq_card_sub_plaqSum R L)
  rw [heq]
  exact continuous_const.sub (continuous_wilsonPlaqSum R L)

lemma continuous_boltzmannWeight {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ) :
    Continuous (fun U : Config4D L R.Carrier => Real.exp (-wilsonAction4D R L β U)) :=
  Real.continuous_exp.comp (continuous_wilsonAction4D R L β).neg

lemma integrable_boltzmannWeight {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ) :
    Integrable (fun U : Config4D L R.Carrier => Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
  (continuous_boltzmannWeight R L β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma integrable_mul_boltzmannWeight_of_continuous {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
  (hF.mul (continuous_boltzmannWeight R L β)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma integrable_mul_boltzmannWeight_of_integrable {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F : Config4D L R.Carrier → ℝ}
    (hF : Integrable F (latticeHaarMeasure R L)) :
    Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) := by
  let M : ℝ := 2 * |β| * (Fintype.card (Plaq4D L) : ℝ)
  have hWF : Integrable (fun U => Real.exp (-wilsonAction4D R L β U) * F U)
      (latticeHaarMeasure R L) := by
    refine hF.bdd_mul (c := Real.exp M) (continuous_boltzmannWeight R L β).aestronglyMeasurable ?_
    refine Eventually.of_forall (fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have habs : |wilsonAction4D R L β U| ≤ M := by
      rw [wilsonAction4D_eq_mul_defectSum, abs_mul]
      calc |β| * |wilsonDefectSum R L U|
          ≤ |β| * (2 * (Fintype.card (Plaq4D L) : ℝ)) :=
            mul_le_mul_of_nonneg_left (abs_wilsonDefectSum_le R L U) (abs_nonneg β)
        _ = M := by dsimp only [M]; ring
    linarith [neg_le_abs (wilsonAction4D R L β U)]
  simpa only [mul_comm] using hWF

lemma abs_wilsonAction4D_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (U : Config4D L R.Carrier) :
    |wilsonAction4D R L β U| ≤ 2 * |β| * (Fintype.card (Plaq4D L) : ℝ) := by
  rw [wilsonAction4D_eq_mul_defectSum, abs_mul]
  calc |β| * |wilsonDefectSum R L U|
      ≤ |β| * (2 * (Fintype.card (Plaq4D L) : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_wilsonDefectSum_le R L U) (abs_nonneg β)
    _ = 2 * |β| * (Fintype.card (Plaq4D L) : ℝ) := by ring

lemma wilsonExpectation_const {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β c : ℝ) :
    wilsonExpectation R L β (fun _ => c) = c := by
  unfold wilsonExpectation
  have hZ : wilsonPartitionFn R L β ≠ 0 := ne_of_gt (wilsonPartitionFn_pos R L β)
  rw [integral_const_mul]
  change c * wilsonPartitionFn R L β / wilsonPartitionFn R L β = c
  exact mul_div_cancel_right₀ c hZ

lemma wilsonExpectation_add {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F H : Config4D L R.Carrier → ℝ}
    (hF : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L))
    (hH : Integrable (fun U => H U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L)) :
    wilsonExpectation R L β (fun U => F U + H U) =
      wilsonExpectation R L β F + wilsonExpectation R L β H := by
  unfold wilsonExpectation
  have hadd : (fun U => (F U + H U) * Real.exp (-wilsonAction4D R L β U)) =
      (fun U => F U * Real.exp (-wilsonAction4D R L β U) +
        H U * Real.exp (-wilsonAction4D R L β U)) := by
    funext U; ring
  rw [hadd, integral_add hF hH, add_div]

lemma wilsonExpectation_sub {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F H : Config4D L R.Carrier → ℝ}
    (hF : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L))
    (hH : Integrable (fun U => H U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L)) :
    wilsonExpectation R L β (fun U => F U - H U) =
      wilsonExpectation R L β F - wilsonExpectation R L β H := by
  unfold wilsonExpectation
  have hsub : (fun U => (F U - H U) * Real.exp (-wilsonAction4D R L β U)) =
      (fun U => F U * Real.exp (-wilsonAction4D R L β U) -
        H U * Real.exp (-wilsonAction4D R L β U)) := by
    funext U; ring
  rw [hsub, integral_sub hF hH, sub_div]

lemma wilsonExpectation_const_mul {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β c : ℝ)
    (F : Config4D L R.Carrier → ℝ) :
    wilsonExpectation R L β (fun U => c * F U) = c * wilsonExpectation R L β F := by
  unfold wilsonExpectation
  have hmul : (fun U => (c * F U) * Real.exp (-wilsonAction4D R L β U)) =
      (fun U => c * (F U * Real.exp (-wilsonAction4D R L β U))) := by
    funext U; ring
  rw [hmul, integral_const_mul, mul_div_assoc]

lemma wilsonExpectation_nonneg {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F : Config4D L R.Carrier → ℝ} (hF : ∀ U, 0 ≤ F U) :
    0 ≤ wilsonExpectation R L β F := by
  unfold wilsonExpectation
  refine div_nonneg ?_ (le_of_lt (wilsonPartitionFn_pos R L β))
  refine integral_nonneg (fun U => mul_nonneg (hF U) (le_of_lt (Real.exp_pos _)))

/-- Covariance functional under the literal bare 4D Wilson Boltzmann measure. -/
noncomputable def wilsonCov {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    (F H : Config4D L R.Carrier → ℝ) : ℝ :=
  wilsonExpectation R L β (fun U => F U * H U) -
    wilsonExpectation R L β F * wilsonExpectation R L β H

/-- Variance functional under the literal bare 4D Wilson Boltzmann measure. -/
noncomputable def wilsonVar {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    (F : Config4D L R.Carrier → ℝ) : ℝ :=
  wilsonCov R L β F F

lemma wilsonVar_eq_expectation_sq_sub {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    wilsonVar R L β F =
      wilsonExpectation R L β (fun U => (F U - wilsonExpectation R L β F) ^ 2) := by
  set m := wilsonExpectation R L β F
  have h1 : (fun U => (F U - m) ^ 2) = fun U => (F U * F U - (2 * m) * F U) + m ^ 2 := by
    funext U; ring
  have hFF_int : Integrable (fun U => (F U * F U) * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_continuous R L β (hF.mul hF)
  have hF_int : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_continuous R L β hF
  have h2mF_int : Integrable (fun U => ((2 * m) * F U) * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_continuous R L β (continuous_const.mul hF)
  have hsub_int : Integrable
      (fun U => (F U * F U - (2 * m) * F U) * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_continuous R L β ((hF.mul hF).sub (continuous_const.mul hF))
  have hc_int : Integrable (fun U => m ^ 2 * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_continuous R L β continuous_const
  rw [h1, wilsonExpectation_add R L β hsub_int hc_int,
    wilsonExpectation_sub R L β hFF_int h2mF_int,
    wilsonExpectation_const_mul R L β (2 * m) F,
    wilsonExpectation_const R L β (m ^ 2)]
  unfold wilsonVar wilsonCov
  change wilsonExpectation R L β (fun U => F U * F U) - m * m = _
  ring

lemma wilsonVar_nonneg {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    0 ≤ wilsonVar R L β F := by
  rw [wilsonVar_eq_expectation_sq_sub R L β hF]
  exact wilsonExpectation_nonneg R L β (fun U => sq_nonneg _)

/-! ## Section 1: Exact `β`-Differentiability, Covariance Identity & Specific-Heat Positivity -/

/-- General parametric `β`-differentiation of unnormalized bare Wilson Boltzmann integrals
`b ↦ ∫ U, F U * exp(-wilsonAction4D R L b U) ∂μ` via Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`. -/
theorem hasDerivAt_wilsonBoltzmannIntegral {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    HasDerivAt
      (fun b => ∫ U, F U * Real.exp (-wilsonAction4D R L b U) ∂(latticeHaarMeasure R L))
      (-(∫ U, F U * wilsonDefectSum R L U * Real.exp (-wilsonAction4D R L β U)
          ∂(latticeHaarMeasure R L)))
      β := by
  let μ := latticeHaarMeasure R L
  let D : ℝ := 2 * (Fintype.card (Plaq4D L) : ℝ)
  let G_fn : ℝ → Config4D L R.Carrier → ℝ :=
    fun b U => F U * Real.exp (-wilsonAction4D R L b U)
  let G'_fn : ℝ → Config4D L R.Carrier → ℝ :=
    fun b U => -(F U * wilsonDefectSum R L U * Real.exp (-wilsonAction4D R L b U))
  obtain ⟨CF, hCF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hCF_nonneg : 0 ≤ CF := (norm_nonneg (F (fun _ => 1))).trans (hCF _ (Set.mem_univ _))
  let M : ℝ := (|β| + 1) * D
  let bound : Config4D L R.Carrier → ℝ := fun _ => CF * D * Real.exp M
  have hs : Metric.ball β 1 ∈ 𝓝 β := Metric.ball_mem_nhds β zero_lt_one
  have hG_meas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable (G_fn b) μ :=
    Eventually.of_forall (fun b =>
      (hF.mul (continuous_boltzmannWeight R L b)).aestronglyMeasurable)
  have hG_int : Integrable (G_fn β) μ :=
    integrable_mul_boltzmannWeight_of_continuous R L β hF
  have hG'_meas : AEStronglyMeasurable (G'_fn β) μ :=
    ((hF.mul (continuous_wilsonDefectSum R L)).mul
      (continuous_boltzmannWeight R L β)).neg.aestronglyMeasurable
  have h_bound : ∀ᵐ U ∂μ, ∀ b ∈ Metric.ball β 1, ‖G'_fn b U‖ ≤ bound U :=
    Eventually.of_forall (fun U b hb => by
      have hb_abs : |b| ≤ |β| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hb
        have htri : |b| ≤ |b - β| + |β| := by
          have := abs_add_le (b - β) β
          simpa using this
        linarith
      have hact_le : -wilsonAction4D R L b U ≤ M := by
        have h1 : |wilsonAction4D R L b U| ≤ |b| * D := by
          rw [wilsonAction4D_eq_mul_defectSum, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_wilsonDefectSum_le R L U) (abs_nonneg b)
        have h2 : |b| * D ≤ (|β| + 1) * D :=
          mul_le_mul_of_nonneg_right hb_abs (by dsimp only [D]; positivity)
        have h3 : -wilsonAction4D R L b U ≤ |wilsonAction4D R L b U| := neg_le_abs _
        exact h3.trans (h1.trans h2)
      have hFU : |F U| ≤ CF := by simpa [Real.norm_eq_abs] using hCF U (Set.mem_univ U)
      have hDU : |wilsonDefectSum R L U| ≤ D := abs_wilsonDefectSum_le R L U
      have hD_nonneg : 0 ≤ D := by dsimp only [D]; positivity
      dsimp only [G'_fn, bound]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |F U| * |wilsonDefectSum R L U| * Real.exp (-wilsonAction4D R L b U)
          ≤ (CF * D) * Real.exp (-wilsonAction4D R L b U) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hFU hDU (abs_nonneg _) hCF_nonneg)
              (le_of_lt (Real.exp_pos _))
        _ ≤ CF * D * Real.exp M :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hact_le)
              (mul_nonneg hCF_nonneg hD_nonneg))
  have h_bound_int : Integrable bound μ := integrable_const _
  have h_diff : ∀ᵐ U ∂μ, ∀ b ∈ Metric.ball β 1,
      HasDerivAt (fun t => G_fn t U) (G'_fn b U) b :=
    Eventually.of_forall (fun U b _ => by
      dsimp only [G_fn, G'_fn]
      have hlin : HasDerivAt (fun t : ℝ => -(t * wilsonDefectSum R L U))
          (-wilsonDefectSum R L U) b := by
        have h1 : HasDerivAt (fun t : ℝ => t * wilsonDefectSum R L U) (wilsonDefectSum R L U) b := by
          simpa using (hasDerivAt_id b).mul_const (wilsonDefectSum R L U)
        exact h1.neg
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t * wilsonDefectSum R L U)))
          (Real.exp (-(b * wilsonDefectSum R L U)) * (-wilsonDefectSum R L U)) b :=
        hlin.exp
      have hmul := hexp.const_mul (F U)
      convert hmul using 1
      · funext t; rw [wilsonAction4D_eq_mul_defectSum]
      · rw [wilsonAction4D_eq_mul_defectSum]; ring)
  have hres :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hG_meas hG_int hG'_meas
      h_bound h_bound_int h_diff).2
  convert hres using 1
  dsimp only [G'_fn]
  rw [integral_neg]

/-- **Theorem 1A (`hasDerivAt_wilsonPartitionFn_defect`):**
Exact `β`-derivative of the literal bare 4D Wilson partition function in terms of `wilsonDefectSum`:
`d/dβ Z(β, L) = -∫ S_defect(U) exp(-S_W(β, U)) dμ`. -/
theorem hasDerivAt_wilsonPartitionFn_defect {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ) :
    HasDerivAt
      (fun b => wilsonPartitionFn R L b)
      (-(∫ U, wilsonDefectSum R L U * Real.exp (-wilsonAction4D R L β U)
          ∂(latticeHaarMeasure R L)))
      β := by
  have h := hasDerivAt_wilsonBoltzmannIntegral R L β (continuous_const (y := (1 : ℝ)))
  convert h using 1
  · funext b; simp [wilsonPartitionFn]
  · simp

/-- **Theorem 1B (`hasDerivAt_wilsonPartitionFn`):**
Exact `β`-derivative of `wilsonPartitionFn R L b` expressed via the plaquette trace sum `S_plaq`:
`d/dβ Z(β, L) = ∫ (S_plaq(U) - |Plaq4D L|) exp(-S_W(β, U)) dμ`. -/
theorem hasDerivAt_wilsonPartitionFn {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ) :
    HasDerivAt
      (fun b => wilsonPartitionFn R L b)
      (∫ U, (wilsonPlaqSum R L U - (Fintype.card (Plaq4D L) : ℝ)) *
          Real.exp (-wilsonAction4D R L β U) ∂(latticeHaarMeasure R L))
      β := by
  have h := hasDerivAt_wilsonPartitionFn_defect R L β
  convert h using 1
  rw [← integral_neg]
  congr 1
  funext U
  rw [wilsonDefectSum_eq_card_sub_plaqSum]
  ring

/-- **Theorem 1C (`hasDerivAt_wilsonExpectation_defect`):**
Exact `β`-derivative of the literal bare 4D Wilson expectation in terms of `wilsonDefectSum`:
`d/dβ ⟨F⟩_{L,β} = -Cov_{L,β}(F, S_defect)`. -/
theorem hasDerivAt_wilsonExpectation_defect {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    HasDerivAt
      (fun b => wilsonExpectation R L b F)
      (-wilsonCov R L β F (wilsonDefectSum R L))
      β := by
  have hN := hasDerivAt_wilsonBoltzmannIntegral R L β hF
  have hZ := hasDerivAt_wilsonPartitionFn_defect R L β
  have hZ_ne : wilsonPartitionFn R L β ≠ 0 := ne_of_gt (wilsonPartitionFn_pos R L β)
  have hdiv := hN.div hZ hZ_ne
  convert hdiv using 1
  · funext b; rfl
  · unfold wilsonCov wilsonExpectation
    field_simp [hZ_ne]
    ring

/-- **Theorem 1D (`hasDerivAt_wilsonExpectation`):**
Exact `β`-derivative covariance identity for every continuous observable `F`:
`d/dβ ⟨F⟩_{L,β} = Cov_{L,β}(F, S_plaq) = ⟨F * S_plaq⟩_{L,β} - ⟨F⟩_{L,β} ⟨S_plaq⟩_{L,β}`. -/
theorem hasDerivAt_wilsonExpectation {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    HasDerivAt
      (fun b => wilsonExpectation R L b F)
      (wilsonCov R L β F (wilsonPlaqSum R L))
      β := by
  have h := hasDerivAt_wilsonExpectation_defect R L β hF
  convert h using 1
  have hdef : wilsonDefectSum R L =
      fun U => (Fintype.card (Plaq4D L) : ℝ) - wilsonPlaqSum R L U :=
    funext (wilsonDefectSum_eq_card_sub_plaqSum R L)
  set c : ℝ := (Fintype.card (Plaq4D L) : ℝ)
  have hF_int : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_continuous R L β hF
  have hS_int : Integrable (fun U => wilsonPlaqSum R L U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_continuous R L β (continuous_wilsonPlaqSum R L)
  have hc_int : Integrable (fun U => c * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_continuous R L β (continuous_const (y := c))
  have hcF_int : Integrable (fun U => (c * F U) * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_continuous R L β ((continuous_const (y := c)).mul hF)
  have hFS_int : Integrable
      (fun U => (F U * wilsonPlaqSum R L U) * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_continuous R L β
      (hF.mul (continuous_wilsonPlaqSum R L))
  unfold wilsonCov
  rw [hdef]
  have hmul : (fun U => F U * (c - wilsonPlaqSum R L U)) =
      (fun U => c * F U - F U * wilsonPlaqSum R L U) := by
    funext U; ring
  rw [hmul, wilsonExpectation_sub R L β hcF_int hFS_int,
    wilsonExpectation_const_mul R L β c F,
    wilsonExpectation_sub R L β hc_int hS_int,
    wilsonExpectation_const R L β c]
  ring

/-- **Theorem 1E (`wilson_specific_heat_nonneg`):**
Exact non-negativity of the specific heat / plaquette-trace susceptibility for every `G`, `R`,
`L ≥ 1`, and `β : ℝ`:
`0 ≤ deriv (fun b => wilsonExpectation R L b (wilsonPlaqSum R L)) β = Var_{L,β}(S_plaq)`. -/
theorem wilson_specific_heat_nonneg {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ) :
    0 ≤ deriv (fun b => wilsonExpectation R L b (wilsonPlaqSum R L)) β := by
  rw [(hasDerivAt_wilsonExpectation R L β (continuous_wilsonPlaqSum R L)).deriv]
  exact wilsonVar_nonneg R L β (continuous_wilsonPlaqSum R L)

/-- Equivalent defect-energy monotonicity: `d/dβ ⟨S_defect⟩_{L,β} = -Var_{L,β}(S_defect) ≤ 0`. -/
theorem wilson_defect_energy_deriv_nonpos {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ) :
    deriv (fun b => wilsonExpectation R L b (wilsonDefectSum R L)) β ≤ 0 := by
  rw [(hasDerivAt_wilsonExpectation_defect R L β (continuous_wilsonDefectSum R L)).deriv]
  exact neg_nonpos.mpr (wilsonVar_nonneg R L β (continuous_wilsonDefectSum R L))

/-! ## Section 2: Exact Non-Perturbative Balaban Block-Spin Effective Action Disintegration -/

/-- Retained/coarse links `A := {e ∈ Link4D L // P e}`. -/
abbrev LinkA (L : ℕ) (P : Link4D L → Prop) := { e : Link4D L // P e }

/-- Integrated fluctuation links `B := {e ∈ Link4D L // ¬ P e}`. -/
abbrev LinkB (L : ℕ) (P : Link4D L → Prop) := { e : Link4D L // ¬ P e }

/-- Projection onto the retained/coarse link variables `U_A`. -/
def projA {L : ℕ} {Carrier : Type*} (P : Link4D L → Prop)
    (U : Config4D L Carrier) : LinkA L P → Carrier :=
  fun e => U e.1

/-- Projection onto the fluctuation link variables `U_B`. -/
def projB {L : ℕ} {Carrier : Type*} (P : Link4D L → Prop)
    (U : Config4D L Carrier) : LinkB L P → Carrier :=
  fun e => U e.1

/-- Recombine coarse links `U_A` and fluctuation links `U_B` into a full lattice configuration. -/
def mergeLinks {L : ℕ} {Carrier : Type*} (P : Link4D L → Prop) [DecidablePred P]
    (U_A : LinkA L P → Carrier) (U_B : LinkB L P → Carrier) : Config4D L Carrier :=
  fun e => if h : P e then U_A ⟨e, h⟩ else U_B ⟨e, h⟩

lemma mergeLinks_proj {L : ℕ} {Carrier : Type*} (P : Link4D L → Prop) [DecidablePred P]
    (U : Config4D L Carrier) :
    mergeLinks P (projA P U) (projB P U) = U := by
  funext e
  dsimp only [mergeLinks, projA, projB]
  split_ifs <;> rfl

lemma projA_mergeLinks {L : ℕ} {Carrier : Type*} (P : Link4D L → Prop) [DecidablePred P]
    (U_A : LinkA L P → Carrier) (U_B : LinkB L P → Carrier) :
    projA P (mergeLinks P U_A U_B) = U_A := by
  funext ⟨e, h⟩
  simp [projA, mergeLinks, h]

lemma projB_mergeLinks {L : ℕ} {Carrier : Type*} (P : Link4D L → Prop) [DecidablePred P]
    (U_A : LinkA L P → Carrier) (U_B : LinkB L P → Carrier) :
    projB P (mergeLinks P U_A U_B) = U_B := by
  funext ⟨e, h⟩
  simp [projB, mergeLinks, h]

/-- Product Haar probability measure `μ_A` on the retained/coarse links. -/
noncomputable def coarseHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (P : Link4D L → Prop) [DecidablePred P] : Measure (LinkA L P → R.Carrier) :=
  Measure.pi (fun _ : LinkA L P => R.haarProb)

/-- Product Haar probability measure `μ_B` on the fluctuation links. -/
noncomputable def fluctHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (P : Link4D L → Prop) [DecidablePred P] : Measure (LinkB L P → R.Carrier) :=
  Measure.pi (fun _ : LinkB L P => R.haarProb)

instance isProbabilityMeasure_coarseHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (P : Link4D L → Prop) [DecidablePred P] : IsProbabilityMeasure (coarseHaarMeasure R L P) := by
  unfold coarseHaarMeasure; infer_instance

instance isProbabilityMeasure_fluctHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (P : Link4D L → Prop) [DecidablePred P] : IsProbabilityMeasure (fluctHaarMeasure R L P) := by
  unfold fluctHaarMeasure; infer_instance

/-- Inner fluctuation partition function
`Z_fluct(β, U_A) = ∫ exp(-S_W(β, mergeLinks P U_A U_B)) dμ_B`. -/
noncomputable def balabanFluctZ {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P]
    (U_A : LinkA L P → R.Carrier) : ℝ :=
  ∫ U_B, Real.exp (-wilsonAction4D R L β (mergeLinks P U_A U_B))
    ∂(fluctHaarMeasure R L P)

/-- Literal non-perturbative Balaban block-spin effective action
`S_eff(β, U_A) = -log ∫ exp(-S_W(β, mergeLinks P U_A U_B)) dμ_B`. -/
noncomputable def balabanEffAction {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P]
    (U_A : LinkA L P → R.Carrier) : ℝ :=
  -Real.log (balabanFluctZ R L β P U_A)

lemma continuous_mergeLinks {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ)
    (P : Link4D L → Prop) [DecidablePred P] :
    Continuous (fun p : (LinkA L P → R.Carrier) × (LinkB L P → R.Carrier) =>
      mergeLinks P p.1 p.2) := by
  refine continuous_pi (fun e => ?_)
  dsimp only [mergeLinks]
  split_ifs with h
  · exact (continuous_apply (⟨e, h⟩ : LinkA L P)).comp continuous_fst
  · exact (continuous_apply (⟨e, h⟩ : LinkB L P)).comp continuous_snd

/-- **Theorem 2A (`balabanFluctZ_pos`):**
Strict positivity of the inner fluctuation partition function `Z_fluct(β, U_A) > 0`
for every coarse configuration `U_A`, with uniform lower bound `exp(-M)`. -/
theorem balabanFluctZ_pos {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P]
    (U_A : LinkA L P → R.Carrier) :
    0 < balabanFluctZ R L β P U_A := by
  let M : ℝ := 2 * |β| * (Fintype.card (Plaq4D L) : ℝ)
  have hcont_B : Continuous (fun U_B : LinkB L P → R.Carrier =>
      Real.exp (-wilsonAction4D R L β (mergeLinks P U_A U_B))) :=
    (continuous_boltzmannWeight R L β).comp
      ((continuous_mergeLinks R L P).comp (continuous_const.prodMk continuous_id))
  have hint_B : Integrable (fun U_B : LinkB L P → R.Carrier =>
      Real.exp (-wilsonAction4D R L β (mergeLinks P U_A U_B)))
      (fluctHaarMeasure R L P) :=
    hcont_B.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle_pt : ∀ U_B, Real.exp (-M) ≤
      Real.exp (-wilsonAction4D R L β (mergeLinks P U_A U_B)) := fun U_B => by
    apply Real.exp_le_exp.mpr
    have habs := abs_wilsonAction4D_le R L β (mergeLinks P U_A U_B)
    linarith [(le_abs_self _).trans habs]
  have hmono : (∫ _U_B, Real.exp (-M) ∂(fluctHaarMeasure R L P)) ≤
      balabanFluctZ R L β P U_A :=
    integral_mono (integrable_const _) hint_B hle_pt
  have hconst : (∫ _U_B, Real.exp (-M) ∂(fluctHaarMeasure R L P)) = Real.exp (-M) := by
    simp
  linarith [Real.exp_pos (-M)]

lemma exp_neg_balabanEffAction {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P]
    (U_A : LinkA L P → R.Carrier) :
    Real.exp (-balabanEffAction R L β P U_A) = balabanFluctZ R L β P U_A := by
  unfold balabanEffAction
  rw [neg_neg, Real.exp_log (balabanFluctZ_pos R L β P U_A)]

/-- Continuity of the inner fluctuation partition function `balabanFluctZ`. -/
theorem continuous_balabanFluctZ {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P] :
    Continuous (balabanFluctZ R L β P) := by
  let M : ℝ := 2 * |β| * (Fintype.card (Plaq4D L) : ℝ)
  refine MeasureTheory.continuous_of_dominated
    (bound := fun _ : LinkB L P → R.Carrier => Real.exp M) ?_ ?_ (integrable_const _) ?_
  · intro U_A
    exact ((continuous_boltzmannWeight R L β).comp
      ((continuous_mergeLinks R L P).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · intro U_A
    refine Eventually.of_forall (fun U_B => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have habs := abs_wilsonAction4D_le R L β (mergeLinks P U_A U_B)
    linarith [neg_le_abs (wilsonAction4D R L β (mergeLinks P U_A U_B))]
  · refine Eventually.of_forall (fun U_B => ?_)
    exact (continuous_boltzmannWeight R L β).comp
      ((continuous_mergeLinks R L P).comp (continuous_id.prodMk continuous_const))

/-- **Theorem 2B (`continuous_balabanEffAction`):**
Continuity (hence Borel measurability) of the literal non-perturbative effective action. -/
theorem continuous_balabanEffAction {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P] :
    Continuous (balabanEffAction R L β P) :=
  ((continuous_balabanFluctZ R L β P).log
    (fun U_A => ne_of_gt (balabanFluctZ_pos R L β P U_A))).neg

theorem measurable_balabanEffAction {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P] :
    Measurable (balabanEffAction R L β P) :=
  (continuous_balabanEffAction R L β P).measurable

/-- Exact measure-preserving disintegration of `latticeHaarMeasure` into `μ_A.prod μ_B`. -/
lemma integral_latticeHaar_eq_nested {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (P : Link4D L → Prop) [DecidablePred P]
    {f : Config4D L R.Carrier → ℝ}
    (hf : Integrable f (latticeHaarMeasure R L)) :
    (∫ U, f U ∂(latticeHaarMeasure R L)) =
      ∫ U_A, (∫ U_B, f (mergeLinks P U_A U_B) ∂(fluctHaarMeasure R L P))
        ∂(coarseHaarMeasure R L P) := by
  let e : Config4D L R.Carrier ≃ᵐ (LinkA L P → R.Carrier) × (LinkB L P → R.Carrier) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => R.Carrier) P
  have hmp : MeasurePreserving e (latticeHaarMeasure R L)
      ((coarseHaarMeasure R L P).prod (fluctHaarMeasure R L P)) := by
    unfold latticeHaarMeasure coarseHaarMeasure fluctHaarMeasure
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => R.haarProb) P
  have he_symm : ∀ p : (LinkA L P → R.Carrier) × (LinkB L P → R.Carrier),
      e.symm p = mergeLinks P p.1 p.2 := by
    intro ⟨U_A, U_B⟩
    funext x
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, mergeLinks]
  have hf_prod : Integrable (fun p => f (e.symm p))
      ((coarseHaarMeasure R L P).prod (fluctHaarMeasure R L P)) :=
    (hmp.symm e).integrable_comp_of_integrable hf
  calc ∫ U, f U ∂(latticeHaarMeasure R L)
      = ∫ p, f (e.symm p) ∂((coarseHaarMeasure R L P).prod (fluctHaarMeasure R L P)) := by
        simpa using (hmp.symm e).integral_comp' (g := f) |>.symm
    _ = ∫ U_A, (∫ U_B, f (e.symm (U_A, U_B)) ∂(fluctHaarMeasure R L P))
          ∂(coarseHaarMeasure R L P) :=
        MeasureTheory.integral_prod (fun p => f (e.symm p)) hf_prod
    _ = ∫ U_A, (∫ U_B, f (mergeLinks P U_A U_B) ∂(fluctHaarMeasure R L P))
          ∂(coarseHaarMeasure R L P) := by
        simp_rw [he_symm]

/-- **Theorem 2C (`wilsonPartitionFn_eq_balaban_integral`):**
Exact nested Haar-integral partition identity:
`Z(β, L) = ∫ U_A, exp(-S_eff(β, U_A)) dμ_A`. -/
theorem wilsonPartitionFn_eq_balaban_integral {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P] :
    wilsonPartitionFn R L β =
      ∫ U_A, Real.exp (-balabanEffAction R L β P U_A) ∂(coarseHaarMeasure R L P) := by
  unfold wilsonPartitionFn
  rw [integral_latticeHaar_eq_nested R L P (integrable_boltzmannWeight R L β)]
  refine integral_congr_ae (Eventually.of_forall (fun U_A => ?_))
  dsimp only
  rw [exp_neg_balabanEffAction]
  rfl

/-- **Theorem 2D (`wilsonExpectation_coarse_eq_balaban`):**
Exact coarse-observable expectation identity under the non-perturbative Balaban effective action
for any `Integrable` coarse observable `F`. -/
theorem wilsonExpectation_coarse_eq_balaban {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P]
    {F : (LinkA L P → R.Carrier) → ℝ}
    (hF : Integrable F (coarseHaarMeasure R L P)) :
    wilsonExpectation R L β (fun U => F (projA P U)) =
      (∫ U_A, F U_A * Real.exp (-balabanEffAction R L β P U_A) ∂(coarseHaarMeasure R L P)) /
        wilsonPartitionFn R L β := by
  unfold wilsonExpectation
  congr 1
  let e : Config4D L R.Carrier ≃ᵐ (LinkA L P → R.Carrier) × (LinkB L P → R.Carrier) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => R.Carrier) P
  have hmp : MeasurePreserving e (latticeHaarMeasure R L)
      ((coarseHaarMeasure R L P).prod (fluctHaarMeasure R L P)) := by
    unfold latticeHaarMeasure coarseHaarMeasure fluctHaarMeasure
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => R.haarProb) P
  have hmp_projA : MeasurePreserving (projA P) (latticeHaarMeasure R L)
      (coarseHaarMeasure R L P) :=
    (measurePreserving_fst (μ := coarseHaarMeasure R L P) (ν := fluctHaarMeasure R L P)).comp hmp
  have hF_pull : Integrable (fun U => F (projA P U)) (latticeHaarMeasure R L) :=
    hmp_projA.integrable_comp_of_integrable hF
  have hFW_int : Integrable
      (fun U => F (projA P U) * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_integrable R L β hF_pull
  rw [integral_latticeHaar_eq_nested R L P hFW_int]
  refine integral_congr_ae (Eventually.of_forall (fun U_A => ?_))
  simp_rw [projA_mergeLinks, integral_const_mul, exp_neg_balabanEffAction]
  rfl

/-- Convenience corollary of `wilsonExpectation_coarse_eq_balaban` for continuous observables. -/
theorem wilsonExpectation_coarse_eq_balaban_of_continuous {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P]
    {F : (LinkA L P → R.Carrier) → ℝ} (hF : Continuous F) :
    wilsonExpectation R L β (fun U => F (projA P U)) =
      (∫ U_A, F U_A * Real.exp (-balabanEffAction R L β P U_A) ∂(coarseHaarMeasure R L P)) /
        wilsonPartitionFn R L β :=
  wilsonExpectation_coarse_eq_balaban R L β P
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Gauge transformation action restricted to retained/coarse links `A`. -/
def gaugeTransformA {L : ℕ} {Carrier : Type*} [Group Carrier]
    (P : Link4D L → Prop) (g : Site4D L → Carrier)
    (U_A : LinkA L P → Carrier) : LinkA L P → Carrier :=
  fun e => g e.1.1 * U_A e * (g (shiftSite L e.1.1 e.1.2))⁻¹

/-- Gauge transformation action restricted to fluctuation links `B`. -/
def gaugeTransformB {L : ℕ} {Carrier : Type*} [Group Carrier]
    (P : Link4D L → Prop) (g : Site4D L → Carrier)
    (U_B : LinkB L P → Carrier) : LinkB L P → Carrier :=
  fun e => g e.1.1 * U_B e * (g (shiftSite L e.1.1 e.1.2))⁻¹

lemma gaugeTransform_mergeLinks {L : ℕ} {Carrier : Type*} [Group Carrier]
    (P : Link4D L → Prop) [DecidablePred P] (g : Site4D L → Carrier)
    (U_A : LinkA L P → Carrier) (U_B : LinkB L P → Carrier) :
    gaugeTransform L g (mergeLinks P U_A U_B) =
      mergeLinks P (gaugeTransformA P g U_A) (gaugeTransformB P g U_B) := by
  funext e
  dsimp only [gaugeTransform, mergeLinks, gaugeTransformA, gaugeTransformB]
  split_ifs <;> rfl

/-- On any compact topological group, the normalized Haar probability measure is right-invariant
(proved directly from uniqueness of left-invariant Haar measures on compact groups). -/
lemma isMulRightInvariant_haarProb {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) :
    Measure.IsMulRightInvariant R.haarProb := by
  refine ⟨fun b => ?_⟩
  let ν : Measure R.Carrier := R.haarProb.map (· * b)
  have hmeas_r : Measurable (fun x : R.Carrier => x * b) :=
    (continuous_id.mul continuous_const).measurable
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hmeas_r MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : ν.IsMulLeftInvariant := by
    refine ⟨fun a => ?_⟩
    have hmeas_l : Measurable (fun x : R.Carrier => a * x) :=
      (continuous_const.mul continuous_id).measurable
    dsimp only [ν]
    rw [Measure.map_map hmeas_l hmeas_r]
    change Measure.map (fun x : R.Carrier => a * (x * b)) R.haarProb =
      Measure.map (fun x : R.Carrier => x * b) R.haarProb
    have hcomm : (fun x : R.Carrier => a * (x * b)) = (fun x : R.Carrier => x * b) ∘ (fun x : R.Carrier => a * x) := by
      funext x; simp [mul_assoc]
    rw [hcomm, ← Measure.map_map hmeas_r hmeas_l, map_mul_left_eq_self R.haarProb a]
  have hsmul : ν = Measure.haarScalarFactor ν R.haarProb • R.haarProb :=
    Measure.isMulInvariant_eq_smul_of_compactSpace ν R.haarProb
  have h1 : (1 : ENNReal) = (Measure.haarScalarFactor ν R.haarProb : ENNReal) := by
    have huniv := congrArg (fun m : Measure R.Carrier => m Set.univ) hsmul
    simpa [smul_apply, smul_eq_mul] using huniv
  change ν = R.haarProb
  rw [hsmul, show (Measure.haarScalarFactor ν R.haarProb : NNReal) = 1 by
    exact_mod_cast h1.symm, one_smul]

/-- On any compact topological group, the normalized Haar measure preserves simultaneous
left-and-right multiplication `x ↦ a * x * b⁻¹`. -/
lemma measurePreserving_mul_left_right_haar {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (a b : R.Carrier) :
    MeasurePreserving (fun x : R.Carrier => a * x * b⁻¹) R.haarProb R.haarProb := by
  have : Measure.IsMulRightInvariant R.haarProb := isMulRightInvariant_haarProb R
  exact (measurePreserving_mul_right R.haarProb b⁻¹).comp
    (measurePreserving_mul_left R.haarProb a)

/-- Gauge transformation on the fluctuation links preserves `fluctHaarMeasure`. -/
lemma measurePreserving_gaugeTransformB {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (P : Link4D L → Prop) [DecidablePred P] (g : Site4D L → R.Carrier) :
    MeasurePreserving (gaugeTransformB P g) (fluctHaarMeasure R L P) (fluctHaarMeasure R L P) := by
  have hcoord : ∀ e : LinkB L P,
      MeasurePreserving (fun x : R.Carrier => g e.1.1 * x * (g (shiftSite L e.1.1 e.1.2))⁻¹)
        R.haarProb R.haarProb :=
    fun e => measurePreserving_mul_left_right_haar R (g e.1.1) (g (shiftSite L e.1.1 e.1.2))
  refine ⟨?_, ?_⟩
  · refine Measurable.of_eval (fun e => ?_)
    exact (hcoord e).measurable.comp (measurable_pi_apply e)
  · unfold fluctHaarMeasure
    have hmap := Measure.pi_map_pi
      (μ := fun _ : LinkB L P => R.haarProb)
      (f := fun e x => g e.1.1 * x * (g (shiftSite L e.1.1 e.1.2))⁻¹)
      (hμ := fun e => by rw [(hcoord e).map_eq]; infer_instance)
      (fun e => (hcoord e).measurable.aemeasurable)
    have hfun : (fun (x : LinkB L P → R.Carrier) (e : LinkB L P) =>
        g e.1.1 * x e * (g (shiftSite L e.1.1 e.1.2))⁻¹) = gaugeTransformB P g := rfl
    rw [hfun] at hmap
    rw [hmap]
    congr 1
    funext e
    exact (hcoord e).map_eq

theorem balabanFluctZ_gauge_invariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P]
    (g : Site4D L → R.Carrier) (U_A : LinkA L P → R.Carrier) :
    balabanFluctZ R L β P (gaugeTransformA P g U_A) = balabanFluctZ R L β P U_A := by
  unfold balabanFluctZ
  have hmp := measurePreserving_gaugeTransformB R L P g
  let φ : (LinkB L P → R.Carrier) → ℝ := fun U_B =>
    Real.exp (-wilsonAction4D R L β (mergeLinks P (gaugeTransformA P g U_A) U_B))
  have hφ_cont : Continuous φ :=
    (continuous_boltzmannWeight R L β).comp
      ((continuous_mergeLinks R L P).comp
        ((continuous_const (y := gaugeTransformA P g U_A)).prodMk continuous_id))
  calc ∫ U_B, φ U_B ∂(fluctHaarMeasure R L P)
      = ∫ U_B, φ U_B ∂(Measure.map (gaugeTransformB P g) (fluctHaarMeasure R L P)) := by
          rw [hmp.map_eq]
    _ = ∫ U_B, φ (gaugeTransformB P g U_B) ∂(fluctHaarMeasure R L P) :=
          integral_map hmp.measurable.aemeasurable hφ_cont.aestronglyMeasurable
    _ = ∫ U_B, Real.exp (-wilsonAction4D R L β
          (gaugeTransform L g (mergeLinks P U_A U_B)))
        ∂(fluctHaarMeasure R L P) := by
          dsimp only [φ]
          simp_rw [gaugeTransform_mergeLinks]
    _ = ∫ U_B, Real.exp (-wilsonAction4D R L β (mergeLinks P U_A U_B))
        ∂(fluctHaarMeasure R L P) := by
          simp_rw [wilsonAction4D_gauge_invariant]

/-- **Theorem 2E (`balabanEffAction_gauge_invariant`):**
Exact local gauge invariance of the literal non-perturbative Balaban effective action under
**every** lattice gauge transformation `g : Site4D L → R.Carrier` (by gauge invariance of
`wilsonAction4D` and bi-invariance of the compact-group Haar measure `fluctHaarMeasure`). -/
theorem balabanEffAction_gauge_invariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P]
    (g : Site4D L → R.Carrier) (U_A : LinkA L P → R.Carrier) :
    balabanEffAction R L β P (gaugeTransformA P g U_A) = balabanEffAction R L β P U_A := by
  unfold balabanEffAction
  rw [balabanFluctZ_gauge_invariant]

/-- Specialized corollary for gauge transformations acting trivially on all endpoints of
fluctuation links `B` (so `gaugeTransformB P g = id`). -/
theorem balabanEffAction_gauge_invariant_on_coarse_support {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (P : Link4D L → Prop) [DecidablePred P]
    (g : Site4D L → R.Carrier)
    (_hg : ∀ e : Link4D L, ¬ P e → g e.1 = 1 ∧ g (shiftSite L e.1 e.2) = 1)
    (U_A : LinkA L P → R.Carrier) :
    balabanEffAction R L β P (gaugeTransformA P g U_A) = balabanEffAction R L β P U_A :=
  balabanEffAction_gauge_invariant R L β P g U_A

/-! ## Section 3: Small-Field / Large-Field Indicator Split & Exponential Peierls Suppression -/

/-- **Theorem 3A (`wilsonExpectation_sf_lf_split`):**
Exact small-field / large-field indicator decomposition for any measurable set
`SF : Set (Config4D L R.Carrier)` and any `Integrable` observable `F`. -/
theorem wilsonExpectation_sf_lf_split {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {SF : Set (Config4D L R.Carrier)} (hSF : MeasurableSet SF)
    {F : Config4D L R.Carrier → ℝ}
    (hF : Integrable F (latticeHaarMeasure R L)) :
    wilsonExpectation R L β F =
      wilsonExpectation R L β (SF.indicator F) + wilsonExpectation R L β (SFᶜ.indicator F) := by
  have hFW_int : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    integrable_mul_boltzmannWeight_of_integrable R L β hF
  have hind_mul : ∀ (S : Set (Config4D L R.Carrier)),
      (fun U => S.indicator F U * Real.exp (-wilsonAction4D R L β U)) =
        S.indicator (fun U => F U * Real.exp (-wilsonAction4D R L β U)) := by
    intro S; funext U
    by_cases hU : U ∈ S <;> simp [hU]
  unfold wilsonExpectation
  rw [← add_div, hind_mul SF, hind_mul SFᶜ,
    ← integral_add (hFW_int.indicator hSF) (hFW_int.indicator hSF.compl)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall (fun U => ?_))
  by_cases hU : U ∈ SF <;> simp [hU]

/-- Convenience corollary of `wilsonExpectation_sf_lf_split` for continuous observables. -/
theorem wilsonExpectation_sf_lf_split_of_continuous {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {SF : Set (Config4D L R.Carrier)} (hSF : MeasurableSet SF)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    wilsonExpectation R L β F =
      wilsonExpectation R L β (SF.indicator F) + wilsonExpectation R L β (SFᶜ.indicator F) :=
  wilsonExpectation_sf_lf_split R L β hSF
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Open small-field neighborhood around the flat vacuum `U ≡ 1`:
`SF_δ = {U | wilsonDefectSum R L U < δ}`. -/
def smallFieldNbhd {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (δ : ℝ) :
    Set (Config4D L R.Carrier) :=
  { U | wilsonDefectSum R L U < δ }

lemma isOpen_smallFieldNbhd {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (δ : ℝ) :
    IsOpen (smallFieldNbhd R L δ) :=
  isOpen_lt (continuous_wilsonDefectSum R L) continuous_const

lemma one_mem_smallFieldNbhd {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] {δ : ℝ} (hδ : 0 < δ) :
    (fun _ : Link4D L => (1 : R.Carrier)) ∈ smallFieldNbhd R L δ := by
  change wilsonDefectSum R L (fun _ => 1) < δ
  rw [wilsonDefectSum_one]
  exact hδ

/-- Strict positivity of the Haar probability of every small-field neighborhood `SF_δ` (`δ > 0`). -/
theorem latticeHaarMeasure_smallFieldNbhd_pos {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] {δ : ℝ} (hδ : 0 < δ) :
    0 < (latticeHaarMeasure R L).real (smallFieldNbhd R L δ) := by
  have hopen := isOpen_smallFieldNbhd R L δ
  have hmem := one_mem_smallFieldNbhd R L hδ
  have hnhds : smallFieldNbhd R L δ ∈ 𝓝 (fun _ : Link4D L => (1 : R.Carrier)) :=
    hopen.mem_nhds hmem
  rw [nhds_pi] at hnhds
  rw [Filter.mem_pi'] at hnhds
  rcases hnhds with ⟨I, t, ht_nhds, ht_sub⟩
  let V : Link4D L → Set R.Carrier := fun e => interior (t e)
  have hV_open : ∀ e, IsOpen (V e) := fun e => isOpen_interior
  have hV_mem : ∀ e, (1 : R.Carrier) ∈ V e := fun e =>
    mem_interior_iff_mem_nhds.mpr (ht_nhds e)
  have hV_sub : Set.univ.pi V ⊆ smallFieldNbhd R L δ := by
    intro U hU
    refine ht_sub ?_
    intro e _
    exact interior_subset (hU e (Set.mem_univ e))
  have hprod_pos : 0 < (latticeHaarMeasure R L) (Set.univ.pi V) := by
    unfold latticeHaarMeasure
    rw [Measure.pi_pi, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun e _ =>
      ne_of_gt ((hV_open e).measure_pos R.haarProb ⟨1, hV_mem e⟩))
  have hmeas_pos : 0 < (latticeHaarMeasure R L) (smallFieldNbhd R L δ) :=
    hprod_pos.trans_le (measure_mono hV_sub)
  have hmeas_ne_top : (latticeHaarMeasure R L) (smallFieldNbhd R L δ) ≠ ⊤ :=
    measure_ne_top _ _
  rw [Measure.real]
  exact ENNReal.toReal_pos (ne_of_gt hmeas_pos) hmeas_ne_top

/-- **Theorem 3B (`wilsonPartitionFn_ge_smallFieldNbhd`):**
Lower bound on the bare Wilson partition function from any small-field neighborhood `SF_δ`
(`β ≥ 0`, `δ > 0`):
`μ(SF_δ) * exp(-β * δ) ≤ Z(β, L)`. -/
theorem wilsonPartitionFn_ge_smallFieldNbhd {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    {β δ : ℝ} (hβ : 0 ≤ β) :
    (latticeHaarMeasure R L).real (smallFieldNbhd R L δ) * Real.exp (-β * δ) ≤
      wilsonPartitionFn R L β := by
  let S := smallFieldNbhd R L δ
  have hS_meas : MeasurableSet S := (isOpen_smallFieldNbhd R L δ).measurableSet
  have hpt : ∀ U : Config4D L R.Carrier,
      S.indicator (fun _ => Real.exp (-β * δ)) U ≤
        Real.exp (-wilsonAction4D R L β U) := by
    intro U
    by_cases hU : U ∈ S
    · simp only [Set.indicator_of_mem hU]
      apply Real.exp_le_exp.mpr
      have hlt : wilsonDefectSum R L U < δ := hU
      rw [wilsonAction4D_eq_mul_defectSum]
      nlinarith
    · simp only [Set.indicator_of_notMem hU]
      exact le_of_lt (Real.exp_pos _)
  have hind_int : Integrable (S.indicator (fun _ => Real.exp (-β * δ)))
      (latticeHaarMeasure R L) :=
    (integrable_const _).indicator hS_meas
  have hmono := integral_mono hind_int (integrable_boltzmannWeight R L β) hpt
  have heval : (∫ U, S.indicator (fun _ => Real.exp (-β * δ)) U ∂(latticeHaarMeasure R L)) =
      (latticeHaarMeasure R L).real S * Real.exp (-β * δ) := by
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul]
  rw [heval] at hmono
  exact hmono

/-- **Theorem 3C (`wilson_peierls_exponential_markov`):**
Literal exponential Markov / Peierls bound on the bare 4D Wilson probability of large-field
defect configurations `{U | Δ ≤ wilsonDefectSum R L U}` for any `β ≥ 0` and `Δ ≥ 0`:
`⟨1_{Δ ≤ S_defect}⟩_{L,β} ≤ exp(-β * Δ) / Z(β, L)`. -/
theorem wilson_peierls_exponential_markov {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    {β Δ : ℝ} (hβ : 0 ≤ β) (_hΔ : 0 ≤ Δ) :
    wilsonExpectation R L β
      (Set.indicator {U | Δ ≤ wilsonDefectSum R L U} (fun _ => (1 : ℝ))) ≤
      Real.exp (-β * Δ) / wilsonPartitionFn R L β := by
  let LF : Set (Config4D L R.Carrier) := {U | Δ ≤ wilsonDefectSum R L U}
  have hLF_meas : MeasurableSet LF :=
    (isClosed_le continuous_const (continuous_wilsonDefectSum R L)).measurableSet
  have hpt : ∀ U : Config4D L R.Carrier,
      LF.indicator (fun _ => (1 : ℝ)) U * Real.exp (-wilsonAction4D R L β U) ≤
        Real.exp (-β * Δ) := by
    intro U
    by_cases hU : U ∈ LF
    · simp only [Set.indicator_of_mem hU, one_mul]
      apply Real.exp_le_exp.mpr
      have hge : Δ ≤ wilsonDefectSum R L U := hU
      rw [wilsonAction4D_eq_mul_defectSum]
      nlinarith
    · simp only [Set.indicator_of_notMem hU, zero_mul]
      exact le_of_lt (Real.exp_pos _)
  have hind_mul : (fun U => LF.indicator (fun _ => (1 : ℝ)) U *
        Real.exp (-wilsonAction4D R L β U)) =
      LF.indicator (fun U => Real.exp (-wilsonAction4D R L β U)) := by
    funext U
    by_cases hU : U ∈ LF <;> simp [hU]
  have hint_lhs : Integrable (fun U => LF.indicator (fun _ => (1 : ℝ)) U *
        Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L) := by
    rw [hind_mul]
    exact (integrable_boltzmannWeight R L β).indicator hLF_meas
  have hnum_le : (∫ U, LF.indicator (fun _ => (1 : ℝ)) U *
        Real.exp (-wilsonAction4D R L β U) ∂(latticeHaarMeasure R L)) ≤
      Real.exp (-β * Δ) := by
    have hmono := integral_mono hint_lhs (integrable_const (Real.exp (-β * Δ))) hpt
    simpa using hmono
  unfold wilsonExpectation
  exact div_le_div_of_nonneg_right hnum_le (le_of_lt (wilsonPartitionFn_pos R L β))

/-- **Theorem 3D (`wilson_peierls_exponential_suppression`):**
Sharp exponential Peierls suppression ratio combining `wilson_peierls_exponential_markov` with
the positive-Haar small-field vacuum neighborhood lower bound on `Z(β, L)`:
for any `β ≥ 0`, `Δ ≥ 0`, and `δ > 0`,
`⟨1_{Δ ≤ S_defect}⟩_{L,β} ≤ exp(-β * (Δ - δ)) / μ(SF_δ)`. -/
theorem wilson_peierls_exponential_suppression {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    {β Δ δ : ℝ} (hβ : 0 ≤ β) (hΔ : 0 ≤ Δ) (hδ : 0 < δ) :
    wilsonExpectation R L β
      (Set.indicator {U | Δ ≤ wilsonDefectSum R L U} (fun _ => (1 : ℝ))) ≤
      Real.exp (-β * (Δ - δ)) / (latticeHaarMeasure R L).real (smallFieldNbhd R L δ) := by
  have hmarkov := wilson_peierls_exponential_markov R L hβ hΔ
  have hZ_lo := wilsonPartitionFn_ge_smallFieldNbhd R L (δ := δ) hβ
  have hμ_pos := latticeHaarMeasure_smallFieldNbhd_pos R L hδ
  have hden_pos : 0 < (latticeHaarMeasure R L).real (smallFieldNbhd R L δ) * Real.exp (-β * δ) :=
    mul_pos hμ_pos (Real.exp_pos _)
  calc wilsonExpectation R L β
        (Set.indicator {U | Δ ≤ wilsonDefectSum R L U} (fun _ => (1 : ℝ)))
      ≤ Real.exp (-β * Δ) / wilsonPartitionFn R L β := hmarkov
    _ ≤ Real.exp (-β * Δ) /
          ((latticeHaarMeasure R L).real (smallFieldNbhd R L δ) * Real.exp (-β * δ)) :=
        div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hden_pos hZ_lo
    _ = (Real.exp (-β * Δ) / Real.exp (-β * δ)) /
          (latticeHaarMeasure R L).real (smallFieldNbhd R L δ) := by
        rw [div_div, mul_comm (Real.exp (-β * δ))]
    _ = Real.exp (-β * (Δ - δ)) /
          (latticeHaarMeasure R L).real (smallFieldNbhd R L δ) := by
        rw [← Real.exp_sub]
        congr 2
        ring

end SubGoal2LiteralSingleStepRGAndPeierls
