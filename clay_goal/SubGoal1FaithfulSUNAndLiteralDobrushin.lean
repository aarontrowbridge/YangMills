import ClayMillenniumTargetHardened
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Block

/-!
# Sub-Goal 1: Faithful `SU(2)` / `SU(N)` Realizations & Literal Dobrushin-to-Crossover Bridge

This standalone file (0 `sorry`, 0 warnings, strictly `[propext, Classical.choice, Quot.sound]`)
establishes two concrete foundations for `ClayMillenniumTargetHardened`:

1. **Goal 1 — Concrete Faithful Compact Simple Lie Realizations:**
   - `faithfulSU2Realization`: an explicit, concrete `FaithfulCompactSimpleLieRealization (.SU 2 _)`
     realized on the unit quaternion 3-sphere `S³ = Metric.sphere (0 : Quaternion ℝ) 1`, with:
     - `plaqTrace q = q.1.re`,
     - exact 4-channel continuous real positive-definite Gram factorization
       `plaqTrace (a * b⁻¹) = a.re*b.re + a.imI*b.imI + a.imJ*b.imJ + a.imK*b.imK`,
     - exact faithfulness `plaqTrace q = 1 ↔ q = 1`,
     - `nonAbelian` via `i * j = k ≠ -k = j * i`,
     - `h_nontriv_trace` via `-1`,
     - `lieDim = 3`, `dualCoxeter = 2`.
   - General `N ≥ 2` on `Matrix.specialUnitaryGroup (Fin N) ℂ`:
     - exact `2 * N^2`-channel continuous real positive-definite Gram factorization of
       `plaqTraceSUN N g = (1 / N) * (Matrix.trace g.1).re`,
     - exact faithfulness `plaqTraceSUN N g = 1 ↔ g = 1`,
     - `|plaqTraceSUN N g| ≤ 1`, conjugation and inverse invariance,
     - `nonAbelian`, `h_nontriv_trace`, `CompactSpace`, `T2Space`,
       `SecondCountableTopology`, `IsTopologicalGroup`,
     - `ConnectedSpace` (via `PathConnectedSpace` by elementary `SU(2)` Givens rotations
       + induction on `N`),
     - **full** `faithfulSUNRealization (N : ℕ) (hN : 2 ≤ N) :
       FaithfulCompactSimpleLieRealization (.SU N hN)` for **all** `N ≥ 2`!

2. **Goal 2 — Literal `MeasureTheory.integral` Dobrushin-to-`HardenedCrossoverBridgeData`:**
   - Unconditional properties of the literal bare 4D Wilson Boltzmann expectation
     `wilsonExpectation R.toCompactSimpleLieRealization L β` (`wilsonMeasure`, linearity,
     boundedness, centered covariance identity, single-link oscillation bound `≤ 2`).
   - Exact finite-range Dobrushin matrix Neumann-series decay theorem (`Cpow`, light-cone
     vanishing beyond `k * r`, summability, exact exponential bound via `m_lat = -log α_UB / r`).
   - `dobrushin_cluster_to_hardened_crossover` and `dobrushin_matrix_to_hardened_crossover`,
     producing `Nonempty (HardenedCrossoverBridgeData G)` directly from `L`-uniform Dobrushin
     contraction on the literal `wilsonExpectation`, together with concrete `SU(2)` and `SU(N)`
     specializations.
-/

open YMMassGapClosures ClayMillenniumTarget ClayMillenniumTargetHardened
open MeasureTheory TopologicalSpace Filter Metric
open scoped Topology BigOperators Matrix

namespace SubGoal1FaithfulSUNAndLiteralDobrushin

/-! ## Part 1A: Concrete `SU(2)` Realization via Unit Quaternions `S³` -/

/-- The unit quaternion 3-sphere `S³ = { q : Quaternion ℝ | ‖q‖ = 1 }`, modeling `SU(2)`. -/
abbrev SU2Quat : Type := Metric.sphere (0 : Quaternion ℝ) 1

lemma su2Quat_norm_eq_one (q : SU2Quat) : ‖q.1‖ = 1 := by
  simp

lemma su2Quat_normSq_eq_one (q : SU2Quat) : Quaternion.normSq q.1 = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, su2Quat_norm_eq_one]
  ring

lemma mem_su2Quat_iff_normSq (q : Quaternion ℝ) :
    q ∈ Metric.sphere (0 : Quaternion ℝ) 1 ↔ Quaternion.normSq q = 1 := by
  rw [mem_sphere_zero_iff_norm, Quaternion.normSq_eq_norm_mul_self]
  constructor
  · intro h; rw [h]; ring
  · intro h
    have hnn : 0 ≤ ‖q‖ := norm_nonneg q
    nlinarith

lemma su2Quat_normSq_eq_sum_sq (q : Quaternion ℝ) :
    Quaternion.normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 :=
  Quaternion.normSq_def' q

lemma su2Quat_star_mul_self (q : SU2Quat) : star q.1 * q.1 = 1 := by
  have hn : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def']; exact su2Quat_normSq_eq_one q
  ext <;> simp <;> nlinarith

lemma su2Quat_mul_star_self (q : SU2Quat) : q.1 * star q.1 = 1 := by
  have hn : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def']; exact su2Quat_normSq_eq_one q
  ext <;> simp <;> nlinarith

lemma su2Quat_inv_eq_star (q : SU2Quat) : q.1⁻¹ = star q.1 := by
  rw [Quaternion.inv_def, su2Quat_normSq_eq_one q, inv_one, one_smul]

instance : Group SU2Quat where
  one := ⟨1, by rw [mem_su2Quat_iff_normSq]; simp⟩
  mul a b := ⟨a.1 * b.1, by
    rw [mem_su2Quat_iff_normSq, map_mul, su2Quat_normSq_eq_one a, su2Quat_normSq_eq_one b, mul_one]⟩
  inv a := ⟨star a.1, by
    rw [mem_su2Quat_iff_normSq, Quaternion.normSq_star, su2Quat_normSq_eq_one a]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (su2Quat_star_mul_self a)

@[simp] lemma su2Quat_one_val : ((1 : SU2Quat) : Quaternion ℝ) = 1 := rfl
@[simp] lemma su2Quat_mul_val (a b : SU2Quat) : ((a * b : SU2Quat) : Quaternion ℝ) = a.1 * b.1 := rfl
@[simp] lemma su2Quat_inv_val (a : SU2Quat) : ((a⁻¹ : SU2Quat) : Quaternion ℝ) = star a.1 := rfl

instance : IsTopologicalGroup SU2Quat where
  continuous_mul :=
    Continuous.subtype_mk
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))
      _
  continuous_inv :=
    Continuous.subtype_mk (continuous_star.comp continuous_subtypeVal) _

/-- `ℝ`-linear equivalence `Quaternion ℝ ≃ₗ[ℝ] (Fin 4 → ℝ)` to compute `rank ℝ (Quaternion ℝ)`. -/
def quatToFin4 : Quaternion ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv q := by cases q; rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' a b := by
    funext i
    fin_cases i <;> simp
  map_smul' r a := by
    funext i
    fin_cases i <;> simp

lemma one_lt_rank_quaternion : (1 : Cardinal) < Module.rank ℝ (Quaternion ℝ) := by
  have hrank : Module.rank ℝ (Quaternion ℝ) = 4 := by
    rw [quatToFin4.rank_eq, rank_fin_fun]
    norm_num
  rw [hrank]
  norm_num

noncomputable instance instPathConnectedSU2Quat : PathConnectedSpace SU2Quat := by
  have hpc : IsPathConnected (Metric.sphere (0 : Quaternion ℝ) 1) :=
    isPathConnected_sphere one_lt_rank_quaternion 0 (by norm_num)
  exact isPathConnected_iff_pathConnectedSpace.mp hpc

noncomputable instance instConnectedSU2Quat : ConnectedSpace SU2Quat :=
  PathConnectedSpace.connectedSpace

noncomputable instance instMeasurableSU2Quat : MeasurableSpace SU2Quat := borel SU2Quat
noncomputable instance instBorelSU2Quat : BorelSpace SU2Quat := ⟨rfl⟩

/-- `SU(2)` unit quaternion imaginary unit `i`. -/
noncomputable def quatI : SU2Quat := ⟨⟨0, 1, 0, 0⟩, by
  rw [mem_su2Quat_iff_normSq, Quaternion.normSq_def']; norm_num⟩

/-- `SU(2)` unit quaternion imaginary unit `j`. -/
noncomputable def quatJ : SU2Quat := ⟨⟨0, 0, 1, 0⟩, by
  rw [mem_su2Quat_iff_normSq, Quaternion.normSq_def']; norm_num⟩

/-- `SU(2)` central element `-1`. -/
noncomputable def quatNegOne : SU2Quat := ⟨⟨-1, 0, 0, 0⟩, by
  rw [mem_su2Quat_iff_normSq, Quaternion.normSq_def']; norm_num⟩

lemma quat_re_mul_comm (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

/-- 4-channel Gram feature map on `SU2Quat`. -/
def su2GramMap (r : Fin 4) (q : SU2Quat) : ℝ :=
  match r with
  | 0 => q.1.re
  | 1 => q.1.imI
  | 2 => q.1.imJ
  | 3 => q.1.imK

/-- Exact 4-channel continuous real positive-definite Gram factorization on `SU2Quat`. -/
theorem su2Quat_plaqTrace_pos_def (a b : SU2Quat) :
    ((a * b⁻¹ : SU2Quat).1).re = ∑ r : Fin 4, su2GramMap r a * su2GramMap r b := by
  simp only [su2Quat_mul_val, su2Quat_inv_val, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Fin.sum_univ_four, su2GramMap]
  ring

/-- Explicit, concrete, `0`-`sorry` `FaithfulCompactSimpleLieRealization (.SU 2 _)`
realized on the unit quaternion 3-sphere `SU2Quat = Metric.sphere (0 : Quaternion ℝ) 1`. -/
noncomputable def faithfulSU2Realization :
    FaithfulCompactSimpleLieRealization (.SU 2 (by norm_num)) where
  Carrier := SU2Quat
  nonAbelian := by
    refine ⟨quatI, quatJ, ?_⟩
    intro h
    have hk := congrArg (fun q : SU2Quat => q.1.imK) h
    simp only [su2Quat_mul_val, Quaternion.imK_mul, quatI, quatJ] at hk
    norm_num at hk
  plaqTrace q := q.1.re
  plaqTrace_continuous := Quaternion.continuous_re.comp continuous_subtypeVal
  plaqTrace_one := rfl
  plaqTrace_eq_one_iff q := by
    constructor
    · intro hre
      have hn : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
        rw [← Quaternion.normSq_def']; exact su2Quat_normSq_eq_one q
      rw [hre] at hn
      have hI : q.1.imI = 0 := by nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imJ, sq_nonneg q.1.imK]
      have hJ : q.1.imJ = 0 := by nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imJ, sq_nonneg q.1.imK]
      have hK : q.1.imK = 0 := by nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imJ, sq_nonneg q.1.imK]
      apply Subtype.ext
      ext <;> simp [hre, hI, hJ, hK]
    · intro h; rw [h]; rfl
  plaqTrace_abs_le_one q := by
    have hn : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def']; exact su2Quat_normSq_eq_one q
    have hsq : q.1.re ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imJ, sq_nonneg q.1.imK]
    exact abs_le_of_sq_le_sq (by simpa using hsq) (by norm_num)
  plaqTrace_conj h g := by
    simp only [su2Quat_mul_val, su2Quat_inv_val]
    rw [quat_re_mul_comm, ← mul_assoc, su2Quat_star_mul_self, one_mul]
  plaqTrace_inv q := by
    simp only [su2Quat_inv_val, Quaternion.re_star]
  lieDim := 3
  hlieDim := rfl
  dualCoxeter := 2
  hdualCoxeter := by norm_num [CompactSimpleGroup.h_vee]
  h_nontriv_trace := ⟨quatNegOne, by change (-1 : ℝ) < 1; norm_num⟩
  h_pos_def :=
    ⟨4, su2GramMap, fun r => by
      fin_cases r
      · exact Quaternion.continuous_re.comp continuous_subtypeVal
      · exact Quaternion.continuous_imI.comp continuous_subtypeVal
      · exact Quaternion.continuous_imJ.comp continuous_subtypeVal
      · exact Quaternion.continuous_imK.comp continuous_subtypeVal,
      su2Quat_plaqTrace_pos_def⟩

/-! ## Part 1B: General `N ≥ 2` Realization on `Matrix.specialUnitaryGroup (Fin N) ℂ` -/

abbrev SUN (N : ℕ) := Matrix.specialUnitaryGroup (Fin N) ℂ

lemma sun_mul_conjTranspose {N : ℕ} (g : SUN N) : g.1 * g.1ᴴ = 1 := by
  have hu : g.1 ∈ Matrix.unitaryGroup (Fin N) ℂ := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hu)

lemma sun_conjTranspose_mul {N : ℕ} (g : SUN N) : g.1ᴴ * g.1 = 1 := by
  have hu : g.1 ∈ Matrix.unitaryGroup (Fin N) ℂ := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hu)

lemma sun_inv_val {N : ℕ} (g : SUN N) : (g⁻¹ : SUN N).1 = g.1ᴴ := rfl

lemma sun_row_norm_sq_eq_one {N : ℕ} (g : SUN N) (i : Fin N) :
    ∑ j : Fin N, ‖g.1 i j‖ ^ 2 = 1 := by
  have hdiag := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M i i).re) (sun_mul_conjTranspose g)
  have heq : ∀ j : Fin N, (g.1 i j * star (g.1 i j)).re = ‖g.1 i j‖ ^ 2 := by
    intro j
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum, heq] at hdiag
  exact hdiag

lemma sun_entry_norm_le_one {N : ℕ} (g : SUN N) (i j : Fin N) :
    ‖g.1 i j‖ ≤ 1 := by
  have hle : ‖g.1 i j‖ ^ 2 ≤ ∑ k : Fin N, ‖g.1 i k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖g.1 i k‖) (Finset.mem_univ j)
  rw [sun_row_norm_sq_eq_one g i] at hle
  nlinarith [norm_nonneg (g.1 i j)]

/-- Normalized real fundamental trace `(1/N) Re Tr(g)` on `SU(N)`. -/
noncomputable def plaqTraceSUN (N : ℕ) (g : SUN N) : ℝ :=
  (1 / (N : ℝ)) * (Matrix.trace g.1).re

lemma plaqTraceSUN_continuous (N : ℕ) : Continuous (plaqTraceSUN N) := by
  unfold plaqTraceSUN
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  change Continuous (fun g : SUN N => ∑ i : Fin N, g.1 i i)
  have hsum : ∀ s : Finset (Fin N), Continuous (fun g : SUN N => ∑ i ∈ s, g.1 i i) := by
    intro s
    refine Finset.induction_on s (by simpa using continuous_const) (fun a s' ha ih => ?_)
    have heq : (fun g : SUN N => ∑ i ∈ insert a s', g.1 i i) =
        (fun g : SUN N => g.1 a a + ∑ i ∈ s', g.1 i i) := by
      funext g; exact Finset.sum_insert ha
    rw [heq]
    have ha_cont : Continuous (fun g : SUN N => g.1 a a) :=
      (continuous_apply a).comp ((continuous_apply a).comp continuous_subtypeVal)
    exact ha_cont.add ih
  exact hsum Finset.univ

lemma plaqTraceSUN_one (N : ℕ) (hN : 2 ≤ N) : plaqTraceSUN N 1 = 1 := by
  have hpos : (N : ℝ) ≠ 0 := by positivity
  simp only [plaqTraceSUN, Submonoid.coe_one, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  field_simp [hpos]

lemma plaqTraceSUN_eq_one_iff (N : ℕ) (hN : 2 ≤ N) (g : SUN N) :
    plaqTraceSUN N g = 1 ↔ g = 1 := by
  have hpos : (0 : ℝ) < (N : ℝ) := by positivity
  constructor
  · intro h
    have htr : (Matrix.trace g.1).re = (N : ℝ) := by
      unfold plaqTraceSUN at h
      field_simp [hpos.ne'] at h
      linarith
    have hfrob : ∑ i : Fin N, ∑ j : Fin N, ‖(g.1 - 1) i j‖ ^ 2 = 0 := by
      have hterm : ∀ i j : Fin N,
          ‖(g.1 - 1) i j‖ ^ 2 = ((g.1 - 1) i j * star ((g.1 - 1) i j)).re := by
        intro i j
        rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]
      have hsum_eq : ∑ i : Fin N, ∑ j : Fin N, ((g.1 - 1) i j * star ((g.1 - 1) i j)).re =
          (Matrix.trace ((g.1 - 1) * (g.1 - 1)ᴴ)).re := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
      rw [hsum_eq]
      have hexp : (g.1 - 1) * (g.1 - 1)ᴴ = g.1 * g.1ᴴ - g.1 - g.1ᴴ + 1 := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub,
          one_mul, mul_one]
        abel
      rw [hexp, sun_mul_conjTranspose g]
      have htr_conj : (Matrix.trace g.1ᴴ).re = (Matrix.trace g.1).re := by
        simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Complex.re_sum]
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
        Complex.add_re, Complex.sub_re, Complex.natCast_re, htr_conj, htr]
      ring
    have hentry : ∀ i j : Fin N, g.1 i j = (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
      intro i j
      have hrow_zero : ∑ j' : Fin N, ‖(g.1 - 1) i j'‖ ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (f := fun i' => ∑ j' : Fin N, ‖(g.1 - 1) i' j'‖ ^ 2)
            (fun i' _ => Finset.sum_nonneg (fun j' _ => sq_nonneg _))
            (Finset.mem_univ i)).trans_eq hfrob)
          (Finset.sum_nonneg (fun j' _ => sq_nonneg _))
      have hij_sq : ‖(g.1 - 1) i j‖ ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (f := fun j' => ‖(g.1 - 1) i j'‖ ^ 2)
            (fun j' _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hrow_zero)
          (sq_nonneg _)
      have hij : (g.1 - 1) i j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hij_sq)
      exact sub_eq_zero.mp hij
    apply Subtype.ext
    ext i j
    exact hentry i j
  · intro h; rw [h]; exact plaqTraceSUN_one N hN

lemma plaqTraceSUN_abs_le_one (N : ℕ) (hN : 2 ≤ N) (g : SUN N) :
    |plaqTraceSUN N g| ≤ 1 := by
  have hpos : (0 : ℝ) < (N : ℝ) := by positivity
  unfold plaqTraceSUN
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hpos)]
  have hsum : |(Matrix.trace g.1).re| ≤ (N : ℝ) := by
    calc |(Matrix.trace g.1).re|
        = |∑ i : Fin N, (g.1 i i).re| := by simp [Matrix.trace, Matrix.diag, Complex.re_sum]
      _ ≤ ∑ i : Fin N, |(g.1 i i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ =>
          (Complex.abs_re_le_norm (g.1 i i)).trans (sun_entry_norm_le_one g i i))
      _ = (N : ℝ) := by simp
  calc (1 / (N : ℝ)) * |(Matrix.trace g.1).re|
      ≤ (1 / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp [hpos.ne']

lemma plaqTraceSUN_conj (N : ℕ) (h g : SUN N) :
    plaqTraceSUN N (h * g * h⁻¹) = plaqTraceSUN N g := by
  unfold plaqTraceSUN
  congr 2
  change Matrix.trace (h.1 * g.1 * h.1ᴴ) = Matrix.trace g.1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sun_conjTranspose_mul h, one_mul]

lemma plaqTraceSUN_inv (N : ℕ) (g : SUN N) :
    plaqTraceSUN N g⁻¹ = plaqTraceSUN N g := by
  unfold plaqTraceSUN
  congr 1
  change (Matrix.trace g.1ᴴ).re = (Matrix.trace g.1).re
  simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Complex.re_sum]

/-- Index equivalence `Fin (2 * N * N) ≃ Fin 2 × Fin N × Fin N` for the `2 N²`-channel Gram map. -/
def gramIdxEquiv (N : ℕ) : Fin (2 * N * N) ≃ (Fin 2 × Fin N × Fin N) :=
  (finCongr (by ring : 2 * N * N = 2 * (N * N))).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv.symm))

/-- Continuous `2 N²`-channel real positive-definite Gram feature map on `SU(N)`. -/
noncomputable def sunGramMap (N : ℕ) (r : Fin (2 * N * N)) (g : SUN N) : ℝ :=
  let (c, i, j) := gramIdxEquiv N r
  (1 / Real.sqrt (N : ℝ)) * (if c = 0 then (g.1 i j).re else (g.1 i j).im)

lemma sunGramMap_continuous (N : ℕ) (r : Fin (2 * N * N)) :
    Continuous (sunGramMap N r) := by
  unfold sunGramMap
  dsimp only
  split_ifs
  · exact continuous_const.mul (Complex.continuous_re.comp
      ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtypeVal)))
  · exact continuous_const.mul (Complex.continuous_im.comp
      ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtypeVal)))

/-- Exact `2 N²`-channel continuous real positive-definite Gram factorization on `SU(N)`
for every `N ≥ 2`. -/
theorem sun_plaqTrace_pos_def (N : ℕ) (hN : 2 ≤ N) (a b : SUN N) :
    plaqTraceSUN N (a * b⁻¹) = ∑ r : Fin (2 * N * N), sunGramMap N r a * sunGramMap N r b := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrt_sq : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hN_pos.le]
  rw [← (gramIdxEquiv N).symm.sum_comp]
  have hsum :
      ∑ p : Fin 2 × Fin N × Fin N,
          sunGramMap N ((gramIdxEquiv N).symm p) a * sunGramMap N ((gramIdxEquiv N).symm p) b =
        ∑ p : Fin 2 × Fin N × Fin N,
          (1 / (N : ℝ)) *
            ((if p.1 = 0 then (a.1 p.2.1 p.2.2).re else (a.1 p.2.1 p.2.2).im) *
             (if p.1 = 0 then (b.1 p.2.1 p.2.2).re else (b.1 p.2.1 p.2.2).im)) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [sunGramMap, Equiv.apply_symm_apply]
    have hmul : (1 / Real.sqrt (N : ℝ)) *
          (if p.1 = 0 then (a.1 p.2.1 p.2.2).re else (a.1 p.2.1 p.2.2).im) *
        ((1 / Real.sqrt (N : ℝ)) *
          (if p.1 = 0 then (b.1 p.2.1 p.2.2).re else (b.1 p.2.1 p.2.2).im))
        = ((1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ))) *
          ((if p.1 = 0 then (a.1 p.2.1 p.2.2).re else (a.1 p.2.1 p.2.2).im) *
           (if p.1 = 0 then (b.1 p.2.1 p.2.2).re else (b.1 p.2.1 p.2.2).im)) := by ring
    rw [hmul, hsqrt_sq]
  rw [hsum, ← Finset.mul_sum]
  have hsplit : ∑ p : Fin 2 × Fin N × Fin N,
      (if p.1 = 0 then (a.1 p.2.1 p.2.2).re else (a.1 p.2.1 p.2.2).im) *
      (if p.1 = 0 then (b.1 p.2.1 p.2.2).re else (b.1 p.2.1 p.2.2).im) =
    (∑ i : Fin N, ∑ j : Fin N, (a.1 i j).re * (b.1 i j).re) +
    (∑ i : Fin N, ∑ j : Fin N, (a.1 i j).im * (b.1 i j).im) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : (∑ x : Fin N × Fin N,
        (if (0 : Fin 2) = 0 then (a.1 x.1 x.2).re else (a.1 x.1 x.2).im) *
        (if (0 : Fin 2) = 0 then (b.1 x.1 x.2).re else (b.1 x.1 x.2).im)) =
        ∑ i : Fin N, ∑ j : Fin N, (a.1 i j).re * (b.1 i j).re := by
      simp [Fintype.sum_prod_type]
    have h1 : (∑ x : Fin N × Fin N,
        (if (1 : Fin 2) = 0 then (a.1 x.1 x.2).re else (a.1 x.1 x.2).im) *
        (if (1 : Fin 2) = 0 then (b.1 x.1 x.2).re else (b.1 x.1 x.2).im)) =
        ∑ i : Fin N, ∑ j : Fin N, (a.1 i j).im * (b.1 i j).im := by
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [hne, Fintype.sum_prod_type]
    exact congrArg₂ (· + ·) h0 h1
  rw [hsplit]
  unfold plaqTraceSUN
  congr 1
  change (Matrix.trace (a.1 * b.1ᴴ)).re = _
  rw [← Finset.sum_add_distrib]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- Embed a `2 × 2` matrix `M` into the `(0, k)` coordinate plane of an `N × N` matrix
(`k : Fin N`, `k ≠ 0`), fixing all other coordinates. -/
def embed2x2 {N : ℕ} [NeZero N] (k : Fin N) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    if i = 0 ∧ j = 0 then M 0 0
    else if i = 0 ∧ j = k then M 0 1
    else if i = k ∧ j = 0 then M 1 0
    else if i = k ∧ j = k then M 1 1
    else if i = j then 1
    else 0

lemma embed2x2_one {N : ℕ} [NeZero N] (k : Fin N) :
    embed2x2 k 1 = 1 := by
  ext i j
  unfold embed2x2
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
    by_cases hik : i = k <;> by_cases hjk : j = k
  all_goals simp_all [Matrix.one_apply]

lemma embed2x2_conjTranspose {N : ℕ} [NeZero N] (k : Fin N) (hk : k ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (embed2x2 k M)ᴴ = embed2x2 k Mᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, embed2x2]
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
    by_cases hik : i = k <;> by_cases hjk : j = k
  all_goals try (exact absurd (hi0.symm.trans hik) hk.symm)
  all_goals try (exact absurd (hj0.symm.trans hjk) hk.symm)
  all_goals simp_all [eq_comm]

lemma embed2x2_mul {N : ℕ} [NeZero N] (k : Fin N) (hk : k ≠ 0) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed2x2 k A * embed2x2 k B = embed2x2 k (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  have h0k : (0 : Fin N) ≠ k := hk.symm
  have hsum2 : ∀ f : Fin N → ℂ,
      (∀ l, l ≠ 0 → l ≠ k → f l = 0) →
      ∑ l : Fin N, f l = f 0 + f k := by
    intro f hf
    have hs : ∑ l : Fin N, f l = ∑ l ∈ ({0, k} : Finset (Fin N)), f l := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro l _ hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact hf l hl.1 hl.2
    rw [hs, Finset.sum_pair h0k]
  have hrow_out : ∀ r : Fin N, r ≠ 0 → r ≠ k → ∀ c : Fin N,
      embed2x2 k A r c = if r = c then 1 else 0 := by
    intro r hr0 hrk c
    simp [embed2x2, hr0, hrk]
  have hcol_out : ∀ c : Fin N, c ≠ 0 → c ≠ k → ∀ r : Fin N,
      embed2x2 k B r c = if r = c then 1 else 0 := by
    intro c hc0 hck r
    simp [embed2x2, hc0, hck]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0
      rw [hsum2 _ (fun l hl0 hlk => by simp [embed2x2, hl0, hlk, Ne.symm hl0])]
      simp [embed2x2, hk, h0k, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hjk : j = k
      · subst hjk
        rw [hsum2 _ (fun l hl0 hlk => by simp [embed2x2, hl0, hlk, Ne.symm hl0])]
        simp [embed2x2, hk, Matrix.mul_apply, Fin.sum_univ_two]
      · have hzero : ∑ l : Fin N, embed2x2 k A 0 l * embed2x2 k B l j = 0 :=
          Finset.sum_eq_zero (fun l _ => by
            rw [hcol_out j hj0 hjk l]
            by_cases hlj : l = j
            · subst hlj; simp [embed2x2, hj0, hjk, Ne.symm hj0]
            · simp [hlj])
        rw [hzero]
        simp [embed2x2, hj0, hjk, Ne.symm hj0]
  · by_cases hik : i = k
    · by_cases hj0 : j = 0
      · rw [hik, hj0]
        rw [hsum2 _ (fun l hl0 hlk => by simp [embed2x2, hl0, hlk, Ne.symm hlk])]
        simp [embed2x2, hk, h0k, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hjk : j = k
        · rw [hik, hjk]
          rw [hsum2 _ (fun l hl0 hlk => by simp [embed2x2, hl0, hlk, Ne.symm hlk])]
          simp [embed2x2, hk, h0k, Matrix.mul_apply, Fin.sum_univ_two]
        · have hzero : ∑ l : Fin N, embed2x2 k A k l * embed2x2 k B l j = 0 :=
            Finset.sum_eq_zero (fun l _ => by
              rw [hcol_out j hj0 hjk l]
              by_cases hlj : l = j
              · subst hlj; simp [embed2x2, hj0, hjk, Ne.symm hjk]
              · simp [hlj])
          rw [hik, hzero]
          simp [embed2x2, hj0, hjk, Ne.symm hjk]
    · have hsingle : ∑ l : Fin N, embed2x2 k A i l * embed2x2 k B l j = embed2x2 k B i j := by
        rw [Finset.sum_eq_single i]
        · rw [hrow_out i hi0 hik i]; simp
        · intro l _ hli
          rw [hrow_out i hi0 hik l]
          simp [Ne.symm hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsingle]
      simp [embed2x2, hi0, hik]

lemma embed2x2_det {N : ℕ} [NeZero N] (k : Fin N) (hk : k ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (embed2x2 k M).det = M.det := by
  have hN : 2 ≤ N := by
    by_contra hlt
    have hk0 : k.val = 0 := by omega
    exact hk (Fin.ext hk0)
  let idx1 : Fin N := ⟨1, by omega⟩
  have h10 : idx1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [idx1] at this
  let σ : Equiv.Perm (Fin N) := Equiv.swap k idx1
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hk.symm h10.symm
  have hσk : σ k = idx1 := Equiv.swap_apply_left k idx1
  have hdet_eq : (embed2x2 k M).det =
      ((embed2x2 k M).submatrix σ.symm σ.symm).det :=
    (Matrix.det_reindex_self σ (embed2x2 k M)).symm
  rw [hdet_eq]
  have hsub : (embed2x2 k M).submatrix σ.symm σ.symm = embed2x2 idx1 M := by
    ext i j
    simp only [Matrix.submatrix_apply, embed2x2]
    have h0 : ∀ x, σ.symm x = 0 ↔ x = 0 := fun x => by rw [Equiv.symm_apply_eq, hσ0]
    have h1 : ∀ x, σ.symm x = k ↔ x = idx1 := fun x => by rw [Equiv.symm_apply_eq, hσk]
    simp [h0, h1, σ.symm.injective.eq_iff]
  rw [hsub]
  rw [Matrix.det_apply, Matrix.det_fin_two]
  have hpair : ∀ τ : Equiv.Perm (Fin N),
      (∃ i : Fin N, i ≠ 0 ∧ i ≠ idx1 ∧ τ i ≠ i) →
      (∏ i : Fin N, embed2x2 idx1 M (τ i) i) = 0 := by
    rintro τ ⟨i, hi0, hi1, hτi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [embed2x2, hi0, hi1, hτi]
  let τ1 : Equiv.Perm (Fin N) := 1
  let τ2 : Equiv.Perm (Fin N) := Equiv.swap 0 idx1
  have hτ_ne : τ1 ≠ τ2 := by
    intro h
    have h0 := congrArg (fun τ : Equiv.Perm (Fin N) => τ 0) h
    simp [τ1, τ2, h10.symm] at h0
  have hsum :
      ∑ τ : Equiv.Perm (Fin N), Equiv.Perm.sign τ • ∏ i : Fin N, embed2x2 idx1 M (τ i) i =
        ∑ τ ∈ ({τ1, τ2} : Finset (Equiv.Perm (Fin N))),
          Equiv.Perm.sign τ • ∏ i : Fin N, embed2x2 idx1 M (τ i) i := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro τ _ hτ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ
    by_cases hfix : ∀ i : Fin N, i ≠ 0 → i ≠ idx1 → τ i = i
    · have h0_mem : τ 0 = 0 ∨ τ 0 = idx1 := by
        by_contra hnot
        push Not at hnot
        have hself := hfix (τ 0) hnot.1 hnot.2
        have heq := τ.injective hself
        exact hnot.1 heq
      rcases h0_mem with h0 | h0
      · have h1 : τ idx1 = idx1 := by
          by_contra hnot
          have h10' : τ idx1 ≠ 0 := fun he => h10 (τ.injective (he.trans h0.symm))
          have hself := hfix (τ idx1) h10' hnot
          exact hnot (τ.injective hself)
        have : τ = τ1 := by
          apply Equiv.ext; intro i
          by_cases hi0 : i = 0
          · subst hi0; exact h0
          · by_cases hi1 : i = idx1
            · subst hi1; exact h1
            · exact hfix i hi0 hi1
        exact absurd this hτ.1
      · have h1 : τ idx1 = 0 := by
          by_contra hnot
          have h11' : τ idx1 ≠ idx1 := fun he => h10 (τ.injective (he.trans h0.symm))
          have hself := hfix (τ idx1) hnot h11'
          exact h11' (τ.injective hself)
        have : τ = τ2 := by
          apply Equiv.ext; intro i
          by_cases hi0 : i = 0
          · subst hi0; simp [τ2, h0]
          · by_cases hi1 : i = idx1
            · subst hi1; simp [τ2, h1]
            · simp [τ2, Equiv.swap_apply_of_ne_of_ne hi0 hi1, hfix i hi0 hi1]
        exact absurd this hτ.2
    · push Not at hfix
      simp [hpair τ hfix]
  rw [hsum, Finset.sum_pair hτ_ne]
  have hp1 : ∏ i : Fin N, embed2x2 idx1 M (τ1 i) i = M 0 0 * M 1 1 := by
    have hs : ∏ i : Fin N, embed2x2 idx1 M i i =
        ∏ i ∈ ({0, idx1} : Finset (Fin N)), embed2x2 idx1 M i i := by
      refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [embed2x2, hi.1, hi.2]
    change ∏ i : Fin N, embed2x2 idx1 M i i = _
    rw [hs, Finset.prod_pair h10.symm]
    simp [embed2x2, h10]
  have hp2 : ∏ i : Fin N, embed2x2 idx1 M (τ2 i) i = M 1 0 * M 0 1 := by
    have hs : ∏ i : Fin N, embed2x2 idx1 M (τ2 i) i =
        ∏ i ∈ ({0, idx1} : Finset (Fin N)), embed2x2 idx1 M (τ2 i) i := by
      refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [τ2, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, embed2x2, hi.1, hi.2]
    rw [hs, Finset.prod_pair h10.symm]
    simp [τ2, embed2x2, h10]
  have hsign1 : Equiv.Perm.sign τ1 = 1 := Equiv.Perm.sign_one
  have hsign2 : Equiv.Perm.sign τ2 = -1 := Equiv.Perm.sign_swap h10.symm
  rw [hp1, hp2, hsign1, hsign2]
  simp [sub_eq_add_neg, mul_comm]

/-- Continuous group homomorphism `SU2Quat → Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
def su2QuatToSU2 (q : SU2Quat) : SUN 2 :=
  let α : ℂ := ⟨q.1.re, q.1.imI⟩
  let β : ℂ := ⟨q.1.imJ, q.1.imK⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ := ![![α, β], ![-star β, star α]]
  ⟨M, by
    have hnorm : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def']; exact su2Quat_normSq_eq_one q
    have hαβ : α * star α + β * star β = 1 := by
      apply Complex.ext
      · simp [α, β]; nlinarith
      · simp [α, β]; ring
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j
      · change α * star α + β * star β = 1; exact hαβ
      · change α * star (-star β) + β * star (star α) = 0; simp; ring
      · change -star β * star α + star α * star β = 0; ring
      · change -star β * star (-star β) + star α * star (star α) = 1
        simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg]
        rw [mul_comm (star β) β, mul_comm (star α) α, add_comm]
        exact hαβ
    · rw [Matrix.det_fin_two]
      change α * star α - β * -star β = 1
      rw [mul_neg, sub_neg_eq_add]
      exact hαβ⟩

lemma su2QuatToSU2_one : (su2QuatToSU2 1).1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2QuatToSU2, Complex.ext_iff]

lemma su2QuatToSU2_continuous : Continuous su2QuatToSU2 := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  have hre : Continuous (fun q : SU2Quat => q.1.re) :=
    Quaternion.continuous_re.comp continuous_subtypeVal
  have himI : Continuous (fun q : SU2Quat => q.1.imI) :=
    Quaternion.continuous_imI.comp continuous_subtypeVal
  have himJ : Continuous (fun q : SU2Quat => q.1.imJ) :=
    Quaternion.continuous_imJ.comp continuous_subtypeVal
  have himK : Continuous (fun q : SU2Quat => q.1.imK) :=
    Quaternion.continuous_imK.comp continuous_subtypeVal
  have hα : Continuous (fun q : SU2Quat => (⟨q.1.re, q.1.imI⟩ : ℂ)) :=
    ((Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp himI).mul (continuous_const : Continuous (fun _ : SU2Quat => Complex.I)))).congr
      (fun q => by apply Complex.ext <;> simp)
  have hβ : Continuous (fun q : SU2Quat => (⟨q.1.imJ, q.1.imK⟩ : ℂ)) :=
    ((Complex.continuous_ofReal.comp himJ).add
      ((Complex.continuous_ofReal.comp himK).mul (continuous_const : Continuous (fun _ : SU2Quat => Complex.I)))).congr
      (fun q => by apply Complex.ext <;> simp)
  fin_cases i <;> fin_cases j
  · exact hα
  · exact hβ
  · exact (continuous_star.comp hβ).neg
  · exact continuous_star.comp hα

/-- Embed `q : SU2Quat` into the `(0, k)` plane of `SU(N)`. -/
def embedSU2Quat {N : ℕ} [NeZero N] (k : Fin N) (hk : k ≠ 0) (q : SU2Quat) : SUN N :=
  ⟨embed2x2 k (su2QuatToSU2 q).1, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        embed2x2_conjTranspose k hk, embed2x2_mul k hk, sun_mul_conjTranspose, embed2x2_one]
    · rw [embed2x2_det k hk]
      exact (Matrix.mem_specialUnitaryGroup_iff.mp (su2QuatToSU2 q).2).2⟩

lemma embedSU2Quat_continuous {N : ℕ} [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    Continuous (embedSU2Quat k hk) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  change Continuous (fun q : SU2Quat => embed2x2 k (su2QuatToSU2 q).1 i j)
  unfold embed2x2
  have hent : ∀ a b : Fin 2, Continuous (fun q : SU2Quat => (su2QuatToSU2 q).1 a b) :=
    fun a b => (continuous_apply b).comp ((continuous_apply a).comp
      ((continuous_subtypeVal : Continuous (fun g : SUN 2 => g.1)).comp su2QuatToSU2_continuous))
  split_ifs
  · exact hent 0 0
  · exact hent 0 1
  · exact hent 1 0
  · exact hent 1 1
  · exact continuous_const
  · exact continuous_const

lemma embedSU2Quat_one {N : ℕ} [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    embedSU2Quat k hk 1 = 1 :=
  Subtype.ext (by change embed2x2 k (su2QuatToSU2 1).1 = 1; rw [su2QuatToSU2_one, embed2x2_one])

lemma joined_one_embedSU2Quat {N : ℕ} [NeZero N] (k : Fin N) (hk : k ≠ 0) (q : SU2Quat) :
    Joined (1 : SUN N) (embedSU2Quat k hk q) := by
  have hj : Joined (1 : SU2Quat) q := PathConnectedSpace.joined 1 q
  simpa [embedSU2Quat_one] using hj.map (embedSU2Quat_continuous k hk)

/-- Block embedding `SU(N) → SU(N + 1)` putting `1` in the `(0, 0)` corner and `W` in the bottom-right block. -/
def embedSucc {N : ℕ} (W : SUN N) : SUN (N + 1) :=
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun i j =>
      Fin.cases
        (Fin.cases 1 (fun _ => 0) j)
        (fun i' => Fin.cases 0 (fun j' => W.1 i' j') j)
        i
  ⟨M, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simp [M]
      · intro j'; simp [M, Ne.symm (Fin.succ_ne_zero j')]
      · intro i'; simp [M, Fin.succ_ne_zero i']
      · intro i' j'
        have h := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => X j' i') (sun_mul_conjTranspose W)
        simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm] using h
    · have hdet : M.det = W.1.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have h0 : (∑ x : Fin N, (-1 : ℂ) ^ (x.succ : ℕ) * M 0 x.succ *
            (M.submatrix Fin.succ x.succ.succAbove).det) = 0 :=
          Finset.sum_eq_zero (fun x _ => by simp [M])
        rw [h0, add_zero]
        have hsub : M.submatrix Fin.succ (0 : Fin (N + 1)).succAbove = W.1 := by
          ext i' j'
          change M i'.succ ((0 : Fin (N + 1)).succAbove j') = W.1 i' j'
          rw [Fin.succAbove_zero]
          rfl
        change (-1 : ℂ) ^ (0 : ℕ) * M 0 0 * (M.submatrix Fin.succ (0 : Fin (N + 1)).succAbove).det = W.1.det
        rw [hsub]
        simp [M]
      rw [hdet]
      exact (Matrix.mem_specialUnitaryGroup_iff.mp W.2).2⟩

lemma embedSucc_continuous {N : ℕ} : Continuous (embedSucc (N := N)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  refine Fin.cases ?_ ?_ j <;> refine Fin.cases ?_ ?_ i
  · exact continuous_const
  · intro _; exact continuous_const
  · intro _; exact continuous_const
  · intro i' j'
    exact (continuous_apply j').comp
      ((continuous_apply i').comp (continuous_subtypeVal : Continuous (fun W : SUN N => W.1)))

lemma embedSucc_one {N : ℕ} : embedSucc (1 : SUN N) = 1 := by
  apply Subtype.ext
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [embedSucc, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

/-- Continuous path joining `1` to `diag(e^{i θ}, e^{-i θ}, 1, ..., 1)` in `SU(N)` (`N ≥ 2`). -/
lemma joined_one_diagPhase {N : ℕ} [NeZero N] (k : Fin N) (hk : k ≠ 0) (θ : ℝ) :
    let q : SU2Quat := ⟨⟨Real.cos θ, Real.sin θ, 0, 0⟩, by
      rw [mem_su2Quat_iff_normSq, Quaternion.normSq_def']
      nlinarith [Real.cos_sq_add_sin_sq θ]⟩
    Joined (1 : SUN N) (embedSU2Quat k hk q) :=
  joined_one_embedSU2Quat k hk _

/-- Every `U ∈ SU(N)` is joined to `1` by a continuous path in `SU(N)` (for all `N : ℕ`),
proved by induction on `N` using elementary `SU(2)` Givens rotations! -/
theorem sun_joined_one : ∀ (N : ℕ) (U : SUN N), Joined (1 : SUN N) U
  | 0, U => by
    have : U = 1 := Subtype.ext (by ext i; exact i.elim0)
    rw [this]
  | 1, U => by
    have hdet : U.1 0 0 = 1 := by
      have h := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
      simpa [Matrix.det_fin_one] using h
    have : U = 1 := Subtype.ext (by
      ext i j; fin_cases i; fin_cases j; simpa [Matrix.one_apply] using hdet)
    rw [this]
  | N + 2, U => by
    -- Step 1: By multiplying on the left by a product of `SU(2)` Givens rotations (each joined to `1`),
    -- zero out entries `(m, 0)` of the first column for all `m = 1, ..., N + 1`.
    have hzero : ∀ (m : ℕ), m ≤ N + 1 →
        ∃ V : SUN (N + 2), Joined (1 : SUN (N + 2)) V ∧
          ∀ j : Fin (N + 2), 0 < j.val → j.val ≤ m → (V * U).1 j 0 = 0 := by
      intro m hm
      induction m with
      | zero =>
        exact ⟨1, Joined.refl 1, fun j h1 h2 => by omega⟩
      | succ m ih =>
        obtain ⟨V, hV_join, hV_zero⟩ := ih (by omega)
        let k : Fin (N + 2) := ⟨m + 1, by omega⟩
        have hk : k ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k] at this
        let W := V * U
        let a : ℂ := W.1 0 0
        let b : ℂ := W.1 k 0
        let r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
        by_cases hr : r = 0
        · have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 := by
            have := Real.sq_sqrt (by positivity : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2)
            change r ^ 2 = _ at this
            rw [hr] at this; linarith
          have hb : b = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a‖, norm_nonneg b])
          refine ⟨V, hV_join, fun j h1 h2 => ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact hb
          · have : j.val ≤ m := by
              have : j.val ≠ m + 1 := fun he => hjk (Fin.ext he)
              omega
            exact hV_zero j h1 this
        · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
          have hnorm_q : (a.re / r) ^ 2 + (-a.im / r) ^ 2 + (b.re / r) ^ 2 + (-b.im / r) ^ 2 = 1 := by
            have hsq : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 :=
              Real.sq_sqrt (by positivity)
            have ha_sq : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            have hb_sq : b.re ^ 2 + b.im ^ 2 = ‖b‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            field_simp [hr_pos.ne']
            linarith
          let q : SU2Quat := ⟨⟨a.re / r, -a.im / r, b.re / r, -b.im / r⟩, by
            rw [mem_su2Quat_iff_normSq, Quaternion.normSq_def']; exact hnorm_q⟩
          let R : SUN (N + 2) := embedSU2Quat k hk q
          have hR_join : Joined (1 : SUN (N + 2)) R := joined_one_embedSU2Quat k hk q
          have hRV_join : Joined (1 : SUN (N + 2)) (R * V) := by
            have hmul := hR_join.mul hV_join
            simpa using hmul
          refine ⟨R * V, hRV_join, fun j h1 h2 => ?_⟩
          have hassoc : (R * V * U).1 = R.1 * W.1 := by
            rw [mul_assoc]
            rfl
          rw [hassoc, Matrix.mul_apply]
          have hrow_k : R.1 k 0 = -star (⟨b.re / r, -b.im / r⟩ : ℂ) := by
            have hk' : k ≠ 0 := hk
            simp [R, embedSU2Quat, embed2x2, su2QuatToSU2, hk', q]
          have hrow_k' : R.1 k k = star (⟨a.re / r, -a.im / r⟩ : ℂ) := by
            have hk' : k ≠ 0 := hk
            simp [R, embedSU2Quat, embed2x2, su2QuatToSU2, hk', q]
          by_cases hjk : j = k
          · subst hjk
            have hs : ∑ l : Fin (N + 2), R.1 k l * W.1 l 0 =
                ∑ l ∈ ({0, k} : Finset (Fin (N + 2))), R.1 k l * W.1 l 0 := by
              refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
              intro l _ hl
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
              have hlk_zero : R.1 k l = 0 := by
                simp [R, embedSU2Quat, embed2x2, hk, hl.1, hl.2, Ne.symm hl.2]
              rw [hlk_zero, zero_mul]
            rw [hs, Finset.sum_pair hk.symm, hrow_k, hrow_k']
            apply Complex.ext <;>
              simp [a, b, RCLike.star_def, Complex.mul_re, Complex.mul_im] <;> ring
          · have hj_le : j.val ≤ m := by
              have : j.val ≠ m + 1 := fun he => hjk (Fin.ext he)
              omega
            have hj0 : j ≠ 0 := by intro h; subst h; simp at h1
            have hsingle : ∑ l : Fin (N + 2), R.1 j l * W.1 l 0 = R.1 j j * W.1 j 0 := by
              refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h)
              intro l _ hlj
              have hjl : R.1 j l = 0 := by
                simp [R, embedSU2Quat, embed2x2, hj0, hjk, Ne.symm hlj]
              rw [hjl, zero_mul]
            rw [hsingle, hV_zero j h1 hj_le, mul_zero]
    obtain ⟨V, hV_join, hV_zero⟩ := hzero (N + 1) le_rfl
    let W := V * U
    have hW_col : ∀ j : Fin (N + 2), j ≠ 0 → W.1 j 0 = 0 := fun j hj =>
      hV_zero j (Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))) (by omega)
    -- Step 2: First entry `w = W 0 0` has unit norm, so multiply on left by `diag(star w, w, 1, ..., 1)`.
    let k1 : Fin (N + 2) := ⟨1, by omega⟩
    have hk1 : k1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k1] at this
    let w : ℂ := W.1 0 0
    have hw_norm : ‖w‖ = 1 := by
      have hcol := congrArg (fun M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ => (M 0 0).re)
        (sun_conjTranspose_mul W)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum] at hcol
      rw [Finset.sum_eq_single 0] at hcol
      · rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq] at hcol
        nlinarith [norm_nonneg w]
      · intro l _ hl
        rw [hW_col l hl]; simp
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hq_norm : w.re ^ 2 + (-w.im) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := by
      have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq w
        rw [hw_norm, one_pow, Complex.normSq_apply] at this
        linarith
      nlinarith
    let qPhase : SU2Quat := ⟨⟨w.re, -w.im, 0, 0⟩, by
      rw [mem_su2Quat_iff_normSq, Quaternion.normSq_def']; exact hq_norm⟩
    let D : SUN (N + 2) := embedSU2Quat k1 hk1 qPhase
    have hD_join : Joined (1 : SUN (N + 2)) D := joined_one_embedSU2Quat k1 hk1 qPhase
    let Z : SUN (N + 2) := D * W
    have hZ_00 : Z.1 0 0 = 1 := by
      change (D.1 * W.1) 0 0 = 1
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · have hD00 : D.1 0 0 = star w := by
          apply Complex.ext <;> simp [D, embedSU2Quat, embed2x2, su2QuatToSU2, qPhase]
        rw [hD00, RCLike.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, hw_norm]
        simp
      · intro l _ hl
        rw [hW_col l hl, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hZ_col : ∀ j : Fin (N + 2), j ≠ 0 → Z.1 j 0 = 0 := by
      intro j hj
      change (D.1 * W.1) j 0 = 0
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · have hDj0 : D.1 j 0 = 0 := by
          simp [D, embedSU2Quat, embed2x2, su2QuatToSU2, qPhase, hj, Ne.symm hk1]
          intro _; rfl
        rw [hDj0, zero_mul]
      · intro l _ hl
        rw [hW_col l hl, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 0) h
    -- Since Z is unitary and first column is e_0, first row is e_0^T!
    have hZ_row : ∀ j : Fin (N + 2), j ≠ 0 → Z.1 0 j = 0 := by
      intro j hj
      have h00 := sun_row_norm_sq_eq_one Z 0
      have hle : ‖Z.1 0 0‖ ^ 2 + ‖Z.1 0 j‖ ^ 2 ≤ ∑ l : Fin (N + 2), ‖Z.1 0 l‖ ^ 2 := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg
          (s := ({0, j} : Finset (Fin (N + 2)))) (t := Finset.univ)
          (Finset.subset_univ _) (fun l _ _ => sq_nonneg ‖Z.1 0 l‖)
        rwa [Finset.sum_pair hj.symm] at hsub
      rw [h00, hZ_00, norm_one, one_pow] at hle
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Z.1 0 j)])
    -- Extract bottom-right block Z' ∈ SU(N + 1)
    let Z'M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := fun i j => Z.1 i.succ j.succ
    have hZ_eq_embed : Z.1 =
        (fun i j =>
          Fin.cases
            (Fin.cases 1 (fun _ => 0) j)
            (fun i' => Fin.cases 0 (fun j' => Z'M i' j') j)
            i) := by
      ext i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · exact hZ_00
      · intro j'; exact hZ_row j'.succ (Fin.succ_ne_zero j')
      · intro i'; exact hZ_col i'.succ (Fin.succ_ne_zero i')
      · intro i' j'; rfl
    let Z' : SUN (N + 1) := ⟨Z'M, by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        ext i' j'
        have h := congrArg (fun M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ => M i'.succ j'.succ)
          (sun_mul_conjTranspose Z)
        rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
        simp only [Matrix.conjTranspose_apply, hZ_col i'.succ (Fin.succ_ne_zero i'),
          zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at h
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply, RCLike.star_def]
        exact h
      · have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp Z.2).2
        let M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
          fun i j =>
            Fin.cases
              (Fin.cases 1 (fun _ => 0) j)
              (fun i' => Fin.cases 0 (fun j' => Z'M i' j') j)
              i
        have hZM : Z.1 = M := hZ_eq_embed
        have hMdet : M.det = Z'M.det := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have h0 : (∑ x : Fin (N + 1), (-1 : ℂ) ^ (x.succ : ℕ) * M 0 x.succ *
              (M.submatrix Fin.succ x.succ.succAbove).det) = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp [M])
          rw [h0, add_zero]
          have hsub : M.submatrix Fin.succ (0 : Fin (N + 2)).succAbove = Z'M := by
            ext i' j'
            change M i'.succ ((0 : Fin (N + 2)).succAbove j') = Z'M i' j'
            rw [Fin.succAbove_zero]
            rfl
          change (-1 : ℂ) ^ (0 : ℕ) * M 0 0 * (M.submatrix Fin.succ (0 : Fin (N + 2)).succAbove).det = Z'M.det
          rw [hsub]
          simp [M]
        rw [← hMdet, ← hZM]
        exact hdet⟩
    have hZ_eq : Z = embedSucc Z' := Subtype.ext hZ_eq_embed
    have hZ'_join : Joined (1 : SUN (N + 1)) Z' := sun_joined_one (N + 1) Z'
    have hZ_join : Joined (1 : SUN (N + 2)) Z := by
      rw [hZ_eq]
      simpa [embedSucc_one] using hZ'_join.map embedSucc_continuous
    -- Combine: U = (D * V)⁻¹ * Z is joined to 1!
    have hDV_join : Joined (1 : SUN (N + 2)) (D * V) := by
      simpa using hD_join.mul hV_join
    have hU_eq : U = (D * V)⁻¹ * Z := by
      simp [Z, W, mul_assoc]
    have hDV_inv_join : Joined (1 : SUN (N + 2)) (D * V)⁻¹ := by
      have hcont : Continuous (fun g : SUN (N + 2) => g⁻¹) :=
        Continuous.subtype_mk (continuous_star.comp continuous_subtypeVal) _
      simpa using hDV_join.map hcont
    rw [hU_eq]
    simpa using hDV_inv_join.mul hZ_join

instance instIsTopologicalGroupSUN (N : ℕ) : IsTopologicalGroup (SUN N) where
  continuous_mul :=
    Continuous.subtype_mk
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))
      _
  continuous_inv :=
    Continuous.subtype_mk (continuous_star.comp continuous_subtypeVal) _

instance instSecondCountableSUN (N : ℕ) : SecondCountableTopology (SUN N) := by
  let f : SUN N → (Fin N → Fin N → ℂ) := fun g => g.1
  have hind : Topology.IsInducing f := Topology.IsInducing.subtypeVal
  exact hind.secondCountableTopology

noncomputable instance instPathConnectedSUN (N : ℕ) : PathConnectedSpace (SUN N) :=
  ⟨⟨1⟩, fun x y => (sun_joined_one N x).symm.trans (sun_joined_one N y)⟩

instance instConnectedSUN (N : ℕ) : ConnectedSpace (SUN N) :=
  PathConnectedSpace.connectedSpace

noncomputable instance instMeasurableSUN (N : ℕ) : MeasurableSpace (SUN N) := borel (SUN N)
noncomputable instance instBorelSUN (N : ℕ) : BorelSpace (SUN N) := ⟨rfl⟩

/-- Non-abelian witness pair in `SU(N)` for all `N ≥ 2` via embedded Pauli matrices. -/
theorem sun_nonAbelian (N : ℕ) (hN : 2 ≤ N) :
    ∃ g h : SUN N, g * h ≠ h * g := by
  have : NeZero N := ⟨by omega⟩
  let k : Fin N := ⟨1, by omega⟩
  have hk : k ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k] at this
  let g := embedSU2Quat k hk quatI
  let h := embedSU2Quat k hk quatJ
  refine ⟨g, h, fun heq => ?_⟩
  have hent := congrArg (fun X : SUN N => (X.1 0 k).im) heq
  change ((embed2x2 k (su2QuatToSU2 quatI).1 * embed2x2 k (su2QuatToSU2 quatJ).1) 0 k).im =
    ((embed2x2 k (su2QuatToSU2 quatJ).1 * embed2x2 k (su2QuatToSU2 quatI).1) 0 k).im at hent
  rw [embed2x2_mul k hk, embed2x2_mul k hk] at hent
  have h1 : (embed2x2 k ((su2QuatToSU2 quatI).1 * (su2QuatToSU2 quatJ).1) 0 k).im = 1 := by
    change (((su2QuatToSU2 quatI).1 * (su2QuatToSU2 quatJ).1) 0 1).im = 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [su2QuatToSU2, quatI, quatJ, RCLike.star_def]
  have h2 : (embed2x2 k ((su2QuatToSU2 quatJ).1 * (su2QuatToSU2 quatI).1) 0 k).im = -1 := by
    change (((su2QuatToSU2 quatJ).1 * (su2QuatToSU2 quatI).1) 0 1).im = -1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [su2QuatToSU2, quatI, quatJ, RCLike.star_def]
  linarith

/-- Non-trivial trace witness `diag(-1, -1, 1, ..., 1) ∈ SU(N)` with `plaqTraceSUN < 1`. -/
theorem sun_nontriv_trace (N : ℕ) (hN : 2 ≤ N) :
    ∃ g : SUN N, plaqTraceSUN N g < 1 := by
  have : NeZero N := ⟨by omega⟩
  let k : Fin N := ⟨1, by omega⟩
  have hk : k ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k] at this
  let g := embedSU2Quat k hk quatNegOne
  refine ⟨g, ?_⟩
  have hpos : (0 : ℝ) < (N : ℝ) := by positivity
  unfold plaqTraceSUN
  have htr : (Matrix.trace g.1).re = (N : ℝ) - 4 := by
    have hdiag : ∀ i : Fin N, (g.1 i i).re = if i = 0 ∨ i = k then -1 else 1 := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; simp [g, embedSU2Quat, embed2x2, su2QuatToSU2, quatNegOne]
      · by_cases hik : i = k
        · subst hik; simp [g, embedSU2Quat, embed2x2, su2QuatToSU2, quatNegOne, hk]
        · simp [g, embedSU2Quat, embed2x2, hi0, hik]
    calc (Matrix.trace g.1).re
        = ∑ i : Fin N, (g.1 i i).re := by simp [Matrix.trace, Matrix.diag, Complex.re_sum]
      _ = ∑ i : Fin N, (1 + (if i = 0 ∨ i = k then (-2 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hdiag i]; split_ifs <;> norm_num
      _ = (N : ℝ) + ∑ i : Fin N, (if i = 0 ∨ i = k then (-2 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib]; simp
      _ = (N : ℝ) + (-4) := by
          congr 1
          have hs : ∑ i : Fin N, (if i = 0 ∨ i = k then (-2 : ℝ) else 0) =
              ∑ i ∈ ({0, k} : Finset (Fin N)), (if i = 0 ∨ i = k then (-2 : ℝ) else 0) := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2]
          rw [hs, Finset.sum_pair hk.symm]
          norm_num
      _ = (N : ℝ) - 4 := by ring
  rw [htr]
  rw [div_mul_eq_mul_div, one_mul, div_lt_one hpos]
  linarith

/-- Full, concrete, `0`-`sorry` `FaithfulCompactSimpleLieRealization (.SU N hN)`
for **ALL** `N ≥ 2` on `Matrix.specialUnitaryGroup (Fin N) ℂ`! -/
noncomputable def faithfulSUNRealization (N : ℕ) (hN : 2 ≤ N) :
    FaithfulCompactSimpleLieRealization (.SU N hN) where
  Carrier := SUN N
  nonAbelian := sun_nonAbelian N hN
  plaqTrace := plaqTraceSUN N
  plaqTrace_continuous := plaqTraceSUN_continuous N
  plaqTrace_one := plaqTraceSUN_one N hN
  plaqTrace_eq_one_iff := plaqTraceSUN_eq_one_iff N hN
  plaqTrace_abs_le_one := plaqTraceSUN_abs_le_one N hN
  plaqTrace_conj := plaqTraceSUN_conj N
  plaqTrace_inv := plaqTraceSUN_inv N
  lieDim := N ^ 2 - 1
  hlieDim := rfl
  dualCoxeter := (N : ℝ)
  hdualCoxeter := rfl
  h_nontriv_trace := sun_nontriv_trace N hN
  h_pos_def := ⟨2 * N * N, sunGramMap N, sunGramMap_continuous N, sun_plaqTrace_pos_def N hN⟩

/-! ## Part 2: Literal `MeasureTheory.integral` Dobrushin-to-`HardenedCrossoverBridgeData` -/

/-- Plaquette observable `Op p U = R.plaqTrace (plaqHolonomy L U p)`. -/
def plaqObs {G : CompactSimpleGroup} (R : FaithfulCompactSimpleLieRealization G)
    (L : ℕ) (p : Plaq4D L) (U : Config4D L R.Carrier) : ℝ :=
  R.plaqTrace (plaqHolonomy L U p)

lemma continuous_plaqObs {G : CompactSimpleGroup} (R : FaithfulCompactSimpleLieRealization G)
    (L : ℕ) (p : Plaq4D L) :
    Continuous (plaqObs R L p) := by
  unfold plaqObs plaqHolonomy
  refine R.plaqTrace_continuous.comp ?_
  have h1 : Continuous (fun U : Config4D L R.Carrier => U (p.1, p.2.1.1)) :=
    continuous_apply _
  have h2 : Continuous (fun U : Config4D L R.Carrier => U (shiftSite L p.1 p.2.1.1, p.2.1.2)) :=
    continuous_apply _
  have h3 : Continuous (fun U : Config4D L R.Carrier => (U (shiftSite L p.1 p.2.1.2, p.2.1.1))⁻¹) :=
    (continuous_apply _).inv
  have h4 : Continuous (fun U : Config4D L R.Carrier => (U (p.1, p.2.1.2))⁻¹) :=
    (continuous_apply _).inv
  exact ((h1.mul h2).mul h3).mul h4

lemma abs_plaqObs_le_one {G : CompactSimpleGroup} (R : FaithfulCompactSimpleLieRealization G)
    (L : ℕ) (p : Plaq4D L) (U : Config4D L R.Carrier) :
    |plaqObs R L p U| ≤ 1 :=
  R.plaqTrace_abs_le_one _

/-- Exact single-link oscillation bound on any elementary plaquette observable. -/
lemma plaqObs_osc_le_two {G : CompactSimpleGroup} (R : FaithfulCompactSimpleLieRealization G)
    (L : ℕ) (p : Plaq4D L) (U U' : Config4D L R.Carrier) :
    |plaqObs R L p U - plaqObs R L p U'| ≤ 2 := by
  have h1 := abs_plaqObs_le_one R L p U
  have h2 := abs_plaqObs_le_one R L p U'
  have hsub := abs_sub (plaqObs R L p U) (plaqObs R L p U')
  linarith

/-- Unconditional normalization: `wilsonExpectation R L β (fun _ => c) = c`. -/
theorem wilsonExpectation_const {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β c : ℝ) :
    wilsonExpectation R L β (fun _ => c) = c := by
  unfold wilsonExpectation wilsonPartitionFn
  have hZ : 0 < wilsonPartitionFn R L β := wilsonPartitionFn_pos R L β
  have hpull : (∫ U, c * Real.exp (-wilsonAction4D R L β U) ∂(latticeHaarMeasure R L)) =
      c * ∫ U, Real.exp (-wilsonAction4D R L β U) ∂(latticeHaarMeasure R L) :=
    integral_const_mul c _
  rw [hpull]
  exact mul_div_cancel_right₀ c hZ.ne'

/-- Unconditional linearity (subtraction) of the literal bare Wilson expectation. -/
theorem wilsonExpectation_sub {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F H : Config4D L R.Carrier → ℝ} (hF : Continuous F) (hH : Continuous H) :
    wilsonExpectation R L β (fun U => F U - H U) =
      wilsonExpectation R L β F - wilsonExpectation R L β H := by
  unfold wilsonExpectation
  have hw : Continuous (fun U : Config4D L R.Carrier => Real.exp (-wilsonAction4D R L β U)) :=
    Real.continuous_exp.comp (continuous_wilsonAction4D R L β).neg
  have hFi : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L) :=
    (hF.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHi : Integrable (fun U => H U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L) :=
    (hH.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrew : (fun U => (F U - H U) * Real.exp (-wilsonAction4D R L β U)) =
      (fun U => F U * Real.exp (-wilsonAction4D R L β U) - H U * Real.exp (-wilsonAction4D R L β U)) := by
    funext U; ring
  rw [hrew, integral_sub hFi hHi, sub_div]

/-- Unconditional linearity (scalar multiplication) of the literal bare Wilson expectation. -/
theorem wilsonExpectation_const_mul {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β c : ℝ)
    (F : Config4D L R.Carrier → ℝ) :
    wilsonExpectation R L β (fun U => c * F U) = c * wilsonExpectation R L β F := by
  unfold wilsonExpectation
  have hrew : (fun U => c * F U * Real.exp (-wilsonAction4D R L β U)) =
      (fun U => c * (F U * Real.exp (-wilsonAction4D R L β U))) := by
    funext U; ring
  rw [hrew, integral_const_mul, mul_div_assoc]

/-- Unconditional exact centered covariance identity for literal `wilsonExpectation`. -/
theorem wilsonExpectation_cov_centered {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F H : Config4D L R.Carrier → ℝ} (hF : Continuous F) (hH : Continuous H) :
    wilsonExpectation R L β (fun U => F U * H U) -
        wilsonExpectation R L β F * wilsonExpectation R L β H =
      wilsonExpectation R L β (fun U => (F U - wilsonExpectation R L β F) * H U) := by
  have hrew : (fun U => (F U - wilsonExpectation R L β F) * H U) =
      (fun U => F U * H U - wilsonExpectation R L β F * H U) := by
    funext U; ring
  rw [hrew, wilsonExpectation_sub R L β (F := fun U => F U * H U)
      (H := fun U => wilsonExpectation R L β F * H U)
      (hF.mul hH) (continuous_const.mul hH),
    wilsonExpectation_const_mul]

/-- The 4 links belonging to an elementary plaquette `p = (x, (μ, ν))`. -/
def plaqLinks (L : ℕ) (p : Plaq4D L) : Finset (Link4D L) :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  {(x, μ), (shiftSite L x μ, ν), (shiftSite L x ν, μ), (x, ν)}

/-- Triangle inequality for the 1D periodic Lee distance `zmodDist L`. -/
lemma zmodDist_triangle (L : ℕ) [NeZero L] (a b c : ZMod L) :
    zmodDist L a c ≤ zmodDist L a b + zmodDist L b c := by
  unfold zmodDist
  have hval_add : ∀ x y : ZMod L, (x + y).val ≤ x.val + y.val := by
    intro x y
    rw [ZMod.val_add]
    exact Nat.mod_le _ _
  have h1 : (a - c).val ≤ (a - b).val + (b - c).val := by
    simpa [sub_add_sub_cancel] using hval_add (a - b) (b - c)
  have h2 : (c - a).val ≤ (c - b).val + (b - a).val := by
    simpa [sub_add_sub_cancel] using hval_add (c - b) (b - a)
  have h_sub_bound : ∀ u v : ZMod L,
      min (u - v).val (v - u).val ≤ u.val + v.val := by
    intro u v
    by_cases hle : v.val ≤ u.val
    · have hcast : ((u.val - v.val : ℕ) : ZMod L) = u - v := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hlt : u.val - v.val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt u)
      have hval : (u - v).val = u.val - v.val := by
        rw [← hcast, ZMod.val_natCast_of_lt hlt]
      exact (Nat.min_le_left _ _).trans (by omega)
    · have hle' : u.val ≤ v.val := Nat.le_of_not_le hle
      have hcast : ((v.val - u.val : ℕ) : ZMod L) = v - u := by
        rw [Nat.cast_sub hle', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hlt : v.val - u.val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt v)
      have hval : (v - u).val = v.val - u.val := by
        rw [← hcast, ZMod.val_natCast_of_lt hlt]
      exact (Nat.min_le_right _ _).trans (by omega)
  have h3 : min (a - c).val (c - a).val ≤ (a - b).val + (c - b).val := by
    have h := h_sub_bound (a - b) (c - b)
    rwa [show (a - b) - (c - b) = a - c by ring,
         show (c - b) - (a - b) = c - a by ring] at h
  have h4 : min (a - c).val (c - a).val ≤ (b - a).val + (b - c).val := by
    have h := h_sub_bound (b - c) (b - a)
    rw [show (b - c) - (b - a) = a - c by ring,
        show (b - a) - (b - c) = c - a by ring] at h
    omega
  omega

/-- Triangle inequality for the 4D periodic torus `ℓ¹` distance `torusDist4 L`. -/
lemma torusDist4_triangle (L : ℕ) [NeZero L] (x y z : Site4D L) :
    torusDist4 L x z ≤ torusDist4 L x y + torusDist4 L y z := by
  unfold torusDist4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun μ _ => ?_)
  exact_mod_cast zmodDist_triangle L (x μ) (y μ) (z μ)

lemma torusDist4_nonneg (L : ℕ) [NeZero L] (x y : Site4D L) :
    0 ≤ torusDist4 L x y :=
  Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma torusDist4_self (L : ℕ) [NeZero L] (x : Site4D L) :
    torusDist4 L x x = 0 := by
  simp [torusDist4, zmodDist]

lemma torusDist4_shiftSite_le_one (L : ℕ) [NeZero L] (x : Site4D L) (μ : Fin 4) :
    torusDist4 L x (shiftSite L x μ) ≤ 1 := by
  unfold torusDist4
  rw [Finset.sum_eq_single μ]
  · simp only [shiftSite, ↓reduceIte, zmodDist]
    have hle : (x μ - (x μ + 1)).val ⊓ (x μ + 1 - x μ).val ≤ (1 : ZMod L).val := by
      have : x μ + 1 - x μ = 1 := by ring
      rw [this]
      exact Nat.min_le_right _ _
    have h1 : (1 : ZMod L).val ≤ 1 := by
      have hcast : (1 : ZMod L) = ((1 : ℕ) : ZMod L) := by simp
      rw [hcast, ZMod.val_natCast]
      exact Nat.mod_le 1 L
    exact_mod_cast hle.trans h1
  · intro ν _ hν
    simp [shiftSite, hν, zmodDist]
  · intro h; exact absurd (Finset.mem_univ μ) h

lemma torusDist4_plaqLink_le_one (L : ℕ) [NeZero L] (p : Plaq4D L)
    {e : Link4D L} (he : e ∈ plaqLinks L p) :
    torusDist4 L p.1 e.1 ≤ 1 := by
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · rw [torusDist4_self]; norm_num
  · exact torusDist4_shiftSite_le_one L p.1 p.2.1.1
  · exact torusDist4_shiftSite_le_one L p.1 p.2.1.2
  · rw [torusDist4_self]; norm_num

lemma torusDist4_symm (L : ℕ) [NeZero L] (x y : Site4D L) :
    torusDist4 L x y = torusDist4 L y x := by
  unfold torusDist4 zmodDist
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [Nat.min_comm]

lemma torusDist4_le_linkDist_add_two (L : ℕ) [NeZero L] (p q : Plaq4D L)
    {e₁ e₂ : Link4D L} (he₁ : e₁ ∈ plaqLinks L p) (he₂ : e₂ ∈ plaqLinks L q) :
    torusDist4 L p.1 q.1 ≤ torusDist4 L e₁.1 e₂.1 + 2 := by
  have h1 := torusDist4_plaqLink_le_one L p he₁
  have h2 := torusDist4_plaqLink_le_one L q he₂
  rw [torusDist4_symm L q.1 e₂.1] at h2
  have ht1 := torusDist4_triangle L p.1 e₁.1 q.1
  have ht2 := torusDist4_triangle L e₁.1 e₂.1 q.1
  linarith

/-- Recursive matrix power `C^k` of a Dobrushin interdependence matrix on `Link4D L`. -/
noncomputable def dobrushinPow {L : ℕ} [NeZero L] (C : Link4D L → Link4D L → ℝ) :
    ℕ → Link4D L → Link4D L → ℝ
  | 0, e₁, e₂ => if e₁ = e₂ then 1 else 0
  | k + 1, e₁, e₂ => ∑ e : Link4D L, C e₁ e * dobrushinPow C k e e₂

lemma dobrushinPow_nonneg {L : ℕ} [NeZero L] {C : Link4D L → Link4D L → ℝ}
    (hC : ∀ e₁ e₂, 0 ≤ C e₁ e₂) :
    ∀ k e₁ e₂, 0 ≤ dobrushinPow C k e₁ e₂
  | 0, e₁, e₂ => by unfold dobrushinPow; split_ifs <;> norm_num
  | k + 1, e₁, e₂ =>
    Finset.sum_nonneg (fun e _ => mul_nonneg (hC e₁ e) (dobrushinPow_nonneg hC k e e₂))

lemma dobrushinPow_row_sum_le {L : ℕ} [NeZero L] {C : Link4D L → Link4D L → ℝ} {α : ℝ}
    (hC : ∀ e₁ e₂, 0 ≤ C e₁ e₂) (hα : 0 ≤ α)
    (hrow : ∀ e₁, ∑ e₂ : Link4D L, C e₁ e₂ ≤ α) :
    ∀ k e₁, ∑ e₂ : Link4D L, dobrushinPow C k e₁ e₂ ≤ α ^ k
  | 0, e₁ => by simp [dobrushinPow]
  | k + 1, e₁ => by
    unfold dobrushinPow
    rw [Finset.sum_comm]
    calc ∑ e : Link4D L, ∑ e₂ : Link4D L, C e₁ e * dobrushinPow C k e e₂
        = ∑ e : Link4D L, C e₁ e * ∑ e₂ : Link4D L, dobrushinPow C k e e₂ := by
          refine Finset.sum_congr rfl (fun e _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ e : Link4D L, C e₁ e * α ^ k :=
          Finset.sum_le_sum (fun e _ =>
            mul_le_mul_of_nonneg_left (dobrushinPow_row_sum_le hC hα hrow k e) (hC e₁ e))
      _ = (∑ e : Link4D L, C e₁ e) * α ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ α * α ^ k := mul_le_mul_of_nonneg_right (hrow e₁) (pow_nonneg hα k)
      _ = α ^ (k + 1) := by ring

lemma dobrushinPow_le_pow {L : ℕ} [NeZero L] {C : Link4D L → Link4D L → ℝ} {α : ℝ}
    (hC : ∀ e₁ e₂, 0 ≤ C e₁ e₂) (hα : 0 ≤ α)
    (hrow : ∀ e₁, ∑ e₂ : Link4D L, C e₁ e₂ ≤ α)
    (k : ℕ) (e₁ e₂ : Link4D L) :
    dobrushinPow C k e₁ e₂ ≤ α ^ k :=
  (Finset.single_le_sum (fun e _ => dobrushinPow_nonneg hC k e₁ e) (Finset.mem_univ e₂)).trans
    (dobrushinPow_row_sum_le hC hα hrow k e₁)

/-- Finite-range light-cone vanishing: if `C e₁ e₂ = 0` for `torusDist4 e₁.1 e₂.1 > r`,
then `(C^k)_{e₁, e₂} = 0` whenever `torusDist4 e₁.1 e₂.1 > k * r`. -/
lemma dobrushinPow_eq_zero_of_dist_gt {L : ℕ} [NeZero L]
    {C : Link4D L → Link4D L → ℝ} {r : ℝ}
    (hrange : ∀ e₁ e₂, r < torusDist4 L e₁.1 e₂.1 → C e₁ e₂ = 0) :
    ∀ (k : ℕ) (e₁ e₂ : Link4D L), (k : ℝ) * r < torusDist4 L e₁.1 e₂.1 →
      dobrushinPow C k e₁ e₂ = 0 := by
  intro k
  induction k with
  | zero =>
    intro e₁ e₂ hgt
    unfold dobrushinPow
    have hne : e₁ ≠ e₂ := by
      intro he; subst he
      simp [torusDist4_self] at hgt
    simp [hne]
  | succ k ih =>
    intro e₁ e₂ hgt
    unfold dobrushinPow
    refine Finset.sum_eq_zero (fun e _ => ?_)
    by_cases h1 : r < torusDist4 L e₁.1 e.1
    · rw [hrange e₁ e h1, zero_mul]
    · push Not at h1
      have h2 : (k : ℝ) * r < torusDist4 L e.1 e₂.1 := by
        have ht := torusDist4_triangle L e₁.1 e.1 e₂.1
        push_cast at hgt
        linarith
      rw [ih e e₂ h2, mul_zero]

/-- Exact Dobrushin Neumann-series exponential decay bound:
`∑' k, (C^k)_{e₁, e₂} ≤ (1 / (1 - α)) * exp(-(-log α / r) * torusDist4 e₁.1 e₂.1)`. -/
theorem dobrushin_neumann_exp_decay {L : ℕ} [NeZero L]
    {C : Link4D L → Link4D L → ℝ} {α r : ℝ}
    (hC : ∀ e₁ e₂, 0 ≤ C e₁ e₂)
    (hα_pos : 0 < α) (hα_lt : α < 1) (hr_pos : 0 < r)
    (hrow : ∀ e₁, ∑ e₂ : Link4D L, C e₁ e₂ ≤ α)
    (hrange : ∀ e₁ e₂, r < torusDist4 L e₁.1 e₂.1 → C e₁ e₂ = 0)
    (e₁ e₂ : Link4D L) :
    (∑' k : ℕ, dobrushinPow C k e₁ e₂) ≤
      (1 / (1 - α)) * Real.exp (-(-Real.log α / r) * torusDist4 L e₁.1 e₂.1) := by
  let d : ℝ := torusDist4 L e₁.1 e₂.1
  let K : ℕ := Nat.ceil (d / r)
  have hterm_zero : ∀ k : ℕ, k < K → dobrushinPow C k e₁ e₂ = 0 := by
    intro k hk
    apply dobrushinPow_eq_zero_of_dist_gt hrange k e₁ e₂
    have hlt : (k : ℝ) < d / r := Nat.lt_ceil.mp hk
    exact (lt_div_iff₀ hr_pos).mp hlt
  have hsumm : Summable (fun k : ℕ => dobrushinPow C k e₁ e₂) :=
    Summable.of_nonneg_of_le
      (fun k => dobrushinPow_nonneg hC k e₁ e₂)
      (fun k => dobrushinPow_le_pow hC hα_pos.le hrow k e₁ e₂)
      (summable_geometric_of_lt_one hα_pos.le hα_lt)
  have hshift : (∑' k : ℕ, dobrushinPow C k e₁ e₂) =
      ∑' n : ℕ, dobrushinPow C (n + K) e₁ e₂ := by
    have hsum_add := (hsumm.sum_add_tsum_nat_add K).symm
    rw [hsum_add]
    have hfin : ∑ k ∈ Finset.range K, dobrushinPow C k e₁ e₂ = 0 :=
      Finset.sum_eq_zero (fun k hk => hterm_zero k (Finset.mem_range.mp hk))
    rw [hfin, zero_add]
  have htail_le : (∑' n : ℕ, dobrushinPow C (n + K) e₁ e₂) ≤ α ^ K * (1 - α)⁻¹ := by
    have hgeom : Summable (fun n : ℕ => α ^ K * α ^ n) :=
      (summable_geometric_of_lt_one hα_pos.le hα_lt).mul_left (α ^ K)
    calc (∑' n : ℕ, dobrushinPow C (n + K) e₁ e₂)
        ≤ ∑' n : ℕ, α ^ K * α ^ n :=
          Summable.tsum_le_tsum
            (fun n => by
              have h := dobrushinPow_le_pow hC hα_pos.le hrow (n + K) e₁ e₂
              rwa [pow_add, mul_comm] at h)
            (hsumm.comp_injective (add_left_injective K)) hgeom
      _ = α ^ K * ∑' n : ℕ, α ^ n := tsum_mul_left
      _ = α ^ K * (1 - α)⁻¹ := by rw [tsum_geometric_of_lt_one hα_pos.le hα_lt]
  have hpow_exp : α ^ K ≤ Real.exp (-(-Real.log α / r) * d) := by
    have hK_ge : d / r ≤ (K : ℝ) := Nat.le_ceil (d / r)
    have hlog_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt
    calc α ^ K
        = Real.exp ((K : ℝ) * Real.log α) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hα_pos, mul_comm]
      _ ≤ Real.exp ((d / r) * Real.log α) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hK_ge hlog_neg.le)
      _ = Real.exp (-(-Real.log α / r) * d) := by congr 1; ring
  rw [hshift]
  calc (∑' n : ℕ, dobrushinPow C (n + K) e₁ e₂)
      ≤ α ^ K * (1 - α)⁻¹ := htail_le
    _ = (1 / (1 - α)) * α ^ K := by rw [one_div, mul_comm]
    _ ≤ (1 / (1 - α)) * Real.exp (-(-Real.log α / r) * d) :=
        mul_le_mul_of_nonneg_left hpow_exp (by positivity)

/-- **Goal 2A (Direct geometric-decay Dobrushin → `HardenedCrossoverBridgeData`):**
Given a `FaithfulCompactSimpleLieRealization G`, a UV handoff coupling `3 ≤ β_UV ≤ β_0`,
an `L`-uniform Dobrushin contraction parameter `α_UB ∈ (0, 1)`, and a geometric covariance
decay bound directly on the literal bare lattice `wilsonExpectation`, constructs a genuine
`Nonempty (HardenedCrossoverBridgeData G)`. -/
theorem dobrushin_cluster_to_hardened_crossover
    (G : CompactSimpleGroup)
    (R : FaithfulCompactSimpleLieRealization G)
    (β_UV β_0 : ℝ) (hβ_UV : 3 ≤ β_UV) (hβ_0_ge_UV : β_UV ≤ β_0)
    (L_0 : ℕ) (hL_0 : 1 ≤ L_0)
    (α_UB : ℝ) (hα_UB_pos : 0 < α_UB) (hα_UB_lt : α_UB < 1)
    (C_0 : ℝ) (hC_0 : 0 < C_0)
    (hDobrushin :
      ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
      ∀ (p q : Plaq4D L),
        |wilsonExpectation R.toCompactSimpleLieRealization L β_0
            (fun U => plaqObs R L p U * plaqObs R L q U) -
          wilsonExpectation R.toCompactSimpleLieRealization L β_0 (plaqObs R L p) *
            wilsonExpectation R.toCompactSimpleLieRealization L β_0 (plaqObs R L q)| ≤
          C_0 * α_UB ^ torusDist4 L p.1 q.1) :
    Nonempty (HardenedCrossoverBridgeData G) :=
  ⟨{ R := R
     β_UV := β_UV
     hβ_UV := hβ_UV
     β_0 := β_0
     hβ_0_ge_UV := hβ_0_ge_UV
     L_0 := L_0
     hL_0 := hL_0
     α_UB := α_UB
     hα_UB_pos := hα_UB_pos
     hα_UB_lt := hα_UB_lt
     C_corr := C_0
     hC_corr := hC_0
     m_lat := -Real.log α_UB
     hm_lat := by linarith [Real.log_neg hα_UB_pos hα_UB_lt]
     hBareWilsonCluster := fun L _ hL p q => by
       have heq : α_UB ^ torusDist4 L p.1 q.1 =
           Real.exp (-(-Real.log α_UB) * torusDist4 L p.1 q.1) := by
         rw [Real.rpow_def_of_pos hα_UB_pos]; congr 1; ring
       have h := hDobrushin L hL p q
       rw [heq] at h
       exact h }⟩

/-- **Goal 2B (Finite-range Dobrushin Matrix Neumann Series → `HardenedCrossoverBridgeData`):**
Given a `FaithfulCompactSimpleLieRealization G`, a UV handoff coupling `3 ≤ β_UV ≤ β_0`,
and an `L`-uniform family of finite-range (`r > 0`) Dobrushin interdependence matrices
`C L : Link4D L → Link4D L → ℝ` with uniform contraction `sup_e₁ ∑_e₂ C L e₁ e₂ ≤ α_UB < 1`
bounding the literal `wilsonExpectation` plaquette covariance via the Dobrushin Neumann series
`∑' k, (C L)^k`, produces a genuine `Nonempty (HardenedCrossoverBridgeData G)` with explicit
lattice mass gap `m_lat = -Real.log α_UB / r > 0` and explicit constant
`C_corr = (32 / (1 - α_UB)) * Real.exp (2 * (-Real.log α_UB / r))`. -/
theorem dobrushin_matrix_to_hardened_crossover
    (G : CompactSimpleGroup)
    (R : FaithfulCompactSimpleLieRealization G)
    (β_UV β_0 : ℝ) (hβ_UV : 3 ≤ β_UV) (hβ_0_ge_UV : β_UV ≤ β_0)
    (L_0 : ℕ) (hL_0 : 1 ≤ L_0)
    (α_UB r : ℝ) (hα_UB_pos : 0 < α_UB) (hα_UB_lt : α_UB < 1) (hr_pos : 0 < r)
    (C : (L : ℕ) → [NeZero L] → Link4D L → Link4D L → ℝ)
    (hC_nonneg : ∀ (L : ℕ) [NeZero L] e₁ e₂, 0 ≤ C L e₁ e₂)
    (hC_row : ∀ (L : ℕ) [NeZero L] e₁, ∑ e₂ : Link4D L, C L e₁ e₂ ≤ α_UB)
    (hC_range : ∀ (L : ℕ) [NeZero L] e₁ e₂, r < torusDist4 L e₁.1 e₂.1 → C L e₁ e₂ = 0)
    (hDobrushinCov :
      ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
      ∀ (p q : Plaq4D L),
        |wilsonExpectation R.toCompactSimpleLieRealization L β_0
            (fun U => plaqObs R L p U * plaqObs R L q U) -
          wilsonExpectation R.toCompactSimpleLieRealization L β_0 (plaqObs R L p) *
            wilsonExpectation R.toCompactSimpleLieRealization L β_0 (plaqObs R L q)| ≤
          (1 / 2 : ℝ) * ∑ e₁ ∈ plaqLinks L p, ∑ e₂ ∈ plaqLinks L q,
            (2 * 2 : ℝ) * ∑' k : ℕ, dobrushinPow (C L) k e₁ e₂) :
    Nonempty (HardenedCrossoverBridgeData G) := by
  let m_lat : ℝ := -Real.log α_UB / r
  have hm_lat : 0 < m_lat := div_pos (by linarith [Real.log_neg hα_UB_pos hα_UB_lt]) hr_pos
  let C_corr : ℝ := (32 / (1 - α_UB)) * Real.exp (2 * m_lat)
  have hC_corr : 0 < C_corr := by
    have h1 : 0 < 1 - α_UB := sub_pos.mpr hα_UB_lt
    positivity
  refine ⟨{ R := R
            β_UV := β_UV
            hβ_UV := hβ_UV
            β_0 := β_0
            hβ_0_ge_UV := hβ_0_ge_UV
            L_0 := L_0
            hL_0 := hL_0
            α_UB := α_UB
            hα_UB_pos := hα_UB_pos
            hα_UB_lt := hα_UB_lt
            C_corr := C_corr
            hC_corr := hC_corr
            m_lat := m_lat
            hm_lat := hm_lat
            hBareWilsonCluster := fun L _ hL p q => ?_ }⟩
  have hcard : ∀ s : Plaq4D L, (plaqLinks L s).card ≤ 4 := by
    intro s
    unfold plaqLinks
    calc ({(s.1, s.2.1.1), (shiftSite L s.1 s.2.1.1, s.2.1.2),
            (shiftSite L s.1 s.2.1.2, s.2.1.1), (s.1, s.2.1.2)} : Finset (Link4D L)).card
        ≤ 1 + ({(shiftSite L s.1 s.2.1.1, s.2.1.2),
            (shiftSite L s.1 s.2.1.2, s.2.1.1), (s.1, s.2.1.2)} : Finset (Link4D L)).card := by
          have := Finset.card_insert_le (s.1, s.2.1.1)
            {(shiftSite L s.1 s.2.1.1, s.2.1.2), (shiftSite L s.1 s.2.1.2, s.2.1.1), (s.1, s.2.1.2)}
          omega
      _ ≤ 1 + (1 + ({(shiftSite L s.1 s.2.1.2, s.2.1.1), (s.1, s.2.1.2)} : Finset (Link4D L)).card) := by
          have := Finset.card_insert_le (shiftSite L s.1 s.2.1.1, s.2.1.2)
            {(shiftSite L s.1 s.2.1.2, s.2.1.1), (s.1, s.2.1.2)}
          omega
      _ ≤ 1 + (1 + (1 + 1)) := by
          have := Finset.card_insert_le (shiftSite L s.1 s.2.1.2, s.2.1.1) {(s.1, s.2.1.2)}
          simp at this
          omega
      _ = 4 := by norm_num
  have hterm : ∀ e₁ ∈ plaqLinks L p, ∀ e₂ ∈ plaqLinks L q,
      (2 * 2 : ℝ) * (∑' k : ℕ, dobrushinPow (C L) k e₁ e₂) ≤
        (4 / (1 - α_UB)) * Real.exp (2 * m_lat) * Real.exp (-m_lat * torusDist4 L p.1 q.1) := by
    intro e₁ he₁ e₂ he₂
    have hneu := dobrushin_neumann_exp_decay
      (hC_nonneg L) hα_UB_pos hα_UB_lt hr_pos (hC_row L) (hC_range L) e₁ e₂
    have hdist : torusDist4 L p.1 q.1 - 2 ≤ torusDist4 L e₁.1 e₂.1 := by
      linarith [torusDist4_le_linkDist_add_two L p q he₁ he₂]
    have hexp_le : Real.exp (-m_lat * torusDist4 L e₁.1 e₂.1) ≤
        Real.exp (2 * m_lat) * Real.exp (-m_lat * torusDist4 L p.1 q.1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc (2 * 2 : ℝ) * (∑' k : ℕ, dobrushinPow (C L) k e₁ e₂)
        ≤ 4 * ((1 / (1 - α_UB)) * Real.exp (-m_lat * torusDist4 L e₁.1 e₂.1)) := by
          nlinarith
      _ ≤ 4 * ((1 / (1 - α_UB)) *
            (Real.exp (2 * m_lat) * Real.exp (-m_lat * torusDist4 L p.1 q.1))) := by
          have h1 : 0 < 1 - α_UB := sub_pos.mpr hα_UB_lt
          gcongr
      _ = (4 / (1 - α_UB)) * Real.exp (2 * m_lat) * Real.exp (-m_lat * torusDist4 L p.1 q.1) := by
          ring
  let B : ℝ := (4 / (1 - α_UB)) * Real.exp (2 * m_lat) * Real.exp (-m_lat * torusDist4 L p.1 q.1)
  have hB_nonneg : 0 ≤ B := by
    have h1 : 0 < 1 - α_UB := sub_pos.mpr hα_UB_lt
    positivity
  calc |wilsonExpectation R.toCompactSimpleLieRealization L β_0
          (fun U => plaqObs R L p U * plaqObs R L q U) -
        wilsonExpectation R.toCompactSimpleLieRealization L β_0 (plaqObs R L p) *
          wilsonExpectation R.toCompactSimpleLieRealization L β_0 (plaqObs R L q)|
      ≤ (1 / 2 : ℝ) * ∑ e₁ ∈ plaqLinks L p, ∑ e₂ ∈ plaqLinks L q,
          (2 * 2 : ℝ) * ∑' k : ℕ, dobrushinPow (C L) k e₁ e₂ :=
        hDobrushinCov L hL p q
    _ ≤ (1 / 2 : ℝ) * ∑ _e₁ ∈ plaqLinks L p, ∑ _e₂ ∈ plaqLinks L q, B :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun e₁ he₁ =>
            Finset.sum_le_sum (fun e₂ he₂ => hterm e₁ he₁ e₂ he₂)))
          (by norm_num)
    _ = (1 / 2 : ℝ) * ((plaqLinks L p).card : ℝ) * ((plaqLinks L q).card : ℝ) * B := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (1 / 2 : ℝ) * 4 * 4 * B := by
        have hp : ((plaqLinks L p).card : ℝ) ≤ 4 := by exact_mod_cast hcard p
        have hq : ((plaqLinks L q).card : ℝ) ≤ 4 := by exact_mod_cast hcard q
        have hpq : ((plaqLinks L p).card : ℝ) * ((plaqLinks L q).card : ℝ) ≤ 4 * 4 :=
          mul_le_mul hp hq (Nat.cast_nonneg _) (by norm_num)
        have h1 : (1 / 2 : ℝ) * ((plaqLinks L p).card : ℝ) * ((plaqLinks L q).card : ℝ) ≤
            (1 / 2 : ℝ) * 4 * 4 := by linarith
        exact mul_le_mul_of_nonneg_right h1 hB_nonneg
    _ = C_corr * Real.exp (-m_lat * torusDist4 L p.1 q.1) := by
        dsimp only [C_corr, B]; ring

/-- Concrete `SU(2)` specialization of Goal 2 using `faithfulSU2Realization`. -/
theorem su2_dobrushin_matrix_to_hardened_crossover
    (β_UV β_0 : ℝ) (hβ_UV : 3 ≤ β_UV) (hβ_0_ge_UV : β_UV ≤ β_0)
    (L_0 : ℕ) (hL_0 : 1 ≤ L_0)
    (α_UB r : ℝ) (hα_UB_pos : 0 < α_UB) (hα_UB_lt : α_UB < 1) (hr_pos : 0 < r)
    (C : (L : ℕ) → [NeZero L] → Link4D L → Link4D L → ℝ)
    (hC_nonneg : ∀ (L : ℕ) [NeZero L] e₁ e₂, 0 ≤ C L e₁ e₂)
    (hC_row : ∀ (L : ℕ) [NeZero L] e₁, ∑ e₂ : Link4D L, C L e₁ e₂ ≤ α_UB)
    (hC_range : ∀ (L : ℕ) [NeZero L] e₁ e₂, r < torusDist4 L e₁.1 e₂.1 → C L e₁ e₂ = 0)
    (hDobrushinCov :
      ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
      ∀ (p q : Plaq4D L),
        |wilsonExpectation faithfulSU2Realization.toCompactSimpleLieRealization L β_0
            (fun U => plaqObs faithfulSU2Realization L p U * plaqObs faithfulSU2Realization L q U) -
          wilsonExpectation faithfulSU2Realization.toCompactSimpleLieRealization L β_0
              (plaqObs faithfulSU2Realization L p) *
            wilsonExpectation faithfulSU2Realization.toCompactSimpleLieRealization L β_0
              (plaqObs faithfulSU2Realization L q)| ≤
          (1 / 2 : ℝ) * ∑ e₁ ∈ plaqLinks L p, ∑ e₂ ∈ plaqLinks L q,
            (2 * 2 : ℝ) * ∑' k : ℕ, dobrushinPow (C L) k e₁ e₂) :
    Nonempty (HardenedCrossoverBridgeData (.SU 2 (by norm_num))) :=
  dobrushin_matrix_to_hardened_crossover (.SU 2 (by norm_num)) faithfulSU2Realization
    β_UV β_0 hβ_UV hβ_0_ge_UV L_0 hL_0 α_UB r hα_UB_pos hα_UB_lt hr_pos
    C hC_nonneg hC_row hC_range hDobrushinCov

/-- Concrete `SU(2)` specialization of direct geometric-decay Dobrushin → `HardenedCrossoverBridgeData`. -/
theorem su2_dobrushin_cluster_to_hardened_crossover
    (β_UV β_0 : ℝ) (hβ_UV : 3 ≤ β_UV) (hβ_0_ge_UV : β_UV ≤ β_0)
    (L_0 : ℕ) (hL_0 : 1 ≤ L_0)
    (α_UB : ℝ) (hα_UB_pos : 0 < α_UB) (hα_UB_lt : α_UB < 1)
    (C_0 : ℝ) (hC_0 : 0 < C_0)
    (hDobrushin :
      ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
      ∀ (p q : Plaq4D L),
        |wilsonExpectation faithfulSU2Realization.toCompactSimpleLieRealization L β_0
            (fun U => plaqObs faithfulSU2Realization L p U * plaqObs faithfulSU2Realization L q U) -
          wilsonExpectation faithfulSU2Realization.toCompactSimpleLieRealization L β_0
              (plaqObs faithfulSU2Realization L p) *
            wilsonExpectation faithfulSU2Realization.toCompactSimpleLieRealization L β_0
              (plaqObs faithfulSU2Realization L q)| ≤
          C_0 * α_UB ^ torusDist4 L p.1 q.1) :
    Nonempty (HardenedCrossoverBridgeData (.SU 2 (by norm_num))) :=
  dobrushin_cluster_to_hardened_crossover (.SU 2 (by norm_num)) faithfulSU2Realization
    β_UV β_0 hβ_UV hβ_0_ge_UV L_0 hL_0 α_UB hα_UB_pos hα_UB_lt C_0 hC_0 hDobrushin

end SubGoal1FaithfulSUNAndLiteralDobrushin
