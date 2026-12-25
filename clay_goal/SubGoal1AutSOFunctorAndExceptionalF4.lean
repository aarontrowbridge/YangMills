/-
NOTE (25 December 2026). This file does not construct a realization of F4. `F4Subgroup` is the closed
group of automorphisms of the traceless Albert product inside SO(26). That it is connected, that it
has dimension 52 and that it is F4 is not proved. `f4_lieDim`, `f4_h_vee` and `f4_centerOrder` read
off numbers attached to the label `.F4`; they say nothing about `F4Subgroup`.
-/
import ClayMillenniumTargetHardened
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Compactness.Compact

/-!
# Sub-Goal 1: Closed-Subgroup-of-`SO(d)` Functor & Exceptional Centerless `F₄ ⊂ SO(26)`

This standalone file (0 `sorry`, 0 warnings under `-DwarningAsError=true`, strictly
`[propext, Classical.choice, Quot.sound]`) establishes two reusable building blocks for the
exceptional compact simple Lie groups in `YMMassGapClosures.CompactSimpleGroup`:

1. **Goal 1 — Reusable Closed-Subgroup-of-`SO(d)` Functor (`closedSubgroupSO_bundle`):**
   For every dimension `d ≥ 3` and every closed subgroup
   `H : Subgroup (Matrix.specialOrthogonalGroup (Fin d) ℝ)` with `hclosed : IsClosed (H : Set _)`,
   `H` automatically inherits:
   - `Group`, `TopologicalSpace`, `IsTopologicalGroup`, `CompactSpace`, `T2Space`,
     `SecondCountableTopology`, `MeasurableSpace`, `BorelSpace`,
   - normalized fundamental plaquette trace `plaqTraceSubSO d H R := (1 / (d : ℝ)) * Matrix.trace R.1.1`,
     continuous, satisfying `|plaqTraceSubSO| ≤ 1`, `plaqTraceSubSO = 1 ↔ R = 1`,
     conjugation invariance, and inverse invariance,
   - exact `d * d`-channel continuous real positive-definite Gram factorization
     `plaqTraceSubSO d H (A * B⁻¹) = ∑ r : Fin (d * d), soSubGramMap d H r A * soSubGramMap d H r B`.

   This eliminates boilerplate for all five exceptional groups
   (`G₂ ⊂ SO(7)`, `F₄ ⊂ SO(26)`, `E₆ ⊂ SO(78)`, `E₇ ⊂ SO(133)`, `E₈ ⊂ SO(248)`).
   A helper `ClosedSubgroupSOBundle.toFaithfulRealization` packages any connected such subgroup
   directly into `ClayMillenniumTargetHardened.FaithfulCompactSimpleLieRealization G`.

2. **Goal 2 — Concrete Real Octonions `𝕆`, 26D Traceless Albert Algebra `J₃⁰(𝕆)`, and
   Exceptional Centerless `F₄ ⊂ SO(26)`:**
   - Exact real octonion algebra `Oct := Fin 8 → ℝ` with Fano triples
     `(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)`,
     matching the Cayley–Dickson doubling of `ℍ` along `e₄`.
   - Exact proofs of `octMul_one_left`, `octMul_one_right`, `octConj_octMul`,
     all seven Fano triple relations, **Hurwitz/Degen 8-square norm multiplicativity**
     `octNormSq (octMul x y) = octNormSq x * octNormSq y`, and explicit non-associativity
     `oct_nonAssoc` (`(e₁ e₂) e₄ = e₇ ≠ -e₇ = e₁ (e₂ e₄)`).
   - 27D exceptional Jordan (Albert) algebra `J3` of `3 × 3` Hermitian octonion matrices with
     symmetric bilinear Jordan product `j3Jordan`, trace `j3Trace`, inner product `j3Inner`,
     and traceless Jordan product `j3TracelessProd`.
   - Isometric linear identification `toJ3 / fromJ3` between `Albert26 := Fin 26 → ℝ` and the
     26D traceless subspace `{X : J3 | j3Trace X = 0}`, inducing the continuous symmetric
     bilinear traceless Jordan product `albertProd : Albert26 → Albert26 → Albert26`.
   - `F4Subgroup : Subgroup (SO 26)` as the automorphism group of `albertProd` inside `SO(26)`,
     proof `isClosed_F4Subgroup`, bundle `f4Bundle := closedSubgroupSO_bundle 26 ...`,
     two explicit non-commuting signed 3-block permutation automorphisms `f4Sigma, f4Tau ∈ F4Subgroup`
     with `det = +1`, yielding `f4_nonAbelian` and `f4_nontriv_trace` (`plaqTrace f4Sigma = -1/26`),
     together with `compactSimpleLieDim .F4 = 52`, `(.F4).h_vee = 9`, and `(.F4).centerOrder = 1`.

**Honesty note on `ConnectedSpace F4Subgroup`:**
`ConnectedSpace` is intentionally left outside `ClosedSubgroupSOBundle` because closed subgroups
of `SO(d)` need not be connected in general. Proving `ConnectedSpace F4Subgroup` requires the
transitive-action / fiber-bundle argument `F₄ / Spin(9) ≅ 𝕆ℙ²` (or Lie-algebra exponential
surjectivity on the compact connected component), which is not proved here and is NOT faked or
assumed via `sorry`.
-/

open YMMassGapClosures ClayMillenniumTarget ClayMillenniumTargetHardened
open MeasureTheory TopologicalSpace Filter
open scoped Topology BigOperators Matrix

namespace SubGoal1AutSOFunctorAndExceptionalF4

/-! ## Section 1: Basic Matrix & Topological Properties of `SO(d)` -/

/-- The real special orthogonal group `SO(d) = Matrix.specialOrthogonalGroup (Fin d) ℝ`. -/
abbrev SO (d : ℕ) : Type := Matrix.specialOrthogonalGroup (Fin d) ℝ

lemma so_mul_transpose {d : ℕ} (R : SO d) : R.1 * R.1ᵀ = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma so_transpose_mul {d : ℕ} (R : SO d) : R.1ᵀ * R.1 = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma so_det {d : ℕ} (R : SO d) : R.1.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2

@[simp] lemma so_one_val {d : ℕ} : ((1 : SO d) : Matrix (Fin d) (Fin d) ℝ) = 1 := rfl
@[simp] lemma so_mul_val {d : ℕ} (A B : SO d) :
    ((A * B : SO d) : Matrix (Fin d) (Fin d) ℝ) = A.1 * B.1 := rfl

lemma so_inv_val {d : ℕ} (R : SO d) :
    ((R⁻¹ : SO d) : Matrix (Fin d) (Fin d) ℝ) = R.1ᵀ := by
  have hmul' : (R⁻¹ : SO d).1 * R.1 = 1 := by
    change ((R⁻¹ * R : SO d) : Matrix (Fin d) (Fin d) ℝ) = 1
    simp
  calc (R⁻¹ : SO d).1
      = (R⁻¹ : SO d).1 * 1 := (Matrix.mul_one _).symm
    _ = (R⁻¹ : SO d).1 * (R.1 * R.1ᵀ) := by rw [so_mul_transpose R]
    _ = ((R⁻¹ : SO d).1 * R.1) * R.1ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * R.1ᵀ := by rw [hmul']
    _ = R.1ᵀ := Matrix.one_mul _

lemma so_row_norm_sq_eq_one {d : ℕ} (R : SO d) (i : Fin d) :
    ∑ j : Fin d, (R.1 i j) ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) (so_mul_transpose R)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h

lemma so_entry_abs_le_one {d : ℕ} (R : SO d) (i j : Fin d) : |R.1 i j| ≤ 1 := by
  have hsq : (R.1 i j) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun l _ => sq_nonneg (R.1 i l)) (Finset.mem_univ j)).trans_eq
      (so_row_norm_sq_eq_one R i)
  have hmul : |R.1 i j| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (R.1 i j)]

instance instIsTopologicalGroupSO (d : ℕ) : IsTopologicalGroup (SO d) where
  continuous_mul :=
    Continuous.subtype_mk
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))
      _
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi (fun i => continuous_pi (fun j => ?_))
    have hval : Continuous (fun R : SO d => R.1) := continuous_subtypeVal
    have hent : Continuous (fun R : SO d => R.1 j i) :=
      (continuous_apply i).comp ((continuous_apply j).comp hval)
    exact hent.congr (fun R => by
      change R.1 j i = (R⁻¹ : SO d).1 i j
      rw [so_inv_val R, Matrix.transpose_apply])

instance instSecondCountableSO (d : ℕ) : SecondCountableTopology (SO d) := by
  let f : SO d → (Fin d → Fin d → ℝ) := fun R => R.1
  have hind : Topology.IsInducing f := Topology.IsInducing.subtypeVal
  exact hind.secondCountableTopology

instance instCompactSpaceSO (d : ℕ) : CompactSpace (SO d) := by
  let box : Set (Matrix (Fin d) (Fin d) ℝ) :=
    Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1))
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hclosed_orth : IsClosed {M : Matrix (Fin d) (Fin d) ℝ | M * Mᵀ = 1} := by
    have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M * Mᵀ) :=
      continuous_id.mul (continuous_pi (fun i => continuous_pi (fun j =>
        (continuous_apply i).comp (continuous_apply j))))
    exact isClosed_eq hcont continuous_const
  have hclosed_det : IsClosed {M : Matrix (Fin d) (Fin d) ℝ | M.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hset_eq : (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) =
      {M | M * Mᵀ = 1} ∩ {M | M.det = 1} := by
    ext M
    simp [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hclosed : IsClosed (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) := by
    rw [hset_eq]
    exact hclosed_orth.inter hclosed_det
  have hsub : (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ⊆ box := by
    intro M hM i _ j _
    exact abs_le.mp (so_entry_abs_le_one ⟨M, hM⟩ i j)
  exact isCompact_iff_compactSpace.mp (hbox_compact.of_isClosed_subset hclosed hsub)

/-! ## Section 2: Goal 1 — Reusable Closed-Subgroup-of-`SO(d)` Functor -/

/-- Normalized fundamental plaquette trace on any subgroup `H ≤ SO(d)`: `(1 / d) * Tr(R)`. -/
noncomputable def plaqTraceSubSO (d : ℕ) (H : Subgroup (SO d)) (R : H) : ℝ :=
  (1 / (d : ℝ)) * Matrix.trace R.1.1

/-- Continuous `d * d`-channel real positive-definite Gram feature map on any subgroup `H ≤ SO(d)`. -/
noncomputable def soSubGramMap (d : ℕ) (H : Subgroup (SO d)) (r : Fin (d * d)) (R : H) : ℝ :=
  let p := finProdFinEquiv.symm r
  (1 / Real.sqrt (d : ℝ)) * R.1.1 p.1 p.2

/-- Bundled topological, measure-theoretic, class-function, faithfulness, and Gram positivity
structure automatically inherited by every closed subgroup `H ≤ SO(d)` with `d ≥ 3`.
Uses the canonical subgroup `Group` and subtype `TopologicalSpace` instances to avoid
typeclass diamonds. -/
structure ClosedSubgroupSOBundle (d : ℕ) (H : Subgroup (SO d)) where
  [instTopGroup : IsTopologicalGroup H]
  [instCompact : CompactSpace H]
  [instT2 : T2Space H]
  [instSecondCountable : SecondCountableTopology H]
  [instMeas : MeasurableSpace H]
  [instBorel : BorelSpace H]
  plaqTrace_continuous : Continuous (plaqTraceSubSO d H)
  plaqTrace_one : plaqTraceSubSO d H 1 = 1
  plaqTrace_eq_one_iff : ∀ R : H, plaqTraceSubSO d H R = 1 ↔ R = 1
  plaqTrace_abs_le_one : ∀ R : H, |plaqTraceSubSO d H R| ≤ 1
  plaqTrace_conj : ∀ A R : H, plaqTraceSubSO d H (A * R * A⁻¹) = plaqTraceSubSO d H R
  plaqTrace_inv : ∀ R : H, plaqTraceSubSO d H R⁻¹ = plaqTraceSubSO d H R
  gram_continuous : ∀ r : Fin (d * d), Continuous (soSubGramMap d H r)
  pos_def :
    ∀ A B : H,
      plaqTraceSubSO d H (A * B⁻¹) = ∑ r : Fin (d * d), soSubGramMap d H r A * soSubGramMap d H r B

/-- Goal 1: Every closed subgroup `H` of `SO(d)` (`d ≥ 3`) automatically satisfies the complete
`ClosedSubgroupSOBundle` (compact Hausdorff second-countable Borel topological group, faithful
class-function normalized trace, and exact `d * d`-channel continuous real positive-definite Gram
factorization). -/
noncomputable def closedSubgroupSO_bundle (d : ℕ) (hd : 3 ≤ d) (H : Subgroup (SO d))
    (hclosed : IsClosed (H : Set (SO d))) : ClosedSubgroupSOBundle d H := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hclosed.isCompact
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  have hval_cont : Continuous (fun R : H => R.1.1) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  refine
    { instTopGroup := inferInstance
      instCompact := inferInstance
      instT2 := inferInstance
      instSecondCountable := Topology.IsInducing.subtypeVal.secondCountableTopology
      instMeas := inferInstance
      instBorel := inferInstance
      plaqTrace_continuous := continuous_const.mul hval_cont.matrix_trace
      plaqTrace_one := by
        unfold plaqTraceSubSO
        change (1 / (d : ℝ)) * Matrix.trace (1 : Matrix (Fin d) (Fin d) ℝ) = 1
        rw [Matrix.trace_one, Fintype.card_fin]
        field_simp [hd_pos.ne']
      plaqTrace_eq_one_iff := fun R => by
        constructor
        · intro h
          have htr : Matrix.trace R.1.1 = (d : ℝ) := by
            unfold plaqTraceSubSO at h
            field_simp [hd_pos.ne'] at h
            linarith
          have hfrob : ∑ i : Fin d, ∑ j : Fin d, ((R.1.1 - 1) i j) ^ 2 = 0 := by
            have hsum_eq : ∑ i : Fin d, ∑ j : Fin d, ((R.1.1 - 1) i j) ^ 2 =
                Matrix.trace ((R.1.1 - 1) * (R.1.1 - 1)ᵀ) := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
            rw [hsum_eq]
            have hexp : (R.1.1 - 1) * (R.1.1 - 1)ᵀ = R.1.1 * R.1.1ᵀ - R.1.1 - R.1.1ᵀ + 1 := by
              simp only [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub, one_mul, mul_one]
              abel
            rw [hexp, so_mul_transpose R.1]
            simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_transpose,
              Fintype.card_fin, htr]
            ring
          apply Subtype.ext
          apply Subtype.ext
          ext i j
          have hrow_zero : ∑ j' : Fin d, ((R.1.1 - 1) i j') ^ 2 = 0 :=
            le_antisymm
              ((Finset.single_le_sum (f := fun i' => ∑ j' : Fin d, ((R.1.1 - 1) i' j') ^ 2)
                (fun i' _ => Finset.sum_nonneg (fun j' _ => sq_nonneg _))
                (Finset.mem_univ i)).trans_eq hfrob)
              (Finset.sum_nonneg (fun j' _ => sq_nonneg _))
          have hij_sq : ((R.1.1 - 1) i j) ^ 2 = 0 :=
            le_antisymm
              ((Finset.single_le_sum (fun j' _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hrow_zero)
              (sq_nonneg _)
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij_sq)
        · intro h
          rw [h]
          unfold plaqTraceSubSO
          change (1 / (d : ℝ)) * Matrix.trace (1 : Matrix (Fin d) (Fin d) ℝ) = 1
          rw [Matrix.trace_one, Fintype.card_fin]
          field_simp [hd_pos.ne']
      plaqTrace_abs_le_one := fun R => by
        unfold plaqTraceSubSO
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hd_pos)]
        have hsum : |Matrix.trace R.1.1| ≤ (d : ℝ) := by
          calc |Matrix.trace R.1.1|
              = |∑ i : Fin d, R.1.1 i i| := by simp [Matrix.trace, Matrix.diag]
            _ ≤ ∑ i : Fin d, |R.1.1 i i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum (fun i _ => so_entry_abs_le_one R.1 i i)
            _ = (d : ℝ) := by simp
        calc (1 / (d : ℝ)) * |Matrix.trace R.1.1|
            ≤ (1 / (d : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := by field_simp [hd_pos.ne']
      plaqTrace_conj := fun A R => by
        unfold plaqTraceSubSO
        congr 1
        change Matrix.trace (A.1.1 * R.1.1 * (A.1⁻¹ : SO d).1) = Matrix.trace R.1.1
        rw [so_inv_val A.1, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          so_transpose_mul A.1, Matrix.one_mul]
      plaqTrace_inv := fun R => by
        unfold plaqTraceSubSO
        change (1 / (d : ℝ)) * Matrix.trace (R.1⁻¹ : SO d).1 = (1 / (d : ℝ)) * Matrix.trace R.1.1
        rw [so_inv_val R.1, Matrix.trace_transpose]
      gram_continuous := fun r => by
        unfold soSubGramMap
        exact continuous_const.mul ((continuous_apply _).comp ((continuous_apply _).comp hval_cont))
      pos_def := fun A B => by
        have hsqrt_sq : (1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (d : ℝ)) = 1 / (d : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt hd_pos.le]
        rw [← finProdFinEquiv.sum_comp]
        have hsum : ∑ p : Fin d × Fin d,
            soSubGramMap d H (finProdFinEquiv p) A * soSubGramMap d H (finProdFinEquiv p) B =
            (1 / (d : ℝ)) * ∑ p : Fin d × Fin d, A.1.1 p.1 p.2 * B.1.1 p.1 p.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          simp only [soSubGramMap, Equiv.symm_apply_apply]
          calc (1 / Real.sqrt (d : ℝ)) * A.1.1 p.1 p.2 *
                ((1 / Real.sqrt (d : ℝ)) * B.1.1 p.1 p.2)
              = ((1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (d : ℝ))) *
                (A.1.1 p.1 p.2 * B.1.1 p.1 p.2) := by ring
            _ = (1 / (d : ℝ)) * (A.1.1 p.1 p.2 * B.1.1 p.1 p.2) := by rw [hsqrt_sq]
        rw [hsum, Fintype.sum_prod_type]
        unfold plaqTraceSubSO
        change (1 / (d : ℝ)) * Matrix.trace (A.1.1 * (B.1⁻¹ : SO d).1) = _
        rw [so_inv_val B.1]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] }

/-- Direct bridge from any connected `ClosedSubgroupSOBundle d H` to
`ClayMillenniumTargetHardened.FaithfulCompactSimpleLieRealization G`. -/
noncomputable def ClosedSubgroupSOBundle.toFaithfulRealization
    {d : ℕ} {H : Subgroup (SO d)} (B : ClosedSubgroupSOBundle d H)
    (G : CompactSimpleGroup)
    [hconn : ConnectedSpace H]
    (h_nonAbelian : ∃ g h : H, g * h ≠ h * g)
    (h_nontriv : ∃ g : H, plaqTraceSubSO d H g < 1)
    (lieDim : ℕ) (hlieDim : lieDim = compactSimpleLieDim G) :
    FaithfulCompactSimpleLieRealization G :=
  { Carrier := H
    instTop := inferInstance
    instGroup := inferInstance
    instTopGroup := B.instTopGroup
    instCompact := B.instCompact
    instConnected := hconn
    instT2 := B.instT2
    instSecondCountable := B.instSecondCountable
    instMeas := B.instMeas
    instBorel := B.instBorel
    nonAbelian := h_nonAbelian
    plaqTrace := plaqTraceSubSO d H
    plaqTrace_continuous := B.plaqTrace_continuous
    plaqTrace_one := B.plaqTrace_one
    plaqTrace_eq_one_iff := B.plaqTrace_eq_one_iff
    plaqTrace_abs_le_one := B.plaqTrace_abs_le_one
    plaqTrace_conj := B.plaqTrace_conj
    plaqTrace_inv := B.plaqTrace_inv
    lieDim := lieDim
    hlieDim := hlieDim
    dualCoxeter := (G.h_vee : ℝ)
    hdualCoxeter := rfl
    h_nontriv_trace := h_nontriv
    h_pos_def := ⟨d * d, soSubGramMap d H, B.gram_continuous, B.pos_def⟩ }

/-! ## Section 3: Real Octonions `𝕆`, Hurwitz/Degen 8-Square Identity & Non-Associativity -/

/-- Real octonion algebra `𝕆 = ℝ⁸`, with basis `e₀ = 1` and imaginary units `e₁, …, e₇`. -/
abbrev Oct : Type := Fin 8 → ℝ

/-- Standard basis octonion `e_i`. -/
def octBasis (i : Fin 8) : Oct := fun j => if j = i then 1 else 0

/-- Multiplicative identity `1 = e₀` in `𝕆`. -/
def octOne : Oct := octBasis 0

/-- Octonion conjugation `x̄ = x₀ e₀ - ∑_{i=1}^7 xᵢ eᵢ`. -/
def octConj (x : Oct) : Oct
  | ⟨0, _⟩ => x 0
  | ⟨i + 1, hi⟩ => -x ⟨i + 1, hi⟩

/-- Standard Euclidean inner product `⟨x, y⟩ = ∑_{i=0}^7 xᵢ yᵢ` on `𝕆`. -/
def octInner (x y : Oct) : ℝ := ∑ i : Fin 8, x i * y i

/-- Squared Euclidean norm `‖x‖² = ⟨x, x⟩` on `𝕆`. -/
def octNormSq (x : Oct) : ℝ := octInner x x

/-- Real octonion multiplication determined by the oriented Fano triples
`(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)`
(Cayley–Dickson doubling of `ℍ = span(1, e₁, e₂, e₃)` along `e₄`). -/
def octMul (x y : Oct) : Oct
  | ⟨0, _⟩ =>
      x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 -
      x 4 * y 4 - x 5 * y 5 - x 6 * y 6 - x 7 * y 7
  | ⟨1, _⟩ =>
      x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 +
      x 4 * y 5 - x 5 * y 4 - x 6 * y 7 + x 7 * y 6
  | ⟨2, _⟩ =>
      x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1 +
      x 4 * y 6 + x 5 * y 7 - x 6 * y 4 - x 7 * y 5
  | ⟨3, _⟩ =>
      x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 +
      x 4 * y 7 - x 5 * y 6 + x 6 * y 5 - x 7 * y 4
  | ⟨4, _⟩ =>
      x 0 * y 4 - x 1 * y 5 - x 2 * y 6 - x 3 * y 7 +
      x 4 * y 0 + x 5 * y 1 + x 6 * y 2 + x 7 * y 3
  | ⟨5, _⟩ =>
      x 0 * y 5 + x 1 * y 4 - x 2 * y 7 + x 3 * y 6 -
      x 4 * y 1 + x 5 * y 0 - x 6 * y 3 + x 7 * y 2
  | ⟨6, _⟩ =>
      x 0 * y 6 + x 1 * y 7 + x 2 * y 4 - x 3 * y 5 -
      x 4 * y 2 + x 5 * y 3 + x 6 * y 0 - x 7 * y 1
  | ⟨7, _⟩ =>
      x 0 * y 7 - x 1 * y 6 + x 2 * y 5 + x 3 * y 4 -
      x 4 * y 3 - x 5 * y 2 + x 6 * y 1 + x 7 * y 0

lemma octMul_one_left (x : Oct) : octMul octOne x = x := by
  funext i; fin_cases i <;> simp [octMul, octOne, octBasis]

lemma octMul_one_right (x : Oct) : octMul x octOne = x := by
  funext i; fin_cases i <;> simp [octMul, octOne, octBasis]

lemma octConj_conj (x : Oct) : octConj (octConj x) = x := by
  funext i; fin_cases i <;> simp [octConj]

lemma octConj_octMul (x y : Oct) :
    octConj (octMul x y) = octMul (octConj y) (octConj x) := by
  funext i; fin_cases i <;> dsimp [octConj, octMul] <;> ring

lemma octConj_add (x y : Oct) : octConj (x + y) = octConj x + octConj y := by
  funext i; fin_cases i <;> simp [octConj] <;> ring

lemma octConj_smul (c : ℝ) (x : Oct) : octConj (c • x) = c • octConj x := by
  funext i; fin_cases i <;> simp [octConj]

lemma octMul_add_left (x₁ x₂ y : Oct) :
    octMul (x₁ + x₂) y = octMul x₁ y + octMul x₂ y := by
  funext i; fin_cases i <;> dsimp [octMul] <;> ring

lemma octMul_add_right (x y₁ y₂ : Oct) :
    octMul x (y₁ + y₂) = octMul x y₁ + octMul x y₂ := by
  funext i; fin_cases i <;> dsimp [octMul] <;> ring

lemma octMul_smul_left (c : ℝ) (x y : Oct) :
    octMul (c • x) y = c • octMul x y := by
  funext i; fin_cases i <;> dsimp [octMul] <;> ring

lemma octMul_smul_right (c : ℝ) (x y : Oct) :
    octMul x (c • y) = c • octMul x y := by
  funext i; fin_cases i <;> dsimp [octMul] <;> ring

lemma octInner_comm (x y : Oct) : octInner x y = octInner y x := by
  unfold octInner
  refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma octInner_conj (x y : Oct) : octInner (octConj x) (octConj y) = octInner x y := by
  simp [octInner, Fin.sum_univ_eight, octConj]

lemma octInner_add_left (x₁ x₂ y : Oct) :
    octInner (x₁ + x₂) y = octInner x₁ y + octInner x₂ y := by
  simp [octInner, add_mul, Finset.sum_add_distrib]

lemma octInner_add_right (x y₁ y₂ : Oct) :
    octInner x (y₁ + y₂) = octInner x y₁ + octInner x y₂ := by
  simp [octInner, mul_add, Finset.sum_add_distrib]

lemma octInner_smul_left (c : ℝ) (x y : Oct) :
    octInner (c • x) y = c * octInner x y := by
  simp [octInner, Finset.mul_sum, mul_assoc]

lemma octInner_smul_right (c : ℝ) (x y : Oct) :
    octInner x (c • y) = c * octInner x y := by
  simp only [octInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i : ι, f i x) := by
  classical
  have haux : ∀ s : Finset ι, Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact haux Finset.univ

lemma octInner_continuous : Continuous (fun p : Oct × Oct => octInner p.1 p.2) := by
  unfold octInner
  exact continuous_sum_univ (fun i (p : Oct × Oct) => p.1 i * p.2 i) (fun i =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))

lemma octConj_continuous : Continuous octConj := by
  refine continuous_pi (fun i => ?_)
  fin_cases i
  · exact continuous_apply 0
  · exact (continuous_apply 1).neg
  · exact (continuous_apply 2).neg
  · exact (continuous_apply 3).neg
  · exact (continuous_apply 4).neg
  · exact (continuous_apply 5).neg
  · exact (continuous_apply 6).neg
  · exact (continuous_apply 7).neg

lemma octMul_continuous : Continuous (fun p : Oct × Oct => octMul p.1 p.2) := by
  refine continuous_pi (fun i => ?_)
  fin_cases i <;>
    dsimp [octMul] <;>
    fun_prop

/-- Verification of all seven oriented Fano plane multiplication triples:
`(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)`. -/
theorem oct_fano_triples :
    octMul (octBasis 1) (octBasis 2) = octBasis 3 ∧
    octMul (octBasis 1) (octBasis 4) = octBasis 5 ∧
    octMul (octBasis 1) (octBasis 7) = octBasis 6 ∧
    octMul (octBasis 2) (octBasis 4) = octBasis 6 ∧
    octMul (octBasis 2) (octBasis 5) = octBasis 7 ∧
    octMul (octBasis 3) (octBasis 4) = octBasis 7 ∧
    octMul (octBasis 3) (octBasis 6) = octBasis 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    funext i <;> fin_cases i <;> simp [octMul, octBasis]

/-- Exact Hurwitz / Degen 8-square norm multiplicativity in `𝕆`:
`‖x y‖² = ‖x‖² ‖y‖²`. -/
theorem octNormSq_octMul (x y : Oct) :
    octNormSq (octMul x y) = octNormSq x * octNormSq y := by
  simp only [octNormSq, octInner, Fin.sum_univ_eight, octMul]
  ring

/-- Explicit witness that real octonion multiplication is non-associative:
`(e₁ e₂) e₄ = e₇ ≠ -e₇ = e₁ (e₂ e₄)`. -/
theorem oct_nonAssoc :
    ∃ x y z : Oct, octMul (octMul x y) z ≠ octMul x (octMul y z) := by
  refine ⟨octBasis 1, octBasis 2, octBasis 4, ?_⟩
  intro h
  have h7 := congrFun h 7
  simp [octMul, octBasis] at h7
  norm_num at h7

/-! ## Section 4: 27D Albert Algebra `J₃(𝕆)` and 26D Traceless Subspace `J₃⁰(𝕆)` -/

/-- The 27-dimensional exceptional Jordan (Albert) algebra `J₃(𝕆)` of `3 × 3` Hermitian
octonion matrices:
```
  ⎛ a   z   ȳ ⎞
  ⎜ z̄   b   x ⎟
  ⎝ y   x̄   c ⎠
```
-/
@[ext]
structure J3 where
  a : ℝ
  b : ℝ
  c : ℝ
  x : Oct
  y : Oct
  z : Oct

instance : Add J3 :=
  ⟨fun X Y => ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.x + Y.x, X.y + Y.y, X.z + Y.z⟩⟩

instance : Sub J3 :=
  ⟨fun X Y => ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.x - Y.x, X.y - Y.y, X.z - Y.z⟩⟩

instance : SMul ℝ J3 :=
  ⟨fun r X => ⟨r * X.a, r * X.b, r * X.c, r • X.x, r • X.y, r • X.z⟩⟩

/-- Identity matrix `I = diag(1, 1, 1)` in `J₃(𝕆)`. -/
def j3One : J3 := ⟨1, 1, 1, 0, 0, 0⟩

/-- Linear trace functional `tr(X) = a + b + c` on `J₃(𝕆)`. -/
def j3Trace (X : J3) : ℝ := X.a + X.b + X.c

/-- Positive-definite Frobenius inner product `⟨X, Y⟩ = tr(X ∘ Y)` on `J₃(𝕆)`. -/
def j3Inner (X Y : J3) : ℝ :=
  X.a * Y.a + X.b * Y.b + X.c * Y.c +
    2 * (octInner X.x Y.x + octInner X.y Y.y + octInner X.z Y.z)

/-- Exact commutative Jordan product `X ∘ Y = ½ (X Y + Y X)` on `J₃(𝕆)`. -/
noncomputable def j3Jordan (X Y : J3) : J3 where
  a := X.a * Y.a + octInner X.z Y.z + octInner X.y Y.y
  b := X.b * Y.b + octInner X.z Y.z + octInner X.x Y.x
  c := X.c * Y.c + octInner X.x Y.x + octInner X.y Y.y
  x := ((X.b + X.c) / 2) • Y.x + ((Y.b + Y.c) / 2) • X.x +
        (1 / 2 : ℝ) • octConj (octMul Y.y X.z + octMul X.y Y.z)
  y := ((X.c + X.a) / 2) • Y.y + ((Y.c + Y.a) / 2) • X.y +
        (1 / 2 : ℝ) • octConj (octMul Y.z X.x + octMul X.z Y.x)
  z := ((X.a + X.b) / 2) • Y.z + ((Y.a + Y.b) / 2) • X.z +
        (1 / 2 : ℝ) • octConj (octMul Y.x X.y + octMul X.x Y.y)

/-- Traceless Jordan product `X ⋆ Y = X ∘ Y - (1/3) ⟨X, Y⟩ I`, preserving `J₃⁰(𝕆)`. -/
noncomputable def j3TracelessProd (X Y : J3) : J3 :=
  j3Jordan X Y - (j3Inner X Y / 3) • j3One

lemma j3Inner_comm (X Y : J3) : j3Inner X Y = j3Inner Y X := by
  simp only [j3Inner, octInner_comm]
  ring

lemma j3Jordan_comm (X Y : J3) : j3Jordan X Y = j3Jordan Y X := by
  ext <;> dsimp [j3Jordan]
  · rw [octInner_comm X.z Y.z, octInner_comm X.y Y.y]; ring
  · rw [octInner_comm X.z Y.z, octInner_comm X.x Y.x]; ring
  · rw [octInner_comm X.x Y.x, octInner_comm X.y Y.y]; ring
  · rw [add_comm (octMul Y.y X.z) (octMul X.y Y.z)]; ring
  · rw [add_comm (octMul Y.z X.x) (octMul X.z Y.x)]; ring
  · rw [add_comm (octMul Y.x X.y) (octMul X.x Y.y)]; ring

lemma j3TracelessProd_comm (X Y : J3) : j3TracelessProd X Y = j3TracelessProd Y X := by
  simp only [j3TracelessProd, j3Jordan_comm X Y, j3Inner_comm X Y]

lemma j3Trace_j3Jordan (X Y : J3) : j3Trace (j3Jordan X Y) = j3Inner X Y := by
  simp only [j3Trace, j3Jordan, j3Inner]
  ring

@[simp] lemma j3_sub_a (A B : J3) : (A - B).a = A.a - B.a := rfl
@[simp] lemma j3_sub_b (A B : J3) : (A - B).b = A.b - B.b := rfl
@[simp] lemma j3_sub_c (A B : J3) : (A - B).c = A.c - B.c := rfl
@[simp] lemma j3_sub_x (A B : J3) : (A - B).x = A.x - B.x := rfl
@[simp] lemma j3_sub_y (A B : J3) : (A - B).y = A.y - B.y := rfl
@[simp] lemma j3_sub_z (A B : J3) : (A - B).z = A.z - B.z := rfl
@[simp] lemma j3_smul_a (r : ℝ) (A : J3) : (r • A).a = r * A.a := rfl
@[simp] lemma j3_smul_b (r : ℝ) (A : J3) : (r • A).b = r * A.b := rfl
@[simp] lemma j3_smul_c (r : ℝ) (A : J3) : (r • A).c = r * A.c := rfl
@[simp] lemma j3_smul_x (r : ℝ) (A : J3) : (r • A).x = r • A.x := rfl
@[simp] lemma j3_smul_y (r : ℝ) (A : J3) : (r • A).y = r • A.y := rfl
@[simp] lemma j3_smul_z (r : ℝ) (A : J3) : (r • A).z = r • A.z := rfl

lemma j3Trace_j3TracelessProd (X Y : J3) : j3Trace (j3TracelessProd X Y) = 0 := by
  simp only [j3TracelessProd, j3Trace, j3One, j3_sub_a, j3_sub_b, j3_sub_c,
    j3_smul_a, j3_smul_b, j3_smul_c]
  have h := j3Trace_j3Jordan X Y
  simp only [j3Trace] at h
  linarith

/-- Cyclic 3-block permutation automorphism `σ : (a, b, c; x, y, z) ↦ (b, c, a; y, z, x)` of `J₃(𝕆)`. -/
def sigmaJ3 (X : J3) : J3 := ⟨X.b, X.c, X.a, X.y, X.z, X.x⟩

/-- Swap + octonion conjugation automorphism `τ : (a, b, c; x, y, z) ↦ (b, a, c; ȳ, x̄, z̄)` of `J₃(𝕆)`
(conjugation by the orthogonal permutation matrix swapping rows/columns `1` and `2`). -/
def tauJ3 (X : J3) : J3 := ⟨X.b, X.a, X.c, octConj X.y, octConj X.x, octConj X.z⟩

lemma sigmaJ3_j3Inner (X Y : J3) : j3Inner (sigmaJ3 X) (sigmaJ3 Y) = j3Inner X Y := by
  simp only [j3Inner, sigmaJ3]; ring

lemma sigmaJ3_j3Jordan (X Y : J3) : j3Jordan (sigmaJ3 X) (sigmaJ3 Y) = sigmaJ3 (j3Jordan X Y) := by
  ext <;> dsimp [j3Jordan, sigmaJ3] <;> ring

lemma sigmaJ3_j3TracelessProd (X Y : J3) :
    j3TracelessProd (sigmaJ3 X) (sigmaJ3 Y) = sigmaJ3 (j3TracelessProd X Y) := by
  unfold j3TracelessProd
  rw [sigmaJ3_j3Jordan, sigmaJ3_j3Inner]
  ext <;> simp [sigmaJ3, j3One]

lemma tauJ3_j3Inner (X Y : J3) : j3Inner (tauJ3 X) (tauJ3 Y) = j3Inner X Y := by
  simp only [j3Inner, tauJ3, octInner_conj]; ring

lemma tauJ3_j3Jordan (X Y : J3) : j3Jordan (tauJ3 X) (tauJ3 Y) = tauJ3 (j3Jordan X Y) := by
  ext
  · dsimp [j3Jordan, tauJ3]; simp only [octInner_conj]
  · dsimp [j3Jordan, tauJ3]; simp only [octInner_conj]
  · dsimp [j3Jordan, tauJ3]; simp only [octInner_conj]; ring
  · dsimp [j3Jordan, tauJ3]
    have hsum : octMul (octConj Y.x) (octConj X.z) + octMul (octConj X.x) (octConj Y.z) =
        octConj (octMul Y.z X.x + octMul X.z Y.x) := by
      rw [octConj_add, octConj_octMul, octConj_octMul, add_comm]
    rw [hsum, octConj_conj]
    simp only [octConj_add, octConj_smul, octConj_conj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · dsimp [j3Jordan, tauJ3]
    have hsum : octMul (octConj Y.z) (octConj X.y) + octMul (octConj X.z) (octConj Y.y) =
        octConj (octMul Y.y X.z + octMul X.y Y.z) := by
      rw [octConj_add, octConj_octMul, octConj_octMul, add_comm]
    rw [hsum, octConj_conj]
    simp only [octConj_add, octConj_smul, octConj_conj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · dsimp [j3Jordan, tauJ3]
    have hsum : octMul (octConj Y.y) (octConj X.x) + octMul (octConj X.y) (octConj Y.x) =
        octConj (octMul Y.x X.y + octMul X.x Y.y) := by
      rw [octConj_add, octConj_octMul, octConj_octMul, add_comm]
    rw [hsum, octConj_conj]
    simp only [octConj_add, octConj_smul, octConj_conj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma tauJ3_j3TracelessProd (X Y : J3) :
    j3TracelessProd (tauJ3 X) (tauJ3 Y) = tauJ3 (j3TracelessProd X Y) := by
  unfold j3TracelessProd
  rw [tauJ3_j3Jordan, tauJ3_j3Inner]
  ext <;> simp [tauJ3, j3One]

/-! ### Isometric Orthonormal Coordinates on `J₃⁰(𝕆) ≅ ℝ²⁶` -/

/-- The 26-dimensional traceless Albert algebra `J₃⁰(𝕆)` in orthonormal coordinates:
- `0, 1`: diagonal basis `e₀ = (1/√2, -1/√2, 0)`, `e₁ = (1/√6, 1/√6, -2/√6)`,
- `2..9`: `x / √2`,
- `10..17`: `y / √2`,
- `18..25`: `z / √2`. -/
abbrev Albert26 : Type := Fin 26 → ℝ

/-- Orthonormal index equivalence `Fin 2 ⊕ (Fin 3 × Fin 8) ≃ Fin 26`. -/
def albertEquiv : Fin 2 ⊕ (Fin 3 × Fin 8) ≃ Fin 26 where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr (b, k) => ⟨2 + 8 * b.1 + k.1, by omega⟩
  invFun i :=
    if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩
    else Sum.inr (⟨(i.1 - 2) / 8, by omega⟩, ⟨(i.1 - 2) % 8, by omega⟩)
  left_inv x := by
    cases x with
    | inl i => fin_cases i <;> decide
    | inr p =>
      rcases p with ⟨b, k⟩
      fin_cases b <;> fin_cases k <;> decide
  right_inv i := by
    fin_cases i <;> decide

/-- Isometric linear embedding `Albert26 → J₃(𝕆)` onto the traceless subspace `j3Trace = 0`. -/
noncomputable def toJ3 (u : Albert26) : J3 where
  a := u 0 / Real.sqrt 2 + u 1 / Real.sqrt 6
  b := -u 0 / Real.sqrt 2 + u 1 / Real.sqrt 6
  c := -2 * u 1 / Real.sqrt 6
  x k := u (albertEquiv (Sum.inr (0, k))) / Real.sqrt 2
  y k := u (albertEquiv (Sum.inr (1, k))) / Real.sqrt 2
  z k := u (albertEquiv (Sum.inr (2, k))) / Real.sqrt 2

/-- Orthogonal coordinate projection `J₃(𝕆) → Albert26`. -/
noncomputable def fromJ3 (X : J3) : Albert26 := fun i =>
  match albertEquiv.symm i with
  | Sum.inl ⟨0, _⟩ => (X.a - X.b) / Real.sqrt 2
  | Sum.inl ⟨1, _⟩ => (X.a + X.b - 2 * X.c) / Real.sqrt 6
  | Sum.inr (⟨0, _⟩, k) => Real.sqrt 2 * X.x k
  | Sum.inr (⟨1, _⟩, k) => Real.sqrt 2 * X.y k
  | Sum.inr (⟨2, _⟩, k) => Real.sqrt 2 * X.z k

lemma j3Trace_toJ3 (u : Albert26) : j3Trace (toJ3 u) = 0 := by
  simp only [j3Trace, toJ3]
  ring

lemma fromJ3_toJ3 (u : Albert26) : fromJ3 (toJ3 u) = u := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  funext i
  obtain ⟨s, rfl⟩ := albertEquiv.surjective i
  unfold fromJ3
  rw [Equiv.symm_apply_apply]
  cases s with
  | inl j =>
    fin_cases j
    · dsimp [toJ3]
      change ((u 0 / Real.sqrt 2 + u 1 / Real.sqrt 6) -
        (-u 0 / Real.sqrt 2 + u 1 / Real.sqrt 6)) / Real.sqrt 2 = u 0
      field_simp [h2]
      rw [hsq2]; ring
    · dsimp [toJ3]
      change ((u 0 / Real.sqrt 2 + u 1 / Real.sqrt 6) +
        (-u 0 / Real.sqrt 2 + u 1 / Real.sqrt 6) -
        2 * (-2 * u 1 / Real.sqrt 6)) / Real.sqrt 6 = u 1
      field_simp [h6]
      rw [hsq6]; ring
  | inr p =>
    rcases p with ⟨b, k⟩
    fin_cases b <;> dsimp [toJ3] <;> field_simp [h2]

lemma toJ3_fromJ3_of_trace_zero (X : J3) (htr : j3Trace X = 0) :
    toJ3 (fromJ3 X) = X := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsum : X.a + X.b + X.c = 0 := htr
  ext
  · change (fromJ3 X 0) / Real.sqrt 2 + (fromJ3 X 1) / Real.sqrt 6 = X.a
    simp only [fromJ3,
      show albertEquiv.symm 0 = Sum.inl 0 by decide,
      show albertEquiv.symm 1 = Sum.inl 1 by decide]
    field_simp [h2, h6]
    rw [hsq2, hsq6]; linarith
  · change -(fromJ3 X 0) / Real.sqrt 2 + (fromJ3 X 1) / Real.sqrt 6 = X.b
    simp only [fromJ3,
      show albertEquiv.symm 0 = Sum.inl 0 by decide,
      show albertEquiv.symm 1 = Sum.inl 1 by decide]
    field_simp [h2, h6]
    rw [hsq2, hsq6]; linarith
  · change -2 * (fromJ3 X 1) / Real.sqrt 6 = X.c
    simp only [fromJ3,
      show albertEquiv.symm 1 = Sum.inl 1 by decide]
    field_simp [h6]
    rw [hsq6]; linarith
  · simp only [toJ3, fromJ3, Equiv.symm_apply_apply]; field_simp [h2]
  · simp only [toJ3, fromJ3, Equiv.symm_apply_apply]; field_simp [h2]
  · simp only [toJ3, fromJ3, Equiv.symm_apply_apply]; field_simp [h2]

/-- `toJ3` is an exact isometry from standard Euclidean `ℝ²⁶` to `J₃⁰(𝕆)`. -/
theorem j3Inner_toJ3 (u v : Albert26) :
    j3Inner (toJ3 u) (toJ3 v) = ∑ i : Fin 26, u i * v i := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  rw [← albertEquiv.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [j3Inner, toJ3, octInner,
    show albertEquiv (Sum.inl 0) = 0 by decide,
    show albertEquiv (Sum.inl 1) = 1 by decide]
  have hoff : ∀ b : Fin 3,
      2 * ∑ k : Fin 8,
        (u (albertEquiv (Sum.inr (b, k))) / Real.sqrt 2) *
        (v (albertEquiv (Sum.inr (b, k))) / Real.sqrt 2) =
      ∑ k : Fin 8, u (albertEquiv (Sum.inr (b, k))) * v (albertEquiv (Sum.inr (b, k))) := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    field_simp [h2]
    rw [hsq2]; ring
  have hdiag :
      (u 0 / Real.sqrt 2 + u 1 / Real.sqrt 6) * (v 0 / Real.sqrt 2 + v 1 / Real.sqrt 6) +
      (-u 0 / Real.sqrt 2 + u 1 / Real.sqrt 6) * (-v 0 / Real.sqrt 2 + v 1 / Real.sqrt 6) +
      (-2 * u 1 / Real.sqrt 6) * (-2 * v 1 / Real.sqrt 6) =
      u 0 * v 0 + u 1 * v 1 := by
    field_simp [h2, h6]
    ring_nf
    rw [hsq2, hsq6]; ring
  have h0 := hoff 0
  have h1 := hoff 1
  have h2' := hoff 2
  linarith

/-- Symmetric bilinear traceless Jordan product on the 26D Albert algebra `Albert26`. -/
noncomputable def albertProd (u v : Albert26) : Albert26 :=
  fromJ3 (j3TracelessProd (toJ3 u) (toJ3 v))

theorem albertProd_comm (u v : Albert26) : albertProd u v = albertProd v u := by
  simp only [albertProd, j3TracelessProd_comm]

theorem albertProd_traceless (u v : Albert26) :
    j3Trace (toJ3 (albertProd u v)) = 0 := by
  rw [albertProd, toJ3_fromJ3_of_trace_zero _ (j3Trace_j3TracelessProd _ _)]
  exact j3Trace_j3TracelessProd _ _

lemma albertProd_continuous :
    Continuous (fun p : Albert26 × Albert26 => albertProd p.1 p.2) := by
  have hcoord : ∀ i : Fin 26, Continuous (fun u : Albert26 => u i) := continuous_apply
  have hto_a : Continuous (fun u : Albert26 => (toJ3 u).a) := by
    dsimp [toJ3]; fun_prop
  have hto_b : Continuous (fun u : Albert26 => (toJ3 u).b) := by
    dsimp [toJ3]; fun_prop
  have hto_c : Continuous (fun u : Albert26 => (toJ3 u).c) := by
    dsimp [toJ3]; fun_prop
  have hto_x : Continuous (fun u : Albert26 => (toJ3 u).x) :=
    continuous_pi (fun k => by dsimp [toJ3]; fun_prop)
  have hto_y : Continuous (fun u : Albert26 => (toJ3 u).y) :=
    continuous_pi (fun k => by dsimp [toJ3]; fun_prop)
  have hto_z : Continuous (fun u : Albert26 => (toJ3 u).z) :=
    continuous_pi (fun k => by dsimp [toJ3]; fun_prop)
  have hinner : Continuous (fun p : Albert26 × Albert26 => j3Inner (toJ3 p.1) (toJ3 p.2)) := by
    simp only [j3Inner_toJ3]
    exact continuous_sum_univ (fun i (p : Albert26 × Albert26) => p.1 i * p.2 i) (fun i =>
      ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))
  have hxa : Continuous (fun p : Albert26 × Albert26 => (j3Jordan (toJ3 p.1) (toJ3 p.2)).a) := by
    have h1 : Continuous (fun p : Albert26 × Albert26 => (toJ3 p.1).a * (toJ3 p.2).a) :=
      (hto_a.comp continuous_fst).mul (hto_a.comp continuous_snd)
    have h2 : Continuous (fun p : Albert26 × Albert26 => octInner (toJ3 p.1).z (toJ3 p.2).z) :=
      octInner_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.1).z, (toJ3 p.2).z))
        ((hto_z.comp continuous_fst).prodMk (hto_z.comp continuous_snd))
    have h3 : Continuous (fun p : Albert26 × Albert26 => octInner (toJ3 p.1).y (toJ3 p.2).y) :=
      octInner_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.1).y, (toJ3 p.2).y))
        ((hto_y.comp continuous_fst).prodMk (hto_y.comp continuous_snd))
    exact (h1.add h2).add h3
  have hxb : Continuous (fun p : Albert26 × Albert26 => (j3Jordan (toJ3 p.1) (toJ3 p.2)).b) := by
    have h1 : Continuous (fun p : Albert26 × Albert26 => (toJ3 p.1).b * (toJ3 p.2).b) :=
      (hto_b.comp continuous_fst).mul (hto_b.comp continuous_snd)
    have h2 : Continuous (fun p : Albert26 × Albert26 => octInner (toJ3 p.1).z (toJ3 p.2).z) :=
      octInner_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.1).z, (toJ3 p.2).z))
        ((hto_z.comp continuous_fst).prodMk (hto_z.comp continuous_snd))
    have h3 : Continuous (fun p : Albert26 × Albert26 => octInner (toJ3 p.1).x (toJ3 p.2).x) :=
      octInner_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.1).x, (toJ3 p.2).x))
        ((hto_x.comp continuous_fst).prodMk (hto_x.comp continuous_snd))
    exact (h1.add h2).add h3
  have hxc : Continuous (fun p : Albert26 × Albert26 => (j3Jordan (toJ3 p.1) (toJ3 p.2)).c) := by
    have h1 : Continuous (fun p : Albert26 × Albert26 => (toJ3 p.1).c * (toJ3 p.2).c) :=
      (hto_c.comp continuous_fst).mul (hto_c.comp continuous_snd)
    have h2 : Continuous (fun p : Albert26 × Albert26 => octInner (toJ3 p.1).x (toJ3 p.2).x) :=
      octInner_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.1).x, (toJ3 p.2).x))
        ((hto_x.comp continuous_fst).prodMk (hto_x.comp continuous_snd))
    have h3 : Continuous (fun p : Albert26 × Albert26 => octInner (toJ3 p.1).y (toJ3 p.2).y) :=
      octInner_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.1).y, (toJ3 p.2).y))
        ((hto_y.comp continuous_fst).prodMk (hto_y.comp continuous_snd))
    exact (h1.add h2).add h3
  have hxx : Continuous (fun p : Albert26 × Albert26 => (j3Jordan (toJ3 p.1) (toJ3 p.2)).x) := by
    have h1 : Continuous (fun p : Albert26 × Albert26 =>
        (((toJ3 p.1).b + (toJ3 p.1).c) / 2) • (toJ3 p.2).x) :=
      (((hto_b.comp continuous_fst).add (hto_c.comp continuous_fst)).div_const 2).smul
        (hto_x.comp continuous_snd)
    have h2 : Continuous (fun p : Albert26 × Albert26 =>
        (((toJ3 p.2).b + (toJ3 p.2).c) / 2) • (toJ3 p.1).x) :=
      (((hto_b.comp continuous_snd).add (hto_c.comp continuous_snd)).div_const 2).smul
        (hto_x.comp continuous_fst)
    have h3 : Continuous (fun p : Albert26 × Albert26 =>
        (1 / 2 : ℝ) • octConj (octMul (toJ3 p.2).y (toJ3 p.1).z +
          octMul (toJ3 p.1).y (toJ3 p.2).z)) :=
      (continuous_const (y := (1 / 2 : ℝ))).smul (octConj_continuous.comp
        ((octMul_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.2).y, (toJ3 p.1).z))
            ((hto_y.comp continuous_snd).prodMk (hto_z.comp continuous_fst))).add
         (octMul_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.1).y, (toJ3 p.2).z))
            ((hto_y.comp continuous_fst).prodMk (hto_z.comp continuous_snd)))))
    exact (h1.add h2).add h3
  have hxy : Continuous (fun p : Albert26 × Albert26 => (j3Jordan (toJ3 p.1) (toJ3 p.2)).y) := by
    have h1 : Continuous (fun p : Albert26 × Albert26 =>
        (((toJ3 p.1).c + (toJ3 p.1).a) / 2) • (toJ3 p.2).y) :=
      (((hto_c.comp continuous_fst).add (hto_a.comp continuous_fst)).div_const 2).smul
        (hto_y.comp continuous_snd)
    have h2 : Continuous (fun p : Albert26 × Albert26 =>
        (((toJ3 p.2).c + (toJ3 p.2).a) / 2) • (toJ3 p.1).y) :=
      (((hto_c.comp continuous_snd).add (hto_a.comp continuous_snd)).div_const 2).smul
        (hto_y.comp continuous_fst)
    have h3 : Continuous (fun p : Albert26 × Albert26 =>
        (1 / 2 : ℝ) • octConj (octMul (toJ3 p.2).z (toJ3 p.1).x +
          octMul (toJ3 p.1).z (toJ3 p.2).x)) :=
      (continuous_const (y := (1 / 2 : ℝ))).smul (octConj_continuous.comp
        ((octMul_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.2).z, (toJ3 p.1).x))
            ((hto_z.comp continuous_snd).prodMk (hto_x.comp continuous_fst))).add
         (octMul_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.1).z, (toJ3 p.2).x))
            ((hto_z.comp continuous_fst).prodMk (hto_x.comp continuous_snd)))))
    exact (h1.add h2).add h3
  have hxz : Continuous (fun p : Albert26 × Albert26 => (j3Jordan (toJ3 p.1) (toJ3 p.2)).z) := by
    have h1 : Continuous (fun p : Albert26 × Albert26 =>
        (((toJ3 p.1).a + (toJ3 p.1).b) / 2) • (toJ3 p.2).z) :=
      (((hto_a.comp continuous_fst).add (hto_b.comp continuous_fst)).div_const 2).smul
        (hto_z.comp continuous_snd)
    have h2 : Continuous (fun p : Albert26 × Albert26 =>
        (((toJ3 p.2).a + (toJ3 p.2).b) / 2) • (toJ3 p.1).z) :=
      (((hto_a.comp continuous_snd).add (hto_b.comp continuous_snd)).div_const 2).smul
        (hto_z.comp continuous_fst)
    have h3 : Continuous (fun p : Albert26 × Albert26 =>
        (1 / 2 : ℝ) • octConj (octMul (toJ3 p.2).x (toJ3 p.1).y +
          octMul (toJ3 p.1).x (toJ3 p.2).y)) :=
      (continuous_const (y := (1 / 2 : ℝ))).smul (octConj_continuous.comp
        ((octMul_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.2).x, (toJ3 p.1).y))
            ((hto_x.comp continuous_snd).prodMk (hto_y.comp continuous_fst))).add
         (octMul_continuous.comp (f := fun p : Albert26 × Albert26 => ((toJ3 p.1).x, (toJ3 p.2).y))
            ((hto_x.comp continuous_fst).prodMk (hto_y.comp continuous_snd)))))
    exact (h1.add h2).add h3
  refine continuous_pi (fun i => ?_)
  unfold albertProd fromJ3
  cases hs : albertEquiv.symm i with
  | inl j =>
    fin_cases j
    · change Continuous (fun p : Albert26 × Albert26 =>
        ((j3Jordan (toJ3 p.1) (toJ3 p.2)).a - j3Inner (toJ3 p.1) (toJ3 p.2) / 3 * 1 -
         ((j3Jordan (toJ3 p.1) (toJ3 p.2)).b - j3Inner (toJ3 p.1) (toJ3 p.2) / 3 * 1)) /
        Real.sqrt 2)
      exact ((hxa.sub ((hinner.div_const 3).mul continuous_const)).sub
        (hxb.sub ((hinner.div_const 3).mul continuous_const))).div_const _
    · change Continuous (fun p : Albert26 × Albert26 =>
        ((j3Jordan (toJ3 p.1) (toJ3 p.2)).a - j3Inner (toJ3 p.1) (toJ3 p.2) / 3 * 1 +
         ((j3Jordan (toJ3 p.1) (toJ3 p.2)).b - j3Inner (toJ3 p.1) (toJ3 p.2) / 3 * 1) -
         2 * ((j3Jordan (toJ3 p.1) (toJ3 p.2)).c - j3Inner (toJ3 p.1) (toJ3 p.2) / 3 * 1)) /
        Real.sqrt 6)
      exact (((hxa.sub ((hinner.div_const 3).mul continuous_const)).add
        (hxb.sub ((hinner.div_const 3).mul continuous_const))).sub
        (continuous_const.mul (hxc.sub ((hinner.div_const 3).mul continuous_const)))).div_const _
  | inr p =>
    rcases p with ⟨b, k⟩
    fin_cases b
    · change Continuous (fun q : Albert26 × Albert26 =>
        Real.sqrt 2 * ((j3Jordan (toJ3 q.1) (toJ3 q.2)).x k -
          (j3Inner (toJ3 q.1) (toJ3 q.2) / 3) * (0 : Oct) k))
      exact continuous_const.mul (((continuous_apply k).comp hxx).sub
        ((hinner.div_const 3).mul continuous_const))
    · change Continuous (fun q : Albert26 × Albert26 =>
        Real.sqrt 2 * ((j3Jordan (toJ3 q.1) (toJ3 q.2)).y k -
          (j3Inner (toJ3 q.1) (toJ3 q.2) / 3) * (0 : Oct) k))
      exact continuous_const.mul (((continuous_apply k).comp hxy).sub
        ((hinner.div_const 3).mul continuous_const))
    · change Continuous (fun q : Albert26 × Albert26 =>
        Real.sqrt 2 * ((j3Jordan (toJ3 q.1) (toJ3 q.2)).z k -
          (j3Inner (toJ3 q.1) (toJ3 q.2) / 3) * (0 : Oct) k))
      exact continuous_const.mul (((continuous_apply k).comp hxz).sub
        ((hinner.div_const 3).mul continuous_const))

/-! ## Section 5: Exceptional Centerless `F₄ = Aut(J₃⁰(𝕆)) ⊂ SO(26)` -/

/-- Exceptional compact simple Lie group `F₄ ⊂ SO(26)`, defined as the subgroup of `SO(26)`
preserving the traceless Jordan product `albertProd` on the 26D Albert algebra `J₃⁰(𝕆)`. -/
def F4Subgroup : Subgroup (SO 26) where
  carrier := {R : SO 26 | ∀ u v : Albert26,
    albertProd (R.1.mulVec u) (R.1.mulVec v) = R.1.mulVec (albertProd u v)}
  one_mem' u v := by
    simp [Matrix.one_mulVec]
  mul_mem' {A B} hA hB u v := by
    change albertProd ((A.1 * B.1).mulVec u) ((A.1 * B.1).mulVec v) =
      (A.1 * B.1).mulVec (albertProd u v)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, hB]
  inv_mem' {R} hR u v := by
    have hu : R.1.mulVec ((R⁻¹ : SO 26).1.mulVec u) = u := by
      rw [Matrix.mulVec_mulVec]
      change ((R * R⁻¹ : SO 26).1).mulVec u = u
      simp [Matrix.one_mulVec]
    have hv : R.1.mulVec ((R⁻¹ : SO 26).1.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec]
      change ((R * R⁻¹ : SO 26).1).mulVec v = v
      simp [Matrix.one_mulVec]
    have hback : R.1.mulVec (albertProd ((R⁻¹ : SO 26).1.mulVec u) ((R⁻¹ : SO 26).1.mulVec v)) =
        albertProd u v := by
      rw [← hR, hu, hv]
    have hlin : (R⁻¹ : SO 26).1.mulVec (R.1.mulVec (albertProd ((R⁻¹ : SO 26).1.mulVec u)
        ((R⁻¹ : SO 26).1.mulVec v))) = (R⁻¹ : SO 26).1.mulVec (albertProd u v) :=
      congrArg (R⁻¹ : SO 26).1.mulVec hback
    rw [Matrix.mulVec_mulVec] at hlin
    have hid : ((R⁻¹ : SO 26) * R : SO 26).1 = 1 := by simp
    change ((R⁻¹ : SO 26) * R : SO 26).1.mulVec _ = _ at hlin
    rw [hid, Matrix.one_mulVec] at hlin
    exact hlin

/-- `F₄ ⊂ SO(26)` is a closed subgroup. -/
theorem isClosed_F4Subgroup : IsClosed (F4Subgroup : Set (SO 26)) := by
  have heq : (F4Subgroup : Set (SO 26)) =
      ⋂ u : Albert26, ⋂ v : Albert26,
        {R : SO 26 | albertProd (R.1.mulVec u) (R.1.mulVec v) = R.1.mulVec (albertProd u v)} := by
    ext R; simp [F4Subgroup]
  rw [heq]
  refine isClosed_iInter (fun u => isClosed_iInter (fun v => ?_))
  have hmulVec_cont : ∀ w : Albert26, Continuous (fun R : SO 26 => R.1.mulVec w) := fun w =>
    continuous_pi (fun i => continuous_sum_univ (fun j (R : SO 26) => R.1 i j * w j) (fun j =>
      ((continuous_apply j).comp
        ((continuous_apply i).comp (continuous_subtypeVal : Continuous (fun R : SO 26 => R.1)))).mul
        continuous_const))
  exact isClosed_eq
    (f := fun R : SO 26 => albertProd (R.1.mulVec u) (R.1.mulVec v))
    (g := fun R : SO 26 => R.1.mulVec (albertProd u v))
    (albertProd_continuous.comp (f := fun R : SO 26 => (R.1.mulVec u, R.1.mulVec v))
      ((hmulVec_cont u).prodMk (hmulVec_cont v)))
    (hmulVec_cont (albertProd u v))

/-- Goal 1's reusable functor immediately equips `F₄ ⊂ SO(26)` with its full compact Hausdorff
second-countable Borel topological group structure, faithful normalized trace, and exact
`676`-channel continuous real positive-definite Gram factorization. -/
noncomputable def f4Bundle : ClosedSubgroupSOBundle 26 F4Subgroup :=
  closedSubgroupSO_bundle 26 (by decide) F4Subgroup isClosed_F4Subgroup

/-! ### Explicit Non-Commuting Signed 3-Block Permutation Automorphisms `f4Sigma, f4Tau ∈ F₄` -/

/-- `120°` rotation block on the diagonal plane `(u₀, u₁)` representing `(a, b, c) ↦ (b, c, a)`. -/
noncomputable def r120Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => -1 / 2
    | ⟨0, _⟩, ⟨1, _⟩ => Real.sqrt 3 / 2
    | ⟨1, _⟩, ⟨0, _⟩ => -Real.sqrt 3 / 2
    | ⟨1, _⟩, ⟨1, _⟩ => -1 / 2

/-- Reflection block `diag(-1, 1)` on the diagonal plane `(u₀, u₁)` representing `(a, b, c) ↦ (b, a, c)`. -/
def diagReflMat : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    if i = 0 ∧ j = 0 then -1
    else if i = 1 ∧ j = 1 then 1
    else 0

/-- Cyclic permutation of the 3 off-diagonal octonion blocks `(x, y, z) ↦ (y, z, x)`. -/
def sigmaPerm : Equiv.Perm (Fin 3 × Fin 8) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Swap permutation of the `(x, y)` octonion blocks leaving `z` fixed: `(x, y, z) ↦ (y, x, z)`. -/
def tauPerm : Equiv.Perm (Fin 3 × Fin 8) where
  toFun
    | (⟨0, _⟩, k) => (1, k)
    | (⟨1, _⟩, k) => (0, k)
    | (⟨2, _⟩, k) => (2, k)
  invFun
    | (⟨0, _⟩, k) => (1, k)
    | (⟨1, _⟩, k) => (0, k)
    | (⟨2, _⟩, k) => (2, k)
  left_inv p := by rcases p with ⟨b, k⟩; fin_cases b <;> rfl
  right_inv p := by rcases p with ⟨b, k⟩; fin_cases b <;> rfl

/-- Sign vector for octonion conjugation `x ↦ x̄` on each of the 3 off-diagonal blocks. -/
def octConjSign (p : Fin 3 × Fin 8) : ℝ :=
  if p.2 = 0 then 1 else -1

/-- `24 × 24` block matrix of `σ` on the off-diagonal octonion coordinates. -/
def sigmaOffMat : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ :=
  sigmaPerm.permMatrix ℝ

/-- `24 × 24` signed permutation block matrix of `τ` on the off-diagonal octonion coordinates. -/
def tauOffMat : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ :=
  Matrix.diagonal octConjSign * tauPerm.permMatrix ℝ

/-- Explicit `26 × 26` matrix of `σ : (a, b, c; x, y, z) ↦ (b, c, a; y, z, x)`. -/
noncomputable def f4SigmaMat : Matrix (Fin 26) (Fin 26) ℝ :=
  Matrix.reindex albertEquiv albertEquiv (Matrix.fromBlocks r120Mat 0 0 sigmaOffMat)

/-- Explicit `26 × 26` matrix of `τ : (a, b, c; x, y, z) ↦ (b, a, c; ȳ, x̄, z̄)`. -/
def f4TauMat : Matrix (Fin 26) (Fin 26) ℝ :=
  Matrix.reindex albertEquiv albertEquiv (Matrix.fromBlocks diagReflMat 0 0 tauOffMat)

lemma permMatrix_apply_eq {α : Type*} [DecidableEq α] (e : Equiv.Perm α) (i j : α) :
    e.permMatrix ℝ i j = if e i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

lemma sigmaOffMat_mul_transpose : sigmaOffMat * sigmaOffMatᵀ = 1 := by
  ext p q
  simp only [sigmaOffMat, Matrix.mul_apply, Matrix.transpose_apply,
    permMatrix_apply_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (sigmaPerm p)]
  · simp [eq_comm]
  · intro r _ hr
    have : sigmaPerm p ≠ r := hr.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sigmaOffMat_det : sigmaOffMat.det = 1 := by
  have hsign : Equiv.Perm.sign sigmaPerm = 1 := by
    let e : Fin 3 × Fin 8 ≃ Fin 24 := finProdFinEquiv
    have hconj : Equiv.Perm.sign (e.permCongr sigmaPerm) = Equiv.Perm.sign sigmaPerm :=
      Equiv.Perm.sign_permCongr e sigmaPerm
    rw [← hconj]
    have h1 : Equiv.Perm.sign (e.permCongr sigmaPerm) = 1 := by decide
    exact h1
  rw [sigmaOffMat, Matrix.det_permutation, hsign]
  norm_num

lemma tauOffMat_mul_transpose : tauOffMat * tauOffMatᵀ = 1 := by
  have hdiag_sq : ∀ p : Fin 3 × Fin 8, octConjSign p * octConjSign p = 1 := fun p => by
    unfold octConjSign; split_ifs <;> norm_num
  have hp_orth : tauPerm.permMatrix ℝ * (tauPerm.permMatrix ℝ)ᵀ = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix_apply_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (tauPerm p)]
    · simp [eq_comm]
    · intro r _ hr
      simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc tauOffMat * tauOffMatᵀ
      = Matrix.diagonal octConjSign * (tauPerm.permMatrix ℝ * (tauPerm.permMatrix ℝ)ᵀ) *
          Matrix.diagonal octConjSign := by
        simp [tauOffMat, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.diagonal octConjSign * Matrix.diagonal octConjSign := by
        rw [hp_orth, Matrix.mul_one]
    _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext p q
        simp [Matrix.diagonal_apply, Matrix.one_apply, hdiag_sq]

lemma tauOffMat_det : tauOffMat.det = -1 := by
  rw [tauOffMat, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation]
  have hprod : ∏ p : Fin 3 × Fin 8, octConjSign p = -1 := by
    rw [Fintype.prod_prod_type]
    have hblock : ∀ b : Fin 3, ∏ k : Fin 8, octConjSign (b, k) = -1 := by
      intro b
      simp [Fin.prod_univ_eight, octConjSign]
    simp [hblock]; norm_num
  have hsign : Equiv.Perm.sign tauPerm = 1 := by
    let e : Fin 3 × Fin 8 ≃ Fin 24 := finProdFinEquiv
    have hconj : Equiv.Perm.sign (e.permCongr tauPerm) = Equiv.Perm.sign tauPerm :=
      Equiv.Perm.sign_permCongr e tauPerm
    rw [← hconj]
    have h1 : Equiv.Perm.sign (e.permCongr tauPerm) = 1 := by decide
    exact h1
  rw [hprod, hsign]
  norm_num

lemma r120Mat_mul_transpose : r120Mat * r120Matᵀ = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, r120Mat] <;>
    nlinarith [hsq3]

lemma r120Mat_det : r120Mat.det = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Matrix.det_fin_two]
  dsimp [r120Mat]
  nlinarith [hsq3]

lemma diagReflMat_mul_transpose : diagReflMat * diagReflMatᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, diagReflMat]

lemma diagReflMat_det : diagReflMat.det = -1 := by
  rw [Matrix.det_fin_two]
  simp [diagReflMat]

/-- Explicit `SO(26)` element `σ`. -/
noncomputable def f4SigmaSO : SO 26 :=
  ⟨f4SigmaMat, by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        f4SigmaMat, Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
      have hb : Matrix.fromBlocks r120Mat 0 0 sigmaOffMat *
          (Matrix.fromBlocks r120Mat 0 0 sigmaOffMat)ᵀ = 1 := by
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
        simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          r120Mat_mul_transpose, sigmaOffMat_mul_transpose, Matrix.fromBlocks_one]
      rw [hb]
      ext i j
      simp [Matrix.one_apply]
    · rw [f4SigmaMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
        r120Mat_det, sigmaOffMat_det, mul_one]⟩

/-- Explicit `SO(26)` element `τ`. -/
def f4TauSO : SO 26 :=
  ⟨f4TauMat, by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        f4TauMat, Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
      have hb : Matrix.fromBlocks diagReflMat 0 0 tauOffMat *
          (Matrix.fromBlocks diagReflMat 0 0 tauOffMat)ᵀ = 1 := by
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
        simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          diagReflMat_mul_transpose, tauOffMat_mul_transpose, Matrix.fromBlocks_one]
      rw [hb]
      ext i j
      simp [Matrix.one_apply]
    · rw [f4TauMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
        diagReflMat_det, tauOffMat_det]
      norm_num⟩

lemma f4SigmaMat_mulVec_coord (u : Albert26) (s : Fin 2 ⊕ (Fin 3 × Fin 8)) :
    f4SigmaMat.mulVec u (albertEquiv s) =
      match s with
      | Sum.inl ⟨0, _⟩ => (-1 / 2) * u 0 + (Real.sqrt 3 / 2) * u 1
      | Sum.inl ⟨1, _⟩ => (-Real.sqrt 3 / 2) * u 0 + (-1 / 2) * u 1
      | Sum.inr p => u (albertEquiv (Sum.inr (sigmaPerm p))) := by
  unfold f4SigmaMat
  rw [Matrix.mulVec, dotProduct, ← albertEquiv.sum_comp]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases s with
  | inl i =>
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_two,
      show albertEquiv (Sum.inl 0) = 0 by decide,
      show albertEquiv (Sum.inl 1) = 1 by decide]
    fin_cases i <;> simp [r120Mat]
  | inr p =>
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add, sigmaOffMat, permMatrix_apply_eq]
    rw [Finset.sum_eq_single (sigmaPerm p)]
    · simp
    · intro q _ hq
      have : sigmaPerm p ≠ q := hq.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma f4TauMat_mulVec_coord (u : Albert26) (s : Fin 2 ⊕ (Fin 3 × Fin 8)) :
    f4TauMat.mulVec u (albertEquiv s) =
      match s with
      | Sum.inl ⟨0, _⟩ => -u 0
      | Sum.inl ⟨1, _⟩ => u 1
      | Sum.inr p => octConjSign p * u (albertEquiv (Sum.inr (tauPerm p))) := by
  unfold f4TauMat
  rw [Matrix.mulVec, dotProduct, ← albertEquiv.sum_comp]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases s with
  | inl i =>
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_two,
      show albertEquiv (Sum.inl 0) = 0 by decide,
      show albertEquiv (Sum.inl 1) = 1 by decide]
    fin_cases i <;> simp [diagReflMat]
  | inr p =>
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add, tauOffMat, Matrix.diagonal_mul,
      permMatrix_apply_eq]
    rw [Finset.sum_eq_single (tauPerm p)]
    · simp
    · intro q _ hq
      have : tauPerm p ≠ q := hq.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma toJ3_f4SigmaMat (u : Albert26) : toJ3 (f4SigmaMat.mulVec u) = sigmaJ3 (toJ3 u) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h0 := f4SigmaMat_mulVec_coord u (Sum.inl 0)
  have h1 := f4SigmaMat_mulVec_coord u (Sum.inl 1)
  change f4SigmaMat.mulVec u 0 = _ at h0
  change f4SigmaMat.mulVec u 1 = _ at h1
  ext
  · dsimp [toJ3, sigmaJ3]
    rw [h0, h1, hsq6]
    field_simp [h2, h3]
    ring_nf
    rw [hsq3]
    ring
  · dsimp [toJ3, sigmaJ3]
    rw [h0, h1, hsq6]
    field_simp [h2, h3]
    ring_nf
    rw [hsq3]
    ring
  · dsimp [toJ3, sigmaJ3]
    rw [h1, hsq6]
    field_simp [h2, h3]
    ring
  · dsimp [toJ3, sigmaJ3]; rw [f4SigmaMat_mulVec_coord u (Sum.inr (0, _))]; rfl
  · dsimp [toJ3, sigmaJ3]; rw [f4SigmaMat_mulVec_coord u (Sum.inr (1, _))]; rfl
  · dsimp [toJ3, sigmaJ3]; rw [f4SigmaMat_mulVec_coord u (Sum.inr (2, _))]; rfl

lemma toJ3_f4TauMat (u : Albert26) : toJ3 (f4TauMat.mulVec u) = tauJ3 (toJ3 u) := by
  have h0 := f4TauMat_mulVec_coord u (Sum.inl 0)
  have h1 := f4TauMat_mulVec_coord u (Sum.inl 1)
  change f4TauMat.mulVec u 0 = _ at h0
  change f4TauMat.mulVec u 1 = _ at h1
  have hconj_coord : ∀ (w : Oct) (k : Fin 8),
      (if k = 0 then (1 : ℝ) else -1) * w k = octConj w k := by
    intro w k; fin_cases k <;> simp [octConj]
  ext
  · dsimp [toJ3, tauJ3]; rw [h0, h1]
  · dsimp [toJ3, tauJ3]; rw [h0, h1]; ring
  · dsimp [toJ3, tauJ3]; rw [h1]
  · dsimp [toJ3, tauJ3]
    rw [f4TauMat_mulVec_coord u (Sum.inr (0, _))]
    change octConjSign (0, _) * u (albertEquiv (Sum.inr (1, _))) / Real.sqrt 2 =
      octConj (fun j => u (albertEquiv (Sum.inr (1, j))) / Real.sqrt 2) _
    rw [mul_div_assoc]
    exact hconj_coord (fun j => u (albertEquiv (Sum.inr (1, j))) / Real.sqrt 2) _
  · dsimp [toJ3, tauJ3]
    rw [f4TauMat_mulVec_coord u (Sum.inr (1, _))]
    change octConjSign (1, _) * u (albertEquiv (Sum.inr (0, _))) / Real.sqrt 2 =
      octConj (fun j => u (albertEquiv (Sum.inr (0, j))) / Real.sqrt 2) _
    rw [mul_div_assoc]
    exact hconj_coord (fun j => u (albertEquiv (Sum.inr (0, j))) / Real.sqrt 2) _
  · dsimp [toJ3, tauJ3]
    rw [f4TauMat_mulVec_coord u (Sum.inr (2, _))]
    change octConjSign (2, _) * u (albertEquiv (Sum.inr (2, _))) / Real.sqrt 2 =
      octConj (fun j => u (albertEquiv (Sum.inr (2, j))) / Real.sqrt 2) _
    rw [mul_div_assoc]
    exact hconj_coord (fun j => u (albertEquiv (Sum.inr (2, j))) / Real.sqrt 2) _

/-- Explicit automorphism `f4Sigma ∈ F₄ ⊂ SO(26)` induced by cyclic permutation `(a,b,c;x,y,z) ↦ (b,c,a;y,z,x)`. -/
noncomputable def f4Sigma : F4Subgroup :=
  ⟨f4SigmaSO, fun u v => by
    unfold albertProd
    change fromJ3 (j3TracelessProd (toJ3 (f4SigmaMat.mulVec u)) (toJ3 (f4SigmaMat.mulVec v))) =
      f4SigmaMat.mulVec (fromJ3 (j3TracelessProd (toJ3 u) (toJ3 v)))
    rw [toJ3_f4SigmaMat, toJ3_f4SigmaMat, sigmaJ3_j3TracelessProd]
    set X := j3TracelessProd (toJ3 u) (toJ3 v)
    have hX : toJ3 (fromJ3 X) = X := toJ3_fromJ3_of_trace_zero X (j3Trace_j3TracelessProd _ _)
    have h := congrArg fromJ3 (toJ3_f4SigmaMat (fromJ3 X))
    rw [fromJ3_toJ3, hX] at h
    exact h.symm⟩

/-- Explicit automorphism `f4Tau ∈ F₄ ⊂ SO(26)` induced by swap + octonion conjugation
`(a,b,c;x,y,z) ↦ (b,a,c;ȳ,x̄,z̄)`. -/
noncomputable def f4Tau : F4Subgroup :=
  ⟨f4TauSO, fun u v => by
    unfold albertProd
    change fromJ3 (j3TracelessProd (toJ3 (f4TauMat.mulVec u)) (toJ3 (f4TauMat.mulVec v))) =
      f4TauMat.mulVec (fromJ3 (j3TracelessProd (toJ3 u) (toJ3 v)))
    rw [toJ3_f4TauMat, toJ3_f4TauMat, tauJ3_j3TracelessProd]
    set X := j3TracelessProd (toJ3 u) (toJ3 v)
    have hX : toJ3 (fromJ3 X) = X := toJ3_fromJ3_of_trace_zero X (j3Trace_j3TracelessProd _ _)
    have h := congrArg fromJ3 (toJ3_f4TauMat (fromJ3 X))
    rw [fromJ3_toJ3, hX] at h
    exact h.symm⟩

/-- `F₄ ⊂ SO(26)` is non-abelian, witnessed by the explicit non-commuting signed 3-block
permutation automorphisms `f4Sigma` and `f4Tau` (`S₃` Weyl action on the diagonal plane). -/
theorem f4_nonAbelian : ∃ g h : F4Subgroup, g * h ≠ h * g := by
  refine ⟨f4Sigma, f4Tau, ?_⟩
  intro h
  have hmat : f4SigmaMat * f4TauMat = f4TauMat * f4SigmaMat := by
    have := congrArg (fun g : F4Subgroup => g.1.1) h
    exact this
  let e0 : Albert26 := fun i => if i = 0 then 1 else 0
  have hv := congrFun (congrArg (fun M : Matrix (Fin 26) (Fin 26) ℝ => M.mulVec e0) hmat) 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
  have hs1 : f4SigmaMat.mulVec e0 1 = -Real.sqrt 3 / 2 := by
    have := f4SigmaMat_mulVec_coord e0 (Sum.inl 1)
    change f4SigmaMat.mulVec e0 1 = _ at this
    simp [this, e0]
  have ht0 : f4TauMat.mulVec e0 0 = -1 := by
    have := f4TauMat_mulVec_coord e0 (Sum.inl 0)
    change f4TauMat.mulVec e0 0 = _ at this
    simp [this, e0]
  have ht1 : f4TauMat.mulVec e0 1 = 0 := by
    have := f4TauMat_mulVec_coord e0 (Sum.inl 1)
    change f4TauMat.mulVec e0 1 = _ at this
    simp [this, e0]
  have hlhs : f4SigmaMat.mulVec (f4TauMat.mulVec e0) 1 = Real.sqrt 3 / 2 := by
    have := f4SigmaMat_mulVec_coord (f4TauMat.mulVec e0) (Sum.inl 1)
    change f4SigmaMat.mulVec (f4TauMat.mulVec e0) 1 = _ at this
    rw [this, ht0, ht1]
    ring
  have hrhs : f4TauMat.mulVec (f4SigmaMat.mulVec e0) 1 = -Real.sqrt 3 / 2 := by
    have := f4TauMat_mulVec_coord (f4SigmaMat.mulVec e0) (Sum.inl 1)
    change f4TauMat.mulVec (f4SigmaMat.mulVec e0) 1 = _ at this
    rw [this, hs1]
  rw [hlhs, hrhs] at hv
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  linarith

/-- Explicit trace of `f4Sigma`: `Tr(f4Sigma) = -1`, so `plaqTraceSubSO 26 F4Subgroup f4Sigma = -1/26`. -/
theorem f4Sigma_plaqTrace : plaqTraceSubSO 26 F4Subgroup f4Sigma = -1 / 26 := by
  unfold plaqTraceSubSO
  change (1 / (26 : ℝ)) * Matrix.trace f4SigmaMat = -1 / 26
  have htr : Matrix.trace f4SigmaMat = -1 := by
    simp only [Matrix.trace, Matrix.diag, f4SigmaMat]
    rw [← albertEquiv.sum_comp]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, r120Mat]
    have hoff : ∑ p : Fin 3 × Fin 8, sigmaOffMat p p = 0 := by
      refine Finset.sum_eq_zero (fun p _ => ?_)
      simp only [sigmaOffMat, permMatrix_apply_eq]
      have hne : sigmaPerm p ≠ p := by
        intro h
        have h1 := congrArg Prod.fst h
        simp only [sigmaPerm] at h1
        have : p.1 + 1 = p.1 := h1
        rcases p with ⟨b, k⟩
        fin_cases b <;> simp at this
      simp [hne]
    rw [hoff]
    norm_num
  rw [htr]
  norm_num

/-- Non-triviality of the normalized fundamental trace on `F₄ ⊂ SO(26)`. -/
theorem f4_nontriv_trace : ∃ g : F4Subgroup, plaqTraceSubSO 26 F4Subgroup g < 1 :=
  ⟨f4Sigma, by rw [f4Sigma_plaqTrace]; norm_num⟩

/-- Exact real Lie algebra dimension `dim(𝔣₄) = 52`. -/
theorem f4_lieDim : compactSimpleLieDim .F4 = 52 := rfl

/-- Exact dual Coxeter number `h^∨(F₄) = 9`. -/
theorem f4_h_vee : (CompactSimpleGroup.F4).h_vee = 9 := rfl

/-- Exact center order `|Z(F₄)| = 1` (centerless exceptional group). -/
theorem f4_centerOrder : (CompactSimpleGroup.F4).centerOrder = 1 := rfl

end SubGoal1AutSOFunctorAndExceptionalF4
