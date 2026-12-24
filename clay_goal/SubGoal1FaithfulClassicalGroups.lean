import ClayMillenniumTargetHardened
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Compactness.Compact

/-!
# Sub-Goal 1: Faithful Classical Orthogonal Realizations (`SO(3)`, `SO(2n+1)`, `SO(2n)`)

This standalone file (0 `sorry`, 0 warnings under `-DwarningAsError=true`, strictly
`[propext, Classical.choice, Quot.sound]`) constructs concrete, faithful Mathlib realizations
`ClayMillenniumTargetHardened.FaithfulCompactSimpleLieRealization` for all three orthogonal
compact simple Lie group families in `YMMassGapClosures.CompactSimpleGroup`:

1. **`SO(m)` for every `m ≥ 3`** on `Matrix.specialOrthogonalGroup (Fin m) ℝ`:
   - `plaqTraceSO m R := (1 / (m : ℝ)) * Matrix.trace R.1`,
   - exact `m * m`-channel continuous real positive-definite Gram factorization
     `plaqTraceSO m (A * B⁻¹) = ∑ r : Fin (m * m), soGramMap m r A * soGramMap m r B`,
   - exact faithfulness `plaqTraceSO m R = 1 ↔ R = 1` (via `‖R - 1‖_F² = 2m - 2 Tr R`),
   - `|plaqTraceSO m R| ≤ 1`, conjugation invariance, inverse invariance,
   - `nonAbelian` via explicit 90° rotations in the `(0, 1)` and `(0, 2)` planes,
   - `h_nontriv_trace` via `diag(-1, -1, 1, ..., 1)`,
   - `PathConnectedSpace` / `ConnectedSpace` by induction on `m` using elementary embedded
     `SO(2)` Givens rotations `(cos θ, sin θ)`,
   - `CompactSpace`, `T2Space`, `SecondCountableTopology`, `IsTopologicalGroup`,
     `MeasurableSpace`, `BorelSpace`.

2. **All three orthogonal `FaithfulCompactSimpleLieRealization` instances:**
   - `faithfulSO3Realization : FaithfulCompactSimpleLieRealization .SO3`
     (`m = 3`, `lieDim = 3`, `dualCoxeter = 2`, plus proved `so3_center_trivial`),
   - `faithfulSOOddRealization (n : ℕ) (hn : 2 ≤ n) : FaithfulCompactSimpleLieRealization (.SO_odd n hn)`
     (`m = 2 * n + 1`, `lieDim = n * (2 * n + 1)`, `dualCoxeter = 2 * n - 1`),
   - `faithfulSOEvenRealization (n : ℕ) (hn : 4 ≤ n) : FaithfulCompactSimpleLieRealization (.SO_even n hn)`
     (`m = 2 * n`, `lieDim = n * (2 * n - 1)`, `dualCoxeter = 2 * n - 2`).

3. **Dobrushin-to-`HardenedCrossoverBridgeData` specializations:**
   - `so_dobrushin_cluster_to_hardened_crossover` (general helper for any `G` and `R`),
   - `so3_dobrushin_cluster_to_hardened_crossover`,
   - `soOdd_dobrushin_cluster_to_hardened_crossover`,
   - `soEven_dobrushin_cluster_to_hardened_crossover`.
-/

open YMMassGapClosures ClayMillenniumTarget ClayMillenniumTargetHardened
open MeasureTheory TopologicalSpace Filter
open scoped Topology BigOperators Matrix

namespace SubGoal1FaithfulClassicalGroups

/-! ## Section 1: Basic Matrix & Topological Properties of `SO(m)` -/

/-- The real special orthogonal group `SO(m) = Matrix.specialOrthogonalGroup (Fin m) ℝ`. -/
abbrev SO (m : ℕ) : Type := Matrix.specialOrthogonalGroup (Fin m) ℝ

lemma so_mul_transpose {m : ℕ} (R : SO m) : R.1 * R.1ᵀ = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma so_transpose_mul {m : ℕ} (R : SO m) : R.1ᵀ * R.1 = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma so_det {m : ℕ} (R : SO m) : R.1.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2

@[simp] lemma so_one_val {m : ℕ} : ((1 : SO m) : Matrix (Fin m) (Fin m) ℝ) = 1 := rfl
@[simp] lemma so_mul_val {m : ℕ} (A B : SO m) :
    ((A * B : SO m) : Matrix (Fin m) (Fin m) ℝ) = A.1 * B.1 := rfl

lemma so_inv_val {m : ℕ} (R : SO m) :
    ((R⁻¹ : SO m) : Matrix (Fin m) (Fin m) ℝ) = R.1ᵀ := by
  have hmul : R.1ᵀ * R.1 = 1 := so_transpose_mul R
  have hmul' : (R⁻¹ : SO m).1 * R.1 = 1 := by
    change ((R⁻¹ * R : SO m) : Matrix (Fin m) (Fin m) ℝ) = 1
    simp
  calc (R⁻¹ : SO m).1
      = (R⁻¹ : SO m).1 * 1 := (Matrix.mul_one _).symm
    _ = (R⁻¹ : SO m).1 * (R.1 * R.1ᵀ) := by rw [so_mul_transpose R]
    _ = ((R⁻¹ : SO m).1 * R.1) * R.1ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * R.1ᵀ := by rw [hmul']
    _ = R.1ᵀ := Matrix.one_mul _

lemma so_row_norm_sq_eq_one {m : ℕ} (R : SO m) (i : Fin m) :
    ∑ j : Fin m, (R.1 i j) ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) (so_mul_transpose R)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h

lemma so_col_norm_sq_eq_one {m : ℕ} (R : SO m) (j : Fin m) :
    ∑ i : Fin m, (R.1 i j) ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j j) (so_transpose_mul R)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h

lemma so_entry_abs_le_one {m : ℕ} (R : SO m) (i j : Fin m) : |R.1 i j| ≤ 1 := by
  have hsq : (R.1 i j) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun l _ => sq_nonneg (R.1 i l)) (Finset.mem_univ j)).trans_eq
      (so_row_norm_sq_eq_one R i)
  have hmul : |R.1 i j| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (R.1 i j)]

instance instIsTopologicalGroupSO (m : ℕ) : IsTopologicalGroup (SO m) where
  continuous_mul :=
    Continuous.subtype_mk
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))
      _
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi (fun i => continuous_pi (fun j => ?_))
    have hval : Continuous (fun R : SO m => R.1) := continuous_subtypeVal
    have hent : Continuous (fun R : SO m => R.1 j i) :=
      (continuous_apply i).comp ((continuous_apply j).comp hval)
    exact hent.congr (fun R => by
      change R.1 j i = (R⁻¹ : SO m).1 i j
      rw [so_inv_val R, Matrix.transpose_apply])

instance instSecondCountableSO (m : ℕ) : SecondCountableTopology (SO m) := by
  let f : SO m → (Fin m → Fin m → ℝ) := fun R => R.1
  have hind : Topology.IsInducing f := Topology.IsInducing.subtypeVal
  exact hind.secondCountableTopology

instance instCompactSpaceSO (m : ℕ) : CompactSpace (SO m) := by
  let box : Set (Matrix (Fin m) (Fin m) ℝ) :=
    Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1))
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hclosed_orth : IsClosed {M : Matrix (Fin m) (Fin m) ℝ | M * Mᵀ = 1} := by
    have hcont : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => M * Mᵀ) :=
      continuous_id.mul (continuous_pi (fun i => continuous_pi (fun j =>
        (continuous_apply i).comp (continuous_apply j))))
    exact isClosed_eq hcont continuous_const
  have hclosed_det : IsClosed {M : Matrix (Fin m) (Fin m) ℝ | M.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hset_eq : (Matrix.specialOrthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) =
      {M | M * Mᵀ = 1} ∩ {M | M.det = 1} := by
    ext M
    simp [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hclosed : IsClosed (Matrix.specialOrthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
    rw [hset_eq]
    exact hclosed_orth.inter hclosed_det
  have hsub : (Matrix.specialOrthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) ⊆ box := by
    intro M hM i _ j _
    have h := so_entry_abs_le_one ⟨M, hM⟩ i j
    exact abs_le.mp h
  exact isCompact_iff_compactSpace.mp (hbox_compact.of_isClosed_subset hclosed hsub)

noncomputable instance instMeasurableSO (m : ℕ) : MeasurableSpace (SO m) := borel (SO m)
noncomputable instance instBorelSO (m : ℕ) : BorelSpace (SO m) := ⟨rfl⟩

/-! ## Section 2: Normalized Plaquette Trace, Faithfulness & Positive-Definite Gram Map -/

/-- Normalized fundamental plaquette trace on `SO(m)`: `(1 / m) * Tr(R)`. -/
noncomputable def plaqTraceSO (m : ℕ) (R : SO m) : ℝ :=
  (1 / (m : ℝ)) * Matrix.trace R.1

lemma plaqTraceSO_continuous (m : ℕ) : Continuous (plaqTraceSO m) :=
  continuous_const.mul (continuous_subtypeVal : Continuous (fun R : SO m => R.1)).matrix_trace

lemma plaqTraceSO_one (m : ℕ) (hm : 3 ≤ m) : plaqTraceSO m 1 = 1 := by
  have hpos : (0 : ℝ) < (m : ℝ) := by positivity
  unfold plaqTraceSO
  rw [so_one_val, Matrix.trace_one, Fintype.card_fin]
  field_simp [hpos.ne']

/-- Exact faithfulness `plaqTraceSO m R = 1 ↔ R = 1` via the Frobenius identity
`‖R - 1‖_F² = 2 m - 2 Tr R`. -/
lemma plaqTraceSO_eq_one_iff (m : ℕ) (hm : 3 ≤ m) (R : SO m) :
    plaqTraceSO m R = 1 ↔ R = 1 := by
  have hpos : (0 : ℝ) < (m : ℝ) := by positivity
  constructor
  · intro h
    have htr : Matrix.trace R.1 = (m : ℝ) := by
      unfold plaqTraceSO at h
      field_simp [hpos.ne'] at h
      linarith
    have hfrob : ∑ i : Fin m, ∑ j : Fin m, ((R.1 - 1) i j) ^ 2 = 0 := by
      have hsum_eq : ∑ i : Fin m, ∑ j : Fin m, ((R.1 - 1) i j) ^ 2 =
          Matrix.trace ((R.1 - 1) * (R.1 - 1)ᵀ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [hsum_eq]
      have hexp : (R.1 - 1) * (R.1 - 1)ᵀ = R.1 * R.1ᵀ - R.1 - R.1ᵀ + 1 := by
        simp only [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub, one_mul, mul_one]
        abel
      rw [hexp, so_mul_transpose R]
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_transpose,
        Fintype.card_fin, htr]
      ring
    apply Subtype.ext
    ext i j
    have hrow_zero : ∑ j' : Fin m, ((R.1 - 1) i j') ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum (f := fun i' => ∑ j' : Fin m, ((R.1 - 1) i' j') ^ 2)
          (fun i' _ => Finset.sum_nonneg (fun j' _ => sq_nonneg _))
          (Finset.mem_univ i)).trans_eq hfrob)
        (Finset.sum_nonneg (fun j' _ => sq_nonneg _))
    have hij_sq : ((R.1 - 1) i j) ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun j' _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hrow_zero)
        (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij_sq)
  · intro h; rw [h]; exact plaqTraceSO_one m hm

lemma plaqTraceSO_abs_le_one (m : ℕ) (hm : 3 ≤ m) (R : SO m) :
    |plaqTraceSO m R| ≤ 1 := by
  have hpos : (0 : ℝ) < (m : ℝ) := by positivity
  unfold plaqTraceSO
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hpos)]
  have hsum : |Matrix.trace R.1| ≤ (m : ℝ) := by
    calc |Matrix.trace R.1|
        = |∑ i : Fin m, R.1 i i| := by simp [Matrix.trace, Matrix.diag]
      _ ≤ ∑ i : Fin m, |R.1 i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun i _ => so_entry_abs_le_one R i i)
      _ = (m : ℝ) := by simp
  calc (1 / (m : ℝ)) * |Matrix.trace R.1|
      ≤ (1 / (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp [hpos.ne']

lemma plaqTraceSO_conj (m : ℕ) (H R : SO m) :
    plaqTraceSO m (H * R * H⁻¹) = plaqTraceSO m R := by
  unfold plaqTraceSO
  congr 1
  change Matrix.trace (H.1 * R.1 * (H⁻¹ : SO m).1) = Matrix.trace R.1
  rw [so_inv_val H, Matrix.trace_mul_comm, ← Matrix.mul_assoc, so_transpose_mul H, Matrix.one_mul]

lemma plaqTraceSO_inv (m : ℕ) (R : SO m) :
    plaqTraceSO m R⁻¹ = plaqTraceSO m R := by
  unfold plaqTraceSO
  have htr : Matrix.trace (R⁻¹ : SO m).1 = Matrix.trace R.1 := by
    rw [so_inv_val R, Matrix.trace_transpose]
  rw [htr]

/-- Continuous `m * m`-channel real positive-definite Gram feature map on `SO(m)`. -/
noncomputable def soGramMap (m : ℕ) (r : Fin (m * m)) (R : SO m) : ℝ :=
  let p := finProdFinEquiv.symm r
  (1 / Real.sqrt (m : ℝ)) * R.1 p.1 p.2

lemma soGramMap_continuous (m : ℕ) (r : Fin (m * m)) :
    Continuous (soGramMap m r) := by
  unfold soGramMap
  exact continuous_const.mul
    ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtypeVal))

/-- Exact `m * m`-channel continuous real positive-definite Gram factorization on `SO(m)`
for every `m ≥ 3`. -/
theorem so_plaqTrace_pos_def (m : ℕ) (hm : 3 ≤ m) (A B : SO m) :
    plaqTraceSO m (A * B⁻¹) = ∑ r : Fin (m * m), soGramMap m r A * soGramMap m r B := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsqrt_sq : (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) = 1 / (m : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hm_pos.le]
  rw [← finProdFinEquiv.sum_comp]
  have hsum : ∑ p : Fin m × Fin m,
      soGramMap m (finProdFinEquiv p) A * soGramMap m (finProdFinEquiv p) B =
      (1 / (m : ℝ)) * ∑ p : Fin m × Fin m, A.1 p.1 p.2 * B.1 p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [soGramMap, Equiv.symm_apply_apply]
    calc (1 / Real.sqrt (m : ℝ)) * A.1 p.1 p.2 * ((1 / Real.sqrt (m : ℝ)) * B.1 p.1 p.2)
        = ((1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (m : ℝ))) * (A.1 p.1 p.2 * B.1 p.1 p.2) := by
          ring
      _ = (1 / (m : ℝ)) * (A.1 p.1 p.2 * B.1 p.1 p.2) := by rw [hsqrt_sq]
  rw [hsum, Fintype.sum_prod_type]
  unfold plaqTraceSO
  have htr : Matrix.trace (A * B⁻¹ : SO m).1 =
      ∑ i : Fin m, ∑ j : Fin m, A.1 i j * B.1 i j := by
    change Matrix.trace (A.1 * (B⁻¹ : SO m).1) = _
    rw [so_inv_val B]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [htr]

/-! ## Section 3: Embedded `SO(2)` Givens Rotations & Path-Connectedness -/

/-- Embed a real `2 × 2` matrix `M` into the `(0, k)` coordinate plane of an `m × m` matrix
(`k ≠ 0`), fixing all other coordinates. -/
def embed2x2Real {m : ℕ} [NeZero m] (k : Fin m) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    if i = 0 ∧ j = 0 then M 0 0
    else if i = 0 ∧ j = k then M 0 1
    else if i = k ∧ j = 0 then M 1 0
    else if i = k ∧ j = k then M 1 1
    else if i = j then 1
    else 0

lemma embed2x2Real_one {m : ℕ} [NeZero m] (k : Fin m) :
    embed2x2Real k 1 = 1 := by
  ext i j
  unfold embed2x2Real
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
    by_cases hik : i = k <;> by_cases hjk : j = k
  all_goals simp_all [Matrix.one_apply]

lemma embed2x2Real_transpose {m : ℕ} [NeZero m] (k : Fin m) (hk : k ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (embed2x2Real k M)ᵀ = embed2x2Real k Mᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, embed2x2Real]
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
    by_cases hik : i = k <;> by_cases hjk : j = k
  all_goals try (exact absurd (hi0.symm.trans hik) hk.symm)
  all_goals try (exact absurd (hj0.symm.trans hjk) hk.symm)
  all_goals simp_all [eq_comm]

lemma embed2x2Real_mul {m : ℕ} [NeZero m] (k : Fin m) (hk : k ≠ 0)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    embed2x2Real k A * embed2x2Real k B = embed2x2Real k (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  have h0k : (0 : Fin m) ≠ k := hk.symm
  have hsum2 : ∀ f : Fin m → ℝ,
      (∀ l, l ≠ 0 → l ≠ k → f l = 0) →
      ∑ l : Fin m, f l = f 0 + f k := by
    intro f hf
    have hs : ∑ l : Fin m, f l = ∑ l ∈ ({0, k} : Finset (Fin m)), f l := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro l _ hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact hf l hl.1 hl.2
    rw [hs, Finset.sum_pair h0k]
  have hrow_out : ∀ r : Fin m, r ≠ 0 → r ≠ k → ∀ c : Fin m,
      embed2x2Real k A r c = if r = c then 1 else 0 := by
    intro r hr0 hrk c; simp [embed2x2Real, hr0, hrk]
  have hcol_out : ∀ c : Fin m, c ≠ 0 → c ≠ k → ∀ r : Fin m,
      embed2x2Real k B r c = if r = c then 1 else 0 := by
    intro c hc0 hck r; simp [embed2x2Real, hc0, hck]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0
      rw [hsum2 _ (fun l hl0 hlk => by simp [embed2x2Real, hl0, hlk, Ne.symm hl0])]
      simp [embed2x2Real, hk, h0k, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hjk : j = k
      · subst hjk
        rw [hsum2 _ (fun l hl0 hlk => by simp [embed2x2Real, hl0, hlk, Ne.symm hl0])]
        simp [embed2x2Real, hk, Matrix.mul_apply, Fin.sum_univ_two]
      · have hzero : ∑ l : Fin m, embed2x2Real k A 0 l * embed2x2Real k B l j = 0 :=
          Finset.sum_eq_zero (fun l _ => by
            rw [hcol_out j hj0 hjk l]
            by_cases hlj : l = j
            · subst hlj; simp [embed2x2Real, hj0, hjk, Ne.symm hj0]
            · simp [hlj])
        rw [hzero]
        simp [embed2x2Real, hj0, hjk, Ne.symm hj0]
  · by_cases hik : i = k
    · by_cases hj0 : j = 0
      · rw [hik, hj0]
        rw [hsum2 _ (fun l hl0 hlk => by simp [embed2x2Real, hl0, hlk, Ne.symm hlk])]
        simp [embed2x2Real, hk, h0k, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hjk : j = k
        · rw [hik, hjk]
          rw [hsum2 _ (fun l hl0 hlk => by simp [embed2x2Real, hl0, hlk, Ne.symm hlk])]
          simp [embed2x2Real, hk, h0k, Matrix.mul_apply, Fin.sum_univ_two]
        · have hzero : ∑ l : Fin m, embed2x2Real k A k l * embed2x2Real k B l j = 0 :=
            Finset.sum_eq_zero (fun l _ => by
              rw [hcol_out j hj0 hjk l]
              by_cases hlj : l = j
              · subst hlj; simp [embed2x2Real, hj0, hjk, Ne.symm hjk]
              · simp [hlj])
          rw [hik, hzero]
          simp [embed2x2Real, hj0, hjk, Ne.symm hjk]
    · have hsingle : ∑ l : Fin m, embed2x2Real k A i l * embed2x2Real k B l j =
          embed2x2Real k B i j := by
        rw [Finset.sum_eq_single i]
        · rw [hrow_out i hi0 hik i]; simp
        · intro l _ hli; rw [hrow_out i hi0 hik l]; simp [Ne.symm hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsingle]
      simp [embed2x2Real, hi0, hik]

lemma embed2x2Real_det {m : ℕ} [NeZero m] (k : Fin m) (hk : k ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (embed2x2Real k M).det = M.det := by
  have hm : 2 ≤ m := by
    by_contra hlt
    have hk0 : k.val = 0 := by omega
    exact hk (Fin.ext hk0)
  let idx1 : Fin m := ⟨1, by omega⟩
  have h10 : idx1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [idx1] at this
  let σ : Equiv.Perm (Fin m) := Equiv.swap k idx1
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hk.symm h10.symm
  have hσk : σ k = idx1 := Equiv.swap_apply_left k idx1
  have hdet_eq : (embed2x2Real k M).det =
      ((embed2x2Real k M).submatrix σ.symm σ.symm).det :=
    (Matrix.det_reindex_self σ (embed2x2Real k M)).symm
  rw [hdet_eq]
  have hsub : (embed2x2Real k M).submatrix σ.symm σ.symm = embed2x2Real idx1 M := by
    ext i j
    simp only [Matrix.submatrix_apply, embed2x2Real]
    have h0 : ∀ x, σ.symm x = 0 ↔ x = 0 := fun x => by rw [Equiv.symm_apply_eq, hσ0]
    have h1 : ∀ x, σ.symm x = k ↔ x = idx1 := fun x => by rw [Equiv.symm_apply_eq, hσk]
    simp [h0, h1, σ.symm.injective.eq_iff]
  rw [hsub, Matrix.det_apply, Matrix.det_fin_two]
  have hpair : ∀ τ : Equiv.Perm (Fin m),
      (∃ i : Fin m, i ≠ 0 ∧ i ≠ idx1 ∧ τ i ≠ i) →
      (∏ i : Fin m, embed2x2Real idx1 M (τ i) i) = 0 := by
    rintro τ ⟨i, hi0, hi1, hτi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [embed2x2Real, hi0, hi1, hτi])
  let τ1 : Equiv.Perm (Fin m) := 1
  let τ2 : Equiv.Perm (Fin m) := Equiv.swap 0 idx1
  have hτ_ne : τ1 ≠ τ2 := by
    intro h
    have h0 := congrArg (fun τ : Equiv.Perm (Fin m) => τ 0) h
    simp [τ1, τ2, h10.symm] at h0
  have hsum :
      ∑ τ : Equiv.Perm (Fin m), Equiv.Perm.sign τ • ∏ i : Fin m, embed2x2Real idx1 M (τ i) i =
        ∑ τ ∈ ({τ1, τ2} : Finset (Equiv.Perm (Fin m))),
          Equiv.Perm.sign τ • ∏ i : Fin m, embed2x2Real idx1 M (τ i) i := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro τ _ hτ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ
    by_cases hfix : ∀ i : Fin m, i ≠ 0 → i ≠ idx1 → τ i = i
    · have h0_mem : τ 0 = 0 ∨ τ 0 = idx1 := by
        by_contra hnot; push Not at hnot
        exact hnot.1 (τ.injective (hfix (τ 0) hnot.1 hnot.2))
      rcases h0_mem with h0 | h0
      · have h1 : τ idx1 = idx1 := by
          by_contra hnot
          have h10' : τ idx1 ≠ 0 := fun he => h10 (τ.injective (he.trans h0.symm))
          exact hnot (τ.injective (hfix (τ idx1) h10' hnot))
        have : τ = τ1 := Equiv.ext fun i => by
          by_cases hi0 : i = 0
          · subst hi0; exact h0
          · by_cases hi1 : i = idx1
            · subst hi1; exact h1
            · exact hfix i hi0 hi1
        exact absurd this hτ.1
      · have h1 : τ idx1 = 0 := by
          by_contra hnot
          have h11' : τ idx1 ≠ idx1 := fun he => h10 (τ.injective (he.trans h0.symm))
          exact h11' (τ.injective (hfix (τ idx1) hnot h11'))
        have : τ = τ2 := Equiv.ext fun i => by
          by_cases hi0 : i = 0
          · subst hi0; simp [τ2, h0]
          · by_cases hi1 : i = idx1
            · subst hi1; simp [τ2, h1]
            · simp [τ2, Equiv.swap_apply_of_ne_of_ne hi0 hi1, hfix i hi0 hi1]
        exact absurd this hτ.2
    · push Not at hfix
      simp [hpair τ hfix]
  rw [hsum, Finset.sum_pair hτ_ne]
  have hp1 : ∏ i : Fin m, embed2x2Real idx1 M (τ1 i) i = M 0 0 * M 1 1 := by
    have hs : ∏ i : Fin m, embed2x2Real idx1 M i i =
        ∏ i ∈ ({0, idx1} : Finset (Fin m)), embed2x2Real idx1 M i i := by
      refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [embed2x2Real, hi.1, hi.2]
    change ∏ i : Fin m, embed2x2Real idx1 M i i = _
    rw [hs, Finset.prod_pair h10.symm]
    simp [embed2x2Real, h10]
  have hp2 : ∏ i : Fin m, embed2x2Real idx1 M (τ2 i) i = M 1 0 * M 0 1 := by
    have hs : ∏ i : Fin m, embed2x2Real idx1 M (τ2 i) i =
        ∏ i ∈ ({0, idx1} : Finset (Fin m)), embed2x2Real idx1 M (τ2 i) i := by
      refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [τ2, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, embed2x2Real, hi.1, hi.2]
    rw [hs, Finset.prod_pair h10.symm]
    simp [τ2, embed2x2Real, h10]
  have hsign1 : Equiv.Perm.sign τ1 = 1 := Equiv.Perm.sign_one
  have hsign2 : Equiv.Perm.sign τ2 = -1 := Equiv.Perm.sign_swap h10.symm
  rw [hp1, hp2, hsign1, hsign2]
  simp [sub_eq_add_neg, mul_comm]

/-- Planar `2 × 2` rotation matrix `![![c, -s], ![s, c]]`. -/
def rot2D (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![c, -s], ![s, c]]

/-- Elementary embedded `SO(2)` Givens rotation in the `(0, k)` plane with parameters
`(c, s)` satisfying `c² + s² = 1`. -/
def embedSO2 {m : ℕ} [NeZero m] (k : Fin m) (hk : k ≠ 0) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    SO m :=
  ⟨embed2x2Real k (rot2D c s), by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        embed2x2Real_transpose k hk, embed2x2Real_mul k hk]
      have hrot : rot2D c s * (rot2D c s)ᵀ = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
        fin_cases i <;> fin_cases j <;>
          simp [rot2D] <;>
          nlinarith
      rw [hrot, embed2x2Real_one]
    · rw [embed2x2Real_det k hk, Matrix.det_fin_two]
      change c * c - (-s) * s = 1
      nlinarith⟩

/-- Angle-parameterized embedded `SO(2)` Givens rotation in the `(0, k)` plane. -/
noncomputable def givensSO {m : ℕ} [NeZero m] (k : Fin m) (hk : k ≠ 0) (θ : ℝ) : SO m :=
  embedSO2 k hk (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ)

lemma givensSO_zero {m : ℕ} [NeZero m] (k : Fin m) (hk : k ≠ 0) :
    givensSO k hk 0 = 1 := by
  apply Subtype.ext
  change embed2x2Real k (rot2D (Real.cos 0) (Real.sin 0)) = 1
  have h1 : rot2D (Real.cos 0) (Real.sin 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot2D]
  rw [h1, embed2x2Real_one]

lemma givensSO_continuous {m : ℕ} [NeZero m] (k : Fin m) (hk : k ≠ 0) :
    Continuous (givensSO k hk) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  change Continuous (fun θ : ℝ => embed2x2Real k (rot2D (Real.cos θ) (Real.sin θ)) i j)
  unfold embed2x2Real
  split_ifs
  · exact Real.continuous_cos
  · exact Real.continuous_sin.neg
  · exact Real.continuous_sin
  · exact Real.continuous_cos
  · exact continuous_const
  · exact continuous_const

/-- Every embedded `SO(2)` Givens rotation `embedSO2 k hk c s hcs` is path-connected to `1`
via the explicit curve `t ↦ givensSO k hk (t * arg(c + i s))`. -/
lemma joined_one_embedSO2 {m : ℕ} [NeZero m] (k : Fin m) (hk : k ≠ 0)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Joined (1 : SO m) (embedSO2 k hk c s hcs) := by
  let z : ℂ := ⟨c, s⟩
  have hnorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change c * c + s * s = 1
      nlinarith
    nlinarith [norm_nonneg z]
  let θ : ℝ := Complex.arg z
  have hcos : Real.cos θ = c := by
    have h := Complex.norm_mul_cos_arg z
    rw [hnorm, one_mul] at h
    exact h
  have hsin : Real.sin θ = s := by
    have h := Complex.norm_mul_sin_arg z
    rw [hnorm, one_mul] at h
    exact h
  have hθ_eq : givensSO k hk θ = embedSO2 k hk c s hcs := by
    apply Subtype.ext
    simp [givensSO, embedSO2, hcos, hsin]
  have hjoin : Joined (givensSO k hk 0) (givensSO k hk θ) :=
    (PathConnectedSpace.joined (0 : ℝ) θ).map (givensSO_continuous k hk)
  simpa [givensSO_zero, hθ_eq] using hjoin

/-- Block embedding `SO(m) → SO(m + 1)` putting `1` in the `(0, 0)` corner and `W` below-right. -/
def embedSuccSO {m : ℕ} (W : SO m) : SO (m + 1) :=
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun i j =>
      Fin.cases
        (Fin.cases 1 (fun _ => 0) j)
        (fun i' => Fin.cases 0 (fun j' => W.1 i' j') j)
        i
  ⟨M, by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simp [M]
      · intro j'; simp [M, Ne.symm (Fin.succ_ne_zero j')]
      · intro i'; simp [M, Fin.succ_ne_zero i']
      · intro i' j'
        have h := congrArg (fun X : Matrix (Fin m) (Fin m) ℝ => X j' i') (so_mul_transpose W)
        simpa [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, eq_comm] using h
    · have hdet : M.det = W.1.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have h0 : (∑ x : Fin m, (-1 : ℝ) ^ (x.succ : ℕ) * M 0 x.succ *
            (M.submatrix Fin.succ x.succ.succAbove).det) = 0 :=
          Finset.sum_eq_zero (fun x _ => by simp [M])
        rw [h0, add_zero]
        have hsub : M.submatrix Fin.succ (0 : Fin (m + 1)).succAbove = W.1 := by
          ext i' j'
          change M i'.succ ((0 : Fin (m + 1)).succAbove j') = W.1 i' j'
          rw [Fin.succAbove_zero]
          rfl
        change (-1 : ℝ) ^ (0 : ℕ) * M 0 0 *
            (M.submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det = W.1.det
        rw [hsub]
        simp [M]
      rw [hdet, so_det W]⟩

lemma embedSuccSO_continuous {m : ℕ} : Continuous (embedSuccSO (m := m)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  refine Fin.cases ?_ ?_ j <;> refine Fin.cases ?_ ?_ i
  · exact continuous_const
  · intro _; exact continuous_const
  · intro _; exact continuous_const
  · intro i' j'
    exact (continuous_apply j').comp ((continuous_apply i').comp continuous_subtypeVal)

lemma embedSuccSO_one {m : ℕ} : embedSuccSO (1 : SO m) = 1 := by
  apply Subtype.ext
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [embedSuccSO, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

/-- Every `R ∈ SO(m)` is joined to `1` by a continuous path in `SO(m)` (for all `m : ℕ`),
proved by induction on `m` using elementary embedded `SO(2)` Givens rotations! -/
theorem so_joined_one : ∀ (m : ℕ) (R : SO m), Joined (1 : SO m) R
  | 0, R => by
    have : R = 1 := Subtype.ext (by ext i; exact i.elim0)
    rw [this]
  | 1, R => by
    have hdet : R.1 0 0 = 1 := by
      have h := so_det R
      simpa [Matrix.det_fin_one] using h
    have : R = 1 := Subtype.ext (by
      ext i j; fin_cases i; fin_cases j; simpa [Matrix.one_apply] using hdet)
    rw [this]
  | m + 2, R => by
    -- Step 1: Zero out entries `(j, 0)` for `j = 1, ..., m + 1` via left Givens rotations.
    have hzero : ∀ (t : ℕ), t ≤ m + 1 →
        ∃ V : SO (m + 2), Joined (1 : SO (m + 2)) V ∧
          ∀ j : Fin (m + 2), 0 < j.val → j.val ≤ t → (V * R).1 j 0 = 0 := by
      intro t ht
      induction t with
      | zero => exact ⟨1, Joined.refl 1, fun j h1 h2 => by omega⟩
      | succ t ih =>
        obtain ⟨V, hV_join, hV_zero⟩ := ih (by omega)
        let k : Fin (m + 2) := ⟨t + 1, by omega⟩
        have hk : k ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k] at this
        let W := V * R
        let a : ℝ := W.1 0 0
        let b : ℝ := W.1 k 0
        let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
        by_cases hr : r = 0
        · have hab : a ^ 2 + b ^ 2 = 0 := by
            have := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)
            change r ^ 2 = _ at this
            rw [hr] at this; linarith
          have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
          refine ⟨V, hV_join, fun j h1 h2 => ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact hb
          · have : j.val ≤ t := by
              have : j.val ≠ t + 1 := fun he => hjk (Fin.ext he)
              omega
            exact hV_zero j h1 this
        · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
          have hcs : (a / r) ^ 2 + (-b / r) ^ 2 = 1 := by
            have hsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
            field_simp [hr_pos.ne']
            linarith
          let G : SO (m + 2) := embedSO2 k hk (a / r) (-b / r) hcs
          have hG_join : Joined (1 : SO (m + 2)) G := joined_one_embedSO2 k hk (a / r) (-b / r) hcs
          have hGV_join : Joined (1 : SO (m + 2)) (G * V) := by
            simpa using hG_join.mul hV_join
          refine ⟨G * V, hGV_join, fun j h1 h2 => ?_⟩
          have hassoc : (G * V * R).1 = G.1 * W.1 := by rw [mul_assoc]; rfl
          rw [hassoc, Matrix.mul_apply]
          by_cases hjk : j = k
          · subst hjk
            have hs : ∑ l : Fin (m + 2), G.1 k l * W.1 l 0 =
                ∑ l ∈ ({0, k} : Finset (Fin (m + 2))), G.1 k l * W.1 l 0 := by
              refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
              intro l _ hl
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
              have hkl : G.1 k l = 0 := by
                simp [G, embedSO2, embed2x2Real, hk, hl.1, hl.2, Ne.symm hl.2]
              rw [hkl, zero_mul]
            rw [hs, Finset.sum_pair hk.symm]
            have hGk0 : G.1 k 0 = -b / r := by
              simp [G, embedSO2, embed2x2Real, rot2D, hk]
            have hGkk : G.1 k k = a / r := by
              simp [G, embedSO2, embed2x2Real, rot2D, hk]
            rw [hGk0, hGkk]
            change (-b / r) * a + (a / r) * b = 0
            ring
          · have hj_le : j.val ≤ t := by
              have : j.val ≠ t + 1 := fun he => hjk (Fin.ext he)
              omega
            have hj0 : j ≠ 0 := by intro h; subst h; simp at h1
            have hsingle : ∑ l : Fin (m + 2), G.1 j l * W.1 l 0 = G.1 j j * W.1 j 0 := by
              refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h)
              intro l _ hlj
              have hjl : G.1 j l = 0 := by
                simp [G, embedSO2, embed2x2Real, hj0, hjk, Ne.symm hlj]
              rw [hjl, zero_mul]
            rw [hsingle, hV_zero j h1 hj_le, mul_zero]
    obtain ⟨V, hV_join, hV_zero⟩ := hzero (m + 1) le_rfl
    let W := V * R
    have hW_col : ∀ j : Fin (m + 2), j ≠ 0 → W.1 j 0 = 0 := fun j hj =>
      hV_zero j (Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))) (by omega)
    -- Step 2: `(W 0 0)² = 1`, so `W 0 0 = ±1`. If `-1`, multiply by `diag(-1, -1, 1, ..., 1)`.
    have hW00_sq : (W.1 0 0) ^ 2 = 1 := by
      have h := so_col_norm_sq_eq_one W 0
      rw [Finset.sum_eq_single 0] at h
      · exact h
      · intro l _ hl; rw [hW_col l hl]; ring
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hsign : W.1 0 0 = 1 ∨ W.1 0 0 = -1 := by
      have hfac : (W.1 0 0 - 1) * (W.1 0 0 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    let k1 : Fin (m + 2) := ⟨1, by omega⟩
    have hk1 : k1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k1] at this
    have hD_exists : ∃ D : SO (m + 2), Joined (1 : SO (m + 2)) D ∧
        (D * W).1 0 0 = 1 ∧ (∀ j : Fin (m + 2), j ≠ 0 → (D * W).1 j 0 = 0) := by
      rcases hsign with hpos | hneg
      · exact ⟨1, Joined.refl 1, by simpa using hpos, fun j hj => by simpa using hW_col j hj⟩
      · let D : SO (m + 2) := embedSO2 k1 hk1 (-1) 0 (by norm_num)
        have hD_join : Joined (1 : SO (m + 2)) D :=
          joined_one_embedSO2 k1 hk1 (-1) 0 (by norm_num)
        refine ⟨D, hD_join, ?_, ?_⟩
        · change (D.1 * W.1) 0 0 = 1
          rw [Matrix.mul_apply, Finset.sum_eq_single 0]
          · have hD00 : D.1 0 0 = -1 := by
              simp [D, embedSO2, embed2x2Real, rot2D]
            rw [hD00, hneg]; norm_num
          · intro l _ hl; rw [hW_col l hl, mul_zero]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro j hj
          change (D.1 * W.1) j 0 = 0
          rw [Matrix.mul_apply, Finset.sum_eq_single 0]
          · have hDj0 : D.1 j 0 = 0 := by
              by_cases hjk : j = k1
              · subst hjk; simp [D, embedSO2, embed2x2Real, rot2D, hk1]
              · simp [D, embedSO2, embed2x2Real, hj, hjk]
            rw [hDj0, zero_mul]
          · intro l _ hl; rw [hW_col l hl, mul_zero]
          · intro h; exact absurd (Finset.mem_univ 0) h
    obtain ⟨D, hD_join, hZ_00, hZ_col⟩ := hD_exists
    let Z : SO (m + 2) := D * W
    have hZ_row : ∀ j : Fin (m + 2), j ≠ 0 → Z.1 0 j = 0 := by
      intro j hj
      have h00 := so_row_norm_sq_eq_one Z 0
      have hle : (Z.1 0 0) ^ 2 + (Z.1 0 j) ^ 2 ≤ ∑ l : Fin (m + 2), (Z.1 0 l) ^ 2 := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg
          (s := ({0, j} : Finset (Fin (m + 2)))) (t := Finset.univ)
          (Finset.subset_univ _) (fun l _ _ => sq_nonneg (Z.1 0 l))
        rwa [Finset.sum_pair hj.symm] at hsub
      rw [h00, hZ_00] at hle
      nlinarith [sq_nonneg (Z.1 0 j)]
    -- Step 3: Extract bottom-right block `Z' ∈ SO(m + 1)` and apply IH.
    let Z'M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j => Z.1 i.succ j.succ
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
    let Z' : SO (m + 1) := ⟨Z'M, by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i' j'
        have h := congrArg (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ => M i'.succ j'.succ)
          (so_mul_transpose Z)
        rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
        change Z.1 i'.succ 0 * Z.1 j'.succ 0 +
            ∑ l : Fin (m + 1), Z.1 i'.succ l.succ * Z.1 j'.succ l.succ =
            (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i'.succ j'.succ at h
        rw [hZ_col i'.succ (Fin.succ_ne_zero i'), zero_mul, zero_add] at h
        rw [Matrix.mul_apply]
        simp_rw [Matrix.transpose_apply]
        simpa [Z'M, Matrix.one_apply, Fin.succ_inj] using h
      · have hdet := so_det Z
        let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
          fun i j =>
            Fin.cases
              (Fin.cases 1 (fun _ => 0) j)
              (fun i' => Fin.cases 0 (fun j' => Z'M i' j') j)
              i
        have hMdet : M.det = Z'M.det := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have h0 : (∑ x : Fin (m + 1), (-1 : ℝ) ^ (x.succ : ℕ) * M 0 x.succ *
              (M.submatrix Fin.succ x.succ.succAbove).det) = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp [M])
          rw [h0, add_zero]
          have hsub : M.submatrix Fin.succ (0 : Fin (m + 2)).succAbove = Z'M := by
            ext i' j'
            change M i'.succ ((0 : Fin (m + 2)).succAbove j') = Z'M i' j'
            rw [Fin.succAbove_zero]
            rfl
          change (-1 : ℝ) ^ (0 : ℕ) * M 0 0 *
              (M.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det = Z'M.det
          rw [hsub]
          simp [M]
        have hZM : Z.1 = M := hZ_eq_embed
        rw [← hMdet, ← hZM, hdet]⟩
    have hZ_eq : Z = embedSuccSO Z' := Subtype.ext hZ_eq_embed
    have hZ_join : Joined (1 : SO (m + 2)) Z := by
      rw [hZ_eq]
      simpa [embedSuccSO_one] using (so_joined_one (m + 1) Z').map embedSuccSO_continuous
    have hDV_join : Joined (1 : SO (m + 2)) (D * V) := by simpa using hD_join.mul hV_join
    have hDV_inv_join : Joined (1 : SO (m + 2)) (D * V)⁻¹ := by
      simpa using hDV_join.map (continuous_inv : Continuous (fun g : SO (m + 2) => g⁻¹))
    have hR_eq : R = (D * V)⁻¹ * Z := by simp [Z, W, mul_assoc]
    rw [hR_eq]
    simpa using hDV_inv_join.mul hZ_join

noncomputable instance instPathConnectedSO (m : ℕ) : PathConnectedSpace (SO m) :=
  ⟨⟨1⟩, fun x y => (so_joined_one m x).symm.trans (so_joined_one m y)⟩

instance instConnectedSO (m : ℕ) : ConnectedSpace (SO m) :=
  PathConnectedSpace.connectedSpace

/-! ## Section 4: Non-Abelianity, Non-Trivial Trace & Centerlessness of `SO(3)` -/

/-- Explicit non-abelian witness pair in `SO(m)` for every `m ≥ 3`:
90° rotations in the `(0, 1)` and `(0, 2)` coordinate planes fail to commute. -/
theorem so_nonAbelian (m : ℕ) (hm : 3 ≤ m) :
    ∃ g h : SO m, g * h ≠ h * g := by
  have : NeZero m := ⟨by omega⟩
  let k1 : Fin m := ⟨1, by omega⟩
  let k2 : Fin m := ⟨2, by omega⟩
  have hk1 : k1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k1] at this
  have hk2 : k2 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k2] at this
  have hk12 : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k1, k2] at this
  let g : SO m := embedSO2 k1 hk1 0 1 (by norm_num)
  let h : SO m := embedSO2 k2 hk2 0 1 (by norm_num)
  refine ⟨g, h, fun heq => ?_⟩
  have hent := congrArg (fun X : SO m => X.1 k1 k2) heq
  have hlhs : (g * h).1 k1 k2 = -1 := by
    change (g.1 * h.1) k1 k2 = -1
    rw [Matrix.mul_apply]
    have hs : ∑ l : Fin m, g.1 k1 l * h.1 l k2 =
        ∑ l ∈ ({0, k1} : Finset (Fin m)), g.1 k1 l * h.1 l k2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro l _ hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      have hgl : g.1 k1 l = 0 := by
        simp [g, embedSO2, embed2x2Real, hk1, hl.1, hl.2, Ne.symm hl.2]
      rw [hgl, zero_mul]
    rw [hs, Finset.sum_pair hk1.symm]
    have hg10 : g.1 k1 0 = 1 := by simp [g, embedSO2, embed2x2Real, rot2D, hk1]
    have hh02 : h.1 0 k2 = -1 := by simp [h, embedSO2, embed2x2Real, rot2D, hk2]
    have hh12 : h.1 k1 k2 = 0 := by simp [h, embedSO2, embed2x2Real, hk1, hk12]
    rw [hg10, hh02, hh12]; norm_num
  have hrhs : (h * g).1 k1 k2 = 0 := by
    change (h.1 * g.1) k1 k2 = 0
    rw [Matrix.mul_apply, Finset.sum_eq_single k1]
    · have hg12 : g.1 k1 k2 = 0 := by simp [g, embedSO2, embed2x2Real, hk1, hk2, hk12, hk12.symm]
      rw [hg12, mul_zero]
    · intro l _ hl
      have hh1l : h.1 k1 l = 0 := by simp [h, embedSO2, embed2x2Real, hk1, hk12, Ne.symm hl]
      rw [hh1l, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ k1) hmem
  linarith

/-- Non-trivial trace witness `diag(-1, -1, 1, ..., 1) ∈ SO(m)` with `plaqTraceSO m R < 1`. -/
theorem so_nontriv_trace (m : ℕ) (hm : 3 ≤ m) :
    ∃ R : SO m, plaqTraceSO m R < 1 := by
  have : NeZero m := ⟨by omega⟩
  let k1 : Fin m := ⟨1, by omega⟩
  have hk1 : k1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k1] at this
  let R : SO m := embedSO2 k1 hk1 (-1) 0 (by norm_num)
  refine ⟨R, ?_⟩
  have hpos : (0 : ℝ) < (m : ℝ) := by positivity
  unfold plaqTraceSO
  have hdiag : ∀ i : Fin m, R.1 i i = if i = 0 ∨ i = k1 then -1 else 1 := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; simp [R, embedSO2, embed2x2Real, rot2D]
    · by_cases hik : i = k1
      · subst hik; simp [R, embedSO2, embed2x2Real, rot2D, hk1]
      · simp [R, embedSO2, embed2x2Real, hi0, hik]
  have htr : Matrix.trace R.1 = (m : ℝ) - 4 := by
    calc Matrix.trace R.1
        = ∑ i : Fin m, R.1 i i := by simp [Matrix.trace, Matrix.diag]
      _ = ∑ i : Fin m, (1 + if i = 0 ∨ i = k1 then (-2 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun i _ => by rw [hdiag i]; split_ifs <;> norm_num)
      _ = (m : ℝ) + ∑ i : Fin m, (if i = 0 ∨ i = k1 then (-2 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib]; simp
      _ = (m : ℝ) + (-4) := by
          congr 1
          have hs : ∑ i : Fin m, (if i = 0 ∨ i = k1 then (-2 : ℝ) else 0) =
              ∑ i ∈ ({0, k1} : Finset (Fin m)), (if i = 0 ∨ i = k1 then (-2 : ℝ) else 0) := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2]
          rw [hs, Finset.sum_pair hk1.symm]
          norm_num
      _ = (m : ℝ) - 4 := by ring
  rw [htr, one_div_mul_eq_div, div_lt_one hpos]
  linarith

/-- `SO(3)` is centerless: `Z(SO(3)) = {1}`. -/
theorem so3_center_trivial (R : SO 3) (hcent : ∀ S : SO 3, R * S = S * R) : R = 1 := by
  let D01 : SO 3 := embedSO2 (1 : Fin 3) (by decide) (-1) 0 (by norm_num)
  let D02 : SO 3 := embedSO2 (2 : Fin 3) (by decide) (-1) 0 (by norm_num)
  have h01 := hcent D01
  have h02 := hcent D02
  have hdiag_mul : ∀ (k : Fin 3) (hk : k ≠ 0) (i j : Fin 3),
      let D := embedSO2 k hk (-1) 0 (by norm_num)
      (R * D).1 i j = R.1 i j * (if j = 0 ∨ j = k then -1 else 1) ∧
      (D * R).1 i j = (if i = 0 ∨ i = k then -1 else 1) * R.1 i j := by
    intro k hk i j D
    have hD_diag : ∀ r c : Fin 3, D.1 r c = if r = c then (if r = 0 ∨ r = k then -1 else 1) else 0 := by
      intro r c
      by_cases hrc : r = c
      · subst hrc
        by_cases hr0 : r = 0
        · subst hr0; simp [D, embedSO2, embed2x2Real, rot2D]
        · by_cases hrk : r = k
          · subst hrk; simp [D, embedSO2, embed2x2Real, rot2D, hk]
          · simp [D, embedSO2, embed2x2Real, hr0, hrk]
      · simp [D, embedSO2, embed2x2Real, hrc]
        split_ifs <;> simp_all [rot2D]
    constructor
    · change (R.1 * D.1) i j = _
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [hD_diag j j]; simp
      · intro l _ hlj; rw [hD_diag l j]; simp [hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · change (D.1 * R.1) i j = _
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hD_diag i i]; simp
      · intro l _ hli; rw [hD_diag i l]; simp [Ne.symm hli]
      · intro h; exact absurd (Finset.mem_univ i) h
  -- Commuting with `diag(-1, -1, 1)` and `diag(-1, 1, -1)` forces `R` to be diagonal.
  have hoff : ∀ i j : Fin 3, i ≠ j → R.1 i j = 0 := by
    intro i j hij
    have e1 := congrArg (fun X : SO 3 => X.1 i j) h01
    have e2 := congrArg (fun X : SO 3 => X.1 i j) h02
    obtain ⟨l1, r1⟩ := hdiag_mul 1 (by decide) i j
    obtain ⟨l2, r2⟩ := hdiag_mul 2 (by decide) i j
    rw [l1, r1] at e1
    rw [l2, r2] at e2
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change R.1 0 1 * _ = _ * R.1 0 1 at e2; simp at e2; exact by change R.1 0 1 = 0; linarith
    · change R.1 0 2 * _ = _ * R.1 0 2 at e1; simp at e1; exact by change R.1 0 2 = 0; linarith
    · change R.1 1 0 * _ = _ * R.1 1 0 at e2; simp at e2; exact by change R.1 1 0 = 0; linarith
    · exact absurd rfl hij
    · change R.1 1 2 * _ = _ * R.1 1 2 at e1; simp at e1; exact by change R.1 1 2 = 0; linarith
    · change R.1 2 0 * _ = _ * R.1 2 0 at e1; simp at e1; exact by change R.1 2 0 = 0; linarith
    · change R.1 2 1 * _ = _ * R.1 2 1 at e1; simp at e1; exact by change R.1 2 1 = 0; linarith
    · exact absurd rfl hij
  -- Now `R = diag(d0, d1, d2)` with `d_i² = 1` and `d0 * d1 * d2 = 1`.
  -- Commuting with 90° rotations in `(0, 1)` and `(0, 2)` planes forces `d0 = d1 = d2`.
  let G01 : SO 3 := embedSO2 (1 : Fin 3) (by decide) 0 1 (by norm_num)
  let G02 : SO 3 := embedSO2 (2 : Fin 3) (by decide) 0 1 (by norm_num)
  have hdiag_eq : ∀ (k : Fin 3) (hk : k ≠ 0),
      R * embedSO2 k hk 0 1 (by norm_num) = embedSO2 k hk 0 1 (by norm_num) * R →
      R.1 0 0 = R.1 k k := by
    intro k hk hcomm
    have hent := congrArg (fun X : SO 3 => X.1 0 k) hcomm
    change (R.1 * (embedSO2 k hk 0 1 (by norm_num)).1) 0 k =
      ((embedSO2 k hk 0 1 (by norm_num)).1 * R.1) 0 k at hent
    rw [Matrix.mul_apply, Matrix.mul_apply] at hent
    rw [Finset.sum_eq_single 0] at hent
    · rw [Finset.sum_eq_single k] at hent
      · simp [embedSO2, embed2x2Real, rot2D, hk] at hent
        linarith
      · intro l _ hlk; rw [hoff l k hlk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro l _ hl0; rw [hoff 0 l hl0.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hd01 : R.1 0 0 = R.1 1 1 := hdiag_eq 1 (by decide) (hcent G01)
  have hd02 : R.1 0 0 = R.1 2 2 := hdiag_eq 2 (by decide) (hcent G02)
  have hdet : R.1 0 0 * R.1 1 1 * R.1 2 2 = 1 := by
    have h := so_det R
    rw [Matrix.det_fin_three,
      hoff 0 1 (by decide), hoff 0 2 (by decide),
      hoff 1 0 (by decide), hoff 1 2 (by decide),
      hoff 2 0 (by decide), hoff 2 1 (by decide)] at h
    linarith
  have hd0 : R.1 0 0 = 1 := by
    rw [← hd01, ← hd02] at hdet
    have hsq : R.1 0 0 ^ 2 = 1 := by
      have hr := so_row_norm_sq_eq_one R 0
      rw [Fin.sum_univ_three, hoff 0 1 (by decide), hoff 0 2 (by decide)] at hr
      linarith
    nlinarith
  apply Subtype.ext
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simpa [Matrix.one_apply] using hd0
    · simpa [Matrix.one_apply, ← hd01] using hd0
    · simpa [Matrix.one_apply, ← hd02] using hd0
  · simp [hij, hoff i j hij]

/-! ## Section 5: Faithful Realizations for `SO(3)`, `SO(2n+1)`, and `SO(2n)` -/

/-- Generic constructor bundling `SO(m)` (`m ≥ 3`) into a `FaithfulCompactSimpleLieRealization G`
once the group's exact `lieDim` and `h_vee` match. -/
noncomputable def mkFaithfulSORealization (G : CompactSimpleGroup) (m : ℕ) (hm : 3 ≤ m)
    (hlieDim : m * (m - 1) / 2 = compactSimpleLieDim G) :
    FaithfulCompactSimpleLieRealization G where
  Carrier := SO m
  nonAbelian := so_nonAbelian m hm
  plaqTrace := plaqTraceSO m
  plaqTrace_continuous := plaqTraceSO_continuous m
  plaqTrace_one := plaqTraceSO_one m hm
  plaqTrace_eq_one_iff := plaqTraceSO_eq_one_iff m hm
  plaqTrace_abs_le_one := plaqTraceSO_abs_le_one m hm
  plaqTrace_conj := plaqTraceSO_conj m
  plaqTrace_inv := plaqTraceSO_inv m
  lieDim := m * (m - 1) / 2
  hlieDim := hlieDim
  dualCoxeter := (G.h_vee : ℝ)
  hdualCoxeter := rfl
  h_nontriv_trace := so_nontriv_trace m hm
  h_pos_def := ⟨m * m, soGramMap m, soGramMap_continuous m, so_plaqTrace_pos_def m hm⟩

/-- Concrete, `0`-`sorry` `FaithfulCompactSimpleLieRealization .SO3`
on `SO(3)` (`m = 3`, `lieDim = 3`, `dualCoxeter = 2`, centerless `Z = {1}`). -/
noncomputable def faithfulSO3Realization : FaithfulCompactSimpleLieRealization .SO3 :=
  mkFaithfulSORealization .SO3 3 (by norm_num) (by decide)

/-- Concrete, `0`-`sorry` `FaithfulCompactSimpleLieRealization (.SO_odd n hn)`
on `SO(2n + 1)` (`m = 2n + 1`, `lieDim = n(2n + 1)`, `dualCoxeter = 2n - 1`) for all `n ≥ 2`. -/
noncomputable def faithfulSOOddRealization (n : ℕ) (hn : 2 ≤ n) :
    FaithfulCompactSimpleLieRealization (.SO_odd n hn) :=
  mkFaithfulSORealization (.SO_odd n hn) (2 * n + 1) (by omega) (by
    simp only [compactSimpleLieDim]
    have hsub : 2 * n + 1 - 1 = 2 * n := by omega
    rw [hsub]
    have hmul : (2 * n + 1) * (2 * n) = 2 * (n * (2 * n + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by norm_num : 0 < 2)])

/-- Concrete, `0`-`sorry` `FaithfulCompactSimpleLieRealization (.SO_even n hn)`
on `SO(2n)` (`m = 2n`, `lieDim = n(2n - 1)`, `dualCoxeter = 2n - 2`) for all `n ≥ 4`. -/
noncomputable def faithfulSOEvenRealization (n : ℕ) (hn : 4 ≤ n) :
    FaithfulCompactSimpleLieRealization (.SO_even n hn) :=
  mkFaithfulSORealization (.SO_even n hn) (2 * n) (by omega) (by
    simp only [compactSimpleLieDim]
    have hmul : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by norm_num : 0 < 2)])

/-! ## Section 6: Dobrushin Clustering → `HardenedCrossoverBridgeData` Specializations -/

/-- General Dobrushin geometric-decay clustering on the literal bare lattice `wilsonExpectation`
at `3 ≤ β_UV ≤ β_0` gives `Nonempty (HardenedCrossoverBridgeData G)`. -/
theorem so_dobrushin_cluster_to_hardened_crossover
    (G : CompactSimpleGroup)
    (R : FaithfulCompactSimpleLieRealization G)
    (β_UV β_0 : ℝ) (hβ_UV : 3 ≤ β_UV) (hβ_0_ge_UV : β_UV ≤ β_0)
    (L_0 : ℕ) (hL_0 : 1 ≤ L_0)
    (α_UB : ℝ) (hα_UB_pos : 0 < α_UB) (hα_UB_lt : α_UB < 1)
    (C_0 : ℝ) (hC_0 : 0 < C_0)
    (hDobrushin :
      ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
      ∀ (p q : Plaq4D L),
        let Op : Plaq4D L → Config4D L R.Carrier → ℝ :=
          fun r U => R.plaqTrace (plaqHolonomy L U r)
        |wilsonExpectation R.toCompactSimpleLieRealization L β_0 (fun U => Op p U * Op q U) -
          wilsonExpectation R.toCompactSimpleLieRealization L β_0 (Op p) *
            wilsonExpectation R.toCompactSimpleLieRealization L β_0 (Op q)| ≤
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
       dsimp only at h ⊢
       rwa [heq] at h }⟩

/-- Concrete `SO(3)` specialization using `faithfulSO3Realization`. -/
theorem so3_dobrushin_cluster_to_hardened_crossover
    (β_UV β_0 : ℝ) (hβ_UV : 3 ≤ β_UV) (hβ_0_ge_UV : β_UV ≤ β_0)
    (L_0 : ℕ) (hL_0 : 1 ≤ L_0)
    (α_UB : ℝ) (hα_UB_pos : 0 < α_UB) (hα_UB_lt : α_UB < 1)
    (C_0 : ℝ) (hC_0 : 0 < C_0)
    (hDobrushin :
      ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
      ∀ (p q : Plaq4D L),
        let Op : Plaq4D L → Config4D L faithfulSO3Realization.Carrier → ℝ :=
          fun r U => faithfulSO3Realization.plaqTrace (plaqHolonomy L U r)
        |wilsonExpectation faithfulSO3Realization.toCompactSimpleLieRealization L β_0
            (fun U => Op p U * Op q U) -
          wilsonExpectation faithfulSO3Realization.toCompactSimpleLieRealization L β_0 (Op p) *
            wilsonExpectation faithfulSO3Realization.toCompactSimpleLieRealization L β_0 (Op q)| ≤
          C_0 * α_UB ^ torusDist4 L p.1 q.1) :
    Nonempty (HardenedCrossoverBridgeData .SO3) :=
  so_dobrushin_cluster_to_hardened_crossover .SO3 faithfulSO3Realization
    β_UV β_0 hβ_UV hβ_0_ge_UV L_0 hL_0 α_UB hα_UB_pos hα_UB_lt C_0 hC_0 hDobrushin

/-- Concrete `SO(2n + 1)` specialization (`n ≥ 2`) using `faithfulSOOddRealization n hn`. -/
theorem soOdd_dobrushin_cluster_to_hardened_crossover
    (n : ℕ) (hn : 2 ≤ n)
    (β_UV β_0 : ℝ) (hβ_UV : 3 ≤ β_UV) (hβ_0_ge_UV : β_UV ≤ β_0)
    (L_0 : ℕ) (hL_0 : 1 ≤ L_0)
    (α_UB : ℝ) (hα_UB_pos : 0 < α_UB) (hα_UB_lt : α_UB < 1)
    (C_0 : ℝ) (hC_0 : 0 < C_0)
    (hDobrushin :
      ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
      ∀ (p q : Plaq4D L),
        let R := faithfulSOOddRealization n hn
        let Op : Plaq4D L → Config4D L R.Carrier → ℝ :=
          fun r U => R.plaqTrace (plaqHolonomy L U r)
        |wilsonExpectation R.toCompactSimpleLieRealization L β_0 (fun U => Op p U * Op q U) -
          wilsonExpectation R.toCompactSimpleLieRealization L β_0 (Op p) *
            wilsonExpectation R.toCompactSimpleLieRealization L β_0 (Op q)| ≤
          C_0 * α_UB ^ torusDist4 L p.1 q.1) :
    Nonempty (HardenedCrossoverBridgeData (.SO_odd n hn)) :=
  so_dobrushin_cluster_to_hardened_crossover (.SO_odd n hn) (faithfulSOOddRealization n hn)
    β_UV β_0 hβ_UV hβ_0_ge_UV L_0 hL_0 α_UB hα_UB_pos hα_UB_lt C_0 hC_0 hDobrushin

/-- Concrete `SO(2n)` specialization (`n ≥ 4`) using `faithfulSOEvenRealization n hn`. -/
theorem soEven_dobrushin_cluster_to_hardened_crossover
    (n : ℕ) (hn : 4 ≤ n)
    (β_UV β_0 : ℝ) (hβ_UV : 3 ≤ β_UV) (hβ_0_ge_UV : β_UV ≤ β_0)
    (L_0 : ℕ) (hL_0 : 1 ≤ L_0)
    (α_UB : ℝ) (hα_UB_pos : 0 < α_UB) (hα_UB_lt : α_UB < 1)
    (C_0 : ℝ) (hC_0 : 0 < C_0)
    (hDobrushin :
      ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
      ∀ (p q : Plaq4D L),
        let R := faithfulSOEvenRealization n hn
        let Op : Plaq4D L → Config4D L R.Carrier → ℝ :=
          fun r U => R.plaqTrace (plaqHolonomy L U r)
        |wilsonExpectation R.toCompactSimpleLieRealization L β_0 (fun U => Op p U * Op q U) -
          wilsonExpectation R.toCompactSimpleLieRealization L β_0 (Op p) *
            wilsonExpectation R.toCompactSimpleLieRealization L β_0 (Op q)| ≤
          C_0 * α_UB ^ torusDist4 L p.1 q.1) :
    Nonempty (HardenedCrossoverBridgeData (.SO_even n hn)) :=
  so_dobrushin_cluster_to_hardened_crossover (.SO_even n hn) (faithfulSOEvenRealization n hn)
    β_UV β_0 hβ_UV hβ_0_ge_UV L_0 hL_0 α_UB hα_UB_pos hα_UB_lt C_0 hC_0 hDobrushin

end SubGoal1FaithfulClassicalGroups
