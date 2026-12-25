import ClayMillenniumTargetHardened

/-!
# Sub-Goal 2: Coupled-4D Mayer Decoupling, Perforated-Domain Spectral Floor & Combes–Thomas Decay

Standalone, zero-`sorry`, zero-warning, axiom-clean Lean 4 formalization of three
coupled-4D decoupling and perforated-domain theorems required for the Balaban UV
multiscale renormalization group analysis:

1. **`finite_graph_mayer_connected_polymer_expansion`:**
   On any finite edge set `E : Finset α` with Mayer weights `f : α → ℝ`:
   - exact Mayer polymer expansion `∏ e ∈ E, (1 + f e) = ∑ S ∈ E.powerset, ∏ e ∈ S, f e`,
   - exact disconnected-cluster factorization over any disjoint `E₁ E₂ : Finset α`,
   - exact exponential Mayer coupling bound `∏ e ∈ E, |1 + f e| ≤ Real.exp (∑ e ∈ E, |f e|)`,
   - exact connected-perturbation difference `|∏ e ∈ E, (1 + f e) - 1| ≤ Real.exp (∑ e ∈ E, |f e|) - 1`.

2. **`perforated_domain_preserves_hessian_gap`:**
   For any `N : ℕ`, real symmetric `H : Matrix (Fin N) (Fin N) ℝ` with uniform spectral floor
   `∀ v, lam_0 * ∑ i, (v i) ^ 2 ≤ dotProduct v (H.mulVec v)` (`lam_0 > 0`), and any perforated
   small-field subset `Ω : Finset (Fin N)`, the restricted principal submatrix
   `H_Ω := H.submatrix Subtype.val Subtype.val` preserves `lam_0` with zero loss:
   symmetry, quadratic floor, injectivity, `0 < det H_Ω`, `lam_0 ^ Ω.card ≤ det H_Ω`,
   invertibility, and uniform `ℓ²` resolvent bound `(1 / lam_0) ^ 2`.

3. **`perforated_domain_combes_thomas_exponential_decay`:**
   For any finite type `ι`, real symmetric operator `H : Matrix ι ι ℝ` with quadratic floor
   `lam_0 > 0`, distance `d : ι → ι → ℝ` (`d x₀ x₀ = 0`), decay rate `μ : ℝ`, and anchor `x₀`,
   defining `D_μ = diag(exp(μ d(i, x₀)))`, `D_μ_inv = diag(exp(-μ d(i, x₀)))`,
   `H_μ = D_μ * H * D_μ_inv`, and `Δ = H_μ - H`:
   if `∀ v, l2Norm (Δ.mulVec v) ≤ (lam_0 / 2) * l2Norm v`, then `H_μ` has lower norm bound
   `lam_0 / 2`, is invertible, and the exact Green's function satisfies
   `|(H⁻¹.mulVec (Pi.single x₀ 1)) x| ≤ (2 / lam_0) * Real.exp (-μ * d x x₀)` for all `x : ι`.
-/

open scoped BigOperators Matrix

namespace SubGoal2CoupledBKDecouplingAndPerforatedDomain

/-! ## Helper Definitions & `ℓ²` Norm Lemmas -/

/-- Euclidean `ℓ²` norm on a finite real vector space `ι → ℝ`. -/
noncomputable def l2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (v i) ^ 2)

lemma l2Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (l2Norm v) ^ 2 = ∑ i : ι, (v i) ^ 2 := by
  unfold l2Norm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))

lemma l2Norm_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l2Norm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : ι, (v i) ^ 2 = 0 := by
      rw [← l2Norm_sq, h, sq, mul_zero]
    have hzero : ∀ i ∈ (Finset.univ : Finset ι), (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp hsq
    funext i
    have hi : (v i) ^ 2 = 0 := hzero i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [l2Norm]

lemma abs_entry_le_l2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) (x : ι) :
    |v x| ≤ l2Norm v := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ x)

lemma l2Norm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x₀ : ι) :
    l2Norm (Pi.single x₀ (1 : ℝ) : ι → ℝ) = 1 := by
  unfold l2Norm
  have hsum : ∑ i : ι, ((Pi.single x₀ (1 : ℝ) : ι → ℝ) i) ^ 2 = 1 := by
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro h
      exact absurd (Finset.mem_univ x₀) h
  rw [hsum, Real.sqrt_one]

lemma dotProduct_le_l2Norm_mul {ι : Type*} [Fintype ι] (u w : ι → ℝ) :
    dotProduct u w ≤ l2Norm u * l2Norm w := by
  have hcs : (dotProduct u w) ^ 2 ≤ (∑ i : ι, (u i) ^ 2) * (∑ i : ι, (w i) ^ 2) := by
    simpa [dotProduct] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u w)
  have hnonneg : 0 ≤ l2Norm u * l2Norm w := mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg w)
  have hsq : (dotProduct u w) ^ 2 ≤ (l2Norm u * l2Norm w) ^ 2 := by
    calc (dotProduct u w) ^ 2
        ≤ (∑ i : ι, (u i) ^ 2) * (∑ i : ι, (w i) ^ 2) := hcs
      _ = (l2Norm u) ^ 2 * (l2Norm w) ^ 2 := by rw [l2Norm_sq, l2Norm_sq]
      _ = (l2Norm u * l2Norm w) ^ 2 := by ring
  nlinarith [sq_nonneg (l2Norm u * l2Norm w - dotProduct u w),
             sq_nonneg (l2Norm u * l2Norm w + dotProduct u w)]

lemma l2Norm_add_le {ι : Type*} [Fintype ι] (u w : ι → ℝ) :
    l2Norm (u + w) ≤ l2Norm u + l2Norm w := by
  have hnonneg : 0 ≤ l2Norm u + l2Norm w := add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg w)
  have hsq : (l2Norm (u + w)) ^ 2 ≤ (l2Norm u + l2Norm w) ^ 2 := by
    rw [l2Norm_sq]
    have hexp : ∑ i : ι, ((u + w) i) ^ 2 =
        (∑ i : ι, (u i) ^ 2) + 2 * dotProduct u w + (∑ i : ι, (w i) ^ 2) := by
      simp only [Pi.add_apply, dotProduct, Finset.mul_sum]
      calc ∑ i : ι, (u i + w i) ^ 2
          = ∑ i : ι, ((u i) ^ 2 + 2 * (u i * w i) + (w i) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
        _ = (∑ i : ι, (u i) ^ 2) + (∑ i : ι, 2 * (u i * w i)) + (∑ i : ι, (w i) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hexp, ← l2Norm_sq u, ← l2Norm_sq w]
    nlinarith [dotProduct_le_l2Norm_mul u w]
  nlinarith [l2Norm_nonneg (u + w), hnonneg]

lemma l2Norm_sub_le_l2Norm_add {ι : Type*} [Fintype ι] (u w : ι → ℝ) :
    l2Norm u - l2Norm w ≤ l2Norm (u + w) := by
  have hneg : l2Norm (-w) = l2Norm w := by
    unfold l2Norm
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    simp
  have htri : l2Norm u ≤ l2Norm (u + w) + l2Norm w := by
    have h := l2Norm_add_le (u + w) (-w)
    simpa [add_assoc, hneg] using h
  linarith

/-! ## Theorem 1: Exact Finite-Graph Mayer Polymer Factorization -/

/-- Exact finite-graph Mayer polymer expansion, disconnected-cluster factorization,
exponential Mayer coupling bound, and connected-perturbation bound. -/
theorem finite_graph_mayer_connected_polymer_expansion
    {α : Type*} [DecidableEq α] (E : Finset α) (f : α → ℝ) :
    (∏ e ∈ E, (1 + f e) = ∑ S ∈ E.powerset, ∏ e ∈ S, f e) ∧
    (∀ E₁ E₂ : Finset α, Disjoint E₁ E₂ →
      (∑ S ∈ (E₁ ∪ E₂).powerset, ∏ e ∈ S, f e) =
        (∑ S₁ ∈ E₁.powerset, ∏ e ∈ S₁, f e) *
        (∑ S₂ ∈ E₂.powerset, ∏ e ∈ S₂, f e)) ∧
    (∏ e ∈ E, |1 + f e| ≤ Real.exp (∑ e ∈ E, |f e|)) ∧
    (|∏ e ∈ E, (1 + f e) - 1| ≤ Real.exp (∑ e ∈ E, |f e|) - 1) := by
  have hexpand : ∀ F : Finset α, ∀ g : α → ℝ,
      ∏ e ∈ F, (1 + g e) = ∑ S ∈ F.powerset, ∏ e ∈ S, g e := by
    intro F g
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.powerset_insert,
          Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [ih, add_mul, one_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro S hS
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          rw [Finset.prod_insert haS]
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T => T.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · refine Finset.disjoint_left.mpr ?_
        intro S hS hS'
        rcases Finset.mem_image.mp hS' with ⟨T, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))
  have hexp_abs_bound : ∏ e ∈ E, (1 + |f e|) ≤ Real.exp (∑ e ∈ E, |f e|) := by
    rw [Real.exp_sum]
    gcongr with e _
    linarith [Real.add_one_le_exp |f e|]
  refine ⟨hexpand E f, ?_, ?_, ?_⟩
  · intro E₁ E₂ hdisj
    rw [← hexpand (E₁ ∪ E₂) f, ← hexpand E₁ f, ← hexpand E₂ f, Finset.prod_union hdisj]
  · calc ∏ e ∈ E, |1 + f e|
        ≤ ∏ e ∈ E, (1 + |f e|) := by
          gcongr with e _
          have h := abs_add_le (1 : ℝ) (f e)
          simpa using h
      _ ≤ Real.exp (∑ e ∈ E, |f e|) := hexp_abs_bound
  · have hmem : (∅ : Finset α) ∈ E.powerset := Finset.empty_mem_powerset E
    have hsplit : ∑ S ∈ E.powerset, ∏ e ∈ S, f e =
        1 + ∑ S ∈ E.powerset.erase ∅, ∏ e ∈ S, f e := by
      have h := Finset.add_sum_erase E.powerset (fun S => ∏ e ∈ S, f e) hmem
      simp only [Finset.prod_empty] at h
      exact h.symm
    have hsplit_abs : ∑ S ∈ E.powerset, ∏ e ∈ S, |f e| =
        1 + ∑ S ∈ E.powerset.erase ∅, ∏ e ∈ S, |f e| := by
      have h := Finset.add_sum_erase E.powerset (fun S => ∏ e ∈ S, |f e|) hmem
      simp only [Finset.prod_empty] at h
      exact h.symm
    have hdiff : ∏ e ∈ E, (1 + f e) - 1 = ∑ S ∈ E.powerset.erase ∅, ∏ e ∈ S, f e := by
      rw [hexpand E f, hsplit]
      ring
    rw [hdiff]
    calc |∑ S ∈ E.powerset.erase ∅, ∏ e ∈ S, f e|
        ≤ ∑ S ∈ E.powerset.erase ∅, |∏ e ∈ S, f e| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ E.powerset.erase ∅, ∏ e ∈ S, |f e| := by
          refine Finset.sum_congr rfl ?_
          intro S _
          exact Finset.abs_prod S f
      _ = (∑ S ∈ E.powerset, ∏ e ∈ S, |f e|) - 1 := by
          linarith [hsplit_abs]
      _ = (∏ e ∈ E, (1 + |f e|)) - 1 := by
          rw [← hexpand E (fun e => |f e|)]
      _ ≤ Real.exp (∑ e ∈ E, |f e|) - 1 := by
          linarith [hexp_abs_bound]

/-! ## Theorem 2: Perforated-Domain Spectral Floor Inheritance -/

/-- Any principal submatrix `H_Ω := H.submatrix Subtype.val Subtype.val` of a real symmetric
matrix `H` with quadratic spectral floor `lam_0 > 0` inherits the exact same spectral floor
`lam_0`, strict determinant lower bound `lam_0 ^ Ω.card ≤ det H_Ω`, invertibility, and uniform
`ℓ²` resolvent bound `(1 / lam_0) ^ 2` uniformly in `Ω` and `N`. -/
theorem perforated_domain_preserves_hessian_gap
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH_herm : H.IsHermitian)
    {lam_0 : ℝ} (hlam : 0 < lam_0)
    (hcoercive : ∀ v : Fin N → ℝ, lam_0 * (∑ i, (v i) ^ 2) ≤ dotProduct v (H.mulVec v))
    (Ω : Finset (Fin N)) :
    let H_Ω : Matrix {i : Fin N // i ∈ Ω} {i : Fin N // i ∈ Ω} ℝ :=
      H.submatrix Subtype.val Subtype.val
    H_Ω.IsHermitian ∧
    (∀ w : {i : Fin N // i ∈ Ω} → ℝ,
      lam_0 * (∑ i, (w i) ^ 2) ≤ dotProduct w (H_Ω.mulVec w)) ∧
    (∀ w : {i : Fin N // i ∈ Ω} → ℝ, H_Ω.mulVec w = 0 → w = 0) ∧
    (0 < Matrix.det H_Ω ∧ lam_0 ^ Ω.card ≤ Matrix.det H_Ω) ∧
    (IsUnit H_Ω.det ∧
      ∀ w : {i : Fin N // i ∈ Ω} → ℝ,
        ∑ i, ((H_Ω⁻¹.mulVec w) i) ^ 2 ≤ (1 / lam_0) ^ 2 * ∑ i, (w i) ^ 2) := by
  intro H_Ω
  have hΩ_herm : H_Ω.IsHermitian := hH_herm.submatrix Subtype.val
  have hΩ_coercive : ∀ w : {i : Fin N // i ∈ Ω} → ℝ,
      lam_0 * (∑ i, (w i) ^ 2) ≤ dotProduct w (H_Ω.mulVec w) := by
    intro w
    let v : Fin N → ℝ := fun j => if hj : j ∈ Ω then w ⟨j, hj⟩ else 0
    have hnorm : ∑ j : Fin N, (v j) ^ 2 = ∑ i : {i : Fin N // i ∈ Ω}, (w i) ^ 2 := by
      have h1 : ∑ j : Fin N, (v j) ^ 2 = ∑ j ∈ Ω, (v j) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ Ω) ?_
        intro j _ hj
        simp [v, hj]
      rw [h1, ← Finset.sum_coe_sort Ω (fun j => (v j) ^ 2)]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [v, i.property]
    have hquad : dotProduct v (H.mulVec v) = dotProduct w (H_Ω.mulVec w) := by
      have hmul : ∀ j ∈ Ω, (H.mulVec v) j = ∑ k : {k : Fin N // k ∈ Ω}, H j k.val * w k := by
        intro j _
        simp only [Matrix.mulVec, dotProduct]
        have h1 : ∑ k : Fin N, H j k * v k = ∑ k ∈ Ω, H j k * v k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ Ω) ?_
          intro k _ hk
          simp [v, hk]
        rw [h1, ← Finset.sum_coe_sort Ω (fun k => H j k * v k)]
        refine Finset.sum_congr rfl ?_
        intro k _
        simp [v, k.property]
      simp only [dotProduct]
      have h1 : ∑ j : Fin N, v j * (H.mulVec v) j = ∑ j ∈ Ω, v j * (H.mulVec v) j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ Ω) ?_
        intro j _ hj
        simp [v, hj]
      rw [h1, ← Finset.sum_coe_sort Ω (fun j => v j * (H.mulVec v) j)]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hmul i.val i.property]
      simp [v, i.property, H_Ω, Matrix.mulVec, dotProduct]
    have hc := hcoercive v
    rw [hnorm, hquad] at hc
    exact hc
  have hΩ_inj : ∀ w : {i : Fin N // i ∈ Ω} → ℝ, H_Ω.mulVec w = 0 → w = 0 := by
    intro w hw
    have hle : lam_0 * (∑ i, (w i) ^ 2) ≤ 0 := by
      have hc := hΩ_coercive w
      rw [hw, dotProduct_zero] at hc
      exact hc
    have hsum_le : ∑ i, (w i) ^ 2 ≤ 0 := by nlinarith
    have hsum_eq : ∑ i, (w i) ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun i _ => sq_nonneg (w i))
    have hzero : ∀ i ∈ (Finset.univ : Finset {i : Fin N // i ∈ Ω}), (w i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i))).mp hsum_eq
    funext i
    exact sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i))
  have hdet_pow : lam_0 ^ Ω.card ≤ Matrix.det H_Ω := by
    have hdet_eq : Matrix.det H_Ω = ∏ i : {i : Fin N // i ∈ Ω}, hΩ_herm.eigenvalues i := by
      simpa using hΩ_herm.det_eq_prod_eigenvalues
    have heig_ge : ∀ i : {i : Fin N // i ∈ Ω}, lam_0 ≤ hΩ_herm.eigenvalues i := by
      intro i
      let b : {i : Fin N // i ∈ Ω} → ℝ := hΩ_herm.eigenvectorBasis i
      have hmul : H_Ω.mulVec b = hΩ_herm.eigenvalues i • b :=
        hΩ_herm.mulVec_eigenvectorBasis i
      have hnorm : ∑ j : {i : Fin N // i ∈ Ω}, (b j) ^ 2 = 1 := by
        have h := hΩ_herm.eigenvectorBasis.orthonormal.1 i
        have hsq : ‖hΩ_herm.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h, one_pow]
        rw [EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] at hsq
        simpa [b, Real.norm_eq_abs, sq_abs] using hsq
      have hc := hΩ_coercive b
      rw [hmul, dotProduct_smul, smul_eq_mul] at hc
      have hbb : dotProduct b b = 1 := by
        simpa [dotProduct, sq] using hnorm
      rw [hnorm, hbb, mul_one, mul_one] at hc
      exact hc
    rw [hdet_eq]
    have hcard : Fintype.card {i : Fin N // i ∈ Ω} = Ω.card := Fintype.card_coe Ω
    calc lam_0 ^ Ω.card
        = lam_0 ^ Fintype.card {i : Fin N // i ∈ Ω} := by rw [hcard]
      _ = ∏ _i : {i : Fin N // i ∈ Ω}, lam_0 := by simp [Finset.prod_const]
      _ ≤ ∏ i : {i : Fin N // i ∈ Ω}, hΩ_herm.eigenvalues i := by
          gcongr with i _
          exact heig_ge i
  have hdet_pos : 0 < Matrix.det H_Ω := lt_of_lt_of_le (pow_pos hlam Ω.card) hdet_pow
  have hunit : IsUnit H_Ω.det := isUnit_iff_ne_zero.mpr (ne_of_gt hdet_pos)
  have hres : ∀ w : {i : Fin N // i ∈ Ω} → ℝ,
      ∑ i, ((H_Ω⁻¹.mulVec w) i) ^ 2 ≤ (1 / lam_0) ^ 2 * ∑ i, (w i) ^ 2 := by
    intro w
    let u := H_Ω⁻¹.mulVec w
    have hHu : H_Ω.mulVec u = w := by
      change H_Ω.mulVec (H_Ω⁻¹.mulVec w) = w
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H_Ω hunit, Matrix.one_mulVec]
    have hc : lam_0 * (∑ i, (u i) ^ 2) ≤ dotProduct u w := by
      have h := hΩ_coercive u
      rw [hHu] at h
      exact h
    have hcs : dotProduct u w ≤ l2Norm u * l2Norm w := dotProduct_le_l2Norm_mul u w
    have hu_nn : 0 ≤ ∑ i, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
    have hlam_u : lam_0 * l2Norm u ≤ l2Norm w := by
      by_cases hu0 : l2Norm u = 0
      · rw [hu0, mul_zero]; exact l2Norm_nonneg w
      · have hupos : 0 < l2Norm u := lt_of_le_of_ne (l2Norm_nonneg u) (Ne.symm hu0)
        have h1 : lam_0 * (l2Norm u) ^ 2 ≤ l2Norm u * l2Norm w := by
          rw [l2Norm_sq]
          exact le_trans hc hcs
        nlinarith
    have hsq : (lam_0 * l2Norm u) ^ 2 ≤ (l2Norm w) ^ 2 := by
      nlinarith [mul_nonneg (le_of_lt hlam) (l2Norm_nonneg u), l2Norm_nonneg w]
    rw [mul_pow, l2Norm_sq, l2Norm_sq] at hsq
    have hlam_sq_pos : 0 < lam_0 ^ 2 := pow_pos hlam 2
    rw [one_div, inv_pow]
    calc ∑ i, (u i) ^ 2
        = (lam_0 ^ 2)⁻¹ * (lam_0 ^ 2 * ∑ i, (u i) ^ 2) := by
          field_simp [ne_of_gt hlam_sq_pos]
      _ ≤ (lam_0 ^ 2)⁻¹ * ∑ i, (w i) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hlam_sq_pos))
  exact ⟨hΩ_herm, hΩ_coercive, hΩ_inj, ⟨hdet_pos, hdet_pow⟩, ⟨hunit, hres⟩⟩

/-! ## Theorem 3: Perforated-Domain Exponential Combes–Thomas Decay -/

/-- Exact Combes–Thomas exponential Green's-function decay on any finite domain `ι`:
if `Δ := D_μ * H * D_μ_inv - H` has operator `ℓ²` norm at most `lam_0 / 2`, then the
conjugated operator `H_μ := D_μ * H * D_μ_inv` is uniformly bounded below by `lam_0 / 2`
(hence invertible) and the Green's function satisfies
`|(H⁻¹.mulVec (Pi.single x₀ 1)) x| ≤ (2 / lam_0) * Real.exp (-μ * d x x₀)` for all `x : ι`. -/
theorem perforated_domain_combes_thomas_exponential_decay
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH_herm : H.IsHermitian)
    {lam_0 : ℝ} (hlam : 0 < lam_0)
    (hcoercive : ∀ v : ι → ℝ, lam_0 * (∑ i, (v i) ^ 2) ≤ dotProduct v (H.mulVec v))
    (d : ι → ι → ℝ) (μ : ℝ) (x₀ : ι) (hd_diag : d x₀ x₀ = 0)
    (hΔ_bound :
      let D_μ : Matrix ι ι ℝ := Matrix.diagonal (fun i => Real.exp (μ * d i x₀))
      let D_μ_inv : Matrix ι ι ℝ := Matrix.diagonal (fun i => Real.exp (-μ * d i x₀))
      let Δ : Matrix ι ι ℝ := D_μ * H * D_μ_inv - H
      ∀ v : ι → ℝ, l2Norm (Δ.mulVec v) ≤ (lam_0 / 2) * l2Norm v) :
    let D_μ : Matrix ι ι ℝ := Matrix.diagonal (fun i => Real.exp (μ * d i x₀))
    let D_μ_inv : Matrix ι ι ℝ := Matrix.diagonal (fun i => Real.exp (-μ * d i x₀))
    let H_μ : Matrix ι ι ℝ := D_μ * H * D_μ_inv
    (∀ v : ι → ℝ, (lam_0 / 2) * l2Norm v ≤ l2Norm (H_μ.mulVec v)) ∧
    IsUnit H_μ.det ∧
    IsUnit H.det ∧
    (∀ x : ι, |(H⁻¹.mulVec (Pi.single x₀ 1)) x| ≤ (2 / lam_0) * Real.exp (-μ * d x x₀)) := by
  let _ := hH_herm
  intro D_μ D_μ_inv H_μ
  have hH_lower : ∀ v : ι → ℝ, lam_0 * l2Norm v ≤ l2Norm (H.mulVec v) := by
    intro v
    by_cases hv0 : l2Norm v = 0
    · rw [hv0, mul_zero]; exact l2Norm_nonneg _
    · have hvpos : 0 < l2Norm v := lt_of_le_of_ne (l2Norm_nonneg v) (Ne.symm hv0)
      have h1 : lam_0 * (l2Norm v) ^ 2 ≤ l2Norm v * l2Norm (H.mulVec v) := by
        rw [l2Norm_sq]
        exact le_trans (hcoercive v) (dotProduct_le_l2Norm_mul v (H.mulVec v))
      nlinarith
  have hHμ_lower : ∀ v : ι → ℝ, (lam_0 / 2) * l2Norm v ≤ l2Norm (H_μ.mulVec v) := by
    intro v
    let Δ : Matrix ι ι ℝ := H_μ - H
    have hsplit : H_μ.mulVec v = H.mulVec v + Δ.mulVec v := by
      simp [Δ, Matrix.sub_mulVec]
    have htri : l2Norm (H.mulVec v) - l2Norm (Δ.mulVec v) ≤ l2Norm (H_μ.mulVec v) := by
      rw [hsplit]
      exact l2Norm_sub_le_l2Norm_add (H.mulVec v) (Δ.mulVec v)
    have hΔv : l2Norm (Δ.mulVec v) ≤ (lam_0 / 2) * l2Norm v := hΔ_bound v
    have hHv : lam_0 * l2Norm v ≤ l2Norm (H.mulVec v) := hH_lower v
    linarith
  have hunit_of_lower : ∀ A : Matrix ι ι ℝ,
      (∀ v : ι → ℝ, (lam_0 / 2) * l2Norm v ≤ l2Norm (A.mulVec v)) → IsUnit A.det := by
    intro A hA
    have hinj : Function.Injective A.mulVec := by
      intro u w huw
      have hzero : A.mulVec (u - w) = 0 := by
        rw [Matrix.mulVec_sub, huw, sub_self]
      have hle : (lam_0 / 2) * l2Norm (u - w) ≤ 0 := by
        have h := hA (u - w)
        rw [hzero, (l2Norm_eq_zero_iff 0).mpr rfl] at h
        exact h
      have hnorm0 : l2Norm (u - w) = 0 :=
        le_antisymm (by nlinarith) (l2Norm_nonneg _)
      exact sub_eq_zero.mp ((l2Norm_eq_zero_iff (u - w)).mp hnorm0)
    have hA_unit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
    exact (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  have hHμ_unit : IsUnit H_μ.det := hunit_of_lower H_μ hHμ_lower
  have hH_unit : IsUnit H.det := hunit_of_lower H fun v => by
    have := hH_lower v
    nlinarith [l2Norm_nonneg v]
  have hD_mul : D_μ * D_μ_inv = 1 := by
    ext i j
    simp only [D_μ, D_μ_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · rw [← Real.exp_add]
      ring_nf
      simp
    · rfl
  have hD_mul' : D_μ_inv * D_μ = 1 := by
    ext i j
    simp only [D_μ, D_μ_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · rw [← Real.exp_add]
      ring_nf
      simp
    · rfl
  have hHμ_inv_eq : H_μ⁻¹ = D_μ * H⁻¹ * D_μ_inv := by
    have hprod : H_μ * (D_μ * H⁻¹ * D_μ_inv) = 1 := by
      calc H_μ * (D_μ * H⁻¹ * D_μ_inv)
          = D_μ * H * (D_μ_inv * D_μ) * H⁻¹ * D_μ_inv := by
            simp only [H_μ, Matrix.mul_assoc]
        _ = D_μ * (H * H⁻¹) * D_μ_inv := by
            rw [hD_mul', Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = D_μ * D_μ_inv := by
            rw [Matrix.mul_nonsing_inv H hH_unit, Matrix.mul_one]
        _ = 1 := hD_mul
    calc H_μ⁻¹
        = H_μ⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = H_μ⁻¹ * (H_μ * (D_μ * H⁻¹ * D_μ_inv)) := by rw [← hprod]
      _ = (H_μ⁻¹ * H_μ) * (D_μ * H⁻¹ * D_μ_inv) := by rw [← Matrix.mul_assoc]
      _ = 1 * (D_μ * H⁻¹ * D_μ_inv) := by rw [Matrix.nonsing_inv_mul H_μ hHμ_unit]
      _ = D_μ * H⁻¹ * D_μ_inv := Matrix.one_mul _
  refine ⟨hHμ_lower, hHμ_unit, hH_unit, ?_⟩
  intro x
  let e : ι → ℝ := Pi.single x₀ 1
  let u : ι → ℝ := H_μ⁻¹.mulVec e
  have hHμ_u : H_μ.mulVec u = e := by
    change H_μ.mulVec (H_μ⁻¹.mulVec e) = e
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H_μ hHμ_unit, Matrix.one_mulVec]
  have hu_norm : l2Norm u ≤ 2 / lam_0 := by
    have hlow := hHμ_lower u
    rw [hHμ_u, l2Norm_single_one x₀] at hlow
    have hmul : lam_0 * l2Norm u ≤ 2 := by linarith
    calc l2Norm u
        = (lam_0 * l2Norm u) / lam_0 := by field_simp [ne_of_gt hlam]
      _ ≤ 2 / lam_0 := div_le_div_of_nonneg_right hmul (le_of_lt hlam)
  have hDe : D_μ_inv.mulVec e = e := by
    funext i
    simp only [D_μ_inv, Matrix.mulVec_diagonal, e]
    by_cases hi : i = x₀
    · subst hi
      simp [hd_diag]
    · simp [Pi.single_eq_of_ne hi]
  have hux_eq : u x = Real.exp (μ * d x x₀) * (H⁻¹.mulVec e) x := by
    change (H_μ⁻¹.mulVec e) x = _
    rw [hHμ_inv_eq]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDe]
    simp only [D_μ, Matrix.mulVec_diagonal]
  have habs_ux : Real.exp (μ * d x x₀) * |(H⁻¹.mulVec e) x| ≤ 2 / lam_0 := by
    calc Real.exp (μ * d x x₀) * |(H⁻¹.mulVec e) x|
        = |Real.exp (μ * d x x₀) * (H⁻¹.mulVec e) x| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ = |u x| := by rw [hux_eq]
      _ ≤ l2Norm u := abs_entry_le_l2Norm u x
      _ ≤ 2 / lam_0 := hu_norm
  have hexp_inv : Real.exp (-μ * d x x₀) * Real.exp (μ * d x x₀) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  calc |(H⁻¹.mulVec e) x|
      = Real.exp (-μ * d x x₀) * (Real.exp (μ * d x x₀) * |(H⁻¹.mulVec e) x|) := by
        rw [← mul_assoc, hexp_inv, one_mul]
    _ ≤ Real.exp (-μ * d x x₀) * (2 / lam_0) :=
        mul_le_mul_of_nonneg_left habs_ux (le_of_lt (Real.exp_pos _))
    _ = (2 / lam_0) * Real.exp (-μ * d x x₀) := mul_comm _ _

/-- Combined perforated-domain corollary: Theorems 2 and 3 composed directly on any
principal submatrix `H_Ω := H.submatrix Subtype.val Subtype.val`, giving exponential
Green's-function decay with rate `μ` and prefactor `2 / lam_0` uniformly in `Ω` and `N`. -/
theorem perforated_submatrix_combes_thomas_exponential_decay
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH_herm : H.IsHermitian)
    {lam_0 : ℝ} (hlam : 0 < lam_0)
    (hcoercive : ∀ v : Fin N → ℝ, lam_0 * (∑ i, (v i) ^ 2) ≤ dotProduct v (H.mulVec v))
    (Ω : Finset (Fin N))
    (d : Fin N → Fin N → ℝ) (μ : ℝ) (x₀ : {i : Fin N // i ∈ Ω})
    (hd_diag : d x₀.val x₀.val = 0)
    (hΔ_bound :
      let H_Ω : Matrix {i : Fin N // i ∈ Ω} {i : Fin N // i ∈ Ω} ℝ :=
        H.submatrix Subtype.val Subtype.val
      let D_μ : Matrix {i : Fin N // i ∈ Ω} {i : Fin N // i ∈ Ω} ℝ :=
        Matrix.diagonal (fun i => Real.exp (μ * d i.val x₀.val))
      let D_μ_inv : Matrix {i : Fin N // i ∈ Ω} {i : Fin N // i ∈ Ω} ℝ :=
        Matrix.diagonal (fun i => Real.exp (-μ * d i.val x₀.val))
      let Δ := D_μ * H_Ω * D_μ_inv - H_Ω
      ∀ v : {i : Fin N // i ∈ Ω} → ℝ, l2Norm (Δ.mulVec v) ≤ (lam_0 / 2) * l2Norm v) :
    let H_Ω : Matrix {i : Fin N // i ∈ Ω} {i : Fin N // i ∈ Ω} ℝ :=
      H.submatrix Subtype.val Subtype.val
    IsUnit H_Ω.det ∧
    ∀ x : {i : Fin N // i ∈ Ω},
      |(H_Ω⁻¹.mulVec (Pi.single x₀ 1)) x| ≤ (2 / lam_0) * Real.exp (-μ * d x.val x₀.val) := by
  intro H_Ω
  have hperf := perforated_domain_preserves_hessian_gap H hH_herm hlam hcoercive Ω
  have hct := perforated_domain_combes_thomas_exponential_decay
    H_Ω hperf.1 hlam hperf.2.1 (fun i j => d i.val j.val) μ x₀ hd_diag hΔ_bound
  exact ⟨hct.2.2.1, hct.2.2.2⟩

end SubGoal2CoupledBKDecouplingAndPerforatedDomain
