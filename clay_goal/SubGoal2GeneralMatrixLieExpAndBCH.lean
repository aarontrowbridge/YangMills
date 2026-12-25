import ClayMillenniumTargetHardened
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sub-Goal 2: General Matrix Lie-Group `NormedSpace.exp` & Normed-Algebra BCH Bounds

This standalone Lean 4 file (`0` `sorry`, `0` warnings under `-DwarningAsError=true`,
axioms strictly `[propext, Classical.choice, Quot.sound]`) establishes three general,
arbitrary-dimension matrix Lie-group and normed-algebra exponential theorems:

1. **`matrix_exp_skewSymm_mem_SO`:**
   For ANY `n : ℕ` and ANY real skew-symmetric matrix `X : Matrix (Fin n) (Fin n) ℝ` (`Xᵀ = -X`):
   - `(NormedSpace.exp X)ᵀ = NormedSpace.exp (-X)`,
   - `(NormedSpace.exp X)ᵀ * NormedSpace.exp X = 1` and `NormedSpace.exp X * (NormedSpace.exp X)ᵀ = 1`,
   - `Matrix.det (NormedSpace.exp X) = 1` (by connectedness of `Set.Icc (0 : ℝ) 1` under the
     continuous path `t ↦ Matrix.det (NormedSpace.exp (t • X)) ∈ {-1, 1}` with value `1` at `0`),
   - `NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ`.

2. **`matrix_exp_skewHerm_traceless_mem_SU`:**
   For ANY `n : ℕ` and ANY complex matrix `X : Matrix (Fin n) (Fin n) ℂ` with `Xᴴ = -X` and
   `Matrix.trace X = 0`:
   - `(NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1` (and `∈ Matrix.unitaryGroup (Fin n) ℂ`),
   - `Matrix.det (NormedSpace.exp X) = 1` (via `Matrix.IsHermitian.spectral_theorem` on
     `H := (-Complex.I) • X` and `Matrix.IsHermitian.trace_eq_sum_eigenvalues`),
   - `NormedSpace.exp X ∈ Matrix.specialUnitaryGroup (Fin n) ℂ`.

3. **`normed_algebra_exp_taylor_and_commutator_bch`:**
   For ANY complete normed `ℝ`-algebra `A` (`[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
   [NormOneClass A]` — instantiated explicitly to `Matrix (Fin n) (Fin n) ℝ` and
   `Matrix (Fin n) (Fin n) ℂ` under `Matrix.Norms.L2Operator`/`Matrix.Norms.Operator`):
   - General `k`-th order Taylor remainder bound (`normed_algebra_exp_taylor_bound`) and exact
     cubic remainder `‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • (X * X))‖ ≤ Real.exp ‖X‖ * ‖X‖ ^ 3 / 6`,
   - Exact non-Abelian commutator BCH expansion for `‖X‖, ‖Y‖ ≤ r ≤ 1 / 4`:
     `‖exp X * exp Y * exp (-X) * exp (-Y) - (1 + (X * Y - Y * X))‖ ≤ 32 * r ^ 3`,
   - Exact generalized plaquette product bound for `‖a₁‖, ‖a₂‖, ‖a₃‖, ‖a₄‖ ≤ r ≤ 1 / 4`:
     `‖exp a₁ * exp a₂ * exp (-a₃) * exp (-a₄) - (1 + (a₁ + a₂ - a₃ - a₄))‖ ≤ 41 * r ^ 2`.
-/

open scoped Matrix BigOperators Topology

namespace SubGoal2GeneralMatrixLieExpAndBCH

/-! ## Section 1: General Skew-Symmetric Exponential Maps Into `SO(n)` -/

section SkewSymmSO

lemma matrix_exp_neg_mul_exp {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Matrix (Fin n) (Fin n) 𝕜) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_add_of_commute (-X) X ((Commute.refl X).neg_left), neg_add_cancel,
    NormedSpace.exp_zero]

lemma matrix_exp_mul_exp_neg {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Matrix (Fin n) (Fin n) 𝕜) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute X (-X) ((Commute.refl X).neg_right), add_neg_cancel,
    NormedSpace.exp_zero]

set_option backward.isDefEq.respectTransparency false in
lemma matrix_exp_continuous {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous

/-- **Theorem 1 (`matrix_exp_skewSymm_mem_SO`):**
For ANY `n : ℕ` and ANY real skew-symmetric matrix `X : Matrix (Fin n) (Fin n) ℝ` (`Xᵀ = -X`):
- `(NormedSpace.exp X)ᵀ = NormedSpace.exp (-X)`,
- `(NormedSpace.exp X)ᵀ * NormedSpace.exp X = 1`,
- `NormedSpace.exp X * (NormedSpace.exp X)ᵀ = 1`,
- `Matrix.det (NormedSpace.exp X) = 1`,
- `NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ`. -/
theorem matrix_exp_skewSymm_mem_SO {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xᵀ = -X) :
    (NormedSpace.exp X)ᵀ = NormedSpace.exp (-X) ∧
    (NormedSpace.exp X)ᵀ * NormedSpace.exp X = 1 ∧
    NormedSpace.exp X * (NormedSpace.exp X)ᵀ = 1 ∧
    Matrix.det (NormedSpace.exp X) = 1 ∧
    NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hT : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Yᵀ = -Y →
      (NormedSpace.exp Y)ᵀ = NormedSpace.exp (-Y) := by
    intro Y hY
    rw [← Matrix.exp_transpose, hY]
  have h_left : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Yᵀ = -Y →
      (NormedSpace.exp Y)ᵀ * NormedSpace.exp Y = 1 := by
    intro Y hY
    rw [hT Y hY]
    exact matrix_exp_neg_mul_exp Y
  have h_right : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Yᵀ = -Y →
      NormedSpace.exp Y * (NormedSpace.exp Y)ᵀ = 1 := by
    intro Y hY
    rw [hT Y hY]
    exact matrix_exp_mul_exp_neg Y
  have hdet_sq : ∀ t : ℝ, Matrix.det (NormedSpace.exp (t • X)) ^ 2 = 1 := by
    intro t
    have htX : (t • X)ᵀ = -(t • X) := by
      rw [Matrix.transpose_smul, hX, smul_neg]
    have hmul := congrArg Matrix.det (h_left (t • X) htX)
    simpa [Matrix.det_mul, Matrix.det_transpose, sq] using hmul
  have hdet_pm : ∀ t : ℝ, Matrix.det (NormedSpace.exp (t • X)) = 1 ∨
      Matrix.det (NormedSpace.exp (t • X)) = -1 := by
    intro t
    exact sq_eq_one_iff.mp (hdet_sq t)
  let f : ℝ → ℝ := fun t => Matrix.det (NormedSpace.exp (t • X))
  have hf_cont : Continuous f :=
    (matrix_exp_continuous.comp (continuous_id.smul continuous_const)).matrix_det
  have hf_zero : f 0 = 1 := by
    simp [f, NormedSpace.exp_zero]
  have h_conn : IsPreconnected (f '' Set.Icc (0 : ℝ) 1) :=
    (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)).isPreconnected.image f hf_cont.continuousOn
  have h_sub : f '' Set.Icc (0 : ℝ) 1 ⊆ Set.Iio 0 ∪ Set.Ioi 0 := by
    rintro y ⟨t, _, rfl⟩
    rcases hdet_pm t with h1 | hm1
    · exact Or.inr (by simp [f, h1])
    · exact Or.inl (by simp [f, hm1])
  have h_pos_nonempty : ((f '' Set.Icc (0 : ℝ) 1) ∩ Set.Ioi 0).Nonempty :=
    ⟨1, ⟨0, ⟨le_rfl, zero_le_one⟩, hf_zero⟩, Set.mem_Ioi.mpr zero_lt_one⟩
  have h_neg_empty : ¬ ((f '' Set.Icc (0 : ℝ) 1) ∩ Set.Iio 0).Nonempty := by
    intro hne
    have h_inter := h_conn (Set.Iio 0) (Set.Ioi 0) isOpen_Iio isOpen_Ioi h_sub hne h_pos_nonempty
    rcases h_inter with ⟨y, _, hy_neg, hy_pos⟩
    exact lt_asymm (Set.mem_Iio.mp hy_neg) (Set.mem_Ioi.mp hy_pos)
  have hf_one_pos : 0 < f 1 := by
    have h1_mem : f 1 ∈ f '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rcases h_sub h1_mem with hneg | hpos
    · exact absurd ⟨f 1, h1_mem, hneg⟩ h_neg_empty
    · exact hpos
  have hdet_one : Matrix.det (NormedSpace.exp X) = 1 := by
    rcases hdet_pm 1 with h1 | hm1
    · simpa using h1
    · have : f 1 = -1 := hm1
      linarith
  have h_orth : NormedSpace.exp X ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      h_right X hX
  have h_SO : NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨h_orth, hdet_one⟩
  exact ⟨hT X hX, h_left X hX, h_right X hX, hdet_one, h_SO⟩

end SkewSymmSO

/-! ## Section 2: General Skew-Hermitian Traceless Exponential Maps Into `SU(n)` -/

section SkewHermSU

/-- **Theorem 2 (`matrix_exp_skewHerm_traceless_mem_SU`):**
For ANY `n : ℕ` and ANY complex matrix `X : Matrix (Fin n) (Fin n) ℂ` with `Xᴴ = -X` and
`Matrix.trace X = 0`:
- `(NormedSpace.exp X)ᴴ = NormedSpace.exp (-X)`,
- `(NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1` and `NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1`,
- `NormedSpace.exp X ∈ Matrix.unitaryGroup (Fin n) ℂ`,
- `Matrix.det (NormedSpace.exp X) = 1`,
- `NormedSpace.exp X ∈ Matrix.specialUnitaryGroup (Fin n) ℂ`. -/
theorem matrix_exp_skewHerm_traceless_mem_SU {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ = -X) (htr : Matrix.trace X = 0) :
    (NormedSpace.exp X)ᴴ = NormedSpace.exp (-X) ∧
    (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1 ∧
    NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1 ∧
    NormedSpace.exp X ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
    Matrix.det (NormedSpace.exp X) = 1 ∧
    NormedSpace.exp X ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  have hH_adj : (NormedSpace.exp X)ᴴ = NormedSpace.exp (-X) := by
    rw [← Matrix.exp_conjTranspose, hX]
  have h_left : (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1 := by
    rw [hH_adj]
    exact matrix_exp_neg_mul_exp X
  have h_right : NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1 := by
    rw [hH_adj]
    exact matrix_exp_mul_exp_neg X
  have h_unitary : NormedSpace.exp X ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using h_right
  -- Spectral theorem on the Hermitian matrix H := (-i) • X
  let H : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • X
  have hH_herm : H.IsHermitian := by
    change ((-Complex.I) • X)ᴴ = (-Complex.I) • X
    rw [Matrix.conjTranspose_smul, hX]
    simp [smul_neg]
  have hX_eq_IH : X = Complex.I • H := by
    dsimp only [H]
    rw [smul_smul]
    simp
  let U : Matrix.unitaryGroup (Fin n) ℂ := hH_herm.eigenvectorUnitary
  let d : Fin n → ℂ := fun j => Complex.I * (hH_herm.eigenvalues j : ℂ)
  have hU_star_mul : (star U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hU_mul_star : (U : Matrix (Fin n) (Fin n) ℂ) * (star U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  let Uu : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    { val := (U : Matrix (Fin n) (Fin n) ℂ)
      inv := (star U : Matrix (Fin n) (Fin n) ℂ)
      val_inv := hU_mul_star
      inv_val := hU_star_mul }
  have hH_spec : H = (U : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun j => (hH_herm.eigenvalues j : ℂ)) *
      (star U : Matrix (Fin n) (Fin n) ℂ) := by
    have hs := hH_herm.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hs
  have hX_diag : X = (Uu : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      ((Uu⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hX_eq_IH, hH_spec]
    dsimp only [Uu, d]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hexp_X : NormedSpace.exp X = (Uu : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (NormedSpace.exp d) *
      ((Uu⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hX_diag, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hdet_U_inv : Matrix.det ((Uu : Matrix (Fin n) (Fin n) ℂ)) *
      Matrix.det (((Uu⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hexp_d_apply : ∀ j : Fin n, NormedSpace.exp d j = NormedSpace.exp (d j) := by
    intro j
    have hsum : HasSum (fun m : ℕ => (m.factorial⁻¹ : ℂ) • d ^ m) (NormedSpace.exp d) :=
      NormedSpace.exp_series_hasSum_exp' d
    have hsum_j : HasSum (fun m : ℕ => (m.factorial⁻¹ : ℂ) • (d j) ^ m) (NormedSpace.exp d j) := by
      simpa [Pi.smul_apply, Pi.pow_apply] using (Pi.hasSum.mp hsum) j
    exact hsum_j.unique (NormedSpace.exp_series_hasSum_exp' (d j))
  have hdet_eq_prod : Matrix.det (NormedSpace.exp X) =
      ∏ j : Fin n, Complex.exp (Complex.I * (hH_herm.eigenvalues j : ℂ)) := by
    rw [hexp_X, Matrix.det_mul, Matrix.det_mul]
    calc
      Matrix.det (Uu : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.det (Matrix.diagonal (NormedSpace.exp d)) *
          Matrix.det (((Uu⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ))
        = (Matrix.det (Uu : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.det (((Uu⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ))) *
          Matrix.det (Matrix.diagonal (NormedSpace.exp d)) := by ring
      _ = Matrix.det (Matrix.diagonal (NormedSpace.exp d)) := by rw [hdet_U_inv, one_mul]
      _ = ∏ j : Fin n, NormedSpace.exp d j := Matrix.det_diagonal
      _ = ∏ j : Fin n, NormedSpace.exp (d j) := Finset.prod_congr rfl fun j _ => hexp_d_apply j
      _ = ∏ j : Fin n, Complex.exp (Complex.I * (hH_herm.eigenvalues j : ℂ)) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Complex.exp_eq_exp_ℂ]
  have htr_H : Matrix.trace H = ∑ j : Fin n, (hH_herm.eigenvalues j : ℂ) := by
    simpa using hH_herm.trace_eq_sum_eigenvalues
  have hsum_d : ∑ j : Fin n, Complex.I * (hH_herm.eigenvalues j : ℂ) = 0 := by
    rw [← Finset.mul_sum, ← htr_H]
    have : Complex.I * Matrix.trace H = Matrix.trace (Complex.I • H) := by
      simp [Matrix.trace_smul]
    rw [this, ← hX_eq_IH, htr]
  have hdet_one : Matrix.det (NormedSpace.exp X) = 1 := by
    rw [hdet_eq_prod, ← Complex.exp_sum, hsum_d, Complex.exp_zero]
  have h_SU : NormedSpace.exp X ∈ Matrix.specialUnitaryGroup (Fin n) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨h_unitary, hdet_one⟩
  exact ⟨hH_adj, h_left, h_right, h_unitary, hdet_one, h_SU⟩

end SkewHermSU

/-! ## Section 3: General Normed-Algebra Exponential Taylor & Commutator BCH Bounds -/

section NormedAlgebraBCH

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

private lemma factorial_mul_factorial_le (j k : ℕ) :
    j.factorial * k.factorial ≤ (j + k).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
  have hpos : 0 < (k + j).choose k := Nat.choose_pos (Nat.le_add_right k j)
  have hcomm : k + j = j + k := Nat.add_comm k j
  rw [hcomm] at h hpos
  have h1 : k.factorial * j.factorial ≤ (j + k).factorial := by
    calc
      k.factorial * j.factorial
        = 1 * (k.factorial * j.factorial) := (one_mul _).symm
      _ ≤ (j + k).choose k * (k.factorial * j.factorial) := Nat.mul_le_mul_right _ hpos
      _ = (j + k).choose k * k.factorial * j.factorial := by ring
      _ = (j + k).factorial := by simpa [Nat.add_sub_cancel] using h
  simpa [mul_comm] using h1

/-- General all-`X` `k`-th order Taylor remainder bound for `NormedSpace.exp` in any complete
normed `ℝ`-algebra with `‖1‖ = 1`:
`‖exp X - ∑ m ∈ Finset.range k, (m !⁻¹ : ℝ) • X ^ m‖ ≤ Real.exp ‖X‖ * ‖X‖ ^ k / k !`. -/
theorem normed_algebra_exp_taylor_bound (X : A) (k : ℕ) :
    ‖NormedSpace.exp X - ∑ m ∈ Finset.range k, ((m.factorial : ℝ)⁻¹) • X ^ m‖ ≤
      Real.exp ‖X‖ * ‖X‖ ^ k / (k.factorial : ℝ) := by
  let f : ℕ → A := fun m => ((m.factorial : ℝ)⁻¹) • X ^ m
  have hf_hasSum : HasSum f (NormedSpace.exp X) := NormedSpace.exp_series_hasSum_exp' X
  have htail_hasSum : HasSum (fun j => f (j + k))
      (NormedSpace.exp X - ∑ m ∈ Finset.range k, f m) :=
    (hasSum_nat_add_iff' k).mpr hf_hasSum
  let g : ℕ → ℝ := fun j => (‖X‖ ^ k / (k.factorial : ℝ)) * (((j.factorial : ℝ)⁻¹) * ‖X‖ ^ j)
  have hrexp : HasSum (fun j : ℕ => ((j.factorial : ℝ)⁻¹) * ‖X‖ ^ j) (Real.exp ‖X‖) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using h
  have hg_hasSum : HasSum g ((‖X‖ ^ k / (k.factorial : ℝ)) * Real.exp ‖X‖) :=
    hrexp.mul_left (‖X‖ ^ k / (k.factorial : ℝ))
  have hterm_le : ∀ j : ℕ, ‖f (j + k)‖ ≤ g j := by
    intro j
    have hpow' : ‖X ^ (j + k)‖ ≤ ‖X‖ ^ (j + k) := by
      cases hjk : j + k with
      | zero => simp [norm_one]
      | succ m => exact norm_pow_le' X (Nat.succ_pos m)
    have hfact_pos : (0 : ℝ) < (j.factorial : ℝ) * (k.factorial : ℝ) := by positivity
    have hfact_le : (j.factorial : ℝ) * (k.factorial : ℝ) ≤ ((j + k).factorial : ℝ) := by
      exact_mod_cast factorial_mul_factorial_le j k
    have hinv_le : (((j + k).factorial : ℝ)⁻¹) ≤
        ((j.factorial : ℝ)⁻¹) * ((k.factorial : ℝ)⁻¹) := by
      rw [← mul_inv]
      exact inv_anti₀ hfact_pos hfact_le
    have hf_norm : ‖f (j + k)‖ = (((j + k).factorial : ℝ)⁻¹) * ‖X ^ (j + k)‖ := by
      dsimp only [f]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      ‖f (j + k)‖
        = (((j + k).factorial : ℝ)⁻¹) * ‖X ^ (j + k)‖ := hf_norm
      _ ≤ (((j + k).factorial : ℝ)⁻¹) * ‖X‖ ^ (j + k) :=
          mul_le_mul_of_nonneg_left hpow' (by positivity)
      _ ≤ (((j.factorial : ℝ)⁻¹) * ((k.factorial : ℝ)⁻¹)) * ‖X‖ ^ (j + k) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = g j := by
          dsimp only [g]
          rw [pow_add, div_eq_mul_inv]
          ring
  have hf_norm_summable : Summable (fun j => ‖f (j + k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hg_hasSum.summable
  have hle : ‖NormedSpace.exp X - ∑ m ∈ Finset.range k, f m‖ ≤
      (‖X‖ ^ k / (k.factorial : ℝ)) * Real.exp ‖X‖ := by
    rw [← htail_hasSum.tsum_eq]
    calc
      ‖∑' j, f (j + k)‖ ≤ ∑' j, ‖f (j + k)‖ := norm_tsum_le_tsum_norm hf_norm_summable
      _ ≤ ∑' j, g j := hf_norm_summable.tsum_le_tsum hterm_le hg_hasSum.summable
      _ = (‖X‖ ^ k / (k.factorial : ℝ)) * Real.exp ‖X‖ := hg_hasSum.tsum_eq
  simpa [f, mul_div_right_comm, mul_comm] using hle

/-- Cubic Taylor remainder bound (`k = 3`). -/
theorem normed_algebra_exp_cubic_taylor (X : A) :
    ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • (X * X))‖ ≤
      Real.exp ‖X‖ * ‖X‖ ^ 3 / 6 := by
  have h := normed_algebra_exp_taylor_bound X 3
  have hsum : ∑ m ∈ Finset.range 3, ((m.factorial : ℝ)⁻¹) • X ^ m =
      1 + X + (1 / 2 : ℝ) • (X * X) := by
    simp [Finset.sum_range_succ, Nat.factorial, sq]
  rw [hsum] at h
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at h
  exact h

/-- Quadratic Taylor remainder bound (`k = 2`). -/
theorem normed_algebra_exp_quadratic_taylor (X : A) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ Real.exp ‖X‖ * ‖X‖ ^ 2 / 2 := by
  have h := normed_algebra_exp_taylor_bound X 2
  have hsum : ∑ m ∈ Finset.range 2, ((m.factorial : ℝ)⁻¹) • X ^ m = 1 + X := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac] at h
  exact h

/-- Norm bound `‖exp X‖ ≤ Real.exp ‖X‖` (`k = 0`). -/
theorem normed_algebra_norm_exp_le (X : A) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  have h := normed_algebra_exp_taylor_bound X 0
  simpa using h

/-- For `0 ≤ r ≤ 1 / 4`, `Real.exp r ≤ 2`. -/
private lemma real_exp_le_two_of_le_quarter {r : ℝ} (hr : r ≤ 1 / 4) :
    Real.exp r ≤ 2 := by
  have h1 : Real.exp r ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hr
  have h2 : Real.exp (1 / 4) ≤ 1 / (1 - (1 / 4 : ℝ)) := by
    exact Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  linarith

omit [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A] in
/-- Telescoping norm bound for a 4-factor product in any normed ring. -/
private lemma norm_mul4_sub_mul4_le {u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : A} {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hu₂ : ‖u₂‖ ≤ M) (hu₃ : ‖u₃‖ ≤ M) (hu₄ : ‖u₄‖ ≤ M)
    (hv₁ : ‖v₁‖ ≤ M) (hv₂ : ‖v₂‖ ≤ M) (hv₃ : ‖v₃‖ ≤ M)
    (h₁ : ‖u₁ - v₁‖ ≤ δ) (h₂ : ‖u₂ - v₂‖ ≤ δ)
    (h₃ : ‖u₃ - v₃‖ ≤ δ) (h₄ : ‖u₄ - v₄‖ ≤ δ) :
    ‖u₁ * u₂ * u₃ * u₄ - v₁ * v₂ * v₃ * v₄‖ ≤ 4 * M ^ 3 * δ := by
  have htel : u₁ * u₂ * u₃ * u₄ - v₁ * v₂ * v₃ * v₄ =
      ((u₁ - v₁) * u₂ * u₃ * u₄ + v₁ * (u₂ - v₂) * u₃ * u₄) +
      (v₁ * v₂ * (u₃ - v₃) * u₄ + v₁ * v₂ * v₃ * (u₄ - v₄)) := by
    noncomm_ring
  have hb₁ : ‖(u₁ - v₁) * u₂ * u₃ * u₄‖ ≤ M ^ 3 * δ := by
    calc
      ‖(u₁ - v₁) * u₂ * u₃ * u₄‖
        ≤ ‖(u₁ - v₁) * u₂ * u₃‖ * ‖u₄‖ := norm_mul_le _ _
      _ ≤ (‖(u₁ - v₁) * u₂‖ * ‖u₃‖) * ‖u₄‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖u₁ - v₁‖ * ‖u₂‖) * ‖u₃‖) * ‖u₄‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((δ * M) * M) * M := by gcongr
      _ = M ^ 3 * δ := by ring
  have hb₂ : ‖v₁ * (u₂ - v₂) * u₃ * u₄‖ ≤ M ^ 3 * δ := by
    calc
      ‖v₁ * (u₂ - v₂) * u₃ * u₄‖
        ≤ ‖v₁ * (u₂ - v₂) * u₃‖ * ‖u₄‖ := norm_mul_le _ _
      _ ≤ (‖v₁ * (u₂ - v₂)‖ * ‖u₃‖) * ‖u₄‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖v₁‖ * ‖u₂ - v₂‖) * ‖u₃‖) * ‖u₄‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((M * δ) * M) * M := by gcongr
      _ = M ^ 3 * δ := by ring
  have hb₃ : ‖v₁ * v₂ * (u₃ - v₃) * u₄‖ ≤ M ^ 3 * δ := by
    calc
      ‖v₁ * v₂ * (u₃ - v₃) * u₄‖
        ≤ ‖v₁ * v₂ * (u₃ - v₃)‖ * ‖u₄‖ := norm_mul_le _ _
      _ ≤ (‖v₁ * v₂‖ * ‖u₃ - v₃‖) * ‖u₄‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖v₁‖ * ‖v₂‖) * ‖u₃ - v₃‖) * ‖u₄‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((M * M) * δ) * M := by gcongr
      _ = M ^ 3 * δ := by ring
  have hb₄ : ‖v₁ * v₂ * v₃ * (u₄ - v₄)‖ ≤ M ^ 3 * δ := by
    calc
      ‖v₁ * v₂ * v₃ * (u₄ - v₄)‖
        ≤ ‖v₁ * v₂ * v₃‖ * ‖u₄ - v₄‖ := norm_mul_le _ _
      _ ≤ (‖v₁ * v₂‖ * ‖v₃‖) * ‖u₄ - v₄‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖v₁‖ * ‖v₂‖) * ‖v₃‖) * ‖u₄ - v₄‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((M * M) * M) * δ := by gcongr
      _ = M ^ 3 * δ := by ring
  rw [htel]
  calc
    ‖((u₁ - v₁) * u₂ * u₃ * u₄ + v₁ * (u₂ - v₂) * u₃ * u₄) +
        (v₁ * v₂ * (u₃ - v₃) * u₄ + v₁ * v₂ * v₃ * (u₄ - v₄))‖
      ≤ ‖(u₁ - v₁) * u₂ * u₃ * u₄ + v₁ * (u₂ - v₂) * u₃ * u₄‖ +
        ‖v₁ * v₂ * (u₃ - v₃) * u₄ + v₁ * v₂ * v₃ * (u₄ - v₄)‖ := norm_add_le _ _
    _ ≤ (‖(u₁ - v₁) * u₂ * u₃ * u₄‖ + ‖v₁ * (u₂ - v₂) * u₃ * u₄‖) +
        (‖v₁ * v₂ * (u₃ - v₃) * u₄‖ + ‖v₁ * v₂ * v₃ * (u₄ - v₄)‖) := by
          gcongr <;> exact norm_add_le _ _
    _ ≤ (M ^ 3 * δ + M ^ 3 * δ) + (M ^ 3 * δ + M ^ 3 * δ) := by gcongr
    _ = 4 * M ^ 3 * δ := by ring

/-- **Theorem 3 (`normed_algebra_exp_taylor_and_commutator_bch`):**
For ANY complete normed `ℝ`-algebra `A` with `‖1‖ = 1`:
1. Exact cubic Taylor remainder for all `X : A`:
   `‖exp X - (1 + X + (1 / 2 : ℝ) • (X * X))‖ ≤ Real.exp ‖X‖ * ‖X‖ ^ 3 / 6`.
2. Exact non-Abelian commutator BCH expansion for `‖X‖ ≤ r`, `‖Y‖ ≤ r`, `0 ≤ r ≤ 1 / 4`:
   `‖exp X * exp Y * exp (-X) * exp (-Y) - (1 + (X * Y - Y * X))‖ ≤ 32 * r ^ 3`.
3. Exact generalized plaquette product bound for `‖a₁‖, ‖a₂‖, ‖a₃‖, ‖a₄‖ ≤ r`, `0 ≤ r ≤ 1 / 4`:
   `‖exp a₁ * exp a₂ * exp (-a₃) * exp (-a₄) - (1 + (a₁ + a₂ - a₃ - a₄))‖ ≤ 41 * r ^ 2`. -/
theorem normed_algebra_exp_taylor_and_commutator_bch :
    (∀ X : A,
      ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • (X * X))‖ ≤
        Real.exp ‖X‖ * ‖X‖ ^ 3 / 6) ∧
    (∀ (X Y : A) (r : ℝ), 0 ≤ r → r ≤ 1 / 4 → ‖X‖ ≤ r → ‖Y‖ ≤ r →
      ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
          (1 + (X * Y - Y * X))‖ ≤ 32 * r ^ 3) ∧
    (∀ (a₁ a₂ a₃ a₄ : A) (r : ℝ), 0 ≤ r → r ≤ 1 / 4 →
      ‖a₁‖ ≤ r → ‖a₂‖ ≤ r → ‖a₃‖ ≤ r → ‖a₄‖ ≤ r →
      ‖NormedSpace.exp a₁ * NormedSpace.exp a₂ *
          NormedSpace.exp (-a₃) * NormedSpace.exp (-a₄) -
          (1 + (a₁ + a₂ - a₃ - a₄))‖ ≤ 41 * r ^ 2) := by
  refine ⟨normed_algebra_exp_cubic_taylor, ?_, ?_⟩
  · -- Part 2: Non-Abelian commutator BCH expansion with explicit constant C_comm = 32
    intro X Y r hr0 hr4 hX hY
    have hexp_r : Real.exp r ≤ 2 := real_exp_le_two_of_le_quarter hr4
    let P₂ : A → A := fun Z => 1 + Z + (1 / 2 : ℝ) • (Z * Z)
    have hP₂_rem : ∀ Z : A, ‖Z‖ ≤ r → ‖NormedSpace.exp Z - P₂ Z‖ ≤ r ^ 3 / 3 := by
      intro Z hZ
      have h1 := normed_algebra_exp_cubic_taylor Z
      have h2 : Real.exp ‖Z‖ ≤ 2 := (Real.exp_le_exp.mpr hZ).trans hexp_r
      have h3 : ‖Z‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg Z) hZ 3
      calc
        ‖NormedSpace.exp Z - P₂ Z‖ ≤ Real.exp ‖Z‖ * ‖Z‖ ^ 3 / 6 := h1
        _ ≤ 2 * r ^ 3 / 6 := by gcongr
        _ = r ^ 3 / 3 := by ring
    have hP₂_norm : ∀ Z : A, ‖Z‖ ≤ r → ‖P₂ Z‖ ≤ 2 := by
      intro Z hZ
      have hsq : ‖Z * Z‖ ≤ r ^ 2 := by
        calc ‖Z * Z‖ ≤ ‖Z‖ * ‖Z‖ := norm_mul_le Z Z
        _ ≤ r * r := by gcongr
        _ = r ^ 2 := by ring
      calc
        ‖1 + Z + (1 / 2 : ℝ) • (Z * Z)‖
          ≤ ‖1 + Z‖ + ‖(1 / 2 : ℝ) • (Z * Z)‖ := norm_add_le _ _
        _ ≤ (‖(1 : A)‖ + ‖Z‖) + (1 / 2 : ℝ) * ‖Z * Z‖ := by
            gcongr
            · exact norm_add_le _ _
            · rw [norm_smul, Real.norm_eq_abs]; norm_num
        _ ≤ (1 + r) + (1 / 2 : ℝ) * r ^ 2 := by rw [norm_one]; gcongr
        _ ≤ 2 := by nlinarith
    have hexp_norm : ∀ Z : A, ‖Z‖ ≤ r → ‖NormedSpace.exp Z‖ ≤ 2 := fun Z hZ =>
      (normed_algebra_norm_exp_le Z).trans ((Real.exp_le_exp.mpr hZ).trans hexp_r)
    have hnegX : ‖-X‖ ≤ r := by simpa using hX
    have hnegY : ‖-Y‖ ≤ r := by simpa using hY
    have h_exp_vs_poly :
        ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
          P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y)‖ ≤ 32 / 3 * r ^ 3 := by
      have h := norm_mul4_sub_mul4_le (M := 2) (δ := r ^ 3 / 3) (by norm_num) (by positivity)
        (hexp_norm Y hY) (hexp_norm (-X) hnegX) (hexp_norm (-Y) hnegY)
        (hP₂_norm X hX) (hP₂_norm Y hY) (hP₂_norm (-X) hnegX)
        (hP₂_rem X hX) (hP₂_rem Y hY) (hP₂_rem (-X) hnegX) (hP₂_rem (-Y) hnegY)
      linarith
    -- Algebraic expansion of P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y)
    let A₂ : A := X + Y
    let B₂ : A := (1 / 2 : ℝ) • (X * X) + X * Y + (1 / 2 : ℝ) • (Y * Y)
    let T₁ : A := (1 / 2 : ℝ) • (X * (Y * Y)) + (1 / 2 : ℝ) • ((X * X) * Y) +
      (1 / 4 : ℝ) • ((X * X) * (Y * Y))
    let T₂ : A := -((1 / 2 : ℝ) • (X * (Y * Y))) - (1 / 2 : ℝ) • ((X * X) * Y) +
      (1 / 4 : ℝ) • ((X * X) * (Y * Y))
    have hquarter : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
    have hP₂_pos : P₂ X * P₂ Y = 1 + A₂ + B₂ + T₁ := by
      dsimp only [P₂, A₂, B₂, T₁]
      simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
        smul_smul, mul_assoc, hquarter]
      abel
    have hP₂_neg : P₂ (-X) * P₂ (-Y) = 1 - A₂ + B₂ + T₂ := by
      dsimp only [P₂, A₂, B₂, T₂]
      simp only [mul_add, add_mul, one_mul, mul_one, neg_mul, mul_neg, neg_neg, smul_add,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, smul_neg, hquarter]
      abel
    have hpoly_id : P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y) - (1 + (X * Y - Y * X)) =
        (A₂ * B₂ - B₂ * A₂) + B₂ * B₂ + (1 + A₂ + B₂) * T₂ +
          T₁ * (1 - A₂ + B₂) + T₁ * T₂ := by
      have hmid : (P₂ X * P₂ Y) * (P₂ (-X) * P₂ (-Y)) =
          (1 + A₂ + B₂ + T₁) * (1 - A₂ + B₂ + T₂) := by
        rw [hP₂_pos, hP₂_neg]
      have hdeg2 : (2 : ℝ) • B₂ - A₂ * A₂ = X * Y - Y * X := by
        dsimp only [A₂, B₂]
        simp only [two_smul, add_mul, mul_add]
        have h1 : (1 / 2 : ℝ) • (X * X) + (1 / 2 : ℝ) • (X * X) = X * X := by
          rw [← add_smul]; norm_num
        have h2 : (1 / 2 : ℝ) • (Y * Y) + (1 / 2 : ℝ) • (Y * Y) = Y * Y := by
          rw [← add_smul]; norm_num
        calc
          ((1 / 2 : ℝ) • (X * X) + X * Y + (1 / 2 : ℝ) • (Y * Y)) +
              ((1 / 2 : ℝ) • (X * X) + X * Y + (1 / 2 : ℝ) • (Y * Y)) -
              (X * X + Y * X + (X * Y + Y * Y))
            = (((1 / 2 : ℝ) • (X * X) + (1 / 2 : ℝ) • (X * X)) +
               ((1 / 2 : ℝ) • (Y * Y) + (1 / 2 : ℝ) • (Y * Y)) +
               (X * Y + X * Y)) -
              (X * X + Y * Y + X * Y + Y * X) := by abel
          _ = X * Y - Y * X := by rw [h1, h2]; abel
      rw [show P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y) = (P₂ X * P₂ Y) * (P₂ (-X) * P₂ (-Y)) by
            simp only [mul_assoc], hmid]
      rw [← hdeg2, two_smul]
      noncomm_ring
    -- Norm bounds on A₂, B₂, T₁, T₂
    have hA₂_norm : ‖A₂‖ ≤ 2 * r := by
      calc ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := norm_add_le X Y
      _ ≤ r + r := by gcongr
      _ = 2 * r := by ring
    have hXY : ‖X * Y‖ ≤ r ^ 2 := by
      calc ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := norm_mul_le X Y
      _ ≤ r * r := by gcongr
      _ = r ^ 2 := by ring
    have hXX : ‖X * X‖ ≤ r ^ 2 := by
      calc ‖X * X‖ ≤ ‖X‖ * ‖X‖ := norm_mul_le X X
      _ ≤ r * r := by gcongr
      _ = r ^ 2 := by ring
    have hYY : ‖Y * Y‖ ≤ r ^ 2 := by
      calc ‖Y * Y‖ ≤ ‖Y‖ * ‖Y‖ := norm_mul_le Y Y
      _ ≤ r * r := by gcongr
      _ = r ^ 2 := by ring
    have hB₂_norm : ‖B₂‖ ≤ 2 * r ^ 2 := by
      calc
        ‖(1 / 2 : ℝ) • (X * X) + X * Y + (1 / 2 : ℝ) • (Y * Y)‖
          ≤ ‖(1 / 2 : ℝ) • (X * X) + X * Y‖ + ‖(1 / 2 : ℝ) • (Y * Y)‖ := norm_add_le _ _
        _ ≤ (‖(1 / 2 : ℝ) • (X * X)‖ + ‖X * Y‖) + ‖(1 / 2 : ℝ) • (Y * Y)‖ := by
            gcongr; exact norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖X * X‖ + ‖X * Y‖ + (1 / 2 : ℝ) * ‖Y * Y‖ := by
            simp only [norm_smul, Real.norm_eq_abs]; norm_num
        _ ≤ (1 / 2 : ℝ) * r ^ 2 + r ^ 2 + (1 / 2 : ℝ) * r ^ 2 := by gcongr
        _ = 2 * r ^ 2 := by ring
    have hXYY : ‖X * (Y * Y)‖ ≤ r ^ 3 := by
      calc ‖X * (Y * Y)‖ ≤ ‖X‖ * ‖Y * Y‖ := norm_mul_le _ _
      _ ≤ r * r ^ 2 := by gcongr
      _ = r ^ 3 := by ring
    have hXXY : ‖(X * X) * Y‖ ≤ r ^ 3 := by
      calc ‖(X * X) * Y‖ ≤ ‖X * X‖ * ‖Y‖ := norm_mul_le _ _
      _ ≤ r ^ 2 * r := by gcongr
      _ = r ^ 3 := by ring
    have hXXYY : ‖(X * X) * (Y * Y)‖ ≤ r ^ 4 := by
      calc ‖(X * X) * (Y * Y)‖ ≤ ‖X * X‖ * ‖Y * Y‖ := norm_mul_le _ _
      _ ≤ r ^ 2 * r ^ 2 := by gcongr
      _ = r ^ 4 := by ring
    have hT₁_norm : ‖T₁‖ ≤ 2 * r ^ 3 := by
      calc
        ‖(1 / 2 : ℝ) • (X * (Y * Y)) + (1 / 2 : ℝ) • ((X * X) * Y) +
            (1 / 4 : ℝ) • ((X * X) * (Y * Y))‖
          ≤ ‖(1 / 2 : ℝ) • (X * (Y * Y)) + (1 / 2 : ℝ) • ((X * X) * Y)‖ +
            ‖(1 / 4 : ℝ) • ((X * X) * (Y * Y))‖ := norm_add_le _ _
        _ ≤ (‖(1 / 2 : ℝ) • (X * (Y * Y))‖ + ‖(1 / 2 : ℝ) • ((X * X) * Y)‖) +
            ‖(1 / 4 : ℝ) • ((X * X) * (Y * Y))‖ := by gcongr; exact norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖X * (Y * Y)‖ + (1 / 2 : ℝ) * ‖(X * X) * Y‖ +
            (1 / 4 : ℝ) * ‖(X * X) * (Y * Y)‖ := by
            simp only [norm_smul, Real.norm_eq_abs]; norm_num
        _ ≤ (1 / 2 : ℝ) * r ^ 3 + (1 / 2 : ℝ) * r ^ 3 + (1 / 4 : ℝ) * r ^ 4 := by gcongr
        _ ≤ 2 * r ^ 3 := by nlinarith [pow_nonneg hr0 3]
    have hT₂_norm : ‖T₂‖ ≤ 2 * r ^ 3 := by
      calc
        ‖-((1 / 2 : ℝ) • (X * (Y * Y))) - (1 / 2 : ℝ) • ((X * X) * Y) +
            (1 / 4 : ℝ) • ((X * X) * (Y * Y))‖
          ≤ ‖-((1 / 2 : ℝ) • (X * (Y * Y))) - (1 / 2 : ℝ) • ((X * X) * Y)‖ +
            ‖(1 / 4 : ℝ) • ((X * X) * (Y * Y))‖ := norm_add_le _ _
        _ ≤ (‖-((1 / 2 : ℝ) • (X * (Y * Y)))‖ + ‖(1 / 2 : ℝ) • ((X * X) * Y)‖) +
            ‖(1 / 4 : ℝ) • ((X * X) * (Y * Y))‖ := by gcongr; exact norm_sub_le _ _
        _ = (1 / 2 : ℝ) * ‖X * (Y * Y)‖ + (1 / 2 : ℝ) * ‖(X * X) * Y‖ +
            (1 / 4 : ℝ) * ‖(X * X) * (Y * Y)‖ := by
            simp only [norm_neg, norm_smul, Real.norm_eq_abs]; norm_num
        _ ≤ (1 / 2 : ℝ) * r ^ 3 + (1 / 2 : ℝ) * r ^ 3 + (1 / 4 : ℝ) * r ^ 4 := by gcongr
        _ ≤ 2 * r ^ 3 := by nlinarith [pow_nonneg hr0 3]
    have h1AB_pos : ‖1 + A₂ + B₂‖ ≤ 2 := by
      calc
        ‖1 + A₂ + B₂‖ ≤ ‖1 + A₂‖ + ‖B₂‖ := norm_add_le _ _
        _ ≤ (‖(1 : A)‖ + ‖A₂‖) + ‖B₂‖ := by gcongr; exact norm_add_le _ _
        _ ≤ (1 + 2 * r) + 2 * r ^ 2 := by rw [norm_one]; gcongr
        _ ≤ 2 := by nlinarith
    have h1AB_neg : ‖1 - A₂ + B₂‖ ≤ 2 := by
      calc
        ‖1 - A₂ + B₂‖ ≤ ‖1 - A₂‖ + ‖B₂‖ := norm_add_le _ _
        _ ≤ (‖(1 : A)‖ + ‖A₂‖) + ‖B₂‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ (1 + 2 * r) + 2 * r ^ 2 := by rw [norm_one]; gcongr
        _ ≤ 2 := by nlinarith
    have hpoly_bound : ‖P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y) - (1 + (X * Y - Y * X))‖ ≤
        21 * r ^ 3 := by
      rw [hpoly_id]
      have h1 : ‖A₂ * B₂ - B₂ * A₂‖ ≤ 8 * r ^ 3 := by
        calc ‖A₂ * B₂ - B₂ * A₂‖ ≤ ‖A₂ * B₂‖ + ‖B₂ * A₂‖ := norm_sub_le _ _
        _ ≤ ‖A₂‖ * ‖B₂‖ + ‖B₂‖ * ‖A₂‖ := by gcongr <;> exact norm_mul_le _ _
        _ ≤ (2 * r) * (2 * r ^ 2) + (2 * r ^ 2) * (2 * r) := by gcongr
        _ = 8 * r ^ 3 := by ring
      have h2 : ‖B₂ * B₂‖ ≤ r ^ 3 := by
        calc ‖B₂ * B₂‖ ≤ ‖B₂‖ * ‖B₂‖ := norm_mul_le _ _
        _ ≤ (2 * r ^ 2) * (2 * r ^ 2) := by gcongr
        _ = 4 * r ^ 4 := by ring
        _ ≤ r ^ 3 := by nlinarith [pow_nonneg hr0 3]
      have h3 : ‖(1 + A₂ + B₂) * T₂‖ ≤ 4 * r ^ 3 := by
        calc ‖(1 + A₂ + B₂) * T₂‖ ≤ ‖1 + A₂ + B₂‖ * ‖T₂‖ := norm_mul_le _ _
        _ ≤ 2 * (2 * r ^ 3) := by gcongr
        _ = 4 * r ^ 3 := by ring
      have h4 : ‖T₁ * (1 - A₂ + B₂)‖ ≤ 4 * r ^ 3 := by
        calc ‖T₁ * (1 - A₂ + B₂)‖ ≤ ‖T₁‖ * ‖1 - A₂ + B₂‖ := norm_mul_le _ _
        _ ≤ (2 * r ^ 3) * 2 := by gcongr
        _ = 4 * r ^ 3 := by ring
      have h5 : ‖T₁ * T₂‖ ≤ 4 * r ^ 3 := by
        calc ‖T₁ * T₂‖ ≤ ‖T₁‖ * ‖T₂‖ := norm_mul_le _ _
        _ ≤ (2 * r ^ 3) * (2 * r ^ 3) := by gcongr
        _ = 4 * r ^ 6 := by ring
        _ ≤ 4 * r ^ 3 := by
            have hr3 : r ^ 3 ≤ 1 := by nlinarith [pow_nonneg hr0 2]
            nlinarith [pow_nonneg hr0 3]
      calc
        ‖(A₂ * B₂ - B₂ * A₂) + B₂ * B₂ + (1 + A₂ + B₂) * T₂ +
            T₁ * (1 - A₂ + B₂) + T₁ * T₂‖
          ≤ ‖(A₂ * B₂ - B₂ * A₂) + B₂ * B₂ + (1 + A₂ + B₂) * T₂ +
              T₁ * (1 - A₂ + B₂)‖ + ‖T₁ * T₂‖ := norm_add_le _ _
        _ ≤ ‖(A₂ * B₂ - B₂ * A₂) + B₂ * B₂ + (1 + A₂ + B₂) * T₂‖ +
              ‖T₁ * (1 - A₂ + B₂)‖ + ‖T₁ * T₂‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖(A₂ * B₂ - B₂ * A₂) + B₂ * B₂‖ + ‖(1 + A₂ + B₂) * T₂‖ +
              ‖T₁ * (1 - A₂ + B₂)‖ + ‖T₁ * T₂‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖A₂ * B₂ - B₂ * A₂‖ + ‖B₂ * B₂‖ + ‖(1 + A₂ + B₂) * T₂‖ +
              ‖T₁ * (1 - A₂ + B₂)‖ + ‖T₁ * T₂‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 8 * r ^ 3 + r ^ 3 + 4 * r ^ 3 + 4 * r ^ 3 + 4 * r ^ 3 := by gcongr
        _ = 21 * r ^ 3 := by ring
    have htri :
        NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
          (1 + (X * Y - Y * X)) =
        (NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
          P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y)) +
        (P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y) - (1 + (X * Y - Y * X))) := by abel
    rw [htri]
    calc
      ‖(NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
          P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y)) +
        (P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y) - (1 + (X * Y - Y * X)))‖
        ≤ ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
            P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y)‖ +
          ‖P₂ X * P₂ Y * P₂ (-X) * P₂ (-Y) - (1 + (X * Y - Y * X))‖ := norm_add_le _ _
      _ ≤ 32 / 3 * r ^ 3 + 21 * r ^ 3 := by gcongr
      _ ≤ 32 * r ^ 3 := by nlinarith [pow_nonneg hr0 3]
  · -- Part 3: Generalized plaquette product bound with explicit constant C_plaq = 41
    intro a₁ a₂ a₃ a₄ r hr0 hr4 ha₁ ha₂ ha₃ ha₄
    have hexp_r : Real.exp r ≤ 2 := real_exp_le_two_of_le_quarter hr4
    let P₁ : A → A := fun Z => 1 + Z
    have hP₁_rem : ∀ Z : A, ‖Z‖ ≤ r → ‖NormedSpace.exp Z - P₁ Z‖ ≤ r ^ 2 := by
      intro Z hZ
      have h1 := normed_algebra_exp_quadratic_taylor Z
      have h2 : Real.exp ‖Z‖ ≤ 2 := (Real.exp_le_exp.mpr hZ).trans hexp_r
      have h3 : ‖Z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg Z) hZ 2
      calc
        ‖NormedSpace.exp Z - P₁ Z‖ ≤ Real.exp ‖Z‖ * ‖Z‖ ^ 2 / 2 := h1
        _ ≤ 2 * r ^ 2 / 2 := by gcongr
        _ = r ^ 2 := by ring
    have hP₁_norm : ∀ Z : A, ‖Z‖ ≤ r → ‖P₁ Z‖ ≤ 2 := by
      intro Z hZ
      calc ‖1 + Z‖ ≤ ‖(1 : A)‖ + ‖Z‖ := norm_add_le _ _
      _ ≤ 1 + r := by rw [norm_one]; gcongr
      _ ≤ 2 := by linarith
    have hexp_norm : ∀ Z : A, ‖Z‖ ≤ r → ‖NormedSpace.exp Z‖ ≤ 2 := fun Z hZ =>
      (normed_algebra_norm_exp_le Z).trans ((Real.exp_le_exp.mpr hZ).trans hexp_r)
    have hneg₃ : ‖-a₃‖ ≤ r := by simpa using ha₃
    have hneg₄ : ‖-a₄‖ ≤ r := by simpa using ha₄
    have h_exp_vs_poly :
        ‖NormedSpace.exp a₁ * NormedSpace.exp a₂ *
            NormedSpace.exp (-a₃) * NormedSpace.exp (-a₄) -
          P₁ a₁ * P₁ a₂ * P₁ (-a₃) * P₁ (-a₄)‖ ≤ 32 * r ^ 2 := by
      have h := norm_mul4_sub_mul4_le (M := 2) (δ := r ^ 2) (by norm_num) (by positivity)
        (hexp_norm a₂ ha₂) (hexp_norm (-a₃) hneg₃) (hexp_norm (-a₄) hneg₄)
        (hP₁_norm a₁ ha₁) (hP₁_norm a₂ ha₂) (hP₁_norm (-a₃) hneg₃)
        (hP₁_rem a₁ ha₁) (hP₁_rem a₂ ha₂) (hP₁_rem (-a₃) hneg₃) (hP₁_rem (-a₄) hneg₄)
      linarith
    let u : A := a₁ + a₂
    let v : A := -a₃ - a₄
    let q₁ : A := a₁ * a₂
    let q₂ : A := (-a₃) * (-a₄)
    have hpoly_id : P₁ a₁ * P₁ a₂ * P₁ (-a₃) * P₁ (-a₄) - (1 + (a₁ + a₂ - a₃ - a₄)) =
        u * v + (1 + u) * q₂ + q₁ * (1 + v) + q₁ * q₂ := by
      dsimp only [P₁, u, v, q₁, q₂]
      noncomm_ring
    have hu : ‖u‖ ≤ 2 * r := by
      calc ‖a₁ + a₂‖ ≤ ‖a₁‖ + ‖a₂‖ := norm_add_le _ _
      _ ≤ r + r := by gcongr
      _ = 2 * r := by ring
    have hv : ‖v‖ ≤ 2 * r := by
      calc ‖-a₃ - a₄‖ ≤ ‖-a₃‖ + ‖a₄‖ := norm_sub_le _ _
      _ ≤ r + r := by gcongr
      _ = 2 * r := by ring
    have hq₁ : ‖q₁‖ ≤ r ^ 2 := by
      calc ‖a₁ * a₂‖ ≤ ‖a₁‖ * ‖a₂‖ := norm_mul_le _ _
      _ ≤ r * r := by gcongr
      _ = r ^ 2 := by ring
    have hq₂ : ‖q₂‖ ≤ r ^ 2 := by
      calc ‖(-a₃) * (-a₄)‖ ≤ ‖-a₃‖ * ‖-a₄‖ := norm_mul_le _ _
      _ ≤ r * r := by gcongr
      _ = r ^ 2 := by ring
    have h1u : ‖1 + u‖ ≤ 2 := by
      calc ‖1 + u‖ ≤ ‖(1 : A)‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 1 + 2 * r := by rw [norm_one]; gcongr
      _ ≤ 2 := by linarith
    have h1v : ‖1 + v‖ ≤ 2 := by
      calc ‖1 + v‖ ≤ ‖(1 : A)‖ + ‖v‖ := norm_add_le _ _
      _ ≤ 1 + 2 * r := by rw [norm_one]; gcongr
      _ ≤ 2 := by linarith
    have hpoly_bound : ‖P₁ a₁ * P₁ a₂ * P₁ (-a₃) * P₁ (-a₄) - (1 + (a₁ + a₂ - a₃ - a₄))‖ ≤
        9 * r ^ 2 := by
      rw [hpoly_id]
      have h1 : ‖u * v‖ ≤ 4 * r ^ 2 := by
        calc ‖u * v‖ ≤ ‖u‖ * ‖v‖ := norm_mul_le _ _
        _ ≤ (2 * r) * (2 * r) := by gcongr
        _ = 4 * r ^ 2 := by ring
      have h2 : ‖(1 + u) * q₂‖ ≤ 2 * r ^ 2 := by
        calc ‖(1 + u) * q₂‖ ≤ ‖1 + u‖ * ‖q₂‖ := norm_mul_le _ _
        _ ≤ 2 * r ^ 2 := by gcongr
      have h3 : ‖q₁ * (1 + v)‖ ≤ 2 * r ^ 2 := by
        calc ‖q₁ * (1 + v)‖ ≤ ‖q₁‖ * ‖1 + v‖ := norm_mul_le _ _
        _ ≤ r ^ 2 * 2 := by gcongr
        _ = 2 * r ^ 2 := by ring
      have h4 : ‖q₁ * q₂‖ ≤ r ^ 2 := by
        calc ‖q₁ * q₂‖ ≤ ‖q₁‖ * ‖q₂‖ := norm_mul_le _ _
        _ ≤ r ^ 2 * r ^ 2 := by gcongr
        _ = r ^ 4 := by ring
        _ ≤ r ^ 2 := by
            have hr2 : r ^ 2 ≤ 1 := by nlinarith
            nlinarith [pow_nonneg hr0 2]
      calc
        ‖u * v + (1 + u) * q₂ + q₁ * (1 + v) + q₁ * q₂‖
          ≤ ‖u * v + (1 + u) * q₂ + q₁ * (1 + v)‖ + ‖q₁ * q₂‖ := norm_add_le _ _
        _ ≤ ‖u * v + (1 + u) * q₂‖ + ‖q₁ * (1 + v)‖ + ‖q₁ * q₂‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖u * v‖ + ‖(1 + u) * q₂‖ + ‖q₁ * (1 + v)‖ + ‖q₁ * q₂‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ 4 * r ^ 2 + 2 * r ^ 2 + 2 * r ^ 2 + r ^ 2 := by gcongr
        _ = 9 * r ^ 2 := by ring
    have htri :
        NormedSpace.exp a₁ * NormedSpace.exp a₂ *
            NormedSpace.exp (-a₃) * NormedSpace.exp (-a₄) -
          (1 + (a₁ + a₂ - a₃ - a₄)) =
        (NormedSpace.exp a₁ * NormedSpace.exp a₂ *
            NormedSpace.exp (-a₃) * NormedSpace.exp (-a₄) -
          P₁ a₁ * P₁ a₂ * P₁ (-a₃) * P₁ (-a₄)) +
        (P₁ a₁ * P₁ a₂ * P₁ (-a₃) * P₁ (-a₄) - (1 + (a₁ + a₂ - a₃ - a₄))) := by abel
    rw [htri]
    calc
      ‖(NormedSpace.exp a₁ * NormedSpace.exp a₂ *
            NormedSpace.exp (-a₃) * NormedSpace.exp (-a₄) -
          P₁ a₁ * P₁ a₂ * P₁ (-a₃) * P₁ (-a₄)) +
        (P₁ a₁ * P₁ a₂ * P₁ (-a₃) * P₁ (-a₄) - (1 + (a₁ + a₂ - a₃ - a₄)))‖
        ≤ ‖NormedSpace.exp a₁ * NormedSpace.exp a₂ *
              NormedSpace.exp (-a₃) * NormedSpace.exp (-a₄) -
            P₁ a₁ * P₁ a₂ * P₁ (-a₃) * P₁ (-a₄)‖ +
          ‖P₁ a₁ * P₁ a₂ * P₁ (-a₃) * P₁ (-a₄) - (1 + (a₁ + a₂ - a₃ - a₄))‖ := norm_add_le _ _
      _ ≤ 32 * r ^ 2 + 9 * r ^ 2 := by gcongr
      _ = 41 * r ^ 2 := by ring

end NormedAlgebraBCH

/-! ## Section 4: Direct Matrix Instantiations (`Matrix (Fin n) (Fin n) ℝ` and `ℂ`) -/

section MatrixInstantiations

open scoped Matrix.Norms.L2Operator

/-- Direct instantiation of `normed_algebra_exp_taylor_and_commutator_bch` to real
`n × n` matrices with the `L²` operator norm (`n ≥ 1`). -/
theorem matrix_real_exp_taylor_and_commutator_bch (n : ℕ) [NeZero n] :
    (∀ X : Matrix (Fin n) (Fin n) ℝ,
      ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • (X * X))‖ ≤
        Real.exp ‖X‖ * ‖X‖ ^ 3 / 6) ∧
    (∀ (X Y : Matrix (Fin n) (Fin n) ℝ) (r : ℝ), 0 ≤ r → r ≤ 1 / 4 → ‖X‖ ≤ r → ‖Y‖ ≤ r →
      ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
          (1 + (X * Y - Y * X))‖ ≤ 32 * r ^ 3) ∧
    (∀ (a₁ a₂ a₃ a₄ : Matrix (Fin n) (Fin n) ℝ) (r : ℝ), 0 ≤ r → r ≤ 1 / 4 →
      ‖a₁‖ ≤ r → ‖a₂‖ ≤ r → ‖a₃‖ ≤ r → ‖a₄‖ ≤ r →
      ‖NormedSpace.exp a₁ * NormedSpace.exp a₂ *
          NormedSpace.exp (-a₃) * NormedSpace.exp (-a₄) -
          (1 + (a₁ + a₂ - a₃ - a₄))‖ ≤ 41 * r ^ 2) :=
  normed_algebra_exp_taylor_and_commutator_bch

/-- Direct instantiation of `normed_algebra_exp_taylor_and_commutator_bch` to complex
`n × n` matrices with the `L²` operator norm (`n ≥ 1`). -/
theorem matrix_complex_exp_taylor_and_commutator_bch (n : ℕ) [NeZero n] :
    (∀ X : Matrix (Fin n) (Fin n) ℂ,
      ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • (X * X))‖ ≤
        Real.exp ‖X‖ * ‖X‖ ^ 3 / 6) ∧
    (∀ (X Y : Matrix (Fin n) (Fin n) ℂ) (r : ℝ), 0 ≤ r → r ≤ 1 / 4 → ‖X‖ ≤ r → ‖Y‖ ≤ r →
      ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
          (1 + (X * Y - Y * X))‖ ≤ 32 * r ^ 3) ∧
    (∀ (a₁ a₂ a₃ a₄ : Matrix (Fin n) (Fin n) ℂ) (r : ℝ), 0 ≤ r → r ≤ 1 / 4 →
      ‖a₁‖ ≤ r → ‖a₂‖ ≤ r → ‖a₃‖ ≤ r → ‖a₄‖ ≤ r →
      ‖NormedSpace.exp a₁ * NormedSpace.exp a₂ *
          NormedSpace.exp (-a₃) * NormedSpace.exp (-a₄) -
          (1 + (a₁ + a₂ - a₃ - a₄))‖ ≤ 41 * r ^ 2) :=
  normed_algebra_exp_taylor_and_commutator_bch

end MatrixInstantiations

end SubGoal2GeneralMatrixLieExpAndBCH
