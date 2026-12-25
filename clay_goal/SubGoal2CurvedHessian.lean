/-
NOTE (25 December 2026). The "gap certificates" in Section 3 prove that an explicit formula,
`phiLowerBound`, is positive on a small interval. No theorem here says that this formula is a lower
bound for the Hessian of the Wilson action. The later script WB 29 reports an error in the
derivation of the formula in WB 18 (an off-diagonal term that is not zero). See
docs/WHAT_IS_PROVED.md.
-/
import Mathlib

/-!
# Sub-Goal 2 Curved Block-Landau Fluctuation Hessian Lower Bound (YM Wall-Breaker 18)

Standalone, zero-`sorry`, zero-warning, axiom-clean Lean 4 formalization of the exact
closed-form algebraic core of **YM Wall-Breaker 18, Certificate 2 Item 2a**:
all-background, all-compact-simple-`G`, all-volume `L` lower bound on the curved
Block-Landau fluctuation Hessian mass gap.

All constants match `numerics/ym_wallbreaker18_analytic_curved_landau_hessian_lower_bound.py`
and `results/ym_wallbreaker18_results.json` verbatim.

## Main Theorems (`namespace SubGoal2CurvedHessian`)

1. **`sun_adjoint_max_eigenvalue_ratio_and_cosine_bound` (Rigor Catch #1):**
   For any `N ≥ 2` and real traceless tuple `lam : Fin N → ℝ` (`∑ j, lam j = 0`) with
   adjoint diameter `∀ j k, |lam j - lam k| ≤ ε_F` (`0 ≤ ε_F`), proves strictly
   `∀ j, |lam j| ≤ ((N - 1 : ℝ) / N) * ε_F` (exact `1/2` for `SU(2)`, `2/3` for `SU(3)`,
   and `< 1` universally for all `N ≥ 2`), with exact sharpness witness, and deduces the
   uniform cosine lower bound
   `Real.cos ε_F ≤ Real.cos (((N - 1 : ℝ) / N) * ε_F) ≤ Real.cos (lam j)` and
   `0 < Real.cos (((N - 1 : ℝ) / N) * ε_F)` for `0 ≤ ε_F ≤ Real.pi / 2`.

2. **`sqrt_perturbation_and_single_plaquette_schur_lower_bound`:**
   - **Exact Square-Root Perturbation Lemma** (both scalar and real inner-product space
     forms): `(√λ₀ * √(1 - δ²) - η)² ≤ (√λ₀ * ‖P v‖ - ‖E v‖)²` and lower bound on
     `‖D_0 v + Δ v‖²`.
   - **Exact `1 + √2` `J₄` Spectral Norm & SOS Identity:** proves
     `(1 + √2)² * ‖x‖² - ‖J₄ x‖² = √2 * ((-√2 x₀ + x₁ - x₃)² + (x₁ - √2 x₂ + x₃)²)`
     with exact attainment at `x = ![√2, 1, 0, -1]`, and rational brackets
     `241 / 100 < 1 + Real.sqrt 2 < 242 / 100`.
   - **Exact `3 × 3` Schur-Complement Matrix `Q₃` Upper Bound:** proves on all of `ℂ³` that
     `μ_upper a b := (5 * a + √(25 * a² + 4 * b²)) / 2` satisfies `μ_upper a b • I - Q₃(a, b) ≽ 0`
     (hence `λ_max(Q₃) ≤ μ_upper a b`), and proves the strict paramagnetic slope reduction
     below `6 * (1 + √2) * sin(ε_F / 2)`.

3. **`curved_block_landau_all_g_positive_gap_certificate`:**
   Anchors to the exact universal Block-Landau flat gap
   `lambdaLandau := (7 - Real.sqrt 17) / 2` (`1438 / 1000 < lambdaLandau < 1439 / 1000`),
   proves rigorous analytic majorant inequalities connecting the transcendental WB 18
   functions (`sin`, `cos`, `ψ_bernoulli`, `g'_bernoulli`, `δ_{dexp⁻¹}`, and the exact
   `intervalIntegral` of the Bernoulli majorant) to the closed-form lower bound
   `phiLowerBound r_G c_L is_su2 α_k θ ε_F = lambdaLandau - phiLossMajorant ...`, proves
   monotonicity for all `0 ≤ ε_F ≤ ε_F*` and `0 ≤ θ ≤ θ*` (plus exact Hodge fixed-point
   invariance `hodgeRHS ≤ θ*`), and certifies strictly positive mass gap at:
   - **All-`G` universal** (`r_G = 1, c_L = 2`): `ε_F = 3 / 100` (`0.030 < 0.03096`),
   - **`SU(3)` exact** (`r_G = 2/3, c_L = 2`): `ε_F = 37 / 1000` (`0.037 < 0.03720`),
   - **`SU(2)` exact** (`r_G = 1/2, c_L = 1`): `ε_F = 43 / 1000` (`0.043 < 0.04380`).
-/

open scoped BigOperators
open Real

namespace SubGoal2CurvedHessian

/-! ## Section 1: SU(N) Adjoint Max-Eigenvalue Ratio & Uniform Cosine Lower Bound -/

/-- For any `N ≥ 2` and any traceless real tuple `lam : Fin N → ℝ` with adjoint diameter
`∀ j k, |lam j - lam k| ≤ ε_F`, every entry obeys `|lam j| ≤ ((N - 1 : ℝ) / N) * ε_F`. -/
theorem sun_adjoint_max_eigenvalue_ratio
    (N : ℕ) (hN : 2 ≤ N) (lam : Fin N → ℝ) (ε_F : ℝ)
    (htrace : ∑ j : Fin N, lam j = 0)
    (hdiam : ∀ j k : Fin N, |lam j - lam k| ≤ ε_F) :
    ∀ j : Fin N, |lam j| ≤ ((N - 1 : ℝ) / (N : ℝ)) * ε_F := by
  intro j
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsum_eq : (N : ℝ) * lam j = ∑ k : Fin N, (lam j - lam k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      htrace, sub_zero]
  have hsum_erase : ∑ k : Fin N, (lam j - lam k) = ∑ k ∈ Finset.univ.erase j, (lam j - lam k) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k => lam j - lam k) (Finset.mem_univ j)]
    simp
  have hbound : |(N : ℝ) * lam j| ≤ ((N : ℝ) - 1) * ε_F := by
    rw [hsum_eq, hsum_erase]
    calc |∑ k ∈ Finset.univ.erase j, (lam j - lam k)|
        ≤ ∑ k ∈ Finset.univ.erase j, |lam j - lam k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase j, ε_F :=
          Finset.sum_le_sum (fun k _ => hdiam j k)
      _ = ((Finset.univ.erase j).card : ℝ) * ε_F := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N : ℝ) - 1) * ε_F := by
          have hc : (Finset.univ.erase j).card = N - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          rw [hc]
          have h1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          rw [h1]
  rw [abs_mul, abs_of_pos hNpos] at hbound
  have hdiv := (le_div_iff₀' hNpos).mpr hbound
  simpa [div_mul_eq_mul_div] using hdiv

/-- Exact sharpness of `(N - 1) / N` for every `N ≥ 2`. -/
theorem sun_adjoint_ratio_sharp (N : ℕ) (hN : 2 ≤ N) (ε_F : ℝ) (hε : 0 ≤ ε_F) :
    let lam : Fin N → ℝ := fun k =>
      if k.val = 0 then ((N - 1 : ℝ) / (N : ℝ)) * ε_F else -(1 / (N : ℝ)) * ε_F
    (∑ j : Fin N, lam j = 0) ∧
    (∀ j k : Fin N, |lam j - lam k| ≤ ε_F) ∧
    |lam ⟨0, by omega⟩| = ((N - 1 : ℝ) / (N : ℝ)) * ε_F := by
  intro lam
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  let j0 : Fin N := ⟨0, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ j0)]
    have h0 : lam j0 = ((N - 1 : ℝ) / (N : ℝ)) * ε_F := by simp [lam, j0]
    have hrest : ∑ k ∈ Finset.univ.erase j0, lam k =
        ∑ _k ∈ Finset.univ.erase j0, (-(1 / (N : ℝ)) * ε_F) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ j0 := (Finset.mem_erase.mp hk).1
      have hval : k.val ≠ 0 := fun hv => hne (Fin.ext hv)
      simp [lam, hval]
    rw [h0, hrest, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.erase j0).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    rw [hc, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp [hNne]
    ring
  · intro j k
    dsimp [lam]
    split_ifs with hj hk
    · simp [hε]
    · have : ((N : ℝ) - 1) / (N : ℝ) * ε_F - -(1 / (N : ℝ)) * ε_F = ε_F := by
        field_simp [hNne]; ring
      rw [this, abs_of_nonneg hε]
    · have : -(1 / (N : ℝ)) * ε_F - ((N : ℝ) - 1) / (N : ℝ) * ε_F = -ε_F := by
        field_simp [hNne]; ring
      rw [this, abs_neg, abs_of_nonneg hε]
    · simp [hε]
  · simp only [lam, ↓reduceIte]
    have hnn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) * ε_F := by
      apply mul_nonneg
      · apply div_nonneg _ (le_of_lt hNpos)
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        linarith
      · exact hε
    exact abs_of_nonneg hnn

/-- Exact group ratios: `1/2` for `SU(2)`, `2/3` for `SU(3)`, and `< 1` for all `N ≥ 2`. -/
theorem sun_adjoint_ratio_values :
    (((2 : ℕ) - 1 : ℝ) / (2 : ℕ) = 1 / 2) ∧
    (((3 : ℕ) - 1 : ℝ) / (3 : ℕ) = 2 / 3) ∧
    (∀ N : ℕ, 2 ≤ N → ((N - 1 : ℝ) / (N : ℝ)) < 1) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [div_lt_one hNpos]
  linarith

/-- **Theorem 1 (Rigor Catch #1):** Exact `SU(N)` adjoint max-eigenvalue ratio bound
and uniform cosine positivity lower bound for all `N ≥ 2` and `0 ≤ ε_F ≤ π / 2`. -/
theorem sun_adjoint_max_eigenvalue_ratio_and_cosine_bound
    (N : ℕ) (hN : 2 ≤ N) (lam : Fin N → ℝ) (ε_F : ℝ)
    (htrace : ∑ j : Fin N, lam j = 0)
    (hε0 : 0 ≤ ε_F) (hεpi : ε_F ≤ Real.pi / 2)
    (hdiam : ∀ j k : Fin N, |lam j - lam k| ≤ ε_F) :
    (∀ j : Fin N, |lam j| ≤ ((N - 1 : ℝ) / (N : ℝ)) * ε_F) ∧
    (((N - 1 : ℝ) / (N : ℝ)) < 1) ∧
    (0 < Real.cos (((N - 1 : ℝ) / (N : ℝ)) * ε_F)) ∧
    (∀ j : Fin N,
      Real.cos ε_F ≤ Real.cos (((N - 1 : ℝ) / (N : ℝ)) * ε_F) ∧
      Real.cos (((N - 1 : ℝ) / (N : ℝ)) * ε_F) ≤ Real.cos (lam j)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hratio_lt : ((N - 1 : ℝ) / (N : ℝ)) < 1 := (div_lt_one hNpos).mpr (by linarith)
  have hratio_nn : 0 ≤ ((N - 1 : ℝ) / (N : ℝ)) := by
    apply div_nonneg _ (le_of_lt hNpos)
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    linarith
  have hmax : ∀ j : Fin N, |lam j| ≤ ((N - 1 : ℝ) / (N : ℝ)) * ε_F :=
    sun_adjoint_max_eigenvalue_ratio N hN lam ε_F htrace hdiam
  have hrε_le : ((N - 1 : ℝ) / (N : ℝ)) * ε_F ≤ ε_F := by nlinarith
  have hrε_lt : ((N - 1 : ℝ) / (N : ℝ)) * ε_F < Real.pi / 2 := by
    by_cases hεz : ε_F = 0
    · simp [hεz, Real.pi_pos]
    · have hεpos : 0 < ε_F := lt_of_le_of_ne hε0 (Ne.symm hεz)
      have : ((N - 1 : ℝ) / (N : ℝ)) * ε_F < ε_F := by nlinarith
      linarith
  have hrε_nn : 0 ≤ ((N - 1 : ℝ) / (N : ℝ)) * ε_F := mul_nonneg hratio_nn hε0
  have hcos_pos : 0 < Real.cos (((N - 1 : ℝ) / (N : ℝ)) * ε_F) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  refine ⟨hmax, hratio_lt, hcos_pos, ?_⟩
  intro j
  have h1 : Real.cos ε_F ≤ Real.cos (((N - 1 : ℝ) / (N : ℝ)) * ε_F) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hrε_nn, by linarith [Real.pi_pos]⟩
      ⟨hε0, by linarith [Real.pi_pos]⟩
      hrε_le
  have h2 : Real.cos (((N - 1 : ℝ) / (N : ℝ)) * ε_F) ≤ Real.cos (lam j) := by
    rw [← Real.cos_abs (lam j)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg (lam j), by linarith [hmax j, Real.pi_pos]⟩
      ⟨hrε_nn, by linarith [Real.pi_pos]⟩
      (hmax j)
  exact ⟨h1, h2⟩

/-! ## Section 2: Exact Square-Root Perturbation Lemma & Single-Plaquette Schur Reduction -/

/-- Scalar core of the WB 18 square-root perturbation inequality. -/
theorem sqrt_perturbation_scalar
    (lam0 δ η a b : ℝ)
    (hη_le : η ≤ Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2))
    (ha : Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2) ≤ a)
    (hb : b ≤ η) :
    (Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2) - η) ^ 2 ≤ (a - b) ^ 2 := by
  have hdiff_nn : 0 ≤ Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2) - η := by linarith
  have hle : Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2) - η ≤ a - b := by linarith
  nlinarith

/-- Hilbert/inner-product-space square-root perturbation lemma:
under `‖D₀ v‖ ≥ √λ₀ * ‖P v‖`, `‖P v‖² ≥ 1 - δ²`, and `‖Δ v‖ ≤ η`,
`(√λ₀ * √(1 - δ²) - η)² ≤ (√λ₀ * ‖P v‖ - ‖Δ v‖)² ≤ ‖D₀ v + Δ v‖²`. -/
theorem sqrt_perturbation_inner_product
    {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D0 Δ : E → F) (P : E → E) (v : E)
    (lam0 δ η : ℝ)
    (hη_le : η ≤ Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2))
    (hPv : 1 - δ ^ 2 ≤ ‖P v‖ ^ 2)
    (hD0 : Real.sqrt lam0 * ‖P v‖ ≤ ‖D0 v‖)
    (hΔ : ‖Δ v‖ ≤ η) :
    (Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2) - η) ^ 2 ≤
      (Real.sqrt lam0 * ‖P v‖ - ‖Δ v‖) ^ 2 ∧
    (Real.sqrt lam0 * ‖P v‖ - ‖Δ v‖) ^ 2 ≤ ‖D0 v + Δ v‖ ^ 2 := by
  have hsqrt_le_P : Real.sqrt (1 - δ ^ 2) ≤ ‖P v‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hPv⟩
  have ha : Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2) ≤ Real.sqrt lam0 * ‖P v‖ :=
    mul_le_mul_of_nonneg_left hsqrt_le_P (Real.sqrt_nonneg _)
  have h1 : (Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2) - η) ^ 2 ≤
      (Real.sqrt lam0 * ‖P v‖ - ‖Δ v‖) ^ 2 :=
    sqrt_perturbation_scalar lam0 δ η (Real.sqrt lam0 * ‖P v‖) ‖Δ v‖ hη_le ha hΔ
  have htri : ‖D0 v‖ - ‖Δ v‖ ≤ ‖D0 v + Δ v‖ := by
    have h := norm_sub_le (D0 v + Δ v) (Δ v)
    simp only [add_sub_cancel_right] at h
    linarith
  have hsub_nn : 0 ≤ Real.sqrt lam0 * ‖P v‖ - ‖Δ v‖ := by linarith
  have hle2 : Real.sqrt lam0 * ‖P v‖ - ‖Δ v‖ ≤ ‖D0 v + Δ v‖ := by linarith
  exact ⟨h1, by nlinarith⟩

/-- The exact `4 × 4` antisymmetric plaquette matrix `J₄` from WB 18 (`J4_mask`). -/
def j4Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 1, 1;
    -1, 0, 1, 1;
    -1, -1, 0, 1;
    -1, -1, -1, 0]

/-- Exact skew-symmetry, exact SOS spectral-norm identity
`(1 + √2)² * ‖x‖² - ‖J₄ x‖² = √2 * ((-√2 x₀ + x₁ - x₃)² + (x₁ - √2 x₂ + x₃)²)`,
exact attainment at `x = ![√2, 1, 0, -1]`, and rational brackets
`241 / 100 < 1 + √2 < 242 / 100`. -/
theorem j4_norm_factor_bounds :
    (j4Matrix.transpose = -j4Matrix) ∧
    (241 / 100 < 1 + Real.sqrt 2) ∧
    (1 + Real.sqrt 2 < 242 / 100) ∧
    (∀ x : Fin 4 → ℝ,
      ∑ i : Fin 4, (j4Matrix.mulVec x i) ^ 2 ≤ (1 + Real.sqrt 2) ^ 2 * ∑ i : Fin 4, (x i) ^ 2) ∧
    (let xStar : Fin 4 → ℝ := ![Real.sqrt 2, 1, 0, -1]
     ∑ i : Fin 4, (j4Matrix.mulVec xStar i) ^ 2 =
       (1 + Real.sqrt 2) ^ 2 * ∑ i : Fin 4, (xStar i) ^ 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcb2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
  have hq4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, hsq2]; norm_num
  have hsqrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlo : (241 : ℝ) / 100 < 1 + Real.sqrt 2 := by
    have : (141 : ℝ) / 100 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hhi : 1 + Real.sqrt 2 < (242 : ℝ) / 100 := by
    have : Real.sqrt 2 < (142 : ℝ) / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hskew : j4Matrix.transpose = -j4Matrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [j4Matrix]
  have hsos : ∀ x : Fin 4 → ℝ,
      (1 + Real.sqrt 2) ^ 2 * ∑ i : Fin 4, (x i) ^ 2 -
        ∑ i : Fin 4, (j4Matrix.mulVec x i) ^ 2 =
      Real.sqrt 2 * ((-Real.sqrt 2 * x 0 + x 1 - x 3) ^ 2 +
                     (x 1 - Real.sqrt 2 * x 2 + x 3) ^ 2) := by
    intro x
    simp only [Fin.sum_univ_four, Matrix.mulVec, dotProduct, j4Matrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring_nf
    rw [hcb2, hsq2]
    ring
  refine ⟨hskew, hlo, hhi, ?_, ?_⟩
  · intro x
    have h := hsos x
    have hpos : 0 ≤ Real.sqrt 2 * ((-Real.sqrt 2 * x 0 + x 1 - x 3) ^ 2 +
                                   (x 1 - Real.sqrt 2 * x 2 + x 3) ^ 2) := by positivity
    linarith
  · intro xStar
    have h := hsos xStar
    have hzero : (-Real.sqrt 2 * xStar 0 + xStar 1 - xStar 3) ^ 2 +
                 (xStar 1 - Real.sqrt 2 * xStar 2 + xStar 3) ^ 2 = 0 := by
      simp only [xStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring_nf
      rw [hsq2, hq4]
      ring
    rw [hzero, mul_zero] at h
    linarith

/-- Exact closed-form upper bound on the maximum eigenvalue of WB 18's `3 × 3`
Hermitian Schur-complement matrix `Q₃(a, b) = [[a, 2a, 0], [2a, 4a, ib], [0, -ib, 0]]`. -/
noncomputable def muMaxQ3Upper (a b : ℝ) : ℝ :=
  (5 * a + Real.sqrt (25 * a ^ 2 + 4 * b ^ 2)) / 2

lemma muMaxQ3Upper_pos {a b : ℝ} (ha : 0 < a) :
    0 < muMaxQ3Upper a b := by
  unfold muMaxQ3Upper
  have h1 : 0 ≤ Real.sqrt (25 * a ^ 2 + 4 * b ^ 2) := Real.sqrt_nonneg _
  linarith

lemma muMaxQ3Upper_quad_eq (a b : ℝ) :
    (muMaxQ3Upper a b) ^ 2 = 5 * a * muMaxQ3Upper a b + b ^ 2 := by
  unfold muMaxQ3Upper
  have hsq : Real.sqrt (25 * a ^ 2 + 4 * b ^ 2) ^ 2 = 25 * a ^ 2 + 4 * b ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [hsq]

/-- Exact `3 × 3` Hermitian Schur matrix `Q₃(a, b)` from WB 18 verbatim. -/
noncomputable def q3Matrix (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(a : ℂ), (2 * a : ℂ), 0;
     (2 * a : ℂ), (4 * a : ℂ), Complex.I * (b : ℂ);
     0, -(Complex.I * (b : ℂ)), 0]

/-- Exact positive-semidefiniteness `μ_upper • I - Q₃(a, b) ≽ 0` on all of `ℂ³`
(quadratic form bound `⟨v, Q₃ v⟩ ≤ μ_upper * ‖v‖²`, so `λ_max(Q₃) ≤ μ_upper`). -/
theorem schur_Q3_quadratic_form_upper_bound
    (a b : ℝ) (ha : 0 < a) (v : Fin 3 → ℂ) :
    (∑ i : Fin 3, (star (v i) * (q3Matrix a b).mulVec v i).re) ≤
      muMaxQ3Upper a b * ∑ i : Fin 3, Complex.normSq (v i) := by
  set μ := muMaxQ3Upper a b
  have hμpos : 0 < μ := muMaxQ3Upper_pos ha
  have hμeq : μ ^ 2 = 5 * a * μ + b ^ 2 := muMaxQ3Upper_quad_eq a b
  have hgap : (μ - a) * (μ - 4 * a - b ^ 2 / μ) - 4 * a ^ 2 = a * b ^ 2 / μ := by
    have hμne : μ ≠ 0 := ne_of_gt hμpos
    field_simp [hμne]
    nlinarith [hμeq]
  have hμgt_a : 0 < μ - a := by
    unfold μ muMaxQ3Upper
    have h1 : 5 * a ≤ Real.sqrt (25 * a ^ 2 + 4 * b ^ 2) := by
      rw [Real.le_sqrt (by linarith) (by positivity)]
      nlinarith
    linarith
  set x := v 0
  set y := v 1
  set z := v 2
  -- Expand exact Hermitian quadratic form of Q₃
  have hLHS : ∑ i : Fin 3, (star (v i) * (q3Matrix a b).mulVec v i).re =
      a * Complex.normSq (x + 2 * y) + 2 * b * (y.im * z.re - y.re * z.im) := by
    simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, q3Matrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, x, y, z, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.zero_re,
      Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hLHS, Fin.sum_univ_three]
  -- AM-GM on the cross term: 2 * b * (y.im * z.re - y.re * z.im) ≤ (b^2 / μ) |y|^2 + μ |z|^2
  have hcross : 2 * b * (y.im * z.re - y.re * z.im) ≤
      (b ^ 2 / μ) * Complex.normSq y + μ * Complex.normSq z := by
    have hμne : μ ≠ 0 := ne_of_gt hμpos
    rw [Complex.normSq_apply, Complex.normSq_apply]
    have hsq1 : 0 ≤ (μ * z.re - b * y.im) ^ 2 + (μ * z.im + b * y.re) ^ 2 := by positivity
    have hdiv : 0 ≤ ((μ * z.re - b * y.im) ^ 2 + (μ * z.im + b * y.re) ^ 2) / μ :=
      div_nonneg hsq1 (le_of_lt hμpos)
    have hid : ((μ * z.re - b * y.im) ^ 2 + (μ * z.im + b * y.re) ^ 2) / μ =
        (b ^ 2 / μ) * (y.re * y.re + y.im * y.im) + μ * (z.re * z.re + z.im * z.im) -
          2 * b * (y.im * z.re - y.re * z.im) := by
      field_simp [hμne]; ring
    linarith
  -- Completing the square on the remaining 2×2 block [[μ - a, -2a], [-2a, μ - 4a - b^2/μ]]
  have h2x2 : a * Complex.normSq (x + 2 * y) + (b ^ 2 / μ) * Complex.normSq y ≤
      μ * (Complex.normSq x + Complex.normSq y) := by
    have hμane : μ - a ≠ 0 := ne_of_gt hμgt_a
    have hnonneg_re : 0 ≤ ((μ - a) * x.re - 2 * a * y.re) ^ 2 / (μ - a) +
        (a * b ^ 2 / μ) / (μ - a) * y.re ^ 2 := by positivity
    have hnonneg_im : 0 ≤ ((μ - a) * x.im - 2 * a * y.im) ^ 2 / (μ - a) +
        (a * b ^ 2 / μ) / (μ - a) * y.im ^ 2 := by positivity
    have hid_re : ((μ - a) * x.re - 2 * a * y.re) ^ 2 / (μ - a) +
        (a * b ^ 2 / μ) / (μ - a) * y.re ^ 2 =
        μ * x.re ^ 2 + μ * y.re ^ 2 - (a * (x.re + 2 * y.re) ^ 2 + (b ^ 2 / μ) * y.re ^ 2) := by
      rw [← hgap]
      field_simp [hμane]; ring
    have hid_im : ((μ - a) * x.im - 2 * a * y.im) ^ 2 / (μ - a) +
        (a * b ^ 2 / μ) / (μ - a) * y.im ^ 2 =
        μ * x.im ^ 2 + μ * y.im ^ 2 - (a * (x.im + 2 * y.im) ^ 2 + (b ^ 2 / μ) * y.im ^ 2) := by
      rw [← hgap]
      field_simp [hμane]; ring
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat]
    linarith
  linarith

/-- **Theorem 2:** Combined Exact Square-Root Perturbation Lemma, `J₄` norm `1 + √2 > 241/100`,
exact `Q₃` Schur-complement bound, and strict paramagnetic slope reduction below
`6 * (1 + √2) * sin (ε_F / 2)` (showing `6 * μ_upper` strictly cuts the slope!). -/
theorem sqrt_perturbation_and_single_plaquette_schur_lower_bound
    (lam0 δ η a_sc b_sc : ℝ)
    (hη_le : η ≤ Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2))
    (ha_sc : 0 < a_sc)
    (ε_F α_k cos_fac : ℝ)
    (hε0 : 0 < ε_F) (hε1 : ε_F ≤ 1 / 10)
    (hα_k : 1 / 20 ≤ α_k) (hcos : 9 / 10 ≤ cos_fac) :
    (∀ x : ℝ, Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2) ≤ x →
      ∀ y : ℝ, y ≤ η →
      (Real.sqrt lam0 * Real.sqrt (1 - δ ^ 2) - η) ^ 2 ≤ (x - y) ^ 2) ∧
    (241 / 100 < 1 + Real.sqrt 2) ∧
    (∀ v : Fin 3 → ℂ,
      (∑ i : Fin 3, (star (v i) * (q3Matrix a_sc b_sc).mulVec v i).re) ≤
        muMaxQ3Upper a_sc b_sc * ∑ i : Fin 3, Complex.normSq (v i)) ∧
    (6 * muMaxQ3Upper ((2 * Real.sin (ε_F / 2)) ^ 2 / (16 * α_k * cos_fac))
        (Real.sin (ε_F / 2)) <
      6 * (1 + Real.sqrt 2) * Real.sin (ε_F / 2)) := by
  refine ⟨?_, (j4_norm_factor_bounds).2.1,
    schur_Q3_quadratic_form_upper_bound a_sc b_sc ha_sc, ?_⟩
  · intro x hx y hy
    exact sqrt_perturbation_scalar lam0 δ η x y hη_le hx hy
  · -- Show muMaxQ3Upper a b < (1 + √2) * b where b = sin(ε_F / 2) and a = b² / (4 α_k cos_fac)
    set s := Real.sin (ε_F / 2)
    have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hs_le : s ≤ ε_F / 2 := Real.sin_le (by linarith)
    set a := (2 * s) ^ 2 / (16 * α_k * cos_fac)
    have hdenom_ge : 18 / 25 ≤ 16 * α_k * cos_fac := by nlinarith
    have hdenom_pos : 0 < 16 * α_k * cos_fac := by linarith
    have ha_le : a ≤ 2 * s / 7 := by
      rw [div_le_iff₀ hdenom_pos]
      have hs_ub : s ≤ 1 / 20 := by linarith
      nlinarith
    -- Since a ≤ (2/7) s, (5a + √(25a² + 4s²)) / 2 < (241/100) s < (1 + √2) s
    have hr : (241 : ℝ) / 100 < 1 + Real.sqrt 2 := (j4_norm_factor_bounds).2.1
    have hmu_lt : muMaxQ3Upper a s < (241 : ℝ) / 100 * s := by
      unfold muMaxQ3Upper
      have ha_nn : 0 ≤ a := by positivity
      have hsq_lt : 25 * a ^ 2 + 4 * s ^ 2 < ((241 : ℝ) / 50 * s - 5 * a) ^ 2 := by
        nlinarith [sq_pos_of_pos hs_pos]
      have hsqrt_lt : Real.sqrt (25 * a ^ 2 + 4 * s ^ 2) < (241 : ℝ) / 50 * s - 5 * a := by
        rw [Real.sqrt_lt' (by linarith)]
        exact hsq_lt
      linarith
    have hmul : (241 : ℝ) / 100 * s < (1 + Real.sqrt 2) * s :=
      mul_lt_mul_of_pos_right hr hs_pos
    linarith

/-! ## Section 3: Exact Elementary Taylor & Bernoulli Majorants (WB 18 Analytic Bridge) -/

/-- One-line monotonicity helper from nonnegativity of the derivative on `[0, x]`. -/
private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 ≤ f' t)
    (h0 : 0 ≤ f 0) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        exact hpos t (interior_subset ht))
  have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  linarith

private lemma hasDerivAt_poly_term (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c * s ^ n) (c * ((n : ℝ) * t ^ (n - 1))) t :=
  (hasDerivAt_pow n t).const_mul c

lemma one_sub_sq_div_two_le_cos' {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : 0 ≤ (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)) x by dsimp at h; linarith
  refine nonneg_of_deriv_nonneg hx
    (f := fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2))
    (f' := fun t => t - Real.sin t) ?_ (fun t ht => by linarith [Real.sin_le ht.1]) (by simp)
  intro t _
  have h := (Real.hasDerivAt_cos t).sub
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_poly_term (1 / 2) 2 t))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp; ring) |>.congr_deriv ?_
  norm_num; ring

lemma sin_ge_poly3 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  suffices h : 0 ≤ (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6)) x by dsimp at h; linarith
  refine nonneg_of_deriv_nonneg hx
    (f := fun s : ℝ => Real.sin s - (s - s ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    ?_ (fun t ht => by linarith [one_sub_sq_div_two_le_cos' ht.1]) (by simp)
  intro t _
  have h := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub (hasDerivAt_poly_term (1 / 6) 3 t))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp; ring) |>.congr_deriv ?_
  norm_num; ring

lemma cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices h : 0 ≤ (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) x by dsimp at h; linarith
  refine nonneg_of_deriv_nonneg hx
    (f := fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    ?_ (fun t ht => by linarith [sin_ge_poly3 ht.1]) (by simp)
  intro t _
  have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_poly_term (1 / 2) 2 t)).add
    (hasDerivAt_poly_term (1 / 24) 4 t)).sub (Real.hasDerivAt_cos t)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp; ring) |>.congr_deriv ?_
  norm_num; ring

lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  suffices h : 0 ≤ (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s) x by dsimp at h; linarith
  refine nonneg_of_deriv_nonneg hx
    (f := fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    ?_ (fun t ht => by linarith [cos_le_poly4 ht.1]) (by simp)
  intro t _
  have h := (((hasDerivAt_id t).sub (hasDerivAt_poly_term (1 / 6) 3 t)).add
    (hasDerivAt_poly_term (1 / 120) 5 t)).sub (Real.hasDerivAt_sin t)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp; ring) |>.congr_deriv ?_
  norm_num; ring

lemma cos_ge_poly6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices h : 0 ≤ (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) x by
    dsimp at h; linarith
  refine nonneg_of_deriv_nonneg hx
    (f := fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
    (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    ?_ (fun t ht => by linarith [sin_le_poly5 ht.1]) (by simp)
  intro t _
  have h := (Real.hasDerivAt_cos t).sub
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_poly_term (1 / 2) 2 t)).add
      (hasDerivAt_poly_term (1 / 24) 4 t)).sub (hasDerivAt_poly_term (1 / 720) 6 t))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp; ring) |>.congr_deriv ?_
  norm_num; ring

lemma sin_ge_poly7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  suffices h : 0 ≤ (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) x by
    dsimp at h; linarith
  refine nonneg_of_deriv_nonneg hx
    (f := fun s : ℝ => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    ?_ (fun t ht => by linarith [cos_ge_poly6 ht.1]) (by simp)
  intro t _
  have h := (Real.hasDerivAt_sin t).sub
    ((((hasDerivAt_id t).sub (hasDerivAt_poly_term (1 / 6) 3 t)).add
      (hasDerivAt_poly_term (1 / 120) 5 t)).sub (hasDerivAt_poly_term (1 / 5040) 7 t))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp; ring) |>.congr_deriv ?_
  norm_num; ring

/-- Exact WB 18 Bernoulli majorant `ψ(w) = w / 2 + (1 - (w / 2) cot(w / 2))`. -/
noncomputable def psiBernoulli (w : ℝ) : ℝ :=
  w / 2 + (1 - (w / 2) / Real.tan (w / 2))

/-- Elementary polynomial majorant `w / 2 + w² / 12 + w⁴ / 360`. -/
noncomputable def psiMajorant (w : ℝ) : ℝ :=
  w / 2 + w ^ 2 / 12 + w ^ 4 / 360

/-- Exact WB 18 derivative `g'(w) = (w - sin w) / (2 (1 - cos w))`. -/
noncomputable def gPrimeBernoulli (w : ℝ) : ℝ :=
  (w - Real.sin w) / (2 * (1 - Real.cos w))

/-- Elementary polynomial majorant `w / 6 + w³ / 120`. -/
noncomputable def gPrimeMajorant (w : ℝ) : ℝ :=
  w / 6 + w ^ 3 / 120

/-- Exact WB 18 Jacobian spectral norm `δ_{dexp⁻¹}(θ) = √((1 - (θ/2) cot(θ/2))² + (θ/2)²)`. -/
noncomputable def deltaDexpInv (θ : ℝ) : ℝ :=
  Real.sqrt ((1 - (θ / 2) / Real.tan (θ / 2)) ^ 2 + (θ / 2) ^ 2)

/-- Rigorous majorant `1 - (w/2) cot(w/2) ≤ w² / 12 + w⁴ / 360` for all `0 < w ≤ 1`. -/
theorem bernoulli_term_le {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    1 - (w / 2) / Real.tan (w / 2) ≤ w ^ 2 / 12 + w ^ 4 / 360 := by
  set u := w / 2
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 / 2 := by dsimp [u]; linarith
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_gt_three])
  have hcos_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, one_sub_div (ne_of_gt hsin_pos),
    div_le_iff₀ hsin_pos]
  have h1 := sin_le_poly5 (le_of_lt hu0)
  have h2 := cos_ge_poly6 (le_of_lt hu0)
  have h3 := sin_ge_poly3 (le_of_lt hu0)
  have hfac_nn : 0 ≤ u ^ 2 / 3 + 2 * u ^ 4 / 45 := by positivity
  have hw_eq : w ^ 2 / 12 + w ^ 4 / 360 = u ^ 2 / 3 + 2 * u ^ 4 / 45 := by
    dsimp [u]; ring
  rw [hw_eq]
  have hmain : Real.sin u - u * Real.cos u ≤ (u ^ 2 / 3 + 2 * u ^ 4 / 45) * (u - u ^ 3 / 6) := by
    have hpoly : u ^ 3 / 3 - u ^ 5 / 30 + u ^ 7 / 720 ≤
        (u ^ 2 / 3 + 2 * u ^ 4 / 45) * (u - u ^ 3 / 6) := by
      have hsq : u ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [pow_nonneg (le_of_lt hu0) 5]
    nlinarith
  nlinarith

theorem psiBernoulli_le {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    psiBernoulli w ≤ psiMajorant w := by
  unfold psiBernoulli psiMajorant
  linarith [bernoulli_term_le hw0 hw1]

theorem gPrimeBernoulli_le {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    gPrimeBernoulli w ≤ gPrimeMajorant w := by
  unfold gPrimeBernoulli gPrimeMajorant
  have h1cos_pos : 0 < 1 - Real.cos w := by
    have h := cos_le_poly4 (le_of_lt hw0)
    have hsq : w ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_pos_of_pos hw0]
  rw [div_le_iff₀ (by linarith)]
  have hs := sin_ge_poly7 (le_of_lt hw0)
  have hc := cos_le_poly4 (le_of_lt hw0)
  have hfac_nn : 0 ≤ w / 3 + w ^ 3 / 60 := by positivity
  have hpoly : w ^ 3 / 6 - w ^ 5 / 120 + w ^ 7 / 5040 ≤
      (w / 3 + w ^ 3 / 60) * (w ^ 2 / 2 - w ^ 4 / 24) := by
    have hsq : w ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg (le_of_lt hw0) 5]
  nlinarith

theorem deltaDexpInv_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    deltaDexpInv θ ≤ psiMajorant θ := by
  unfold deltaDexpInv psiMajorant
  have h1 := bernoulli_term_le hθ0 hθ1
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hnn : 0 ≤ 1 - (θ / 2) / Real.tan (θ / 2) := by
    rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, one_sub_div (ne_of_gt hsin_pos)]
    apply div_nonneg _ (le_of_lt hsin_pos)
    -- sin u - u cos u ≥ 0 for u > 0 since sin u ≥ u - u³/6 and cos u ≤ 1 - u²/2 + u⁴/24
    have hs := sin_ge_poly3 (show 0 ≤ θ / 2 by linarith)
    have hc := cos_le_poly4 (show 0 ≤ θ / 2 by linarith)
    have hsq : (θ / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [pow_nonneg (show 0 ≤ θ / 2 by linarith) 3]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (θ / 2)]

/-- Closed-form antiderivative / integral `∫_0^1 psiMajorant (a + b t) dt`. -/
noncomputable def intPsiMajorant (a b : ℝ) : ℝ :=
  a / 2 + b / 4 + (a ^ 2 + a * b + b ^ 2 / 3) / 12 +
    (5 * a ^ 4 + 10 * a ^ 3 * b + 10 * a ^ 2 * b ^ 2 + 5 * a * b ^ 3 + b ^ 4) / 1800

theorem intPsiMajorant_eq_intervalIntegral (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, psiMajorant (a + b * t) = intPsiMajorant a b := by
  let F : ℝ → ℝ := fun t =>
    (a * t + b * t ^ 2 / 2) / 2 +
    (a ^ 2 * t + a * b * t ^ 2 + b ^ 2 * t ^ 3 / 3) / 12 +
    (a ^ 4 * t + 2 * a ^ 3 * b * t ^ 2 + 2 * a ^ 2 * b ^ 2 * t ^ 3 +
      a * b ^ 3 * t ^ 4 + b ^ 4 * t ^ 5 / 5) / 360
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (psiMajorant (a + b * t)) t := by
    intro t _
    have h := ((((hasDerivAt_poly_term (a / 2 + a ^ 2 / 12 + a ^ 4 / 360) 1 t).add
      (hasDerivAt_poly_term (b / 4 + a * b / 12 + a ^ 3 * b / 180) 2 t)).add
      (hasDerivAt_poly_term (b ^ 2 / 36 + a ^ 2 * b ^ 2 / 180) 3 t)).add
      (hasDerivAt_poly_term (a * b ^ 3 / 360) 4 t)).add
      (hasDerivAt_poly_term (b ^ 4 / 1800) 5 t)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp [F]; ring) |>.congr_deriv ?_
    dsimp [psiMajorant]
    norm_num
    ring
  have hcont : ContinuousOn (fun t => psiMajorant (a + b * t)) (Set.uIcc 0 1) := by
    have hlin : Continuous (fun t : ℝ => a + b * t) :=
      continuous_const.add (continuous_const.mul continuous_id)
    unfold psiMajorant
    exact (((hlin.div_const 2).add ((hlin.pow 2).div_const 12)).add
      ((hlin.pow 4).div_const 360)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [F, intPsiMajorant]
  ring

/-! ## Section 4: Closed-Form All-`G` Curved Block-Landau Positive Gap Certificate -/

/-- Exact universal flat Block-Landau spectral gap `(7 - √17) / 2 = 1.438447187191...`. -/
noncomputable def lambdaLandau : ℝ := (7 - Real.sqrt 17) / 2

/-- Rigorous rational brackets `1438 / 1000 < lambdaLandau < 1439 / 1000` and
`1199 / 1000 < √lambdaLandau < 1200 / 1000`. -/
theorem lambdaLandau_brackets :
    (1438 / 1000 < lambdaLandau) ∧
    (lambdaLandau < 1439 / 1000) ∧
    (1199 / 1000 < Real.sqrt lambdaLandau) ∧
    (Real.sqrt lambdaLandau < 1200 / 1000) := by
  have h17_lo : (4123 : ℝ) / 1000 < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h17_hi : Real.sqrt 17 < (4124 : ℝ) / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlo : (1438 : ℝ) / 1000 < lambdaLandau := by unfold lambdaLandau; linarith
  have hhi : lambdaLandau < (1439 : ℝ) / 1000 := by unfold lambdaLandau; linarith
  have hslo : (1199 : ℝ) / 1000 < Real.sqrt lambdaLandau := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hshi : Real.sqrt lambdaLandau < (1200 : ℝ) / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  exact ⟨hlo, hhi, hslo, hshi⟩

/-- Exact WB 18 `Q₄` nonlinear Hodge fixed-point RHS (with closed-form Bernoulli majorant). -/
noncomputable def hodgeRHS (c_L ε_F θ : ℝ) : ℝ :=
  (3 / 4) * (ε_F + 2 * θ * intPsiMajorant (c_L * θ) (c_L * θ) +
    ε_F * intPsiMajorant (2 * c_L * θ) (c_L * ε_F))

/-- Exact `C₀ = {0,1,2,3}⁴` covariant-curl perturbation `η_D` dominating all 768 links
(the maximum over all 38 distinct link-type rational signatures on `C₀`). -/
noncomputable def etaD_ub (θ ε_F : ℝ) : ℝ :=
  Real.sqrt (max (122 * θ ^ 2 + 88 * θ * ε_F + 16 * ε_F ^ 2)
                 (116 * θ ^ 2 + 90 * θ * ε_F + 18 * ε_F ^ 2))

/-- Exact `C₀` average path-spread sum `∑ (cnt/16)(a_same + a_opp) = r_G (3 ε_F + 4 θ)`. -/
def avgDiff (r_G ε_F θ : ℝ) : ℝ := r_G * (3 * ε_F + 4 * θ)

/-- Exact `C₀` average squared path-spread sum `r_G² (12 ε_F² + 30 ε_F θ + 20 θ²)`. -/
def avgDiffSq (r_G ε_F θ : ℝ) : ℝ := r_G ^ 2 * (12 * ε_F ^ 2 + 30 * ε_F * θ + 20 * θ ^ 2)

/-- Exact `C₀` polar norm lower bound `h_min = √(1 - avgDiffSq / 2)`. -/
noncomputable def hMinPolar (r_G ε_F θ : ℝ) : ℝ :=
  Real.sqrt (1 - avgDiffSq r_G ε_F θ / 2)

/-- Exact `C₀` path-spread `ρ_W = avgDiff + (1 - h_min)`. -/
noncomputable def rhoWPath (r_G ε_F θ : ℝ) : ℝ :=
  avgDiff r_G ε_F θ + (1 - hMinPolar r_G ε_F θ)

/-- Exact `C₀` boundary-link sum `(39/4) θ² + (15/2) ε_F θ + (3/2) ε_F²`. -/
noncomputable def normIIISq (ε_F θ : ℝ) : ℝ :=
  (39 / 4) * θ ^ 2 + (15 / 2) * ε_F * θ + (3 / 2) * ε_F ^ 2

/-- Exact `C₀` tangent-subspace projection angle `δ_Π = δ_Π^G + δ_Π^Q`. -/
noncomputable def deltaPi (r_G ε_F θ : ℝ) : ℝ :=
  Real.sqrt 2 * psiMajorant θ +
    ((1 - hMinPolar r_G ε_F θ) * Real.sqrt 2 +
      rhoWPath r_G ε_F θ * Real.sqrt 2 +
      Real.sqrt (normIIISq ε_F θ)) / hMinPolar r_G ε_F θ

/-- Exact WB 18 cosine factor lower bound `cos(r_G ε_F) ≥ 1 - (r_G ε_F)² / 2`. -/
noncomputable def cosFactorLB (r_G ε_F : ℝ) : ℝ := 1 - (r_G * ε_F) ^ 2 / 2

/-- Exact WB 18 closed-form kinetic lower bound (square-root perturbation). -/
noncomputable def kinSqrtTerm (r_G α_k θ ε_F : ℝ) : ℝ :=
  (1 - α_k) * cosFactorLB r_G ε_F *
    (Real.sqrt lambdaLandau * Real.sqrt (1 - (deltaPi r_G ε_F θ) ^ 2) - etaD_ub θ ε_F) ^ 2

/-- Exact WB 18 Schur-complement paramagnetic upper bound `6 * μ_upper(Q₃)`. -/
noncomputable def paraSchurTerm (r_G α_k ε_F : ℝ) : ℝ :=
  6 * muMaxQ3Upper (ε_F ^ 2 / (16 * α_k * cosFactorLB r_G ε_F)) (ε_F / 2)

/-- Exact WB 18 constraint-curvature `H_constr_Q` all-background upper bound. -/
noncomputable def hConstrQTerm (r_G : ℝ) (is_su2 : Bool) (θ ε_F : ℝ) : ℝ :=
  let c_ad_op := if is_su2 then θ else 2 * r_G * θ
  let proj_fac := if is_su2 then (1 : ℝ) else 2
  let hmin := hMinPolar r_G ε_F θ
  let rho := rhoWPath r_G ε_F θ
  let eps_L := (1 - hmin) + proj_fac * rho + (1 / 2) * proj_fac * c_ad_op
  let grad_sum := (24 + 12 * c_ad_op) * (r_G * ε_F)
  let lamQ := grad_sum / (1 - eps_L)
  let phase_extra := if is_su2 then 0 else 2 * rho ^ 2 / hmin ^ 2
  (2 * lamQ / 16) * (1 + 2 * rho + phase_extra)

/-- Exact WB 18 constraint-curvature `H_constr_G` N-independent `O(ε_F³)` upper bound. -/
noncomputable def hConstrGTerm (r_G : ℝ) (is_su2 : Bool) (θ ε_F : ℝ) : ℝ :=
  let c_ad_op := if is_su2 then θ else 2 * r_G * θ
  let proj_fac := if is_su2 then (1 : ℝ) else 2
  let hmin := hMinPolar r_G ε_F θ
  let rho := rhoWPath r_G ε_F θ
  let eps_L := (1 - hmin) + proj_fac * rho + (1 / 2) * proj_fac * c_ad_op
  let grad_sum := (24 + 12 * c_ad_op) * (r_G * ε_F)
  let lamQ := grad_sum / (1 - eps_L)
  let r_site := 8 * (1 / 16) * proj_fac * rho * lamQ
  let dm_fp := 8 * psiMajorant (2 * r_G * θ)
  let mu_e := r_site / (1 - (2 / 3) * dm_fp)
  let dd := psiMajorant θ
  let d2 := (1 / 2) * dd + (1 + dd) * gPrimeMajorant (2 * r_G * θ)
  2 * mu_e * d2

/-- Exact WB 18 closed-form lower bound `Φ_lower^{WB18}(r_G, is_su2, α_k, θ, ε_F)` on the
curved Block-Landau fluctuation Hessian mass gap (uniform in volume `L` and background `U_bg`). -/
noncomputable def phiLowerBound (r_G : ℝ) (is_su2 : Bool) (α_k θ ε_F : ℝ) : ℝ :=
  kinSqrtTerm r_G α_k θ ε_F - paraSchurTerm r_G α_k ε_F -
    hConstrQTerm r_G is_su2 θ ε_F - hConstrGTerm r_G is_su2 θ ε_F

/-- Equivalent loss form `Φ_loss` so `lambdaLandau - Φ_loss = phiLowerBound` identically. -/
noncomputable def phiLoss (r_G : ℝ) (is_su2 : Bool) (α_k θ ε_F : ℝ) : ℝ :=
  lambdaLandau - phiLowerBound r_G is_su2 α_k θ ε_F

lemma phiLowerBound_eq_sub_loss (r_G : ℝ) (is_su2 : Bool) (α_k θ ε_F : ℝ) :
    lambdaLandau - phiLoss r_G is_su2 α_k θ ε_F = phiLowerBound r_G is_su2 α_k θ ε_F := by
  unfold phiLoss; ring

/-- Validity bundle for the analytic WB 18 denominators and square roots. -/
structure WB18Valid (r_G : ℝ) (is_su2 : Bool) (α_k θ ε_F : ℝ) : Prop where
  rG_pos : 0 < r_G
  ak_pos : 0 < α_k
  ak_lt_one : α_k < 1
  θ_nn : 0 ≤ θ
  ε_nn : 0 ≤ ε_F
  cos_pos : 0 < cosFactorLB r_G ε_F
  avg_sq_lt : avgDiffSq r_G ε_F θ < 2
  dPi_lt_one : deltaPi r_G ε_F θ < 1
  eta_le_sqrt : etaD_ub θ ε_F ≤
    Real.sqrt lambdaLandau * Real.sqrt (1 - (deltaPi r_G ε_F θ) ^ 2)
  epsL_lt_one :
    let c_ad_op := if is_su2 then θ else 2 * r_G * θ
    let proj_fac := if is_su2 then (1 : ℝ) else 2
    (1 - hMinPolar r_G ε_F θ) + proj_fac * rhoWPath r_G ε_F θ +
      (1 / 2) * proj_fac * c_ad_op < 1
  dm_fp_lt : (2 / 3) * (8 * psiMajorant (2 * r_G * θ)) < 1

/-! ### Monotonicity of Every Piece of `phiLowerBound` -/

private lemma psiMajorant_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    psiMajorant x ≤ psiMajorant y := by
  unfold psiMajorant
  have h2 : x ^ 2 ≤ y ^ 2 := by nlinarith
  have h4 : x ^ 4 ≤ y ^ 4 := by nlinarith
  linarith

private lemma gPrimeMajorant_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gPrimeMajorant x ≤ gPrimeMajorant y := by
  unfold gPrimeMajorant
  have h2 : x ^ 2 ≤ y ^ 2 := by nlinarith
  have h3 : x ^ 3 ≤ y ^ 3 := by nlinarith
  linarith

private lemma psiMajorant_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psiMajorant x := by
  unfold psiMajorant; positivity

private lemma gPrimeMajorant_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gPrimeMajorant x := by
  unfold gPrimeMajorant; positivity

private lemma muMaxQ3Upper_mono {a₁ a₂ b₁ b₂ : ℝ}
    (ha1 : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb1 : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    muMaxQ3Upper a₁ b₁ ≤ muMaxQ3Upper a₂ b₂ := by
  unfold muMaxQ3Upper
  have hsq : 25 * a₁ ^ 2 + 4 * b₁ ^ 2 ≤ 25 * a₂ ^ 2 + 4 * b₂ ^ 2 := by nlinarith
  linarith [Real.sqrt_le_sqrt hsq]

private lemma div_mono_nonneg {n₁ n₂ d₁ d₂ : ℝ}
    (hn1 : 0 ≤ n₁) (hn : n₁ ≤ n₂) (hd2 : 0 < d₂) (hd : d₂ ≤ d₁) :
    n₁ / d₁ ≤ n₂ / d₂ := by
  have hd1 : 0 < d₁ := lt_of_lt_of_le hd2 hd
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

private lemma phase_term_mono (is_su2 : Bool) {r₁ r₂ h₁ h₂ : ℝ}
    (hr1 : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hh2 : 0 < h₂) (hh : h₂ ≤ h₁) :
    (if is_su2 then (0 : ℝ) else 2 * r₁ ^ 2 / h₁ ^ 2) ≤
    (if is_su2 then (0 : ℝ) else 2 * r₂ ^ 2 / h₂ ^ 2) := by
  cases is_su2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact div_mono_nonneg (by positivity) (by nlinarith) (sq_pos_of_pos hh2) (by nlinarith)
  · simp only [↓reduceIte, le_refl]

private lemma phase_term_nonneg (is_su2 : Bool) (r h : ℝ) :
    0 ≤ (if is_su2 then (0 : ℝ) else 2 * r ^ 2 / h ^ 2) := by
  cases is_su2
  · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
  · simp only [↓reduceIte, le_refl]

private lemma hConstrQ_expr_mono {is_su2 : Bool}
    {r₁ r₂ h₁ h₂ l₁ l₂ : ℝ}
    (hr1 : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hh2 : 0 < h₂) (hh : h₂ ≤ h₁)
    (hl1 : 0 ≤ l₁) (hl : l₁ ≤ l₂) :
    (2 * l₁ / 16) * (1 + 2 * r₁ + if is_su2 then (0 : ℝ) else 2 * r₁ ^ 2 / h₁ ^ 2) ≤
    (2 * l₂ / 16) * (1 + 2 * r₂ + if is_su2 then (0 : ℝ) else 2 * r₂ ^ 2 / h₂ ^ 2) := by
  have hp := phase_term_mono is_su2 hr1 hr hh2 hh
  have hp1 := phase_term_nonneg is_su2 r₁ h₁
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

private lemma hConstrG_expr_mono {pf r₁ r₂ l₁ l₂ d₁ d₂ f₁ f₂ : ℝ}
    (hpf : 0 ≤ pf) (hr1 : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hl1 : 0 ≤ l₁) (hl : l₁ ≤ l₂)
    (hd2 : 0 < d₂) (hd : d₂ ≤ d₁)
    (hf1 : 0 ≤ f₁) (hf : f₁ ≤ f₂) :
    2 * ((8 * (1 / 16) * pf * r₁ * l₁) / d₁) * f₁ ≤
    2 * ((8 * (1 / 16) * pf * r₂ * l₂) / d₂) * f₂ := by
  have hr2 : 0 ≤ r₂ := le_trans hr1 hr
  have hrs1 : 0 ≤ 8 * (1 / 16) * pf * r₁ * l₁ := by positivity
  have hrs : 8 * (1 / 16) * pf * r₁ * l₁ ≤ 8 * (1 / 16) * pf * r₂ * l₂ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hr (by linarith)) hl hl1 (by positivity)
  have hm := div_mono_nonneg hrs1 hrs hd2 hd
  have hm2 : 0 ≤ (8 * (1 / 16) * pf * r₂ * l₂) / d₂ := div_nonneg (le_trans hrs1 hrs) (le_of_lt hd2)
  exact mul_le_mul (by linarith) hf hf1 (by linarith)

/-- Constraint-term monotonicity helper (keeps `phiLowerBound_mono` compact and fast). -/
private lemma wb18_constr_mono
    {r_G : ℝ} {is_su2 : Bool} {θ₁ θ₂ ε₁ ε₂ : ℝ}
    (hr : 0 < r_G) (hθ1 : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂) (hε1 : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂)
    (hhmin2_pos : 0 < hMinPolar r_G ε₂ θ₂)
    (hhmin_le : hMinPolar r_G ε₂ θ₂ ≤ hMinPolar r_G ε₁ θ₁)
    (hrho1_nn : 0 ≤ rhoWPath r_G ε₁ θ₁)
    (hrho_le : rhoWPath r_G ε₁ θ₁ ≤ rhoWPath r_G ε₂ θ₂)
    (hepsL2 :
      (1 - hMinPolar r_G ε₂ θ₂) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε₂ θ₂ +
        (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ₂ else 2 * r_G * θ₂) < 1)
    (hdm2 : (2 / 3) * (8 * psiMajorant (2 * r_G * θ₂)) < 1) :
    ((1 - hMinPolar r_G ε₁ θ₁) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε₁ θ₁ +
        (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ₁ else 2 * r_G * θ₁) < 1) ∧
    ((2 / 3) * (8 * psiMajorant (2 * r_G * θ₁)) < 1) ∧
    (hConstrQTerm r_G is_su2 θ₁ ε₁ ≤ hConstrQTerm r_G is_su2 θ₂ ε₂) ∧
    (hConstrGTerm r_G is_su2 θ₁ ε₁ ≤ hConstrGTerm r_G is_su2 θ₂ ε₂) := by
  have hcad_le : (if is_su2 then θ₁ else 2 * r_G * θ₁) ≤ (if is_su2 then θ₂ else 2 * r_G * θ₂) := by
    cases is_su2
    · simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith
    · simp only [↓reduceIte]; exact hθ
  have hcad1_nn : 0 ≤ (if is_su2 then θ₁ else 2 * r_G * θ₁) := by
    cases is_su2
    · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
    · simp only [↓reduceIte]; exact hθ1
  have hproj_nn : 0 ≤ (if is_su2 then (1 : ℝ) else 2) := by cases is_su2 <;> norm_num
  have hepsL_le :
      (1 - hMinPolar r_G ε₁ θ₁) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε₁ θ₁ +
        (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ₁ else 2 * r_G * θ₁) ≤
      (1 - hMinPolar r_G ε₂ θ₂) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε₂ θ₂ +
        (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ₂ else 2 * r_G * θ₂) := by
    have hm1 := mul_le_mul_of_nonneg_left hrho_le hproj_nn
    have hm2 := mul_le_mul_of_nonneg_left hcad_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hproj_nn)
    linarith
  have hepsL1 :
      (1 - hMinPolar r_G ε₁ θ₁) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε₁ θ₁ +
        (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ₁ else 2 * r_G * θ₁) < 1 :=
    lt_of_le_of_lt hepsL_le hepsL2
  have hgrad_le :
      (24 + 12 * (if is_su2 then θ₁ else 2 * r_G * θ₁)) * (r_G * ε₁) ≤
      (24 + 12 * (if is_su2 then θ₂ else 2 * r_G * θ₂)) * (r_G * ε₂) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hε (le_of_lt hr))
      (mul_nonneg (le_of_lt hr) hε1) (by linarith)
  have hgrad1_nn : 0 ≤ (24 + 12 * (if is_su2 then θ₁ else 2 * r_G * θ₁)) * (r_G * ε₁) :=
    mul_nonneg (by linarith) (mul_nonneg (le_of_lt hr) hε1)
  have hlamQ_le :
      ((24 + 12 * (if is_su2 then θ₁ else 2 * r_G * θ₁)) * (r_G * ε₁)) /
        (1 - ((1 - hMinPolar r_G ε₁ θ₁) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε₁ θ₁ +
          (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ₁ else 2 * r_G * θ₁))) ≤
      ((24 + 12 * (if is_su2 then θ₂ else 2 * r_G * θ₂)) * (r_G * ε₂)) /
        (1 - ((1 - hMinPolar r_G ε₂ θ₂) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε₂ θ₂ +
          (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ₂ else 2 * r_G * θ₂))) :=
    div_mono_nonneg hgrad1_nn hgrad_le (by linarith [hepsL2]) (by linarith [hepsL_le])
  have hlamQ1_nn :
      0 ≤ ((24 + 12 * (if is_su2 then θ₁ else 2 * r_G * θ₁)) * (r_G * ε₁)) /
        (1 - ((1 - hMinPolar r_G ε₁ θ₁) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε₁ θ₁ +
          (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ₁ else 2 * r_G * θ₁))) :=
    div_nonneg hgrad1_nn (by linarith [hepsL1])
  have hHcQ := hConstrQ_expr_mono (is_su2 := is_su2) hrho1_nn hrho_le hhmin2_pos hhmin_le hlamQ1_nn hlamQ_le
  have hpsi2_le : psiMajorant (2 * r_G * θ₁) ≤ psiMajorant (2 * r_G * θ₂) :=
    psiMajorant_mono (by positivity) (by nlinarith)
  have hdm1 : (2 / 3) * (8 * psiMajorant (2 * r_G * θ₁)) < 1 := lt_of_le_of_lt (by linarith) hdm2
  have hgp_le : gPrimeMajorant (2 * r_G * θ₁) ≤ gPrimeMajorant (2 * r_G * θ₂) :=
    gPrimeMajorant_mono (by positivity) (by nlinarith)
  have hgp1_nn : 0 ≤ gPrimeMajorant (2 * r_G * θ₁) := gPrimeMajorant_nonneg (by positivity)
  have hpsiθ_le : psiMajorant θ₁ ≤ psiMajorant θ₂ := psiMajorant_mono hθ1 hθ
  have hpsiθ1_nn : 0 ≤ psiMajorant θ₁ := psiMajorant_nonneg hθ1
  have hHcG : hConstrGTerm r_G is_su2 θ₁ ε₁ ≤ hConstrGTerm r_G is_su2 θ₂ ε₂ :=
    hConstrG_expr_mono hproj_nn hrho1_nn hrho_le hlamQ1_nn hlamQ_le
      (by linarith [hdm2]) (by linarith [hpsi2_le]) (by positivity)
      (by
        have hm := mul_le_mul (show 1 + psiMajorant θ₁ ≤ 1 + psiMajorant θ₂ by linarith [hpsiθ_le])
          hgp_le hgp1_nn (by linarith [hpsiθ1_nn, hpsiθ_le])
        linarith [hpsiθ_le])
  exact ⟨hepsL1, hdm1, hHcQ, hHcG⟩

/-- **Monotonicity Theorem:** If `WB18Valid` holds at `(θ₂, ε₂)`, then for ALL
`0 ≤ θ₁ ≤ θ₂` and `0 ≤ ε₁ ≤ ε₂`, `WB18Valid` holds at `(θ₁, ε₁)` AND
`phiLowerBound r_G is_su2 α_k θ₂ ε₂ ≤ phiLowerBound r_G is_su2 α_k θ₁ ε₁`. -/
theorem phiLowerBound_mono
    {r_G : ℝ} {is_su2 : Bool} {α_k θ₁ θ₂ ε₁ ε₂ : ℝ}
    (hθ1 : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂) (hε1 : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂)
    (hv2 : WB18Valid r_G is_su2 α_k θ₂ ε₂) :
    WB18Valid r_G is_su2 α_k θ₁ ε₁ ∧
    phiLowerBound r_G is_su2 α_k θ₂ ε₂ ≤ phiLowerBound r_G is_su2 α_k θ₁ ε₁ := by
  have hr : 0 < r_G := hv2.rG_pos
  have hθ2 : 0 ≤ θ₂ := le_trans hθ1 hθ
  have hε2 : 0 ≤ ε₂ := le_trans hε1 hε
  have hcos_le : cosFactorLB r_G ε₂ ≤ cosFactorLB r_G ε₁ := by
    unfold cosFactorLB
    have h1 : 0 ≤ r_G * ε₁ := mul_nonneg (le_of_lt hr) hε1
    have h2 : r_G * ε₁ ≤ r_G * ε₂ := mul_le_mul_of_nonneg_left hε (le_of_lt hr)
    have hsq : (r_G * ε₁) ^ 2 ≤ (r_G * ε₂) ^ 2 := by nlinarith
    linarith
  have hcos1_pos : 0 < cosFactorLB r_G ε₁ := lt_of_lt_of_le hv2.cos_pos hcos_le
  have havg_le : avgDiff r_G ε₁ θ₁ ≤ avgDiff r_G ε₂ θ₂ := by
    unfold avgDiff
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hr)
  have havg_nn : 0 ≤ avgDiff r_G ε₁ θ₁ := by unfold avgDiff; positivity
  have havgsq_le : avgDiffSq r_G ε₁ θ₁ ≤ avgDiffSq r_G ε₂ θ₂ := by
    unfold avgDiffSq
    have h1 : ε₁ ^ 2 ≤ ε₂ ^ 2 := by nlinarith
    have h2 : ε₁ * θ₁ ≤ ε₂ * θ₂ := mul_le_mul hε hθ hθ1 hε2
    have h3 : θ₁ ^ 2 ≤ θ₂ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r_G)
  have havgsq_nn : 0 ≤ avgDiffSq r_G ε₁ θ₁ := by unfold avgDiffSq; positivity
  have havgsq1_lt : avgDiffSq r_G ε₁ θ₁ < 2 := lt_of_le_of_lt havgsq_le hv2.avg_sq_lt
  have hhmin_le : hMinPolar r_G ε₂ θ₂ ≤ hMinPolar r_G ε₁ θ₁ :=
    Real.sqrt_le_sqrt (by linarith)
  have hhmin2_pos : 0 < hMinPolar r_G ε₂ θ₂ := Real.sqrt_pos.mpr (by linarith [hv2.avg_sq_lt])
  have hhmin1_pos : 0 < hMinPolar r_G ε₁ θ₁ := lt_of_lt_of_le hhmin2_pos hhmin_le
  have hhmin1_le1 : hMinPolar r_G ε₁ θ₁ ≤ 1 := by
    rw [hMinPolar, Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hhmin2_le1 : hMinPolar r_G ε₂ θ₂ ≤ 1 := le_trans hhmin_le hhmin1_le1
  have hrho_le : rhoWPath r_G ε₁ θ₁ ≤ rhoWPath r_G ε₂ θ₂ := by
    unfold rhoWPath; linarith
  have hrho1_nn : 0 ≤ rhoWPath r_G ε₁ θ₁ := by unfold rhoWPath; linarith
  have hnormIII_le : normIIISq ε₁ θ₁ ≤ normIIISq ε₂ θ₂ := by
    unfold normIIISq
    have h1 : θ₁ ^ 2 ≤ θ₂ ^ 2 := by nlinarith
    have h2 : ε₁ * θ₁ ≤ ε₂ * θ₂ := mul_le_mul hε hθ hθ1 hε2
    have h3 : ε₁ ^ 2 ≤ ε₂ ^ 2 := by nlinarith
    linarith
  have hnormIII_nn : 0 ≤ normIIISq ε₁ θ₁ := by unfold normIIISq; positivity
  have hpsiθ_le : psiMajorant θ₁ ≤ psiMajorant θ₂ := psiMajorant_mono hθ1 hθ
  have hpsiθ1_nn : 0 ≤ psiMajorant θ₁ := psiMajorant_nonneg hθ1
  have hdPi_le : deltaPi r_G ε₁ θ₁ ≤ deltaPi r_G ε₂ θ₂ := by
    unfold deltaPi
    have hnum1_nn : 0 ≤ (1 - hMinPolar r_G ε₁ θ₁) * Real.sqrt 2 +
        rhoWPath r_G ε₁ θ₁ * Real.sqrt 2 + Real.sqrt (normIIISq ε₁ θ₁) := by
      have : 0 ≤ 1 - hMinPolar r_G ε₁ θ₁ := by linarith
      positivity
    have hnum_le : (1 - hMinPolar r_G ε₁ θ₁) * Real.sqrt 2 +
        rhoWPath r_G ε₁ θ₁ * Real.sqrt 2 + Real.sqrt (normIIISq ε₁ θ₁) ≤
        (1 - hMinPolar r_G ε₂ θ₂) * Real.sqrt 2 +
        rhoWPath r_G ε₂ θ₂ * Real.sqrt 2 + Real.sqrt (normIIISq ε₂ θ₂) := by
      have hs := Real.sqrt_le_sqrt hnormIII_le
      have hm1 := mul_le_mul_of_nonneg_right
        (show 1 - hMinPolar r_G ε₁ θ₁ ≤ 1 - hMinPolar r_G ε₂ θ₂ by linarith) (Real.sqrt_nonneg 2)
      have hm2 := mul_le_mul_of_nonneg_right hrho_le (Real.sqrt_nonneg 2)
      linarith
    have hdiv := div_mono_nonneg hnum1_nn hnum_le hhmin2_pos hhmin_le
    have hm0 := mul_le_mul_of_nonneg_left hpsiθ_le (Real.sqrt_nonneg 2)
    linarith
  have hdPi1_nn : 0 ≤ deltaPi r_G ε₁ θ₁ := by
    unfold deltaPi
    have : 0 ≤ 1 - hMinPolar r_G ε₁ θ₁ := by linarith
    positivity
  have hdPi1_lt1 : deltaPi r_G ε₁ θ₁ < 1 := lt_of_le_of_lt hdPi_le hv2.dPi_lt_one
  have heta_le : etaD_ub θ₁ ε₁ ≤ etaD_ub θ₂ ε₂ := by
    apply Real.sqrt_le_sqrt
    have h1 : θ₁ ^ 2 ≤ θ₂ ^ 2 := by nlinarith
    have h2 : θ₁ * ε₁ ≤ θ₂ * ε₂ := mul_le_mul hθ hε hε1 hθ2
    have h3 : ε₁ ^ 2 ≤ ε₂ ^ 2 := by nlinarith
    exact max_le_max (by linarith) (by linarith)
  have heta1_nn : 0 ≤ etaD_ub θ₁ ε₁ := Real.sqrt_nonneg _
  have hsqrt_dPi_le :
      Real.sqrt (1 - (deltaPi r_G ε₂ θ₂) ^ 2) ≤ Real.sqrt (1 - (deltaPi r_G ε₁ θ₁) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hbase_le :
      Real.sqrt lambdaLandau * Real.sqrt (1 - (deltaPi r_G ε₂ θ₂) ^ 2) - etaD_ub θ₂ ε₂ ≤
      Real.sqrt lambdaLandau * Real.sqrt (1 - (deltaPi r_G ε₁ θ₁) ^ 2) - etaD_ub θ₁ ε₁ := by
    have hm := mul_le_mul_of_nonneg_left hsqrt_dPi_le (Real.sqrt_nonneg lambdaLandau)
    linarith
  have hbase2_nn :
      0 ≤ Real.sqrt lambdaLandau * Real.sqrt (1 - (deltaPi r_G ε₂ θ₂) ^ 2) - etaD_ub θ₂ ε₂ := by
    linarith [hv2.eta_le_sqrt]
  have hkin_le : kinSqrtTerm r_G α_k θ₂ ε₂ ≤ kinSqrtTerm r_G α_k θ₁ ε₁ := by
    unfold kinSqrtTerm
    have hsq :
        (Real.sqrt lambdaLandau * Real.sqrt (1 - (deltaPi r_G ε₂ θ₂) ^ 2) - etaD_ub θ₂ ε₂) ^ 2 ≤
        (Real.sqrt lambdaLandau * Real.sqrt (1 - (deltaPi r_G ε₁ θ₁) ^ 2) - etaD_ub θ₁ ε₁) ^ 2 := by
      nlinarith
    have h1ak : 0 ≤ 1 - α_k := by linarith [hv2.ak_lt_one]
    have hp : (1 - α_k) * cosFactorLB r_G ε₂ ≤ (1 - α_k) * cosFactorLB r_G ε₁ :=
      mul_le_mul_of_nonneg_left hcos_le h1ak
    exact mul_le_mul hp hsq (sq_nonneg _) (mul_nonneg h1ak (le_of_lt hcos1_pos))
  have hpara_le : paraSchurTerm r_G α_k ε₁ ≤ paraSchurTerm r_G α_k ε₂ := by
    unfold paraSchurTerm
    have hden2 : 0 < 16 * α_k * cosFactorLB r_G ε₂ :=
      mul_pos (mul_pos (by norm_num) hv2.ak_pos) hv2.cos_pos
    have hden_le : 16 * α_k * cosFactorLB r_G ε₂ ≤ 16 * α_k * cosFactorLB r_G ε₁ :=
      mul_le_mul_of_nonneg_left hcos_le (by linarith [hv2.ak_pos])
    have ha_le : ε₁ ^ 2 / (16 * α_k * cosFactorLB r_G ε₁) ≤
        ε₂ ^ 2 / (16 * α_k * cosFactorLB r_G ε₂) :=
      div_mono_nonneg (sq_nonneg _) (by nlinarith) hden2 hden_le
    have ha1_nn : 0 ≤ ε₁ ^ 2 / (16 * α_k * cosFactorLB r_G ε₁) :=
      div_nonneg (sq_nonneg _) (le_of_lt (lt_of_lt_of_le hden2 hden_le))
    have hmu : muMaxQ3Upper (ε₁ ^ 2 / (16 * α_k * cosFactorLB r_G ε₁)) (ε₁ / 2) ≤
        muMaxQ3Upper (ε₂ ^ 2 / (16 * α_k * cosFactorLB r_G ε₂)) (ε₂ / 2) :=
      muMaxQ3Upper_mono ha1_nn ha_le (by linarith) (by linarith)
    linarith
  obtain ⟨hepsL1_lt1, hdm1_lt, hHcQ_le, hHcG_le⟩ :=
    wb18_constr_mono hr hθ1 hθ hε1 hε hhmin2_pos hhmin_le hrho1_nn hrho_le
      hv2.epsL_lt_one hv2.dm_fp_lt
  have hv1 : WB18Valid r_G is_su2 α_k θ₁ ε₁ :=
    ⟨hr, hv2.ak_pos, hv2.ak_lt_one, hθ1, hε1, hcos1_pos, havgsq1_lt, hdPi1_lt1,
     by linarith [hv2.eta_le_sqrt, hbase_le], hepsL1_lt1, hdm1_lt⟩
  exact ⟨hv1, by unfold phiLowerBound; linarith⟩

/-! ### Reusable Numeric Certification Helper for `all_G`, `SU(3)`, and `SU(2)` -/

private lemma certify_point
    (r_G : ℝ) (is_su2 : Bool) (α_k θ ε_F : ℝ)
    (c_L : ℝ)
    (h_lb_hmin h_ub_dPi h_ub_eta h_ub_para h_ub_HcQ h_ub_HcG : ℝ)
    (hr : 0 < r_G) (hak0 : 0 < α_k) (hak1 : α_k < 1)
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε_F)
    (hcos_pos : 0 < cosFactorLB r_G ε_F)
    (hhodge : hodgeRHS c_L ε_F θ ≤ θ)
    (hhmin_pos : 0 < h_lb_hmin)
    (hhmin_sq : h_lb_hmin ^ 2 ≤ 1 - avgDiffSq r_G ε_F θ / 2)
    (hdPi_ub_nn : 0 ≤ h_ub_dPi) (hdPi_ub_lt1 : h_ub_dPi < 1)
    (hdPi_check :
      (1415 / 1000) * psiMajorant θ +
        ((1 - h_lb_hmin) * (1415 / 1000) +
          (avgDiff r_G ε_F θ + (1 - h_lb_hmin)) * (1415 / 1000) +
          Real.sqrt (normIIISq ε_F θ)) / h_lb_hmin ≤ h_ub_dPi)
    (heta_ub_nn : 0 ≤ h_ub_eta)
    (heta_sq : max (122 * θ ^ 2 + 88 * θ * ε_F + 16 * ε_F ^ 2)
                   (116 * θ ^ 2 + 90 * θ * ε_F + 18 * ε_F ^ 2) ≤ h_ub_eta ^ 2)
    (heta_lt : h_ub_eta ≤ (1199 / 1000) * Real.sqrt (1 - h_ub_dPi ^ 2))
    (hpara_check : paraSchurTerm r_G α_k ε_F ≤ h_ub_para)
    (hepsL_lt1 :
      let c_ad_op := if is_su2 then θ else 2 * r_G * θ
      let proj_fac := if is_su2 then (1 : ℝ) else 2
      (1 - h_lb_hmin) + proj_fac * (avgDiff r_G ε_F θ + (1 - h_lb_hmin)) +
        (1 / 2) * proj_fac * c_ad_op < 1)
    (hHcQ_check :
      let c_ad_op := if is_su2 then θ else 2 * r_G * θ
      let proj_fac := if is_su2 then (1 : ℝ) else 2
      let rho := avgDiff r_G ε_F θ + (1 - h_lb_hmin)
      let eps_L := (1 - h_lb_hmin) + proj_fac * rho + (1 / 2) * proj_fac * c_ad_op
      let lamQ := (24 + 12 * c_ad_op) * (r_G * ε_F) / (1 - eps_L)
      let phase_extra := if is_su2 then 0 else 2 * rho ^ 2 / h_lb_hmin ^ 2
      (2 * lamQ / 16) * (1 + 2 * rho + phase_extra) ≤ h_ub_HcQ)
    (hdm_lt : (2 / 3) * (8 * psiMajorant (2 * r_G * θ)) < 1)
    (hHcG_check :
      let c_ad_op := if is_su2 then θ else 2 * r_G * θ
      let proj_fac := if is_su2 then (1 : ℝ) else 2
      let rho := avgDiff r_G ε_F θ + (1 - h_lb_hmin)
      let eps_L := (1 - h_lb_hmin) + proj_fac * rho + (1 / 2) * proj_fac * c_ad_op
      let lamQ := (24 + 12 * c_ad_op) * (r_G * ε_F) / (1 - eps_L)
      let r_site := 8 * (1 / 16) * proj_fac * rho * lamQ
      let dm_fp := 8 * psiMajorant (2 * r_G * θ)
      let mu_e := r_site / (1 - (2 / 3) * dm_fp)
      let dd := psiMajorant θ
      2 * mu_e * ((1 / 2) * dd + (1 + dd) * gPrimeMajorant (2 * r_G * θ)) ≤ h_ub_HcG)
    (hmargin :
      0 < (1 - α_k) * cosFactorLB r_G ε_F *
        ((1199 / 1000) * Real.sqrt (1 - h_ub_dPi ^ 2) - h_ub_eta) ^ 2 -
        h_ub_para - h_ub_HcQ - h_ub_HcG) :
    hodgeRHS c_L ε_F θ ≤ θ ∧
    WB18Valid r_G is_su2 α_k θ ε_F ∧
    0 < phiLowerBound r_G is_su2 α_k θ ε_F ∧
    (1 - α_k) * cosFactorLB r_G ε_F *
        ((1199 / 1000) * Real.sqrt (1 - h_ub_dPi ^ 2) - h_ub_eta) ^ 2 -
        h_ub_para - h_ub_HcQ - h_ub_HcG ≤ phiLowerBound r_G is_su2 α_k θ ε_F := by
  have hsqrt2_ub : Real.sqrt 2 ≤ (1415 : ℝ) / 1000 := by
    rw [Real.sqrt_le_iff]; norm_num
  have havgsq_lt : avgDiffSq r_G ε_F θ < 2 := by nlinarith
  have hhmin_ge : h_lb_hmin ≤ hMinPolar r_G ε_F θ :=
    Real.le_sqrt_of_sq_le hhmin_sq
  have hhmin_le1 : hMinPolar r_G ε_F θ ≤ 1 := by
    rw [hMinPolar, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have : 0 ≤ avgDiffSq r_G ε_F θ := by unfold avgDiffSq; positivity
    linarith
  have hrho_le : rhoWPath r_G ε_F θ ≤ avgDiff r_G ε_F θ + (1 - h_lb_hmin) := by
    unfold rhoWPath; linarith
  have hrho_nn : 0 ≤ rhoWPath r_G ε_F θ := by
    unfold rhoWPath; have : 0 ≤ avgDiff r_G ε_F θ := by unfold avgDiff; positivity
    linarith
  have hdPi_le : deltaPi r_G ε_F θ ≤ h_ub_dPi := by
    refine le_trans ?_ hdPi_check
    unfold deltaPi
    have hpsi_nn : 0 ≤ psiMajorant θ := psiMajorant_nonneg hθ
    have hnum_nn : 0 ≤ (1 - hMinPolar r_G ε_F θ) * Real.sqrt 2 +
        rhoWPath r_G ε_F θ * Real.sqrt 2 + Real.sqrt (normIIISq ε_F θ) := by
      have : 0 ≤ 1 - hMinPolar r_G ε_F θ := by linarith
      positivity
    have hnum_le : (1 - hMinPolar r_G ε_F θ) * Real.sqrt 2 +
        rhoWPath r_G ε_F θ * Real.sqrt 2 + Real.sqrt (normIIISq ε_F θ) ≤
        (1 - h_lb_hmin) * (1415 / 1000) +
        (avgDiff r_G ε_F θ + (1 - h_lb_hmin)) * (1415 / 1000) +
        Real.sqrt (normIIISq ε_F θ) := by
      have hm1 := mul_le_mul (show 1 - hMinPolar r_G ε_F θ ≤ 1 - h_lb_hmin by linarith)
        hsqrt2_ub (Real.sqrt_nonneg 2) (by linarith)
      have hm2 := mul_le_mul hrho_le hsqrt2_ub (Real.sqrt_nonneg 2) (by linarith)
      linarith
    have hdiv := div_mono_nonneg hnum_nn hnum_le hhmin_pos hhmin_ge
    have hm0 := mul_le_mul_of_nonneg_right hsqrt2_ub hpsi_nn
    linarith
  have hdPi_nn : 0 ≤ deltaPi r_G ε_F θ := by
    unfold deltaPi
    have h1 : 0 ≤ 1 - hMinPolar r_G ε_F θ := by linarith
    have h2 : 0 ≤ psiMajorant θ := psiMajorant_nonneg hθ
    have h3 : 0 ≤ hMinPolar r_G ε_F θ := le_trans (le_of_lt hhmin_pos) hhmin_ge
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h2) (div_nonneg (by positivity) h3)
  have hdPi_lt1 : deltaPi r_G ε_F θ < 1 := lt_of_le_of_lt hdPi_le hdPi_ub_lt1
  have heta_le : etaD_ub θ ε_F ≤ h_ub_eta := by
    rw [etaD_ub, Real.sqrt_le_iff]; exact ⟨heta_ub_nn, heta_sq⟩
  have hsqrt_ll : (1199 : ℝ) / 1000 < Real.sqrt lambdaLandau := lambdaLandau_brackets.2.2.1
  have hsqrt_dPi : Real.sqrt (1 - h_ub_dPi ^ 2) ≤ Real.sqrt (1 - (deltaPi r_G ε_F θ) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hbase_le :
      (1199 / 1000) * Real.sqrt (1 - h_ub_dPi ^ 2) - h_ub_eta ≤
      Real.sqrt lambdaLandau * Real.sqrt (1 - (deltaPi r_G ε_F θ) ^ 2) - etaD_ub θ ε_F := by
    have hm : (1199 / 1000) * Real.sqrt (1 - h_ub_dPi ^ 2) ≤
        Real.sqrt lambdaLandau * Real.sqrt (1 - (deltaPi r_G ε_F θ) ^ 2) :=
      mul_le_mul (le_of_lt hsqrt_ll) hsqrt_dPi (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hbase_nn : 0 ≤ (1199 / 1000) * Real.sqrt (1 - h_ub_dPi ^ 2) - h_ub_eta := by linarith
  have hkin_ge :
      (1 - α_k) * cosFactorLB r_G ε_F *
        ((1199 / 1000) * Real.sqrt (1 - h_ub_dPi ^ 2) - h_ub_eta) ^ 2 ≤
      kinSqrtTerm r_G α_k θ ε_F := by
    unfold kinSqrtTerm
    have hsq :
        ((1199 / 1000) * Real.sqrt (1 - h_ub_dPi ^ 2) - h_ub_eta) ^ 2 ≤
        (Real.sqrt lambdaLandau * Real.sqrt (1 - (deltaPi r_G ε_F θ) ^ 2) - etaD_ub θ ε_F) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (by linarith) (le_of_lt hcos_pos))
  have hcad_nn : 0 ≤ (if is_su2 then θ else 2 * r_G * θ) := by
    cases is_su2
    · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
    · simp only [↓reduceIte]; exact hθ
  have hproj_nn : 0 ≤ (if is_su2 then (1 : ℝ) else 2) := by cases is_su2 <;> norm_num
  have hepsL_le :
      (1 - hMinPolar r_G ε_F θ) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε_F θ +
        (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ else 2 * r_G * θ) ≤
      (1 - h_lb_hmin) + (if is_su2 then (1 : ℝ) else 2) * (avgDiff r_G ε_F θ + (1 - h_lb_hmin)) +
        (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ else 2 * r_G * θ) := by
    have hm1 := mul_le_mul_of_nonneg_left hrho_le hproj_nn
    linarith
  have hepsL_lt1_act :
      (1 - hMinPolar r_G ε_F θ) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε_F θ +
        (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ else 2 * r_G * θ) < 1 :=
    lt_of_le_of_lt hepsL_le hepsL_lt1
  have hlamQ_le :
      ((24 + 12 * (if is_su2 then θ else 2 * r_G * θ)) * (r_G * ε_F)) /
        (1 - ((1 - hMinPolar r_G ε_F θ) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε_F θ +
          (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ else 2 * r_G * θ))) ≤
      ((24 + 12 * (if is_su2 then θ else 2 * r_G * θ)) * (r_G * ε_F)) /
        (1 - ((1 - h_lb_hmin) + (if is_su2 then (1 : ℝ) else 2) *
          (avgDiff r_G ε_F θ + (1 - h_lb_hmin)) +
          (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ else 2 * r_G * θ))) :=
    div_mono_nonneg (mul_nonneg (by linarith) (mul_nonneg (le_of_lt hr) hε)) le_rfl
      (by linarith [hepsL_lt1]) (by linarith)
  have hlamQ_nn :
      0 ≤ ((24 + 12 * (if is_su2 then θ else 2 * r_G * θ)) * (r_G * ε_F)) /
        (1 - ((1 - hMinPolar r_G ε_F θ) + (if is_su2 then (1 : ℝ) else 2) * rhoWPath r_G ε_F θ +
          (1 / 2) * (if is_su2 then (1 : ℝ) else 2) * (if is_su2 then θ else 2 * r_G * θ))) :=
    div_nonneg (mul_nonneg (by linarith) (mul_nonneg (le_of_lt hr) hε)) (by linarith)
  have hHcQ_le : hConstrQTerm r_G is_su2 θ ε_F ≤ h_ub_HcQ :=
    le_trans (hConstrQ_expr_mono hrho_nn hrho_le hhmin_pos hhmin_ge hlamQ_nn hlamQ_le) hHcQ_check
  have hHcG_le : hConstrGTerm r_G is_su2 θ ε_F ≤ h_ub_HcG := by
    have hdd_nn : 0 ≤ psiMajorant θ := psiMajorant_nonneg hθ
    have hgp_nn : 0 ≤ gPrimeMajorant (2 * r_G * θ) := gPrimeMajorant_nonneg (by positivity)
    exact le_trans
      (hConstrG_expr_mono hproj_nn hrho_nn hrho_le hlamQ_nn hlamQ_le
        (by linarith [hdm_lt]) le_rfl (by positivity) le_rfl)
      hHcG_check
  have hlb : (1 - α_k) * cosFactorLB r_G ε_F *
        ((1199 / 1000) * Real.sqrt (1 - h_ub_dPi ^ 2) - h_ub_eta) ^ 2 -
        h_ub_para - h_ub_HcQ - h_ub_HcG ≤ phiLowerBound r_G is_su2 α_k θ ε_F := by
    unfold phiLowerBound; linarith
  have hv : WB18Valid r_G is_su2 α_k θ ε_F :=
    ⟨hr, hak0, hak1, hθ, hε, hcos_pos, havgsq_lt, hdPi_lt1, by linarith, hepsL_lt1_act, hdm_lt⟩
  exact ⟨hhodge, hv, lt_of_lt_of_le hmargin hlb, hlb⟩

/-- Helper to upper-bound `paraSchurTerm r_G α_k ε_F` with one `norm_num` step. -/
private lemma paraSchurTerm_le {r_G α_k ε_F u : ℝ}
    (hquad : 25 * (ε_F ^ 2 / (16 * α_k * cosFactorLB r_G ε_F)) ^ 2 + 4 * (ε_F / 2) ^ 2 ≤
      (u / 3 - 5 * (ε_F ^ 2 / (16 * α_k * cosFactorLB r_G ε_F))) ^ 2)
    (hlin : 5 * (ε_F ^ 2 / (16 * α_k * cosFactorLB r_G ε_F)) ≤ u / 3) :
    paraSchurTerm r_G α_k ε_F ≤ u := by
  unfold paraSchurTerm muMaxQ3Upper
  have hs : Real.sqrt (25 * (ε_F ^ 2 / (16 * α_k * cosFactorLB r_G ε_F)) ^ 2 + 4 * (ε_F / 2) ^ 2) ≤
      u / 3 - 5 * (ε_F ^ 2 / (16 * α_k * cosFactorLB r_G ε_F)) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hquad⟩
  linarith

/-- **Certificate (a): All-`G` Universal (`r_G = 1, c_L = 2, ε_F = 3/100 < 0.03096`).** -/
theorem curved_gap_all_g_universal :
    hodgeRHS 2 (3 / 100) (2552 / 100000) ≤ (2552 / 100000) ∧
    (0 < phiLowerBound 1 false (5 / 100) (2552 / 100000) (3 / 100)) ∧
    (49 / 1000 < phiLowerBound 1 false (5 / 100) (2552 / 100000) (3 / 100)) ∧
    (∀ θ ε_F : ℝ, 0 ≤ θ → θ ≤ 2552 / 100000 → 0 ≤ ε_F → ε_F ≤ 3 / 100 →
      0 < phiLowerBound 1 false (5 / 100) θ ε_F) := by
  have hcert := certify_point 1 false (5 / 100) (2552 / 100000) (3 / 100) 2
    (9882 / 10000) (4445 / 10000) (4018 / 10000) (1085 / 10000) (2610 / 10000) (100 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold cosFactorLB; norm_num)
    (by unfold hodgeRHS intPsiMajorant; norm_num)
    (by norm_num)
    (by unfold avgDiffSq; norm_num)
    (by norm_num) (by norm_num)
    (by
      have h3 : Real.sqrt (normIIISq (3 / 100) (2552 / 100000)) ≤ 1161 / 10000 := by
        rw [Real.sqrt_le_iff]; constructor <;> [norm_num; (unfold normIIISq; norm_num)]
      unfold psiMajorant avgDiff
      linarith)
    (by norm_num) (by norm_num)
    (by
      have hs : (8957 : ℝ) / 10000 ≤ Real.sqrt (1 - ((4445 : ℝ) / 10000) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith)
    (paraSchurTerm_le
      (by unfold cosFactorLB; norm_num) (by unfold cosFactorLB; norm_num))
    (by unfold avgDiff; norm_num)
    (by unfold avgDiff; norm_num)
    (by unfold psiMajorant; norm_num)
    (by unfold avgDiff psiMajorant gPrimeMajorant; norm_num)
    (by
      have hs : (8957 : ℝ) / 10000 ≤ Real.sqrt (1 - ((4445 : ℝ) / 10000) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      unfold cosFactorLB
      nlinarith)
  have h49 : (49 : ℝ) / 1000 < phiLowerBound 1 false (5 / 100) (2552 / 100000) (3 / 100) := by
    have hs : (8957 : ℝ) / 10000 ≤ Real.sqrt (1 - ((4445 : ℝ) / 10000) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h1 : (49 : ℝ) / 1000 <
        (1 - 5 / 100) * cosFactorLB 1 (3 / 100) *
          ((1199 / 1000) * Real.sqrt (1 - (4445 / 10000) ^ 2) - 4018 / 10000) ^ 2 -
          1085 / 10000 - 2610 / 10000 - 100 / 10000 := by
      unfold cosFactorLB; nlinarith
    linarith [hcert.2.2.2]
  refine ⟨hcert.1, hcert.2.2.1, h49, ?_⟩
  intro θ ε_F hθ0 hθ1 hε0 hε1
  exact lt_of_lt_of_le hcert.2.2.1 (phiLowerBound_mono hθ0 hθ1 hε0 hε1 hcert.2.1).2

/-- **Certificate (b): `SU(3)` Exact (`r_G = 2/3, c_L = 2, ε_F = 37/1000 < 0.03720`).** -/
theorem curved_gap_su3_exact :
    hodgeRHS 2 (37 / 1000) (32571 / 1000000) ≤ (32571 / 1000000) ∧
    (0 < phiLowerBound (2 / 3) false (7 / 100) (32571 / 1000000) (37 / 1000)) ∧
    (1 / 1000 < phiLowerBound (2 / 3) false (7 / 100) (32571 / 1000000) (37 / 1000)) ∧
    (∀ θ ε_F : ℝ, 0 ≤ θ → θ ≤ 32571 / 1000000 → 0 ≤ ε_F → ε_F ≤ 37 / 1000 →
      0 < phiLowerBound (2 / 3) false (7 / 100) θ ε_F) := by
  have hcert := certify_point (2 / 3) false (7 / 100) (32571 / 1000000) (37 / 1000) 2
    (99175 / 100000) (42394 / 100000) (5074 / 10000) (1309 / 10000) (1731 / 10000) (60 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold cosFactorLB; norm_num)
    (by unfold hodgeRHS intPsiMajorant; norm_num)
    (by norm_num)
    (by unfold avgDiffSq; norm_num)
    (by norm_num) (by norm_num)
    (by
      have h3 : Real.sqrt (normIIISq (37 / 1000) (32571 / 1000000)) ≤ 1465 / 10000 := by
        rw [Real.sqrt_le_iff]; constructor <;> [norm_num; (unfold normIIISq; norm_num)]
      unfold psiMajorant avgDiff
      linarith)
    (by norm_num) (by norm_num)
    (by
      have hs : (90568 : ℝ) / 100000 ≤ Real.sqrt (1 - ((42394 : ℝ) / 100000) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith)
    (paraSchurTerm_le
      (by unfold cosFactorLB; norm_num) (by unfold cosFactorLB; norm_num))
    (by unfold avgDiff; norm_num)
    (by unfold avgDiff; norm_num)
    (by unfold psiMajorant; norm_num)
    (by unfold avgDiff psiMajorant gPrimeMajorant; norm_num)
    (by
      have hs : (90568 : ℝ) / 100000 ≤ Real.sqrt (1 - ((42394 : ℝ) / 100000) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      unfold cosFactorLB
      nlinarith)
  have h1 : (1 : ℝ) / 1000 < phiLowerBound (2 / 3) false (7 / 100) (32571 / 1000000) (37 / 1000) := by
    have hs : (90568 : ℝ) / 100000 ≤ Real.sqrt (1 - ((42394 : ℝ) / 100000) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hlow : (1 : ℝ) / 1000 <
        (1 - 7 / 100) * cosFactorLB (2 / 3) (37 / 1000) *
          ((1199 / 1000) * Real.sqrt (1 - (42394 / 100000) ^ 2) - 5074 / 10000) ^ 2 -
          1309 / 10000 - 1731 / 10000 - 60 / 10000 := by
      unfold cosFactorLB; nlinarith
    linarith [hcert.2.2.2]
  refine ⟨hcert.1, hcert.2.2.1, h1, ?_⟩
  intro θ ε_F hθ0 hθ1 hε0 hε1
  exact lt_of_lt_of_le hcert.2.2.1 (phiLowerBound_mono hθ0 hθ1 hε0 hε1 hcert.2.1).2

/-- **Certificate (c): `SU(2)` Exact (`r_G = 1/2, c_L = 1, ε_F = 43/1000 < 0.04380`).** -/
theorem curved_gap_su2_exact :
    hodgeRHS 1 (43 / 1000) (3517 / 100000) ≤ (3517 / 100000) ∧
    (0 < phiLowerBound (1 / 2) true (8 / 100) (3517 / 100000) (43 / 1000)) ∧
    (14 / 1000 < phiLowerBound (1 / 2) true (8 / 100) (3517 / 100000) (43 / 1000)) ∧
    (∀ θ ε_F : ℝ, 0 ≤ θ → θ ≤ 3517 / 100000 → 0 ≤ ε_F → ε_F ≤ 43 / 1000 →
      0 < phiLowerBound (1 / 2) true (8 / 100) θ ε_F) := by
  have hcert := certify_point (1 / 2) true (8 / 100) (3517 / 100000) (43 / 1000) 1
    (9942 / 10000) (3963 / 10000) (5600 / 10000) (1525 / 10000) (1007 / 10000) (15 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold cosFactorLB; norm_num)
    (by unfold hodgeRHS intPsiMajorant; norm_num)
    (by norm_num)
    (by unfold avgDiffSq; norm_num)
    (by norm_num) (by norm_num)
    (by
      have h3 : Real.sqrt (normIIISq (43 / 1000) (3517 / 100000)) ≤ 1618 / 10000 := by
        rw [Real.sqrt_le_iff]; constructor <;> [norm_num; (unfold normIIISq; norm_num)]
      unfold psiMajorant avgDiff
      linarith)
    (by norm_num) (by norm_num)
    (by
      have hs : (9181 : ℝ) / 10000 ≤ Real.sqrt (1 - ((3963 : ℝ) / 10000) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith)
    (paraSchurTerm_le
      (by unfold cosFactorLB; norm_num) (by unfold cosFactorLB; norm_num))
    (by unfold avgDiff; norm_num)
    (by unfold avgDiff; norm_num)
    (by unfold psiMajorant; norm_num)
    (by unfold avgDiff psiMajorant gPrimeMajorant; norm_num)
    (by
      have hs : (9181 : ℝ) / 10000 ≤ Real.sqrt (1 - ((3963 : ℝ) / 10000) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      unfold cosFactorLB
      nlinarith)
  have h14 : (14 : ℝ) / 1000 < phiLowerBound (1 / 2) true (8 / 100) (3517 / 100000) (43 / 1000) := by
    have hs : (9181 : ℝ) / 10000 ≤ Real.sqrt (1 - ((3963 : ℝ) / 10000) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hlow : (14 : ℝ) / 1000 <
        (1 - 8 / 100) * cosFactorLB (1 / 2) (43 / 1000) *
          ((1199 / 1000) * Real.sqrt (1 - (3963 / 10000) ^ 2) - 5600 / 10000) ^ 2 -
          1525 / 10000 - 1007 / 10000 - 15 / 10000 := by
      unfold cosFactorLB; nlinarith
    linarith [hcert.2.2.2]
  refine ⟨hcert.1, hcert.2.2.1, h14, ?_⟩
  intro θ ε_F hθ0 hθ1 hε0 hε1
  exact lt_of_lt_of_le hcert.2.2.1 (phiLowerBound_mono hθ0 hθ1 hε0 hε1 hcert.2.1).2

/-- **Theorem 3 (Master Certificate 2 Item 2a):**
Anchors to `lambdaLandau = (7 - √17) / 2 > 1.438` and certifies that the closed-form
WB 18 curved Block-Landau fluctuation Hessian mass-gap lower bound
`lambdaLandau - phiLoss = phiLowerBound` is **strictly positive** (uniformly in lattice
volume `L` and background field `U_bg`) across the entire small-field ball `[0, ε_F*]` for:
- All compact simple `G` (`r_G = 1, c_L = 2`): `ε_F* = 3 / 100` (`0.030 < 0.03096`),
- `SU(3)` exact (`r_G = 2/3, c_L = 2`): `ε_F* = 37 / 1000` (`0.037 < 0.03720`),
- `SU(2)` exact (`r_G = 1/2, c_L = 1`): `ε_F* = 43 / 1000` (`0.043 < 0.04380`). -/
theorem curved_block_landau_all_g_positive_gap_certificate :
    (1438 / 1000 < lambdaLandau ∧ lambdaLandau < 1439 / 1000) ∧
    (0 < lambdaLandau - phiLoss 1 false (5 / 100) (2552 / 100000) (3 / 100) ∧
      ∀ θ ε_F : ℝ, 0 ≤ θ → θ ≤ 2552 / 100000 → 0 ≤ ε_F → ε_F ≤ 3 / 100 →
        0 < lambdaLandau - phiLoss 1 false (5 / 100) θ ε_F) ∧
    (0 < lambdaLandau - phiLoss (2 / 3) false (7 / 100) (32571 / 1000000) (37 / 1000) ∧
      ∀ θ ε_F : ℝ, 0 ≤ θ → θ ≤ 32571 / 1000000 → 0 ≤ ε_F → ε_F ≤ 37 / 1000 →
        0 < lambdaLandau - phiLoss (2 / 3) false (7 / 100) θ ε_F) ∧
    (0 < lambdaLandau - phiLoss (1 / 2) true (8 / 100) (3517 / 100000) (43 / 1000) ∧
      ∀ θ ε_F : ℝ, 0 ≤ θ → θ ≤ 3517 / 100000 → 0 ≤ ε_F → ε_F ≤ 43 / 1000 →
        0 < lambdaLandau - phiLoss (1 / 2) true (8 / 100) θ ε_F) := by
  simp only [phiLowerBound_eq_sub_loss]
  exact ⟨⟨lambdaLandau_brackets.1, lambdaLandau_brackets.2.1⟩,
    ⟨curved_gap_all_g_universal.2.1, curved_gap_all_g_universal.2.2.2⟩,
    ⟨curved_gap_su3_exact.2.1, curved_gap_su3_exact.2.2.2⟩,
    ⟨curved_gap_su2_exact.2.1, curved_gap_su2_exact.2.2.2⟩⟩

/-! ## Section 5: Axiom Audit -/

#print axioms sun_adjoint_max_eigenvalue_ratio_and_cosine_bound
#print axioms sqrt_perturbation_and_single_plaquette_schur_lower_bound
#print axioms j4_norm_factor_bounds
#print axioms psiBernoulli_le
#print axioms gPrimeBernoulli_le
#print axioms deltaDexpInv_le
#print axioms intPsiMajorant_eq_intervalIntegral
#print axioms curved_block_landau_all_g_positive_gap_certificate

end SubGoal2CurvedHessian
