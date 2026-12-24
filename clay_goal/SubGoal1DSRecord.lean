import Mathlib

/-!
# Sub-Goal 1 Dobrushin–Shlosman Record: Machine-Checked Engine (YM Wall-Breaker 23)

This standalone Lean 4 module machine-checks the exact mathematical engine behind
**YM Wall-Breaker 23's zero-MC 4D `SU(2)` Dobrushin–Shlosman record**
(`β_cert^{P2} = 0.3960`, `4.75×` Bakry–Émery `1/12`):

1. **`sharp_holley_stroock_cov_perturbation_bound_c4` (Sharp Constant `C_HS = 4`):**
   - On any finite probability space `(ι, p), (ι, p₀)` and bounded observables `f, Φ : ι → ℝ`
     with `∀ i, |f i| ≤ 1` and `∀ i, |Φ i| ≤ 1`,
     `|cov p f Φ - cov p₀ f Φ| ≤ 2 * (1 + max |μ̄| |ν̄|) * dTV p p₀ ≤ 4 * dTV p p₀`,
     where `μ̄ = (𝔼_p[f] + 𝔼_{p₀}[f]) / 2` and `ν̄ = (𝔼_p[Φ] + 𝔼_{p₀}[Φ]) / 2`.
     This cuts the naive bound `6 * dTV` by `33%`.
   - Exact tightness is witnessed by `sharp_holley_stroock_c4_tight`: as `ε → 0⁺`,
     `p₀ = (1 - ε) δ_{1,1} + ε δ_{-1,-1}`, `p = δ_{1,1}` gives
     `|cov p - cov p₀| / dTV p p₀ = 4 * (1 - ε) → 4`.
   - Exact exponential-tilt TV bound `dTV_exp_tilt_le_tanh`: if
     `p i = p₀ i * exp (ε * h i) / Z` with `∀ i, |h i| ≤ 1` and `ε ≥ 0`, then
     `dTV p p₀ ≤ Real.tanh (ε / 2)`, yielding the combined corollary
     `sharp_holley_stroock_cov_tilt_bound`:
     `|cov p f Φ - cov p₀ f Φ| ≤ 4 * Real.tanh (ε / 2)`.

2. **`collatz_wielandt_weighted_dobrushin_contraction` (Orbit-Stratified Cover Certification):**
   - For any finite orbit index set `O`, nonnegative matrix `A : O → O → ℝ`, strictly positive
     Perron–Frobenius test vector `w : O → ℝ`, and `0 ≤ ρ < 1`:
     - Under `∀ i, ∑ j, A i j * w j ≤ ρ * w i`:
       * Weighted `ℓ^∞` operator contraction `|∑ j, A i j * x j| ≤ ρ * w i * M`.
       * Geometric iteration decay `|(matVec A)^[n] x i| ≤ ρ ^ n * w i * M → 0` as `n → ∞`.
       * Explicit weighted `ℓ^∞` norm decay `weightedInfNorm w ((matVec A)^[n] x) ≤ ρ ^ n * weightedInfNorm w x`.
     - Dual transpose form `collatz_wielandt_weighted_l1_contraction`: under
       `∀ j, ∑ i, w i * A i j ≤ ρ * w j` (`wᵀ A ≤ ρ wᵀ`), weighted `ℓ^1` norm contracts
       geometrically `∑ i, w i * |(matVec A)^[n] x i| ≤ ρ ^ n * ∑ j, w j * |x j| → 0`.
     - Explicit instantiation `wb23_p2_orbit_matrix_certified_contraction` on a rational
       entrywise upper bound `A_wb23_P2` for WB 23's certified `3 × 3` Period-2 orbit matrix
       at `β = 0.3960` with `w_wb23_P2 = ![1, 631/250, 3123/500]` and `ρ = 9996/10000 < 1`.

3. **`d_ext_3d_spatial_block_scaling_monotone_to_two` (Exact `L × L × L` Block Scaling):**
   - For `L ≥ 1`, `N_links L = 3 * L * (L + 1)^2`, `N_int_plaq L = 3 * L^2 * (L + 1)`, and
     `d_ext_avg L = 2 + 12 / (L + 1)`.
   - Proves the exact external-degree counting identity
     `((2 * N_links L + 3 * (4 * N_links L - 4 * N_int_plaq L)) : ℝ) / (N_links L : ℝ) = d_ext_avg L`
     (where each external spatial plaquette contributes `3` external links), checks
     `L = 1, 2, 3, 4 ↦ 8, 6, 5, 22/5`, proves strict monotone decrease
     `d_ext_avg (L + 1) < d_ext_avg L` for all `L ≥ 1`, and proves
     `Filter.Tendsto d_ext_avg Filter.atTop (nhds 2)`.

All theorems are proved with zero `sorry`, zero custom axioms, and zero warnings under
`-DwarningAsError=true`.
-/

open scoped BigOperators

namespace SubGoal1DSRecord

/-! ## Section 1: Sharp Holley–Stroock Covariance Perturbation (`C_HS = 4`) and `tanh(ε/2)` TV Bound -/

section HolleyStroock

variable {ι : Type*} [Fintype ι]

/-- Total variation distance `d_TV(p, p₀) = (1/2) ∑_i |p_i - p₀_i|` on a finite index set. -/
noncomputable def dTV (p p₀ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, |p i - p₀ i|

/-- Expectation `𝔼_p[f] = ∑_i p_i f_i` on a finite index set. -/
def expVal (p f : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * f i

/-- Covariance `Cov_p(f, Φ) = 𝔼_p[f Φ] - 𝔼_p[f] 𝔼_p[Φ]` on a finite index set. -/
def cov (p f Φ : ι → ℝ) : ℝ :=
  (∑ i : ι, p i * f i * Φ i) - (∑ i : ι, p i * f i) * (∑ i : ι, p i * Φ i)

/-- A finite probability distribution: nonnegative weights summing to `1`. -/
structure IsProb (p : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_eq_one : ∑ i : ι, p i = 1

/-- Mean of a `[-1, 1]`-valued observable under a probability distribution lies in `[-1, 1]`. -/
lemma abs_expVal_le_one {p f : ι → ℝ} (hp : IsProb p) (hf : ∀ i, |f i| ≤ 1) :
    |expVal p f| ≤ 1 := by
  unfold expVal
  calc
    |∑ i : ι, p i * f i| ≤ ∑ i : ι, |p i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, p i * |f i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hp.nonneg i)]
    _ ≤ ∑ i : ι, p i * 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (hf i) (hp.nonneg i)
    _ = 1 := by simp [hp.sum_eq_one]

/-- Exact midpoint-centering identity for covariance differences:
`Cov_p(f, Φ) - Cov_{p₀}(f, Φ) = ∑_i (p_i - p₀_i) (f_i - μ̄) (Φ_i - ν̄)`. -/
lemma cov_sub_eq_centered_sum {p p₀ f Φ : ι → ℝ} (hp : IsProb p) (hp₀ : IsProb p₀) :
    let μbar := (expVal p f + expVal p₀ f) / 2
    let νbar := (expVal p Φ + expVal p₀ Φ) / 2
    cov p f Φ - cov p₀ f Φ = ∑ i : ι, (p i - p₀ i) * ((f i - μbar) * (Φ i - νbar)) := by
  intro μbar νbar
  have hsum_zero : ∑ i : ι, (p i - p₀ i) = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hp₀.sum_eq_one, sub_self]
  have hsum_f : ∑ i : ι, (p i - p₀ i) * f i = expVal p f - expVal p₀ f := by
    simp only [sub_mul, Finset.sum_sub_distrib, expVal]
  have hsum_Φ : ∑ i : ι, (p i - p₀ i) * Φ i = expVal p Φ - expVal p₀ Φ := by
    simp only [sub_mul, Finset.sum_sub_distrib, expVal]
  have hsum_fΦ :
      ∑ i : ι, (p i - p₀ i) * (f i * Φ i) =
        (∑ i : ι, p i * f i * Φ i) - ∑ i : ι, p₀ i * f i * Φ i := by
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib]
  have hexpand :
      ∑ i : ι, (p i - p₀ i) * ((f i - μbar) * (Φ i - νbar)) =
        (∑ i : ι, (p i - p₀ i) * (f i * Φ i))
        - νbar * (∑ i : ι, (p i - p₀ i) * f i)
        - μbar * (∑ i : ι, (p i - p₀ i) * Φ i)
        + (μbar * νbar) * (∑ i : ι, (p i - p₀ i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexpand, hsum_fΦ, hsum_f, hsum_Φ, hsum_zero]
  dsimp only [μbar, νbar]
  unfold cov expVal
  ring

/-- Bilinear corner bound: for `x, y, u, v ∈ [-1, 1]`, the centered product shifted by
`u * v + (|u + v| - |u - v|) / 2` has magnitude at most `1 + max |u| |v| ≤ 2`. -/
lemma abs_centered_bilinear_shifted_le (x y u v : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    let c := (|u + v| - |u - v|) / 2
    |(x - u) * (y - v) - u * v - c| ≤ 1 + max |u| |v| := by
  intro c
  rcases abs_le.mp hx with ⟨hx1, hx2⟩
  rcases abs_le.mp hy with ⟨hy1, hy2⟩
  rcases abs_le.mp hu with ⟨hu1, hu2⟩
  rcases abs_le.mp hv with ⟨hv1, hv2⟩
  have hmax : (|u + v| + |u - v|) / 2 = max |u| |v| := by
    rcases le_or_gt 0 (u + v) with h1 | h1 <;>
    rcases le_or_gt 0 (u - v) with h2 | h2 <;>
    rcases le_or_gt 0 u with h3 | h3 <;>
    rcases le_or_gt 0 v with h4 | h4 <;>
    simp only [abs_of_nonneg, abs_of_neg, max_def, *] <;>
    split_ifs <;> linarith
  have hup_corners :
      1 - u - v ≤ 1 + |u + v| ∧
      -1 + u - v ≤ 1 + |u + v| ∧
      -1 - u + v ≤ 1 + |u + v| ∧
      1 + u + v ≤ 1 + |u + v| := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [neg_le_abs (u + v)]
    · linarith [abs_nonneg (u + v)]
    · linarith [abs_nonneg (u + v)]
    · linarith [le_abs_self (u + v)]
  have hlo_corners :
      -1 - |u - v| ≤ 1 - u - v ∧
      -1 - |u - v| ≤ -1 + u - v ∧
      -1 - |u - v| ≤ -1 - u + v ∧
      -1 - |u - v| ≤ 1 + u + v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [abs_nonneg (u - v)]
    · linarith [neg_le_abs (u - v)]
    · linarith [le_abs_self (u - v)]
    · linarith [abs_nonneg (u - v)]
  have hident :
      (x - u) * (y - v) - u * v =
        ((1 + x) * (1 + y) / 4) * (1 - u - v) +
        ((1 + x) * (1 - y) / 4) * (-1 + u - v) +
        ((1 - x) * (1 + y) / 4) * (-1 - u + v) +
        ((1 - x) * (1 - y) / 4) * (1 + u + v) := by ring
  have hw1 : 0 ≤ (1 + x) * (1 + y) / 4 := by nlinarith
  have hw2 : 0 ≤ (1 + x) * (1 - y) / 4 := by nlinarith
  have hw3 : 0 ≤ (1 - x) * (1 + y) / 4 := by nlinarith
  have hw4 : 0 ≤ (1 - x) * (1 - y) / 4 := by nlinarith
  have hsumw : (1 + x) * (1 + y) / 4 + (1 + x) * (1 - y) / 4 +
      (1 - x) * (1 + y) / 4 + (1 - x) * (1 - y) / 4 = 1 := by ring
  have hup : (x - u) * (y - v) - u * v ≤ 1 + |u + v| := by
    rw [hident]
    nlinarith [hup_corners.1, hup_corners.2.1, hup_corners.2.2.1, hup_corners.2.2.2]
  have hlo : -1 - |u - v| ≤ (x - u) * (y - v) - u * v := by
    rw [hident]
    nlinarith [hlo_corners.1, hlo_corners.2.1, hlo_corners.2.2.1, hlo_corners.2.2.2]
  rw [abs_le]
  dsimp only [c]
  constructor <;> linarith [hmax]

/-- Refined sharp Holley–Stroock covariance perturbation bound with explicit midpoint factor:
`|Cov_p(f, Φ) - Cov_{p₀}(f, Φ)| ≤ 2 * (1 + max |μ̄| |ν̄|) * d_TV(p, p₀)`. -/
theorem sharp_holley_stroock_cov_perturbation_bound_refined
    {p p₀ f Φ : ι → ℝ} (hp : IsProb p) (hp₀ : IsProb p₀)
    (hf : ∀ i, |f i| ≤ 1) (hΦ : ∀ i, |Φ i| ≤ 1) :
    let μbar := (expVal p f + expVal p₀ f) / 2
    let νbar := (expVal p Φ + expVal p₀ Φ) / 2
    |cov p f Φ - cov p₀ f Φ| ≤ 2 * (1 + max |μbar| |νbar|) * dTV p p₀ := by
  intro μbar νbar
  have hμp : |expVal p f| ≤ 1 := abs_expVal_le_one hp hf
  have hμ0 : |expVal p₀ f| ≤ 1 := abs_expVal_le_one hp₀ hf
  have hνp : |expVal p Φ| ≤ 1 := abs_expVal_le_one hp hΦ
  have hν0 : |expVal p₀ Φ| ≤ 1 := abs_expVal_le_one hp₀ hΦ
  have hμbar : |μbar| ≤ 1 := by
    dsimp only [μbar]; rw [abs_le] at hμp hμ0 ⊢; constructor <;> linarith
  have hνbar : |νbar| ≤ 1 := by
    dsimp only [νbar]; rw [abs_le] at hνp hν0 ⊢; constructor <;> linarith
  let c : ℝ := (|μbar + νbar| - |μbar - νbar|) / 2
  let k : ℝ := μbar * νbar + c
  have hsum_zero : ∑ i : ι, (p i - p₀ i) = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hp₀.sum_eq_one, sub_self]
  have hshift :
      cov p f Φ - cov p₀ f Φ =
        ∑ i : ι, (p i - p₀ i) * ((f i - μbar) * (Φ i - νbar) - k) := by
    rw [cov_sub_eq_centered_sum hp hp₀]
    have hconst : ∑ i : ι, (p i - p₀ i) * k = 0 := by
      rw [← Finset.sum_mul, hsum_zero, zero_mul]
    calc
      ∑ i : ι, (p i - p₀ i) * ((f i - μbar) * (Φ i - νbar))
          = (∑ i : ι, (p i - p₀ i) * ((f i - μbar) * (Φ i - νbar))) - ∑ i : ι, (p i - p₀ i) * k := by
              rw [hconst, sub_zero]
      _ = ∑ i : ι, (p i - p₀ i) * ((f i - μbar) * (Φ i - νbar) - k) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
  rw [hshift]
  have hpt : ∀ i : ι,
      |(f i - μbar) * (Φ i - νbar) - k| ≤ 1 + max |μbar| |νbar| := by
    intro i
    have h := abs_centered_bilinear_shifted_le (f i) (Φ i) μbar νbar (hf i) (hΦ i) hμbar hνbar
    have heq : (f i - μbar) * (Φ i - νbar) - k = (f i - μbar) * (Φ i - νbar) - μbar * νbar - c := by
      dsimp only [k]; ring
    rw [heq]; exact h
  calc
    |∑ i : ι, (p i - p₀ i) * ((f i - μbar) * (Φ i - νbar) - k)|
        ≤ ∑ i : ι, |(p i - p₀ i) * ((f i - μbar) * (Φ i - νbar) - k)| :=
            Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |p i - p₀ i| * |(f i - μbar) * (Φ i - νbar) - k| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i : ι, |p i - p₀ i| * (1 + max |μbar| |νbar|) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left (hpt i) (abs_nonneg _)
    _ = (∑ i : ι, |p i - p₀ i|) * (1 + max |μbar| |νbar|) := by
            rw [Finset.sum_mul]
    _ = 2 * (1 + max |μbar| |νbar|) * dTV p p₀ := by
            unfold dTV; ring

/-- **Theorem 1A (Sharp Holley–Stroock `C_HS = 4`):**
For any finite probability distributions `p, p₀` and observables `f, Φ` with `|f i| ≤ 1` and
`|Φ i| ≤ 1`,
`|Cov_p(f, Φ) - Cov_{p₀}(f, Φ)| ≤ 4 * d_TV(p, p₀)`. -/
theorem sharp_holley_stroock_cov_perturbation_bound_c4
    {p p₀ f Φ : ι → ℝ} (hp : IsProb p) (hp₀ : IsProb p₀)
    (hf : ∀ i, |f i| ≤ 1) (hΦ : ∀ i, |Φ i| ≤ 1) :
    |cov p f Φ - cov p₀ f Φ| ≤ 4 * dTV p p₀ := by
  have href := sharp_holley_stroock_cov_perturbation_bound_refined hp hp₀ hf hΦ
  dsimp only at href
  have hμbar : |(expVal p f + expVal p₀ f) / 2| ≤ 1 := by
    have h1 := abs_expVal_le_one hp hf
    have h2 := abs_expVal_le_one hp₀ hf
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hνbar : |(expVal p Φ + expVal p₀ Φ) / 2| ≤ 1 := by
    have h1 := abs_expVal_le_one hp hΦ
    have h2 := abs_expVal_le_one hp₀ hΦ
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hmax : max |(expVal p f + expVal p₀ f) / 2| |(expVal p Φ + expVal p₀ Φ) / 2| ≤ 1 :=
    max_le hμbar hνbar
  have hdtv : 0 ≤ dTV p p₀ := by
    unfold dTV
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  nlinarith

/-- Sharpness witness showing `C_HS = 4` cannot be improved: on `Fin 2` with
`p = (1, 0)`, `p₀ = (1 - ε, ε)` (`ε ∈ (0, 1)`), and `f = Φ = (1, -1)`,
`|cov p f Φ - cov p₀ f Φ| = 4 * (1 - ε) * dTV p p₀`. -/
theorem sharp_holley_stroock_c4_tight (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let p : Fin 2 → ℝ := ![1, 0]
    let p₀ : Fin 2 → ℝ := ![1 - ε, ε]
    let f : Fin 2 → ℝ := ![1, -1]
    IsProb p ∧ IsProb p₀ ∧ (∀ i, |f i| ≤ 1) ∧
    dTV p p₀ = ε ∧ |cov p f f - cov p₀ f f| = 4 * (1 - ε) * dTV p p₀ := by
  intro p p₀ f
  have hp : IsProb p := ⟨by intro i; fin_cases i <;> norm_num [p],
    by simp [p, Fin.sum_univ_two]⟩
  have hp₀ : IsProb p₀ := ⟨by intro i; fin_cases i <;> simp [p₀] <;> linarith,
    by simp [p₀, Fin.sum_univ_two]⟩
  have hf : ∀ i, |f i| ≤ 1 := by intro i; fin_cases i <;> norm_num [f]
  have hdtv : dTV p p₀ = ε := by
    unfold dTV
    simp [p, p₀, Fin.sum_univ_two, abs_of_pos hε0, abs_of_neg (neg_lt_zero.mpr hε0)]
    ring
  have hcov : cov p f f - cov p₀ f f = -4 * ε * (1 - ε) := by
    unfold cov
    simp [p, p₀, f, Fin.sum_univ_two]
    ring
  refine ⟨hp, hp₀, hf, hdtv, ?_⟩
  rw [hcov, hdtv]
  have hneg : -4 * ε * (1 - ε) ≤ 0 := by nlinarith
  rw [abs_of_nonpos hneg]
  ring

/-- Helper: `Real.tanh (ε / 2) = (Real.exp ε - 1) / (Real.exp ε + 1)`. -/
lemma tanh_half_eq (ε : ℝ) :
    Real.tanh (ε / 2) = (Real.exp ε - 1) / (Real.exp ε + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (ε / 2) := Real.exp_pos _
  have hmul : Real.exp (ε / 2) * Real.exp (ε / 2) = Real.exp ε := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hden1 : Real.exp (ε / 2) + Real.exp (-(ε / 2)) ≠ 0 := by positivity
  have hden2 : Real.exp ε + 1 ≠ 0 := by positivity
  field_simp [hden1, hden2]
  nlinarith [hmul, hinv]

/-- **Theorem 1B (Exact `tanh(ε / 2)` TV Bound for Exponential Tilts):**
For any finite probability distribution `p₀`, bounded observable `h` with `|h i| ≤ 1`,
and `ε ≥ 0`, the tilted distribution `p i = p₀ i * exp (ε * h i) / Z` satisfies
`d_TV(p, p₀) ≤ tanh (ε / 2)`. -/
theorem dTV_exp_tilt_le_tanh
    {p₀ h : ι → ℝ} {ε : ℝ} (hp₀ : IsProb p₀) (hh : ∀ i, |h i| ≤ 1) (hε : 0 ≤ ε) :
    let Z := ∑ i : ι, p₀ i * Real.exp (ε * h i)
    let p := fun i => p₀ i * Real.exp (ε * h i) / Z
    dTV p p₀ ≤ Real.tanh (ε / 2) := by
  intro Z p
  have hbd : ∀ i : ι, Real.exp (-ε) ≤ Real.exp (ε * h i) ∧ Real.exp (ε * h i) ≤ Real.exp ε := by
    intro i
    rcases abs_le.mp (hh i) with ⟨h1, h2⟩
    exact ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith)⟩
  have hZ_lo : Real.exp (-ε) ≤ Z := by
    calc
      Real.exp (-ε) = ∑ i : ι, p₀ i * Real.exp (-ε) := by
        rw [← Finset.sum_mul, hp₀.sum_eq_one, one_mul]
      _ ≤ ∑ i : ι, p₀ i * Real.exp (ε * h i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbd i).1 (hp₀.nonneg i)
  have hZ_hi : Z ≤ Real.exp ε := by
    calc
      Z = ∑ i : ι, p₀ i * Real.exp (ε * h i) := rfl
      _ ≤ ∑ i : ι, p₀ i * Real.exp ε :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbd i).2 (hp₀.nonneg i)
      _ = Real.exp ε := by rw [← Finset.sum_mul, hp₀.sum_eq_one, one_mul]
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lo
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hZ1 : Z = 1 := by
      have := hZ_lo; have := hZ_hi; simp at *; linarith
    have hp_eq : ∀ i, p i = p₀ i := by intro i; simp [p, hZ1]
    simp [dTV, hp_eq]
  · let r : ι → ℝ := fun i => Real.exp (ε * h i) / Z
    let m : ℝ := Real.exp (-ε) / Z
    let M : ℝ := Real.exp ε / Z
    have hm_pos : 0 < m := div_pos (Real.exp_pos _) hZ_pos
    have hm_le_one : m ≤ 1 := (div_le_one hZ_pos).mpr hZ_lo
    have hone_le_M : 1 ≤ M := (one_le_div hZ_pos).mpr hZ_hi
    have hMm_pos : 0 < M - m := by
      have : Real.exp (-ε) < Real.exp ε := Real.exp_lt_exp.mpr (by linarith)
      exact sub_pos.mpr (div_lt_div_of_pos_right this hZ_pos)
    have hsum_r : ∑ i : ι, p₀ i * r i = 1 := by
      calc
        ∑ i : ι, p₀ i * (Real.exp (ε * h i) / Z)
            = (∑ i : ι, p₀ i * Real.exp (ε * h i)) / Z := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 1 := div_self (ne_of_gt hZ_pos)
    have hconv : ∀ i : ι,
        (M - m) * |r i - 1| ≤ 2 * (M - 1) * (1 - m) + (M + m - 2) * (r i - 1) := by
      intro i
      have hr_lo : m ≤ r i := div_le_div_of_nonneg_right (hbd i).1 (le_of_lt hZ_pos)
      have hr_hi : r i ≤ M := div_le_div_of_nonneg_right (hbd i).2 (le_of_lt hZ_pos)
      rcases le_or_gt (r i) 1 with hle | hgt
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; nlinarith
      · rw [abs_of_pos (sub_pos.mpr hgt)]; nlinarith
    have hsum_abs :
        (M - m) * ∑ i : ι, p₀ i * |r i - 1| ≤ 2 * (M - 1) * (1 - m) := by
      rw [Finset.mul_sum]
      calc
        ∑ i : ι, (M - m) * (p₀ i * |r i - 1|)
            = ∑ i : ι, p₀ i * ((M - m) * |r i - 1|) := by
                refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i : ι, p₀ i * (2 * (M - 1) * (1 - m) + (M + m - 2) * (r i - 1)) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hconv i) (hp₀.nonneg i)
        _ = 2 * (M - 1) * (1 - m) * (∑ i : ι, p₀ i) +
            (M + m - 2) * ((∑ i : ι, p₀ i * r i) - ∑ i : ι, p₀ i) := by
              have hsplit :
                  ∑ i : ι, p₀ i * (2 * (M - 1) * (1 - m) + (M + m - 2) * (r i - 1)) =
                    (∑ i : ι, (2 * (M - 1) * (1 - m)) * p₀ i) +
                    (∑ i : ι, (M + m - 2) * (p₀ i * r i)) -
                    (∑ i : ι, (M + m - 2) * p₀ i) := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
              ring
        _ = 2 * (M - 1) * (1 - m) := by rw [hp₀.sum_eq_one, hsum_r]; ring
    have hdtv_eq : dTV p p₀ = (1 / 2 : ℝ) * ∑ i : ι, p₀ i * |r i - 1| := by
      unfold dTV
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have : p i - p₀ i = p₀ i * (r i - 1) := by dsimp only [p, r]; ring
      rw [this, abs_mul, abs_of_nonneg (hp₀.nonneg i)]
    have hstep1 : dTV p p₀ ≤ (M - 1) * (1 - m) / (M - m) := by
      rw [hdtv_eq, le_div_iff₀ hMm_pos]
      linarith
    have hstep2 : (M - 1) * (1 - m) / (M - m) ≤ (Real.exp ε - 1) / (Real.exp ε + 1) := by
      set a : ℝ := Real.exp ε with ha_def
      have ha_gt : 1 < a := by rw [ha_def]; exact Real.one_lt_exp_iff.mpr hε_pos
      have hM_eq : M = a ^ 2 * m := by
        dsimp only [M, m, a]
        have hmul : Real.exp ε ^ 2 * Real.exp (-ε) = Real.exp ε := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc
          Real.exp ε / Z = (Real.exp ε ^ 2 * Real.exp (-ε)) / Z := by rw [hmul]
          _ = Real.exp ε ^ 2 * (Real.exp (-ε) / Z) := by ring
      rw [hM_eq]
      have hden1 : 0 < a ^ 2 * m - m := by
        have : 1 < a ^ 2 := by nlinarith
        nlinarith
      have hden2 : 0 < a + 1 := by linarith
      rw [div_le_div_iff₀ hden1 hden2]
      have hdiff :
          (a - 1) * (a ^ 2 * m - m) - (a ^ 2 * m - 1) * (1 - m) * (a + 1) =
            (a + 1) * (a * m - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (a * m - 1)]
    rw [tanh_half_eq]
    exact le_trans hstep1 hstep2

/-- Combined Holley–Stroock perturbation bound for an exponential tilt:
`|Cov_p(f, Φ) - Cov_{p₀}(f, Φ)| ≤ 4 * tanh (ε / 2)`. -/
theorem sharp_holley_stroock_cov_tilt_bound
    {p₀ h f Φ : ι → ℝ} {ε : ℝ}
    (hp₀ : IsProb p₀) (hh : ∀ i, |h i| ≤ 1) (hε : 0 ≤ ε)
    (hf : ∀ i, |f i| ≤ 1) (hΦ : ∀ i, |Φ i| ≤ 1) :
    let Z := ∑ i : ι, p₀ i * Real.exp (ε * h i)
    let p := fun i => p₀ i * Real.exp (ε * h i) / Z
    |cov p f Φ - cov p₀ f Φ| ≤ 4 * Real.tanh (ε / 2) := by
  intro Z p
  have hZ_pos : 0 < Z := by
    have hlo : Real.exp (-ε) ≤ Z := by
      calc
        Real.exp (-ε) = ∑ i : ι, p₀ i * Real.exp (-ε) := by
          rw [← Finset.sum_mul, hp₀.sum_eq_one, one_mul]
        _ ≤ ∑ i : ι, p₀ i * Real.exp (ε * h i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          apply mul_le_mul_of_nonneg_left _ (hp₀.nonneg i)
          exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hh i)).1])
    exact lt_of_lt_of_le (Real.exp_pos _) hlo
  have hp : IsProb p :=
    ⟨fun i => div_nonneg (mul_nonneg (hp₀.nonneg i) (le_of_lt (Real.exp_pos _))) (le_of_lt hZ_pos),
     by
       dsimp only [p]
       rw [← Finset.sum_div]
       exact div_self (ne_of_gt hZ_pos)⟩
  calc
    |cov p f Φ - cov p₀ f Φ| ≤ 4 * dTV p p₀ :=
      sharp_holley_stroock_cov_perturbation_bound_c4 hp hp₀ hf hΦ
    _ ≤ 4 * Real.tanh (ε / 2) :=
      mul_le_mul_of_nonneg_left (dTV_exp_tilt_le_tanh hp₀ hh hε) (by norm_num)

end HolleyStroock

/-! ## Section 2: Collatz–Wielandt Weighted Dobrushin–Shlosman Contraction -/

section CollatzWielandt

variable {O : Type*} [Fintype O]

/-- Matrix–vector action `(A x)_i = ∑_j A_{ij} x_j`. -/
def matVec (A : O → O → ℝ) (x : O → ℝ) (i : O) : ℝ :=
  ∑ j : O, A i j * x j

/-- Weighted `ℓ^∞` norm `‖x‖_w = max_i |x_i| / w_i` on a nonempty finite orbit set. -/
noncomputable def weightedInfNorm [Nonempty O] (w x : O → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |x i| / w i)

/-- **Theorem 2A (Weighted `ℓ^∞` Collatz–Wielandt Operator Contraction):**
If `A ≥ 0`, `w > 0`, `M ≥ 0`, and `∀ i, ∑_j A_{ij} w_j ≤ ρ w_i`, then
`|x_j| ≤ w_j M` implies `|(A x)_i| ≤ ρ w_i M`. -/
theorem collatz_wielandt_weighted_step_nonneg
    {A : O → O → ℝ} {w x : O → ℝ} {ρ M : ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hsub : ∀ i, ∑ j : O, A i j * w j ≤ ρ * w i)
    (hM : 0 ≤ M)
    (hx : ∀ j, |x j| ≤ w j * M) :
    ∀ i, |matVec A x i| ≤ ρ * w i * M := by
  intro i
  unfold matVec
  calc
    |∑ j : O, A i j * x j|
        ≤ ∑ j : O, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : O, A i j * |x j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hA i j)]
    _ ≤ ∑ j : O, A i j * (w j * M) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hA i j)
    _ = (∑ j : O, A i j * w j) * M := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ρ * w i * M := mul_le_mul_of_nonneg_right (hsub i) hM

/-- **Theorem 2B (Collatz–Wielandt Weighted Dobrushin–Shlosman Contraction & Geometric Decay):**
Under `A ≥ 0`, `w > 0`, `0 ≤ ρ < 1`, and `∀ i, ∑_j A_{ij} w_j ≤ ρ w_i`:
1. Single-step weighted `ℓ^∞` contraction (`‖A x‖_w ≤ ρ ‖x‖_w`).
2. Exact geometric iteration bound `|(A^[n] x)_i| ≤ ρ^n w_i M` for every `n : ℕ`.
3. Exponential decay `Filter.Tendsto (fun n => (A^[n] x)_i) atTop (nhds 0)` for every orbit `i`. -/
theorem collatz_wielandt_weighted_dobrushin_contraction
    {A : O → O → ℝ} {w : O → ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hw : ∀ i, 0 < w i)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsub : ∀ i, ∑ j : O, A i j * w j ≤ ρ * w i) :
    (∀ x M, 0 ≤ M → (∀ j, |x j| ≤ w j * M) → ∀ i, |matVec A x i| ≤ ρ * w i * M) ∧
    (∀ (n : ℕ) x M, 0 ≤ M → (∀ j, |x j| ≤ w j * M) →
      ∀ i, |(matVec A)^[n] x i| ≤ ρ ^ n * w i * M) ∧
    (∀ x i, Filter.Tendsto (fun n => (matVec A)^[n] x i) Filter.atTop (nhds 0)) := by
  have hstep : ∀ x M, 0 ≤ M → (∀ j, |x j| ≤ w j * M) →
      ∀ i, |matVec A x i| ≤ ρ * w i * M :=
    fun _ _ hM hx => collatz_wielandt_weighted_step_nonneg hA hsub hM hx
  have hiter : ∀ (n : ℕ) x M, 0 ≤ M → (∀ j, |x j| ≤ w j * M) →
      ∀ i, |(matVec A)^[n] x i| ≤ ρ ^ n * w i * M := by
    intro n
    induction n with
    | zero =>
      intro x M _ hx i
      simpa using hx i
    | succ n ih =>
      intro x M hM hx i
      rw [Function.iterate_succ_apply']
      have hprev : ∀ j, |(matVec A)^[n] x j| ≤ w j * (ρ ^ n * M) := by
        intro j
        have := ih x M hM hx j
        linarith
      have hnext := hstep ((matVec A)^[n] x) (ρ ^ n * M) (mul_nonneg (pow_nonneg hρ0 n) hM) hprev i
      calc
        |matVec A ((matVec A)^[n] x) i| ≤ ρ * w i * (ρ ^ n * M) := hnext
        _ = ρ ^ (n + 1) * w i * M := by rw [pow_succ]; ring
  have htend : ∀ x i, Filter.Tendsto (fun n => (matVec A)^[n] x i) Filter.atTop (nhds 0) := by
    intro x i
    let M : ℝ := ∑ j : O, |x j| / w j
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (le_of_lt (hw j))
    have hxM : ∀ j, |x j| ≤ w j * M := by
      intro j
      have hle : |x j| / w j ≤ M :=
        Finset.single_le_sum (fun k _ => div_nonneg (abs_nonneg _) (le_of_lt (hw k)))
          (Finset.mem_univ j)
      have := (div_le_iff₀ (hw j)).mp hle
      linarith
    have hgeom : Filter.Tendsto (fun n : ℕ => ρ ^ n * (w i * M)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (w i * M)
    refine squeeze_zero_norm (fun n => ?_) hgeom
    rw [Real.norm_eq_abs]
    have := hiter n x M hM0 hxM i
    linarith
  exact ⟨hstep, hiter, htend⟩

/-- Weighted `ℓ^∞` norm contraction corollary on any nonempty finite orbit set. -/
theorem collatz_wielandt_weighted_inf_norm_decay [Nonempty O]
    {A : O → O → ℝ} {w : O → ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hw : ∀ i, 0 < w i)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsub : ∀ i, ∑ j : O, A i j * w j ≤ ρ * w i)
    (x : O → ℝ) (n : ℕ) :
    weightedInfNorm w ((matVec A)^[n] x) ≤ ρ ^ n * weightedInfNorm w x := by
  have hM0 : 0 ≤ weightedInfNorm w x := by
    obtain ⟨i0⟩ := ‹Nonempty O›
    exact le_trans (div_nonneg (abs_nonneg _) (le_of_lt (hw i0)))
      (Finset.le_sup' (fun i => |x i| / w i) (Finset.mem_univ i0))
  have hxM : ∀ j, |x j| ≤ w j * weightedInfNorm w x := by
    intro j
    have hle : |x j| / w j ≤ weightedInfNorm w x :=
      Finset.le_sup' (fun i => |x i| / w i) (Finset.mem_univ j)
    have := (div_le_iff₀ (hw j)).mp hle
    linarith
  have hiter := (collatz_wielandt_weighted_dobrushin_contraction hA hw hρ0 hρ1 hsub).2.1
    n x (weightedInfNorm w x) hM0 hxM
  unfold weightedInfNorm
  refine Finset.sup'_le _ _ fun i _ => ?_
  rw [div_le_iff₀ (hw i)]
  have := hiter i
  exact le_trans this (by unfold weightedInfNorm; linarith)

/-- **Dual Transpose Form (`wᵀ A ≤ ρ wᵀ`, matching WB 23's exact Collatz–Wielandt check):**
If `A ≥ 0`, `w > 0`, `0 ≤ ρ < 1`, and `∀ j, ∑_i w_i A_{ij} ≤ ρ w_j`, then the weighted `ℓ^1` norm
contracts geometrically: `∑_i w_i |(A^[n] x)_i| ≤ ρ^n ∑_j w_j |x_j| → 0`. -/
theorem collatz_wielandt_weighted_l1_contraction
    {A : O → O → ℝ} {w : O → ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hw : ∀ i, 0 < w i)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsub : ∀ j, ∑ i : O, w i * A i j ≤ ρ * w j) :
    (∀ x, ∑ i : O, w i * |matVec A x i| ≤ ρ * ∑ j : O, w j * |x j|) ∧
    (∀ (n : ℕ) x, ∑ i : O, w i * |(matVec A)^[n] x i| ≤ ρ ^ n * ∑ j : O, w j * |x j|) ∧
    (∀ x, Filter.Tendsto (fun n => ∑ i : O, w i * |(matVec A)^[n] x i|) Filter.atTop (nhds 0)) := by
  have hstep : ∀ x, ∑ i : O, w i * |matVec A x i| ≤ ρ * ∑ j : O, w j * |x j| := by
    intro x
    calc
      ∑ i : O, w i * |matVec A x i|
          ≤ ∑ i : O, w i * ∑ j : O, A i j * |x j| := by
              refine Finset.sum_le_sum fun i _ => ?_
              apply mul_le_mul_of_nonneg_left _ (le_of_lt (hw i))
              unfold matVec
              calc
                |∑ j : O, A i j * x j| ≤ ∑ j : O, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j : O, A i j * |x j| := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [abs_mul, abs_of_nonneg (hA i j)]
      _ = ∑ j : O, (∑ i : O, w i * A i j) * |x j| := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j : O, (ρ * w j) * |x j| := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hsub j) (abs_nonneg _)
      _ = ρ * ∑ j : O, w j * |x j| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
  have hiter : ∀ (n : ℕ) x,
      ∑ i : O, w i * |(matVec A)^[n] x i| ≤ ρ ^ n * ∑ j : O, w j * |x j| := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      calc
        ∑ i : O, w i * |matVec A ((matVec A)^[n] x) i|
            ≤ ρ * ∑ j : O, w j * |(matVec A)^[n] x j| := hstep _
        _ ≤ ρ * (ρ ^ n * ∑ j : O, w j * |x j|) := mul_le_mul_of_nonneg_left (ih x) hρ0
        _ = ρ ^ (n + 1) * ∑ j : O, w j * |x j| := by rw [pow_succ]; ring
  have htend : ∀ x,
      Filter.Tendsto (fun n => ∑ i : O, w i * |(matVec A)^[n] x i|) Filter.atTop (nhds 0) := by
    intro x
    refine squeeze_zero
      (fun n => Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw i)) (abs_nonneg _))
      (fun n => hiter n x) ?_
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (∑ j : O, w j * |x j|)
  exact ⟨hstep, hiter, htend⟩

/-- Rational entrywise upper bound on WB 23's certified `3 × 3` Period-2 orbit contraction matrix
`A_P2_hi` at `β_cert^{P2} = 0.3960` (every entry rounded strictly up to `10⁻⁴`). -/
noncomputable def A_wb23_P2 : Fin 3 → Fin 3 → ℝ :=
  ![![336 / 625, 6929 / 10000, 4999 / 10000],
    ![617 / 5000, 5557 / 10000, 13609 / 10000],
    ![241 / 10000, 171 / 2500, 923 / 2500]]

/-- Rational Perron–Frobenius test vector `w_R = 1, w_F = 2.524, w_B = 6.246` for WB 23's
Period-2 orbit-stratified cover at `β_cert^{P2} = 0.3960`. -/
noncomputable def w_wb23_P2 : Fin 3 → ℝ := ![1, 631 / 250, 3123 / 500]

/-- **Theorem 2C (Explicit WB 23 `β_cert^{P2} = 0.3960` Certification Check):**
The rational upper-bounding matrix `A_wb23_P2` strictly satisfies Collatz–Wielandt with
`ρ = 9996 / 10000 < 1` and `w_wb23_P2 > 0`, proving unconditional exponential contraction of
both the weighted `ℓ^1` norm under `A_wb23_P2` and the weighted `ℓ^∞` norm under `A_wb23_P2ᵀ`. -/
theorem wb23_p2_orbit_matrix_certified_contraction :
    (∀ i j, 0 ≤ A_wb23_P2 i j) ∧
    (∀ i, 0 < w_wb23_P2 i) ∧
    (∀ j, ∑ i : Fin 3, w_wb23_P2 i * A_wb23_P2 i j ≤ (9996 / 10000 : ℝ) * w_wb23_P2 j) ∧
    (∀ (n : ℕ) x,
      ∑ i : Fin 3, w_wb23_P2 i * |(matVec A_wb23_P2)^[n] x i| ≤
        (9996 / 10000 : ℝ) ^ n * ∑ j : Fin 3, w_wb23_P2 j * |x j|) ∧
    (∀ (n : ℕ) x,
      weightedInfNorm w_wb23_P2 ((matVec (fun i j => A_wb23_P2 j i))^[n] x) ≤
        (9996 / 10000 : ℝ) ^ n * weightedInfNorm w_wb23_P2 x) := by
  have hA : ∀ i j, 0 ≤ A_wb23_P2 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A_wb23_P2]
  have hw : ∀ i, 0 < w_wb23_P2 i := by
    intro i; fin_cases i <;> norm_num [w_wb23_P2]
  have hsub : ∀ j, ∑ i : Fin 3, w_wb23_P2 i * A_wb23_P2 i j ≤ (9996 / 10000 : ℝ) * w_wb23_P2 j := by
    intro j; fin_cases j <;> simp [Fin.sum_univ_three, A_wb23_P2, w_wb23_P2] <;> norm_num
  have hρ0 : (0 : ℝ) ≤ 9996 / 10000 := by norm_num
  have hρ1 : (9996 / 10000 : ℝ) < 1 := by norm_num
  have hl1 := (collatz_wielandt_weighted_l1_contraction hA hw hρ0 hρ1 hsub).2.1
  have hinf : ∀ (n : ℕ) x,
      weightedInfNorm w_wb23_P2 ((matVec (fun i j => A_wb23_P2 j i))^[n] x) ≤
        (9996 / 10000 : ℝ) ^ n * weightedInfNorm w_wb23_P2 x := by
    intro n x
    refine collatz_wielandt_weighted_inf_norm_decay
      (fun i j => hA j i) hw hρ0 hρ1 (fun i => ?_) x n
    calc
      ∑ j : Fin 3, A_wb23_P2 j i * w_wb23_P2 j
          = ∑ j : Fin 3, w_wb23_P2 j * A_wb23_P2 j i := by
              refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ (9996 / 10000 : ℝ) * w_wb23_P2 i := hsub i
  exact ⟨hA, hw, hsub, hl1, hinf⟩

end CollatzWielandt

/-! ## Section 3: Exact `L × L × L` Spatial Block External-Degree Scaling Law -/

section BlockScaling

/-- Number of spatial links in an `L × L × L` 3D spatial block. -/
def N_links (L : ℕ) : ℕ := 3 * L * (L + 1) ^ 2

/-- Number of internal spatial plaquettes in an `L × L × L` 3D spatial block. -/
def N_int_plaq (L : ℕ) : ℕ := 3 * L ^ 2 * (L + 1)

/-- Average external neighbor degree per spatial link in an `L × L × L` block (temporal gauge):
`2` temporal external neighbors plus `12 / (L + 1)` average spatial external neighbors. -/
noncomputable def d_ext_avg (L : ℕ) : ℝ := 2 + 12 / ((L : ℝ) + 1)

/-- **Theorem 3A (Exact External-Degree Counting Identity):**
In temporal gauge, each spatial link has `2` external temporal neighbors and lies in `4`
spatial plaquettes (`4 * N_links L` total incidences). Removing the `4 * N_int_plaq L` internal
incidences leaves `4 * N_links L - 4 * N_int_plaq L = 12 * L * (L + 1)` external spatial
plaquette incidences, each contributing `3` external links (`36 * L * (L + 1)` total).
Dividing by `N_links L` yields `2 + 12 / (L + 1)` identically for all `L ≥ 1`. -/
theorem d_ext_avg_eq_link_plaq_ratio (L : ℕ) (hL : 1 ≤ L) :
    ((2 * N_links L + 3 * (4 * N_links L - 4 * N_int_plaq L)) : ℝ) / (N_links L : ℝ) =
      d_ext_avg L := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
  have hL1pos : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  unfold d_ext_avg N_links N_int_plaq
  push_cast
  field_simp [hLpos.ne', hL1pos.ne']
  ring

/-- Explicit check of the `L = 1, 2, 3, 4` block hierarchy (`8, 6, 5, 4.4`). -/
theorem d_ext_avg_small_values :
    d_ext_avg 1 = 8 ∧
    d_ext_avg 2 = 6 ∧
    d_ext_avg 3 = 5 ∧
    d_ext_avg 4 = 22 / 5 := by
  unfold d_ext_avg
  norm_num

/-- **Theorem 3B (Strict Monotone Decrease):**
`d_ext_avg (L + 1) < d_ext_avg L` for all `L : ℕ` (in particular all `L ≥ 1`). -/
theorem d_ext_avg_strict_anti (L : ℕ) : d_ext_avg (L + 1) < d_ext_avg L := by
  unfold d_ext_avg
  push_cast
  have h1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have h2 : (L : ℝ) + 1 < (L : ℝ) + 1 + 1 := by linarith
  have hdiv : 12 / ((L : ℝ) + 1 + 1) < 12 / ((L : ℝ) + 1) :=
    div_lt_div_of_pos_left (by norm_num) h1 h2
  linarith

/-- **Theorem 3C (Exact Pure-Temporal Floor Limit):**
As block side length `L → ∞`, `d_ext_avg L → 2` (the exact pure-temporal floor). -/
theorem d_ext_avg_tendsto_two :
    Filter.Tendsto d_ext_avg Filter.atTop (nhds 2) := by
  have hnat : Filter.Tendsto (fun L : ℕ => (L : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun L : ℕ => 12 / ((L : ℝ) + 1)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop hnat 12
  unfold d_ext_avg
  simpa using hinv.const_add 2

/-- Combined summary theorem for the `L × L × L` spatial block scaling law. -/
theorem d_ext_3d_spatial_block_scaling_monotone_to_two :
    (∀ L : ℕ, 1 ≤ L →
      ((2 * N_links L + 3 * (4 * N_links L - 4 * N_int_plaq L)) : ℝ) / (N_links L : ℝ) =
        d_ext_avg L) ∧
    (∀ L : ℕ, 1 ≤ L → d_ext_avg (L + 1) < d_ext_avg L) ∧
    Filter.Tendsto d_ext_avg Filter.atTop (nhds 2) :=
  ⟨d_ext_avg_eq_link_plaq_ratio, fun L _ => d_ext_avg_strict_anti L, d_ext_avg_tendsto_two⟩

end BlockScaling

end SubGoal1DSRecord
