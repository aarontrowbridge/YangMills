import Mathlib

/-!
# Sub-Goal 1: YM Wall-Breaker 26 (`β_cert = 0.4035`) and Wall-Breaker 31 (Polchinski / Lichnerowicz Gap)

This standalone Lean 4 module machine-checks:

1. **`tilted_cov_bound_min_eps_and_sharp_witness` (WB 26 Theorem 1 — `2×` Sharper Universal Bound):**
   - For any finite probability distribution `p₀ : ι → ℝ` (`0 ≤ p₀ i`, `∑ i, p₀ i = 1`),
     observables `h, f, Φ : ι → ℝ` with `∀ i, |h i| ≤ 1`, `|f i| ≤ 1`, `|Φ i| ≤ 1`, and `ε ≥ 0`:
     - Under exponential tilt `p t i = p₀ i * exp (t * h i) / Z t`,
       `d/dt cov (p t) f Φ = 𝔼_t[(f - μ_t)(Φ - ν_t)(h - η_t)]` identically.
     - By convexity of `x ↦ |x - μ|^3` on `[-1, 1]` and AM–GM,
       `|𝔼[(f - μ)(Φ - ν)(h - η)]| ≤ ((1 - μ^4) + (1 - ν^4) + (1 - η^4)) / 3 ≤ 1`.
     - Integrating by the mean value theorem gives `|cov (p ε) f Φ - cov p₀ f Φ| ≤ ε`.
     - Combining with sharp Holley–Stroock `|cov p f Φ - cov p₀ f Φ| ≤ 4 * dTV p p₀` and
       `dTV (p ε) p₀ ≤ Real.tanh (ε / 2)` yields
       `|cov (p ε) f Φ - cov p₀ f Φ| ≤ min ε (4 * Real.tanh (ε / 2))`.
     - Sharpness is witnessed on `Fin 4` (`Unif({±1}²)`, `f = x, Φ = y, h = x * y`), where
       `cov (p ε) f Φ - cov p₀ f Φ = Real.tanh ε` (and `m₃ = 1` at `ε = 0`).

2. **`centered_prod_var_le_one_and_wb26_04035_contraction` (WB 26 Theorem 2 & `0.4035` P2 Matrix):**
   - For any finite probability distribution `p : ι → ℝ` and `f, h : ι → ℝ` with `|f i| ≤ 1`, `|h i| ≤ 1`:
     - Exact algebraic sum-of-squares identity
       `(1 - y^2)(1 - 2 μ x + μ^2) + (1 - x^2)(y - η)^2 = (1 + η^2 + μ^2 - 2 η y - 2 μ x + 2 μ η x y) - (x y - η x - μ y)^2`
       implies `Var_p((f - 𝔼[f])(h - 𝔼[h])) ≤ 1 - (|μ| - |η|)^2 ≤ 1`.
     - Exact tightness witness on `Fin 2` at `q = (2 - √2) / 4` achieves `Var = 1`.
   - Dual column Collatz–Wielandt weighted `ℓ¹` contraction: under `wᵀ A ≤ ρ wᵀ` with `w > 0`,
     `A ≥ 0`, `0 ≤ ρ < 1`, we have `∑ i, w i * |(matVec A)^[n] x i| ≤ ρ^n * ∑ j, w j * |x j| → 0`.
   - Explicit rational entrywise upper bound `A_wb26_P2` for WB 26's certified `3 × 3` Period-2
     orbit matrix `cert_222_P2_wb26.A_periodic_hi` at **`β_cert = 0.4035`**, strictly rounded upward
     to `10⁻⁵` (note: ceiling to `10⁻⁴` yields spectral radius `≈ 1.000166 > 1` because the margin
     `1 - 0.9997785 = 0.0002215` is narrower than `10⁻⁴`-rounding perturbation), with positive test
     vector `w_wb26_P2 = ![1, 6313 / 2500, 15543 / 2500]` and exact rational **`ρ = 99984 / 100000 < 1`**.

3. **`s3_vs_s1_ricci_lsi_gap` (WB 31 Polchinski / Lichnerowicz `S³` vs. `S¹` Gap):**
   - For unit-radius round `S^n`, `Ric = n - 1`, `λ₁ = n`, and Lichnerowicz ratio `Ric / λ₁ = (n - 1) / n`:
     `S³` gives `Ric = 2`, `λ₁ = 3`, `Ric / λ₁ = 2 / 3 > 0`, while `S¹` gives `Ric = 0`, `λ₁ = 1`, `Ric / λ₁ = 0`.
   - Exact Polchinski / Gaussian integral `∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * γ * t) = 1 / (2 * γ)`
     for `γ > 0`, contrasted with `¬ IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0)` at `γ = 0`.

All theorems are proved with zero `sorry`, zero custom axioms, and zero warnings under
`-DwarningAsError=true`.
-/

open scoped BigOperators

namespace SubGoal1WB26AndPolchinski

/-! ## Section 1: WB 26 Theorem 1 — Tilted Covariance Bound `min(ε, 4 tanh(ε/2))` & Sharp Witness -/

section TiltedCovariance

/-- Predicate that `p : ι → ℝ` is a finite probability distribution on `ι`. -/
def IsProbDist {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Finite expectation `𝔼_p[f] = ∑ i, p i * f i`. -/
def expect {ι : Type*} [Fintype ι] (p f : ι → ℝ) : ℝ :=
  ∑ i, p i * f i

/-- Finite covariance `cov p f Φ = 𝔼_p[(f - 𝔼_p[f])(Φ - 𝔼_p[Φ])]`. -/
def cov {ι : Type*} [Fintype ι] (p f Φ : ι → ℝ) : ℝ :=
  ∑ i, p i * (f i - expect p f) * (Φ i - expect p Φ)

/-- Finite variance `var p Z = 𝔼_p[(Z - 𝔼_p[Z])^2]`. -/
def var {ι : Type*} [Fintype ι] (p Z : ι → ℝ) : ℝ :=
  ∑ i, p i * (Z i - expect p Z) ^ 2

/-- Finite total variation distance `dTV p p₀ = (1/2) * ∑ i, |p i - p₀ i|`. -/
noncomputable def dTV {ι : Type*} [Fintype ι] (p p₀ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, |p i - p₀ i|

/-- Partition function `Z(t) = ∑ j, p₀ j * exp (t * h j)` of the exponentially tilted measure. -/
noncomputable def tiltedZ {ι : Type*} [Fintype ι] (p₀ h : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j, p₀ j * Real.exp (t * h j)

/-- Exponentially tilted measure `p_t(i) = p₀(i) * exp (t * h i) / Z(t)`. -/
noncomputable def tiltedProb {ι : Type*} [Fintype ι] (p₀ h : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  p₀ i * Real.exp (t * h i) / tiltedZ p₀ h t

lemma tiltedZ_pos {ι : Type*} [Fintype ι] {p₀ h : ι → ℝ} (hp₀ : IsProbDist p₀) (t : ℝ) :
    0 < tiltedZ p₀ h t := by
  have hex : ∃ j₀ : ι, 0 < p₀ j₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j, p₀ j = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hp₀.1 j)
    linarith [hp₀.2]
  obtain ⟨j₀, hj₀⟩ := hex
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hp₀.1 j) (Real.exp_nonneg _)) ?_
  exact ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (Real.exp_pos _)⟩

lemma isProbDist_tiltedProb {ι : Type*} [Fintype ι] {p₀ h : ι → ℝ}
    (hp₀ : IsProbDist p₀) (t : ℝ) : IsProbDist (tiltedProb p₀ h t) := by
  have hZ : 0 < tiltedZ p₀ h t := tiltedZ_pos hp₀ t
  refine ⟨fun i => div_nonneg (mul_nonneg (hp₀.1 i) (Real.exp_nonneg _)) hZ.le, ?_⟩
  unfold tiltedProb
  rw [← Finset.sum_div]
  exact div_self hZ.ne'

lemma tiltedProb_zero {ι : Type*} [Fintype ι] {p₀ h : ι → ℝ} (hp₀ : IsProbDist p₀) :
    tiltedProb p₀ h 0 = p₀ := by
  ext i
  have hZ : tiltedZ p₀ h 0 = 1 := by simp [tiltedZ, hp₀.2]
  simp [tiltedProb, hZ]

lemma abs_expect_le_one {ι : Type*} [Fintype ι] {p f : ι → ℝ}
    (hp : IsProbDist p) (hf : ∀ i, |f i| ≤ 1) : |expect p f| ≤ 1 := by
  calc |∑ i, p i * f i|
      ≤ ∑ i, |p i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, p i * |f i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hp.1 i)]
    _ ≤ ∑ i, p i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hf i) (hp.1 i)
    _ = 1 := by simpa using hp.2

lemma cov_eq_expect_mul_sub {ι : Type*} [Fintype ι] {p f Φ : ι → ℝ} (hp : IsProbDist p) :
    cov p f Φ = expect p (fun i => f i * Φ i) - expect p f * expect p Φ := by
  have h1 : ∀ i, p i * (f i - expect p f) * (Φ i - expect p Φ) =
      p i * (f i * Φ i) - expect p Φ * (p i * f i) - expect p f * (p i * Φ i)
      + expect p f * expect p Φ * p i := by intro i; ring
  have hsum : cov p f Φ =
      ∑ i, (p i * (f i * Φ i) - expect p Φ * (p i * f i) - expect p f * (p i * Φ i)
      + expect p f * expect p Φ * p i) :=
    Finset.sum_congr rfl fun i _ => h1 i
  rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hp.2]
  unfold expect
  ring

/-- Convexity inequality for `x ↦ |x - μ|^3` on `[-1, 1]`. -/
lemma abs_cube_sub_le_linear {x μ : ℝ} (hx : |x| ≤ 1) (hμ : |μ| ≤ 1) :
    |x - μ| ^ 3 ≤ ((1 + x) / 2) * (1 - μ) ^ 3 + ((1 - x) / 2) * (1 + μ) ^ 3 := by
  have hx' := abs_le.mp hx
  have hμ' := abs_le.mp hμ
  by_cases h : μ ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have h1 : 0 ≤ x - μ := by linarith
    have h2 : 0 ≤ 1 - μ := by linarith
    have h3 : 0 ≤ 1 + μ := by linarith
    have h4 : 0 ≤ 1 - x := by linarith
    have hsq : (x - μ) ^ 2 ≤ (1 - μ) ^ 2 := by nlinarith
    have hlin : x - μ ≤ ((1 + x) / 2) * (1 - μ) := by nlinarith
    have hterm1 : (x - μ) ^ 3 ≤ ((1 + x) / 2) * (1 - μ) ^ 3 := by
      have hmul : (x - μ) ^ 2 * (x - μ) ≤ (1 - μ) ^ 2 * (((1 + x) / 2) * (1 - μ)) :=
        mul_le_mul hsq hlin h1 (by positivity)
      linarith
    have hterm2 : 0 ≤ ((1 - x) / 2) * (1 + μ) ^ 3 := by positivity
    linarith
  · push Not at h
    rw [abs_of_neg (sub_neg.mpr h)]
    have h1 : 0 ≤ μ - x := by linarith
    have h2 : 0 ≤ 1 - μ := by linarith
    have h3 : 0 ≤ 1 + μ := by linarith
    have h4 : 0 ≤ 1 + x := by linarith
    have hsq : (μ - x) ^ 2 ≤ (1 + μ) ^ 2 := by nlinarith
    have hlin : μ - x ≤ ((1 - x) / 2) * (1 + μ) := by nlinarith
    have hterm1 : (μ - x) ^ 3 ≤ ((1 - x) / 2) * (1 + μ) ^ 3 := by
      have hmul : (μ - x) ^ 2 * (μ - x) ≤ (1 + μ) ^ 2 * (((1 - x) / 2) * (1 + μ)) :=
        mul_le_mul hsq hlin h1 (by positivity)
      linarith
    have hterm2 : 0 ≤ ((1 + x) / 2) * (1 - μ) ^ 3 := by positivity
    linarith

/-- Sharp third central moment bound: for any `f : ι → ℝ` with `|f i| ≤ 1`,
`𝔼_p[|f - 𝔼_p[f]|^3] ≤ 1 - (𝔼_p[f])^4 ≤ 1`. -/
lemma expect_abs_cube_centered_le_one {ι : Type*} [Fintype ι] {p f : ι → ℝ}
    (hp : IsProbDist p) (hf : ∀ i, |f i| ≤ 1) :
    expect p (fun i => |f i - expect p f| ^ 3) ≤ 1 := by
  set μ := expect p f
  have hμ : |μ| ≤ 1 := abs_expect_le_one hp hf
  have hstep : expect p (fun i => |f i - μ| ^ 3) ≤
      expect p (fun i => ((1 + f i) / 2) * (1 - μ) ^ 3 + ((1 - f i) / 2) * (1 + μ) ^ 3) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (abs_cube_sub_le_linear (hf i) hμ) (hp.1 i)
  have hrhs :
      expect p (fun i => ((1 + f i) / 2) * (1 - μ) ^ 3 + ((1 - f i) / 2) * (1 + μ) ^ 3) =
      1 - μ ^ 4 := by
    unfold expect
    have hterm : ∀ i,
        p i * (((1 + f i) / 2) * (1 - μ) ^ 3 + ((1 - f i) / 2) * (1 + μ) ^ 3) =
        ((1 - μ) ^ 3 + (1 + μ) ^ 3) / 2 * p i
        + ((1 - μ) ^ 3 - (1 + μ) ^ 3) / 2 * (p i * f i) := by intro i; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2]
    change ((1 - μ) ^ 3 + (1 + μ) ^ 3) / 2 * 1 + ((1 - μ) ^ 3 - (1 + μ) ^ 3) / 2 * μ = 1 - μ ^ 4
    ring
  have hμ4 : 0 ≤ μ ^ 4 := by positivity
  linarith

/-- Elementary three-variable AM–GM inequality `a * b * c ≤ (a^3 + b^3 + c^3) / 3`. -/
lemma amgm_three_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
  have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
  have hnn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
  linarith

/-- Sharp universal bound on the centered third mixed moment:
`|𝔼_p[(f - 𝔼[f])(Φ - 𝔼[Φ])(h - 𝔼[h])]| ≤ 1` for all `|f|, |Φ|, |h| ≤ 1`. -/
theorem abs_expect_triple_centered_le_one {ι : Type*} [Fintype ι] {p f Φ h : ι → ℝ}
    (hp : IsProbDist p) (hf : ∀ i, |f i| ≤ 1) (hΦ : ∀ i, |Φ i| ≤ 1) (hh : ∀ i, |h i| ≤ 1) :
    |expect p (fun i => (f i - expect p f) * (Φ i - expect p Φ) * (h i - expect p h))| ≤ 1 := by
  set μ := expect p f
  set ν := expect p Φ
  set η := expect p h
  have h1 := expect_abs_cube_centered_le_one hp hf
  have h2 := expect_abs_cube_centered_le_one hp hΦ
  have h3 := expect_abs_cube_centered_le_one hp hh
  calc |∑ i, p i * ((f i - μ) * (Φ i - ν) * (h i - η))|
      ≤ ∑ i, |p i * ((f i - μ) * (Φ i - ν) * (h i - η))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, p i * (|f i - μ| * |Φ i - ν| * |h i - η|) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hp.1 i), abs_mul, abs_mul]
    _ ≤ ∑ i, p i * ((|f i - μ| ^ 3 + |Φ i - ν| ^ 3 + |h i - η| ^ 3) / 3) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (amgm_three_cube (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)) (hp.1 i)
    _ = (expect p (fun i => |f i - μ| ^ 3)
        + expect p (fun i => |Φ i - ν| ^ 3)
        + expect p (fun i => |h i - η| ^ 3)) / 3 := by
        unfold expect
        have hsplit : ∀ i,
            p i * ((|f i - μ| ^ 3 + |Φ i - ν| ^ 3 + |h i - η| ^ 3) / 3) =
            (p i * |f i - μ| ^ 3 + p i * |Φ i - ν| ^ 3 + p i * |h i - η| ^ 3) / 3 := by
          intro i; ring
        simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ (1 + 1 + 1) / 3 := by linarith
    _ = 1 := by norm_num

lemma hasDerivAt_tiltedZ {ι : Type*} [Fintype ι] (p₀ h : ι → ℝ) (t : ℝ) :
    HasDerivAt (tiltedZ p₀ h) (∑ j, p₀ j * Real.exp (t * h j) * h j) t := by
  unfold tiltedZ
  have hterm : ∀ j ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s => p₀ j * Real.exp (s * h j)) (p₀ j * Real.exp (t * h j) * h j) t := by
    intro j _
    have hlin : HasDerivAt (fun s : ℝ => s * h j) (h j) t := by
      simpa using (hasDerivAt_id t).mul_const (h j)
    have hexp := hlin.exp
    simpa [mul_assoc] using hexp.const_mul (p₀ j)
  exact HasDerivAt.fun_sum hterm

lemma hasDerivAt_tiltedProb {ι : Type*} [Fintype ι] {p₀ h : ι → ℝ}
    (hp₀ : IsProbDist p₀) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => tiltedProb p₀ h s i)
      (tiltedProb p₀ h t i * (h i - expect (tiltedProb p₀ h t) h)) t := by
  have hZpos : tiltedZ p₀ h t ≠ 0 := (tiltedZ_pos hp₀ t).ne'
  have hnum : HasDerivAt (fun s => p₀ i * Real.exp (s * h i))
      (p₀ i * Real.exp (t * h i) * h i) t := by
    have hlin : HasDerivAt (fun s : ℝ => s * h i) (h i) t := by
      simpa using (hasDerivAt_id t).mul_const (h i)
    simpa [mul_assoc] using hlin.exp.const_mul (p₀ i)
  have hden := hasDerivAt_tiltedZ p₀ h t
  have hdiv := hnum.div hden hZpos
  have hval :
      (p₀ i * Real.exp (t * h i) * h i * tiltedZ p₀ h t
        - p₀ i * Real.exp (t * h i) * ∑ j, p₀ j * Real.exp (t * h j) * h j)
        / tiltedZ p₀ h t ^ 2 =
      tiltedProb p₀ h t i * (h i - expect (tiltedProb p₀ h t) h) := by
    unfold tiltedProb expect
    have hsum : ∑ j, p₀ j * Real.exp (t * h j) / tiltedZ p₀ h t * h j =
        (∑ j, p₀ j * Real.exp (t * h j) * h j) / tiltedZ p₀ h t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum]
    field_simp [hZpos]
  rw [hval] at hdiv
  exact hdiv

lemma hasDerivAt_tiltedExpect {ι : Type*} [Fintype ι] {p₀ h : ι → ℝ}
    (hp₀ : IsProbDist p₀) (g : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => expect (tiltedProb p₀ h s) g)
      (expect (tiltedProb p₀ h t) (fun i => g i * h i)
        - expect (tiltedProb p₀ h t) g * expect (tiltedProb p₀ h t) h) t := by
  unfold expect
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s => tiltedProb p₀ h s i * g i)
        (tiltedProb p₀ h t i * (h i - expect (tiltedProb p₀ h t) h) * g i) t :=
    fun i _ => (hasDerivAt_tiltedProb hp₀ t i).mul_const (g i)
  have hsum := HasDerivAt.fun_sum hterm
  have hval :
      ∑ i, tiltedProb p₀ h t i * (h i - expect (tiltedProb p₀ h t) h) * g i =
      (∑ i, tiltedProb p₀ h t i * (g i * h i))
        - (∑ i, tiltedProb p₀ h t i * g i) * (∑ i, tiltedProb p₀ h t i * h i) := by
    have hrew : ∀ i,
        tiltedProb p₀ h t i * (h i - expect (tiltedProb p₀ h t) h) * g i =
        tiltedProb p₀ h t i * (g i * h i)
        - expect (tiltedProb p₀ h t) h * (tiltedProb p₀ h t i * g i) := by intro i; ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i, tiltedProb p₀ h t i * (g i * h i))
        - (∑ j, tiltedProb p₀ h t j * h j) * (∑ i, tiltedProb p₀ h t i * g i) = _
    ring
  rw [hval] at hsum
  exact hsum

/-- Exact derivative of exponentially tilted covariance equals the centered third mixed moment. -/
theorem hasDerivAt_tiltedCov {ι : Type*} [Fintype ι] {p₀ h : ι → ℝ}
    (hp₀ : IsProbDist p₀) (f Φ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => cov (tiltedProb p₀ h s) f Φ)
      (expect (tiltedProb p₀ h t) (fun i =>
        (f i - expect (tiltedProb p₀ h t) f) *
        (Φ i - expect (tiltedProb p₀ h t) Φ) *
        (h i - expect (tiltedProb p₀ h t) h))) t := by
  have heq : (fun s => cov (tiltedProb p₀ h s) f Φ) =
      (fun s => expect (tiltedProb p₀ h s) (fun i => f i * Φ i)
        - expect (tiltedProb p₀ h s) f * expect (tiltedProb p₀ h s) Φ) := by
    ext s; exact cov_eq_expect_mul_sub (isProbDist_tiltedProb hp₀ s)
  rw [heq]
  have hd1 := hasDerivAt_tiltedExpect (p₀ := p₀) (h := h) hp₀ (fun i => f i * Φ i) t
  have hd2 := hasDerivAt_tiltedExpect (p₀ := p₀) (h := h) hp₀ f t
  have hd3 := hasDerivAt_tiltedExpect (p₀ := p₀) (h := h) hp₀ Φ t
  have hd := hd1.fun_sub (hd2.fun_mul hd3)
  set pt := tiltedProb p₀ h t
  set μ := expect pt f
  set ν := expect pt Φ
  set η := expect pt h
  have hpt : IsProbDist pt := isProbDist_tiltedProb hp₀ t
  have hval :
      (expect pt (fun i => f i * Φ i * h i) - expect pt (fun i => f i * Φ i) * η)
        - ((expect pt (fun i => f i * h i) - μ * η) * ν
          + μ * (expect pt (fun i => Φ i * h i) - ν * η)) =
      expect pt (fun i => (f i - μ) * (Φ i - ν) * (h i - η)) := by
    unfold expect
    have hrew : ∀ i,
        pt i * ((f i - μ) * (Φ i - ν) * (h i - η)) =
        pt i * (f i * Φ i * h i) - η * (pt i * (f i * Φ i))
        - ν * (pt i * (f i * h i)) - μ * (pt i * (Φ i * h i))
        + μ * ν * (pt i * h i) + μ * η * (pt i * Φ i) + ν * η * (pt i * f i)
        - μ * ν * η * pt i := by intro i; ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hpt.2]
    change (∑ i, pt i * (f i * Φ i * h i)) - (∑ i, pt i * (f i * Φ i)) * η
        - ((∑ i, pt i * (f i * h i) - μ * η) * ν
          + μ * (∑ i, pt i * (Φ i * h i) - ν * η)) =
      (∑ i, pt i * (f i * Φ i * h i)) - η * (∑ i, pt i * (f i * Φ i))
        - ν * (∑ i, pt i * (f i * h i)) - μ * (∑ i, pt i * (Φ i * h i))
        + μ * ν * η + μ * η * ν + ν * η * μ - μ * ν * η * 1
    ring
  rw [hval] at hd
  exact hd

/-- Universal WB 26 Theorem 1 Lipschitz bound: `|cov (p ε) f Φ - cov p₀ f Φ| ≤ ε`. -/
theorem abs_tiltedCov_sub_le_eps {ι : Type*} [Fintype ι] {p₀ h f Φ : ι → ℝ}
    (hp₀ : IsProbDist p₀) (hh : ∀ i, |h i| ≤ 1) (hf : ∀ i, |f i| ≤ 1) (hΦ : ∀ i, |Φ i| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    |cov (tiltedProb p₀ h ε) f Φ - cov p₀ f Φ| ≤ ε := by
  let g : ℝ → ℝ := fun t => cov (tiltedProb p₀ h t) f Φ
  have hderiv_le : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      ‖deriv g t‖ ≤ 1 := by
    intro t _
    have hd := hasDerivAt_tiltedCov (p₀ := p₀) (h := h) hp₀ f Φ t
    rw [hd.deriv, Real.norm_eq_abs]
    exact abs_expect_triple_centered_le_one (isProbDist_tiltedProb hp₀ t) hf hΦ hh
  have hd_within : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      HasDerivWithinAt g (deriv g t) (Set.Icc (0 : ℝ) ε) t := by
    intro t _
    have hd := hasDerivAt_tiltedCov (p₀ := p₀) (h := h) hp₀ f Φ t
    rw [hd.deriv]
    exact hd.hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hd_within hderiv_le (convex_Icc (0 : ℝ) ε)
    ⟨le_rfl, hε⟩ ⟨hε, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hε, one_mul] at hmvt
  simpa [g, tiltedProb_zero hp₀] using hmvt

/-- Helper for `abs_cov_sub_le_four_dTV` when both averaged means are nonnegative. -/
private lemma abs_cov_sub_le_four_dTV_nonneg {ι : Type*} [Fintype ι] {p p₀ f Φ : ι → ℝ}
    (hp : IsProbDist p) (hp₀ : IsProbDist p₀) (hf : ∀ i, |f i| ≤ 1) (hΦ : ∀ i, |Φ i| ≤ 1)
    (hμ0 : 0 ≤ (expect p f + expect p₀ f) / 2)
    (hν0 : 0 ≤ (expect p Φ + expect p₀ Φ) / 2) :
    |cov p f Φ - cov p₀ f Φ| ≤ 4 * dTV p p₀ := by
  set μbar := (expect p f + expect p₀ f) / 2
  set νbar := (expect p Φ + expect p₀ Φ) / 2
  have hμ1 : μbar ≤ 1 := by
    have h1 := (abs_le.mp (abs_expect_le_one hp hf)).2
    have h2 := (abs_le.mp (abs_expect_le_one hp₀ hf)).2
    change (expect p f + expect p₀ f) / 2 ≤ 1
    linarith
  have hν1 : νbar ≤ 1 := by
    have h1 := (abs_le.mp (abs_expect_le_one hp hΦ)).2
    have h2 := (abs_le.mp (abs_expect_le_one hp₀ hΦ)).2
    change (expect p Φ + expect p₀ Φ) / 2 ≤ 1
    linarith
  have hμbar_le : 0 ≤ μbar := hμ0
  have hνbar_le : 0 ≤ νbar := hν0
  set a : ι → ℝ := fun i => (f i - μbar) * (Φ i - νbar)
  have hcov_eq : ∀ q : ι → ℝ, IsProbDist q →
      expect q a = cov q f Φ + (expect q f - μbar) * (expect q Φ - νbar) := by
    intro q hq
    unfold expect cov
    have hrew : ∀ i,
        q i * ((f i - μbar) * (Φ i - νbar)) =
        q i * (f i - expect q f) * (Φ i - expect q Φ)
        + (expect q Φ - νbar) * (q i * (f i - expect q f))
        + (expect q f - μbar) * (q i * (Φ i - expect q Φ))
        + (expect q f - μbar) * (expect q Φ - νbar) * q i := by intro i; ring
    have hcf : ∑ i, q i * (f i - expect q f) = 0 := by
      have h : ∀ i, q i * (f i - expect q f) = q i * f i - expect q f * q i := by intro i; ring
      simp_rw [h]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2]
      unfold expect; ring
    have hcΦ : ∑ i, q i * (Φ i - expect q Φ) = 0 := by
      have h : ∀ i, q i * (Φ i - expect q Φ) = q i * Φ i - expect q Φ * q i := by intro i; ring
      simp_rw [h]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2]
      unfold expect; ring
    have hsum : ∑ i, q i * a i =
        ∑ i, (q i * (f i - expect q f) * (Φ i - expect q Φ)
          + (expect q Φ - νbar) * (q i * (f i - expect q f))
          + (expect q f - μbar) * (q i * (Φ i - expect q Φ))
          + (expect q f - μbar) * (expect q Φ - νbar) * q i) :=
      Finset.sum_congr rfl fun i _ => hrew i
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hcf, hcΦ, hq.2]
    unfold expect
    ring
  have hdiff_eq : cov p f Φ - cov p₀ f Φ = ∑ i, (p i - p₀ i) * a i := by
    have h1 := hcov_eq p hp
    have h2 := hcov_eq p₀ hp₀
    have hcross : (expect p f - μbar) * (expect p Φ - νbar) =
        (expect p₀ f - μbar) * (expect p₀ Φ - νbar) := by
      simp only [μbar, νbar]; ring
    have hsum : ∑ i, (p i - p₀ i) * a i = expect p a - expect p₀ a := by
      unfold expect
      have h : ∀ i, (p i - p₀ i) * a i = p i * a i - p₀ i * a i := by intro i; ring
      simp_rw [h, Finset.sum_sub_distrib]
    linarith
  set M := (1 + μbar) * (1 + νbar)
  set m := -(1 + μbar) * (1 - νbar) ⊓ (-(1 - μbar) * (1 + νbar))
  set c := (M + m) / 2
  have hrad : (M - m) / 2 ≤ 2 := by
    simp only [M, m]
    rcases min_cases (-(1 + μbar) * (1 - νbar)) (-(1 - μbar) * (1 + νbar)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; nlinarith
    · rw [hmin]; nlinarith
  have ha_bound : ∀ i, |a i - c| ≤ 2 := by
    intro i
    have hfi := abs_le.mp (hf i)
    have hΦi := abs_le.mp (hΦ i)
    have hm_le : m ≤ a i := by
      simp only [m, a]
      by_cases hfx : 0 ≤ f i - μbar
      · by_cases hΦy : 0 ≤ Φ i - νbar
        · have : 0 ≤ (f i - μbar) * (Φ i - νbar) := mul_nonneg hfx hΦy
          have h1 : -(1 + μbar) * (1 - νbar) ≤ 0 := by nlinarith
          have h2 : -(1 - μbar) * (1 + νbar) ≤ 0 := by nlinarith
          linarith [min_le_left (-(1 + μbar) * (1 - νbar)) (-(1 - μbar) * (1 + νbar))]
        · have h1 : -(1 - μbar) * (1 + νbar) ≤ (f i - μbar) * (Φ i - νbar) := by nlinarith
          exact (min_le_right _ _).trans h1
      · by_cases hΦy : 0 ≤ Φ i - νbar
        · have h1 : -(1 + μbar) * (1 - νbar) ≤ (f i - μbar) * (Φ i - νbar) := by nlinarith
          exact (min_le_left _ _).trans h1
        · have : 0 ≤ (f i - μbar) * (Φ i - νbar) := by nlinarith
          have h1 : -(1 + μbar) * (1 - νbar) ≤ 0 := by nlinarith
          linarith [min_le_left (-(1 + μbar) * (1 - νbar)) (-(1 - μbar) * (1 + νbar))]
    have hM_ge : a i ≤ M := by
      simp only [M, a]
      by_cases hfx : 0 ≤ f i - μbar <;> by_cases hΦy : 0 ≤ Φ i - νbar <;> nlinarith
    rw [abs_le]
    change -(2 : ℝ) ≤ a i - (M + m) / 2 ∧ a i - (M + m) / 2 ≤ 2
    constructor <;> linarith
  have hshift : ∑ i, (p i - p₀ i) * a i = ∑ i, (p i - p₀ i) * (a i - c) := by
    have h0 : ∑ i, (p i - p₀ i) = 0 := by
      rw [Finset.sum_sub_distrib, hp.2, hp₀.2, sub_self]
    have hrew : ∀ i, (p i - p₀ i) * (a i - c) = (p i - p₀ i) * a i - c * (p i - p₀ i) := by
      intro i; ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  rw [hdiff_eq, hshift]
  unfold dTV
  calc |∑ i, (p i - p₀ i) * (a i - c)|
      ≤ ∑ i, |(p i - p₀ i) * (a i - c)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |p i - p₀ i| * |a i - c| := by
        refine Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i, |p i - p₀ i| * 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ha_bound i) (abs_nonneg _)
    _ = 4 * ((1 / 2 : ℝ) * ∑ i, |p i - p₀ i|) := by rw [← Finset.sum_mul]; ring

/-- Sharp Holley–Stroock covariance perturbation bound (`C_HS = 4`):
`|cov p f Φ - cov p₀ f Φ| ≤ 4 * dTV p p₀`. -/
theorem abs_cov_sub_le_four_dTV {ι : Type*} [Fintype ι] {p p₀ f Φ : ι → ℝ}
    (hp : IsProbDist p) (hp₀ : IsProbDist p₀) (hf : ∀ i, |f i| ≤ 1) (hΦ : ∀ i, |Φ i| ≤ 1) :
    |cov p f Φ - cov p₀ f Φ| ≤ 4 * dTV p p₀ := by
  have hexp_neg : ∀ q g : ι → ℝ, expect q (-g) = -expect q g := by
    intro q g; unfold expect; simp [← Finset.sum_neg_distrib]
  have hcov_neg_l : ∀ q g₁ g₂ : ι → ℝ, cov q (-g₁) g₂ = -cov q g₁ g₂ := by
    intro q g₁ g₂; unfold cov; rw [hexp_neg]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
  have hcov_neg_r : ∀ q g₁ g₂ : ι → ℝ, cov q g₁ (-g₂) = -cov q g₁ g₂ := by
    intro q g₁ g₂; unfold cov; rw [hexp_neg]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
  by_cases hμ : 0 ≤ (expect p f + expect p₀ f) / 2
  · by_cases hν : 0 ≤ (expect p Φ + expect p₀ Φ) / 2
    · exact abs_cov_sub_le_four_dTV_nonneg hp hp₀ hf hΦ hμ hν
    · have h := abs_cov_sub_le_four_dTV_nonneg hp hp₀ hf (show ∀ i, |(-Φ) i| ≤ 1 from fun i => by simpa using hΦ i) hμ
        (by rw [hexp_neg p Φ, hexp_neg p₀ Φ]; linarith)
      rw [hcov_neg_r p f Φ, hcov_neg_r p₀ f Φ] at h
      have heq : |-cov p f Φ - -cov p₀ f Φ| = |cov p f Φ - cov p₀ f Φ| := by
        rw [show -cov p f Φ - -cov p₀ f Φ = -(cov p f Φ - cov p₀ f Φ) by ring, abs_neg]
      rwa [heq] at h
  · by_cases hν : 0 ≤ (expect p Φ + expect p₀ Φ) / 2
    · have h := abs_cov_sub_le_four_dTV_nonneg hp hp₀ (show ∀ i, |(-f) i| ≤ 1 from fun i => by simpa using hf i) hΦ
        (by rw [hexp_neg p f, hexp_neg p₀ f]; linarith) hν
      rw [hcov_neg_l p f Φ, hcov_neg_l p₀ f Φ] at h
      have heq : |-cov p f Φ - -cov p₀ f Φ| = |cov p f Φ - cov p₀ f Φ| := by
        rw [show -cov p f Φ - -cov p₀ f Φ = -(cov p f Φ - cov p₀ f Φ) by ring, abs_neg]
      rwa [heq] at h
    · have h := abs_cov_sub_le_four_dTV_nonneg hp hp₀
        (show ∀ i, |(-f) i| ≤ 1 from fun i => by simpa using hf i)
        (show ∀ i, |(-Φ) i| ≤ 1 from fun i => by simpa using hΦ i)
        (by rw [hexp_neg p f, hexp_neg p₀ f]; linarith) (by rw [hexp_neg p Φ, hexp_neg p₀ Φ]; linarith)
      rw [hcov_neg_l p f (-Φ), hcov_neg_r p f Φ,
          hcov_neg_l p₀ f (-Φ), hcov_neg_r p₀ f Φ] at h
      simpa using h

/-- Exponential-tilt total variation bound: `dTV (tiltedProb p₀ h ε) p₀ ≤ Real.tanh (ε / 2)`. -/
theorem dTV_tiltedProb_le_tanh {ι : Type*} [Fintype ι] {p₀ h : ι → ℝ}
    (hp₀ : IsProbDist p₀) (hh : ∀ i, |h i| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    dTV (tiltedProb p₀ h ε) p₀ ≤ Real.tanh (ε / 2) := by
  classical
  set p := tiltedProb p₀ h ε
  set Z := tiltedZ p₀ h ε
  have hp : IsProbDist p := isProbDist_tiltedProb hp₀ ε
  have hZpos : 0 < Z := tiltedZ_pos hp₀ ε
  let S : Finset ι := Finset.univ.filter (fun i => p₀ i ≤ p i)
  let Sc : Finset ι := Finset.univ.filter (fun i => ¬ p₀ i ≤ p i)
  have hdisj : Disjoint S Sc := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : S ∪ Sc = Finset.univ := Finset.filter_union_filter_not_eq _ _
  set a := ∑ i ∈ S, p₀ i
  set α := ∑ i ∈ S, p i
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun i _ => hp₀.1 i)
  have h1a : 1 - a = ∑ i ∈ Sc, p₀ i := by
    have : a + ∑ i ∈ Sc, p₀ i = 1 := by
      rw [← Finset.sum_union hdisj, hunion, hp₀.2]
    linarith
  have h1α : 1 - α = ∑ i ∈ Sc, p i := by
    have : α + ∑ i ∈ Sc, p i = 1 := by
      rw [← Finset.sum_union hdisj, hunion, hp.2]
    linarith
  have hdtv_eq : dTV p p₀ = α - a := by
    have hsplit : ∑ i, |p i - p₀ i| = (∑ i ∈ S, (p i - p₀ i)) + (∑ i ∈ Sc, (p₀ i - p i)) := by
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_filter] at hi
        exact abs_of_nonneg (sub_nonneg.mpr hi.2)
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_filter] at hi
        push Not at hi
        rw [abs_of_neg (sub_neg.mpr hi.2), neg_sub]
    unfold dTV
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    change (1 / 2 : ℝ) * ((α - a) + ((∑ i ∈ Sc, p₀ i) - (∑ i ∈ Sc, p i))) = α - a
    linarith
  set E := Real.exp ε
  have hEpos : 0 < E := Real.exp_pos ε
  have hE1 : 1 ≤ E := Real.one_le_exp hε
  have hα_ub : α ≤ a * E / Z := by
    calc α = ∑ i ∈ S, p₀ i * Real.exp (ε * h i) / Z := rfl
      _ ≤ ∑ i ∈ S, p₀ i * E / Z := Finset.sum_le_sum fun i _ =>
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by have := (abs_le.mp (hh i)).2; nlinarith))
              (hp₀.1 i))
            hZpos.le
      _ = a * E / Z := by rw [← Finset.sum_div, ← Finset.sum_mul]
  have h1α_lb : (1 - a) * E⁻¹ / Z ≤ 1 - α := by
    rw [h1α, h1a]
    calc (∑ i ∈ Sc, p₀ i) * E⁻¹ / Z
        = ∑ i ∈ Sc, p₀ i * E⁻¹ / Z := by rw [← Finset.sum_div, ← Finset.sum_mul]
      _ ≤ ∑ i ∈ Sc, p₀ i * Real.exp (ε * h i) / Z := Finset.sum_le_sum fun i _ =>
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (by
                rw [← Real.exp_neg]
                exact Real.exp_le_exp.mpr (by have := (abs_le.mp (hh i)).1; nlinarith))
              (hp₀.1 i))
            hZpos.le
  have hcross : α * (1 - a) ≤ (1 - α) * a * E ^ 2 := by
    have h1 : α * ((1 - a) * E⁻¹ / Z) ≤ (a * E / Z) * (1 - α) :=
      mul_le_mul hα_ub h1α_lb (by
        have h1a0 : 0 ≤ 1 - a := by rw [h1a]; exact Finset.sum_nonneg (fun i _ => hp₀.1 i)
        positivity) (by positivity)
    have h2 : α * (1 - a) * E⁻¹ ≤ (1 - α) * a * E := by
      have hmul := mul_le_mul_of_nonneg_right h1 hZpos.le
      have hL : α * ((1 - a) * E⁻¹ / Z) * Z = α * (1 - a) * E⁻¹ := by
        field_simp [hZpos.ne']
      have hR : a * E / Z * (1 - α) * Z = (1 - α) * a * E := by
        field_simp [hZpos.ne']
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right h2 hEpos.le
    have hL2 : α * (1 - a) * E⁻¹ * E = α * (1 - a) := by
      field_simp [hEpos.ne']
    have hR2 : (1 - α) * a * E * E = (1 - α) * a * E ^ 2 := by ring
    linarith
  have htanh_eq : Real.tanh (ε / 2) = (E - 1) / (E + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hhalf : Real.exp (ε / 2) * Real.exp (ε / 2) = E := by
      rw [← Real.exp_add]; congr 1; ring
    have hne : Real.exp (ε / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hne2 : Real.exp (-(ε / 2)) = (Real.exp (ε / 2))⁻¹ := Real.exp_neg _
    rw [hne2]
    field_simp [hne, (by linarith : E + 1 ≠ 0)]
    nlinarith [hhalf]
  rw [hdtv_eq, htanh_eq]
  have h1a0 : 0 ≤ 1 - a := by rw [h1a]; exact Finset.sum_nonneg (fun i _ => hp₀.1 i)
  have hden_pos : 0 < a * E ^ 2 + (1 - a) := by
    by_cases ha : a = 0
    · simp [ha]
    · have hap : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      nlinarith [sq_pos_of_pos hEpos]
  have hα_frac : α - a ≤ a * (1 - a) * (E ^ 2 - 1) / (a * E ^ 2 + (1 - a)) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith [hcross]
  have hgap : a * (1 - a) * (E ^ 2 - 1) / (a * E ^ 2 + (1 - a)) ≤ (E - 1) / (E + 1) := by
    have hdiff :
        (E - 1) / (E + 1) - a * (1 - a) * (E ^ 2 - 1) / (a * E ^ 2 + (1 - a)) =
        (E - 1) * (a * E - (1 - a)) ^ 2 / ((E + 1) * (a * E ^ 2 + (1 - a))) := by
      have hE1ne : E + 1 ≠ 0 := by linarith
      rw [div_sub_div _ _ hE1ne hden_pos.ne']
      congr 1; ring
    have hnn : 0 ≤ (E - 1) * (a * E - (1 - a)) ^ 2 / ((E + 1) * (a * E ^ 2 + (1 - a))) := by
      apply div_nonneg
      · exact mul_nonneg (by linarith) (sq_nonneg _)
      · positivity
    linarith
  exact hα_frac.trans hgap

/-- Sharpness witness on `Fin 4` (`Unif({±1}²)`): `f = x`, `Φ = y`, `h = x * y`. -/
noncomputable def unif4 : Fin 4 → ℝ := fun _ => 1 / 4
def fW : Fin 4 → ℝ := ![1, 1, -1, -1]
def ΦW : Fin 4 → ℝ := ![1, -1, 1, -1]
def hW : Fin 4 → ℝ := ![1, -1, -1, 1]

lemma isProbDist_unif4 : IsProbDist unif4 := by
  refine ⟨fun _ => by norm_num [unif4], ?_⟩
  norm_num [unif4, Fin.sum_univ_four]

lemma abs_fW_le_one : ∀ i, |fW i| ≤ 1 := by intro i; fin_cases i <;> norm_num [fW]
lemma abs_ΦW_le_one : ∀ i, |ΦW i| ≤ 1 := by intro i; fin_cases i <;> norm_num [ΦW]
lemma abs_hW_le_one : ∀ i, |hW i| ≤ 1 := by intro i; fin_cases i <;> norm_num [hW]

lemma sharpWitness_cov_eq_tanh (ε : ℝ) :
    cov (tiltedProb unif4 hW ε) fW ΦW - cov unif4 fW ΦW = Real.tanh ε := by
  have hZ : tiltedZ unif4 hW ε = (Real.exp ε + Real.exp (-ε)) / 2 := by
    simp only [tiltedZ, unif4, hW, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_neg]
    ring
  have hcosh_pos : 0 < Real.exp ε + Real.exp (-ε) := by positivity
  have hne : Real.exp ε + Real.exp (-ε) ≠ 0 := hcosh_pos.ne'
  have hef : expect (tiltedProb unif4 hW ε) fW = 0 := by
    have hz : tiltedZ unif4 ![1, -1, -1, 1] ε = (Real.exp ε + Real.exp (-ε)) / 2 := hZ
    simp only [expect, tiltedProb, unif4, hW, fW, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_neg]
    rw [hz]; field_simp [hne]; ring
  have heΦ : expect (tiltedProb unif4 hW ε) ΦW = 0 := by
    have hz : tiltedZ unif4 ![1, -1, -1, 1] ε = (Real.exp ε + Real.exp (-ε)) / 2 := hZ
    simp only [expect, tiltedProb, unif4, hW, ΦW, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_neg]
    rw [hz]; field_simp [hne]; ring
  have hcov0 : cov unif4 fW ΦW = 0 := by
    norm_num [cov, expect, unif4, fW, ΦW, Fin.sum_univ_four]
  have hcovε : cov (tiltedProb unif4 hW ε) fW ΦW = Real.tanh ε := by
    have hz : tiltedZ unif4 ![1, -1, -1, 1] ε = (Real.exp ε + Real.exp (-ε)) / 2 := hZ
    rw [cov_eq_expect_mul_sub (isProbDist_tiltedProb isProbDist_unif4 ε), hef, heΦ, mul_zero,
        sub_zero, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    simp only [expect, tiltedProb, unif4, hW, fW, ΦW, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_neg]
    rw [hz]; field_simp [hne]; ring
  rw [hcovε, hcov0, sub_zero]

lemma sharpWitness_deriv_zero_eq_one :
    expect unif4 (fun i =>
      (fW i - expect unif4 fW) * (ΦW i - expect unif4 ΦW) * (hW i - expect unif4 hW)) = 1 := by
  norm_num [expect, unif4, fW, ΦW, hW, Fin.sum_univ_four]

/-- **Theorem 1 (WB 26 `2×` Sharper Universal Tilted Covariance Bound & Sharp Witness):**
For any finite probability distribution `p₀`, bounded observables `|h|, |f|, |Φ| ≤ 1`, and `ε ≥ 0`,
`|cov (p ε) f Φ - cov p₀ f Φ| ≤ min ε (4 * Real.tanh (ε / 2))`, and the `Fin 4` uniform witness
`Unif({±1}²)` attains exact covariance shift `Real.tanh ε` (with derivative `1` at `ε = 0`). -/
theorem tilted_cov_bound_min_eps_and_sharp_witness
    {ι : Type*} [Fintype ι] {p₀ h f Φ : ι → ℝ}
    (hp₀ : IsProbDist p₀) (hh : ∀ i, |h i| ≤ 1) (hf : ∀ i, |f i| ≤ 1) (hΦ : ∀ i, |Φ i| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    |cov (tiltedProb p₀ h ε) f Φ - cov p₀ f Φ| ≤ min ε (4 * Real.tanh (ε / 2)) ∧
    cov (tiltedProb unif4 hW ε) fW ΦW - cov unif4 fW ΦW = Real.tanh ε ∧
    expect unif4 (fun i =>
      (fW i - expect unif4 fW) * (ΦW i - expect unif4 ΦW) * (hW i - expect unif4 hW)) = 1 := by
  refine ⟨le_min (abs_tiltedCov_sub_le_eps hp₀ hh hf hΦ hε) ?_,
    sharpWitness_cov_eq_tanh ε, sharpWitness_deriv_zero_eq_one⟩
  calc |cov (tiltedProb p₀ h ε) f Φ - cov p₀ f Φ|
      ≤ 4 * dTV (tiltedProb p₀ h ε) p₀ :=
        abs_cov_sub_le_four_dTV (isProbDist_tiltedProb hp₀ ε) hp₀ hf hΦ
    _ ≤ 4 * Real.tanh (ε / 2) :=
        mul_le_mul_of_nonneg_left (dTV_tiltedProb_le_tanh hp₀ hh hε) (by norm_num)

end TiltedCovariance

/-! ## Section 2: WB 26 Theorem 2 (`Var((f - μ)(h - η)) ≤ 1`) & Certified `0.4035` P2 Matrix -/

section Theorem2AndWB26Matrix

/-- Exact variance bound `Var_p((f - 𝔼[f])(h - 𝔼[h])) ≤ 1` for any finite probability distribution
and any bounded observables `|f|, |h| ≤ 1`. -/
theorem centered_prod_var_le_one {ι : Type*} [Fintype ι] {p f h : ι → ℝ}
    (hp : IsProbDist p) (hf : ∀ i, |f i| ≤ 1) (hh : ∀ i, |h i| ≤ 1) :
    var p (fun i => (f i - expect p f) * (h i - expect p h)) ≤ 1 := by
  set μ := expect p f
  set η := expect p h
  set Z : ι → ℝ := fun i => (f i - μ) * (h i - η)
  -- Step 1: Shifting by μ * η can only increase second moment: Var(Z) ≤ 𝔼[(Z - μ η)^2]
  have hvar_le : var p Z ≤ expect p (fun i => (Z i - μ * η) ^ 2) := by
    set c := μ * η
    have hrew : ∀ i, p i * (Z i - c) ^ 2 =
        p i * (Z i - expect p Z) ^ 2
        + 2 * (expect p Z - c) * (p i * (Z i - expect p Z))
        + (expect p Z - c) ^ 2 * p i := by intro i; ring
    have hcZ : ∑ i, p i * (Z i - expect p Z) = 0 := by
      have h : ∀ i, p i * (Z i - expect p Z) = p i * Z i - expect p Z * p i := by intro i; ring
      simp_rw [h]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2]
      unfold expect; ring
    have heq : expect p (fun i => (Z i - c) ^ 2) = var p Z + (expect p Z - c) ^ 2 := by
      unfold expect var
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hcZ, hp.2]
      change (∑ i, p i * (Z i - ∑ j, p j * Z j) ^ 2)
          + 2 * ((∑ j, p j * Z j) - c) * 0
          + ((∑ j, p j * Z j) - c) ^ 2 * 1 =
        (∑ i, p i * (Z i - ∑ j, p j * Z j) ^ 2) + ((∑ j, p j * Z j) - c) ^ 2
      ring
    nlinarith [sq_nonneg (expect p Z - c)]
  -- Step 2: Key sum-of-squares identity on [-1, 1]²
  have hptwise : ∀ i, (Z i - μ * η) ^ 2 ≤
      1 + η ^ 2 + μ ^ 2 - 2 * η * h i - 2 * μ * f i + 2 * μ * η * (f i * h i) := by
    intro i
    have hfi := abs_le.mp (hf i)
    have hhi := abs_le.mp (hh i)
    have h1x : 0 ≤ 1 - f i ^ 2 := by nlinarith
    have h1y : 0 ≤ 1 - h i ^ 2 := by nlinarith
    have hpos1 : 0 ≤ 1 - 2 * μ * f i + μ ^ 2 := by nlinarith [sq_nonneg (f i - μ)]
    have hid :
        (1 + η ^ 2 + μ ^ 2 - 2 * η * h i - 2 * μ * f i + 2 * μ * η * (f i * h i))
        - (Z i - μ * η) ^ 2 =
        (1 - h i ^ 2) * (1 - 2 * μ * f i + μ ^ 2) + (1 - f i ^ 2) * (h i - η) ^ 2 := by
      simp only [Z]; ring
    nlinarith [sq_nonneg (h i - η)]
  -- Step 3: Take expectation and bound |𝔼[f h]| ≤ 1
  have hexp_le : expect p (fun i => (Z i - μ * η) ^ 2) ≤
      1 - μ ^ 2 - η ^ 2 + 2 * μ * η * expect p (fun i => f i * h i) := by
    calc expect p (fun i => (Z i - μ * η) ^ 2)
        ≤ expect p (fun i =>
            1 + η ^ 2 + μ ^ 2 - 2 * η * h i - 2 * μ * f i + 2 * μ * η * (f i * h i)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hptwise i) (hp.1 i)
      _ = 1 - μ ^ 2 - η ^ 2 + 2 * μ * η * expect p (fun i => f i * h i) := by
          unfold expect
          have hrew : ∀ i,
              p i * (1 + η ^ 2 + μ ^ 2 - 2 * η * h i - 2 * μ * f i + 2 * μ * η * (f i * h i)) =
              (1 + η ^ 2 + μ ^ 2) * p i - 2 * η * (p i * h i) - 2 * μ * (p i * f i)
              + 2 * μ * η * (p i * (f i * h i)) := by intro i; ring
          simp_rw [hrew]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hp.2]
          change (1 + η ^ 2 + μ ^ 2) * 1 - 2 * η * η - 2 * μ * μ
              + 2 * μ * η * (∑ i, p i * (f i * h i)) =
            1 - μ ^ 2 - η ^ 2 + 2 * μ * η * (∑ i, p i * (f i * h i))
          ring
  have hfh_abs : |expect p (fun i => f i * h i)| ≤ 1 :=
    abs_expect_le_one hp (fun i => by rw [abs_mul]; nlinarith [hf i, hh i, abs_nonneg (f i), abs_nonneg (h i)])
  have hfinal : 1 - μ ^ 2 - η ^ 2 + 2 * μ * η * expect p (fun i => f i * h i) ≤ 1 := by
    have hprod : μ * η * expect p (fun i => f i * h i) ≤ |μ| * |η| := by
      calc μ * η * expect p (fun i => f i * h i)
          ≤ |μ * η * expect p (fun i => f i * h i)| := le_abs_self _
        _ = |μ| * |η| * |expect p (fun i => f i * h i)| := by rw [abs_mul, abs_mul]
        _ ≤ |μ| * |η| * 1 := mul_le_mul_of_nonneg_left hfh_abs (by positivity)
        _ = |μ| * |η| := mul_one _
    have hsq : 0 ≤ (|μ| - |η|) ^ 2 := sq_nonneg _
    have hμsq : |μ| ^ 2 = μ ^ 2 := sq_abs μ
    have hηsq : |η| ^ 2 = η ^ 2 := sq_abs η
    linarith
  linarith

/-- Extremal 2-point witness achieving `Var_p((f - 𝔼[f])^2) = 1` at `q = (2 - √2) / 4`. -/
theorem centered_prod_var_witness_eq_one :
    let q : ℝ := (2 - Real.sqrt 2) / 4
    let p : Fin 2 → ℝ := ![q, 1 - q]
    let f : Fin 2 → ℝ := ![1, -1]
    IsProbDist p ∧ var p (fun i => (f i - expect p f) * (f i - expect p f)) = 1 := by
  intro q p f
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have hp : IsProbDist p := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ (2 - Real.sqrt 2) / 4; linarith
      · change 0 ≤ 1 - (2 - Real.sqrt 2) / 4; linarith [Real.sqrt_nonneg 2]
    · simp only [p, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨hp, ?_⟩
  have hμ : expect p f = 2 * q - 1 := by
    simp only [expect, p, f, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hZ : expect p (fun i => (f i - expect p f) * (f i - expect p f)) =
      4 * q * (1 - q) := by
    rw [hμ]
    simp only [expect, p, f, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hvar : var p (fun i => (f i - expect p f) * (f i - expect p f)) =
      16 * q * (1 - q) * (1 - 2 * q) ^ 2 := by
    unfold var
    rw [hZ, hμ]
    simp only [p, f, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hvar]
  simp only [q]
  nlinarith [hsq2]

/-- Matrix–vector multiplication `(A x)_i = ∑ j, A i j * x j`. -/
def matVec {O : Type*} [Fintype O] (A : O → O → ℝ) (x : O → ℝ) (i : O) : ℝ :=
  ∑ j, A i j * x j

/-- Dual column Collatz–Wielandt weighted `ℓ¹` contraction: if `A ≥ 0`, `w > 0`, `0 ≤ ρ < 1`,
and `wᵀ A ≤ ρ wᵀ`, then the weighted `ℓ¹` norm contracts by `ρ^n` and tends to `0`. -/
theorem col_collatz_wielandt_weighted_l1_contraction
    {O : Type*} [Fintype O] (A : O → O → ℝ) (w : O → ℝ) (ρ : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 < w i) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcw : ∀ j, ∑ i, w i * A i j ≤ ρ * w j) (x : O → ℝ) :
    (∀ n : ℕ, ∑ i, w i * |(matVec A)^[n] x i| ≤ ρ ^ n * ∑ j, w j * |x j|) ∧
    Filter.Tendsto (fun n : ℕ => ∑ i, w i * |(matVec A)^[n] x i|) Filter.atTop (nhds 0) := by
  have hstep : ∀ y : O → ℝ, ∑ i, w i * |matVec A y i| ≤ ρ * ∑ j, w j * |y j| := by
    intro y
    calc ∑ i, w i * |∑ j, A i j * y j|
        ≤ ∑ i, w i * ∑ j, |A i j * y j| := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw i).le
      _ = ∑ i, ∑ j, w i * A i j * |y j| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hA i j)]; ring
      _ = ∑ j, (∑ i, w i * A i j) * |y j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
      _ ≤ ∑ j, (ρ * w j) * |y j| := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hcw j) (abs_nonneg _)
      _ = ρ * ∑ j, w j * |y j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hiter : ∀ n : ℕ, ∑ i, w i * |(matVec A)^[n] x i| ≤ ρ ^ n * ∑ j, w j * |x j| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc ∑ i, w i * |matVec A ((matVec A)^[n] x) i|
          ≤ ρ * ∑ j, w j * |(matVec A)^[n] x j| := hstep _
        _ ≤ ρ * (ρ ^ n * ∑ j, w j * |x j|) := mul_le_mul_of_nonneg_left ih hρ0
        _ = (ρ * ρ ^ n) * ∑ j, w j * |x j| := by ring
  refine ⟨hiter, ?_⟩
  have hnn : ∀ n : ℕ, 0 ≤ ∑ i, w i * |(matVec A)^[n] x i| :=
    fun n => Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (abs_nonneg _)
  have htend : Filter.Tendsto (fun n : ℕ => ρ ^ n * ∑ j, w j * |x j|) Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    simpa using hpow.mul_const (∑ j, w j * |x j|)
  exact squeeze_zero hnn hiter htend

/-- Exact rational entrywise upper bound (rounded strictly upward to `10⁻⁵`) on WB 26's certified
`3 × 3` Period-2 orbit matrix `cert_222_P2_wb26.A_periodic_hi` at `β_cert = 0.4035`. -/
noncomputable def A_wb26_P2 : Fin 3 → Fin 3 → ℝ :=
  ![![54481 / 100000, 70057 / 100000,  50077 / 100000],
    ![12231 / 100000, 55794 / 100000, 136573 / 100000],
    ![ 2351 / 100000,  6678 / 100000,  36452 / 100000]]

/-- Positive rational Perron–Frobenius test vector matching WB 26's `weights_w` at `β = 0.4035`
(`[1.0, 2.5252, 6.2172]`). -/
noncomputable def w_wb26_P2 : Fin 3 → ℝ := ![1, 6313 / 2500, 15543 / 2500]

/-- Exact rational contraction factor `ρ = 99984 / 100000 = 0.99984 < 1`. -/
noncomputable def ρ_wb26_P2 : ℝ := 99984 / 100000

/-- **Theorem 2 (WB 26 `Var((f - μ)(h - η)) ≤ 1` & Certified `β = 0.4035` P2 Matrix Contraction):**
Combines the universal variance bound `Var_p((f - 𝔼[f])(h - 𝔼[h])) ≤ 1` with the certified dual
column Collatz–Wielandt inequality `wᵀ A_wb26_P2 ≤ (99984 / 100000) wᵀ` and geometric weighted `ℓ¹`
contraction to `0`. -/
theorem centered_prod_var_le_one_and_wb26_04035_contraction :
    (∀ (ι : Type) [Fintype ι] (p f h : ι → ℝ),
      IsProbDist p → (∀ i, |f i| ≤ 1) → (∀ i, |h i| ≤ 1) →
      var p (fun i => (f i - expect p f) * (h i - expect p h)) ≤ 1) ∧
    (0 ≤ ρ_wb26_P2 ∧ ρ_wb26_P2 < 1) ∧
    (∀ j : Fin 3, ∑ i : Fin 3, w_wb26_P2 i * A_wb26_P2 i j ≤ ρ_wb26_P2 * w_wb26_P2 j) ∧
    (∀ x : Fin 3 → ℝ,
      (∀ n : ℕ, ∑ i : Fin 3, w_wb26_P2 i * |(matVec A_wb26_P2)^[n] x i| ≤
        ρ_wb26_P2 ^ n * ∑ j : Fin 3, w_wb26_P2 j * |x j|) ∧
      Filter.Tendsto (fun n : ℕ => ∑ i : Fin 3, w_wb26_P2 i * |(matVec A_wb26_P2)^[n] x i|)
        Filter.atTop (nhds 0)) := by
  have hA : ∀ i j : Fin 3, 0 ≤ A_wb26_P2 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A_wb26_P2]
  have hw : ∀ i : Fin 3, 0 < w_wb26_P2 i := by
    intro i; fin_cases i <;> norm_num [w_wb26_P2]
  have hρ0 : 0 ≤ ρ_wb26_P2 := by norm_num [ρ_wb26_P2]
  have hρ1 : ρ_wb26_P2 < 1 := by norm_num [ρ_wb26_P2]
  have hcw : ∀ j : Fin 3, ∑ i : Fin 3, w_wb26_P2 i * A_wb26_P2 i j ≤ ρ_wb26_P2 * w_wb26_P2 j := by
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_three, w_wb26_P2, A_wb26_P2, ρ_wb26_P2]
  refine ⟨fun _ _ _ _ _ hp hf hh => centered_prod_var_le_one hp hf hh,
    ⟨hρ0, hρ1⟩, hcw,
    fun x => col_collatz_wielandt_weighted_l1_contraction A_wb26_P2 w_wb26_P2 ρ_wb26_P2
      hA hw hρ0 hρ1 hcw x⟩

end Theorem2AndWB26Matrix

/-! ## Section 3: WB 31 Polchinski / Lichnerowicz `S³` vs. `S¹` Gap -/

section PolchinskiLichnerowicz

/-- Constant Ricci curvature eigenvalue `Ric(S^n) = n - 1` of the unit-radius round `n`-sphere. -/
def sphereRic (n : ℕ) : ℝ := (n : ℝ) - 1

/-- First nonzero Laplace–Beltrami eigenvalue `λ₁(-Δ_{S^n}) = n` on the unit-radius round `n`-sphere. -/
def sphereLambda1 (n : ℕ) : ℝ := (n : ℝ)

/-- Metric-invariant Lichnerowicz ratio `Ric(S^n) / λ₁(-Δ_{S^n})`. -/
noncomputable def lichnerowiczRatio (n : ℕ) : ℝ := sphereRic n / sphereLambda1 n

/-- **Theorem 3 (WB 31 Polchinski / Lichnerowicz `S³` vs. `S¹` Gap):**
Contrasts unit-radius round `S³` (`Ric = 2`, `λ₁ = 3`, `Ric / λ₁ = 2 / 3 > 0`) against
`S¹` (`Ric = 0`, `λ₁ = 1`, `Ric / λ₁ = 0`), evaluates the exact Polchinski / Bakry–Émery
Gaussian integral `∫ t in Ioi 0, exp (-2 * γ * t) = 1 / (2 * γ)` for `γ > 0`, and proves
non-integrability (pure Bauerschmidt–Bodineau divergence) at `γ = 0`. -/
theorem s3_vs_s1_ricci_lsi_gap :
    (sphereRic 3 = 2 ∧ sphereLambda1 3 = 3 ∧ lichnerowiczRatio 3 = 2 / 3) ∧
    (sphereRic 1 = 0 ∧ sphereLambda1 1 = 1 ∧ lichnerowiczRatio 1 = 0) ∧
    lichnerowiczRatio 1 < lichnerowiczRatio 3 ∧
    (∀ γ : ℝ, 0 < γ →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * γ * t) = 1 / (2 * γ)) ∧
    ¬ MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi (0 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [sphereRic, sphereLambda1, lichnerowiczRatio]
  · norm_num [sphereRic, sphereLambda1, lichnerowiczRatio]
  · norm_num [sphereRic, sphereLambda1, lichnerowiczRatio]
  · intro γ hγ
    have hneg : -2 * γ < 0 := by linarith
    have hint := integral_exp_mul_Ioi hneg (0 : ℝ)
    simpa [mul_zero, Real.exp_zero, div_eq_mul_inv, neg_div] using hint
  · intro h
    have hvol : MeasureTheory.volume (Set.Ioi (0 : ℝ)) < ⊤ := by
      have := h.2
      rw [MeasureTheory.hasFiniteIntegral_iff_norm] at this
      simp [MeasureTheory.lintegral_const] at this
    rw [Real.volume_Ioi] at hvol
    exact lt_irrefl ⊤ hvol

end PolchinskiLichnerowicz

end SubGoal1WB26AndPolchinski

/-! ## Axiom Audit -/
#print axioms SubGoal1WB26AndPolchinski.tilted_cov_bound_min_eps_and_sharp_witness
#print axioms SubGoal1WB26AndPolchinski.centered_prod_var_witness_eq_one
#print axioms SubGoal1WB26AndPolchinski.centered_prod_var_le_one_and_wb26_04035_contraction
#print axioms SubGoal1WB26AndPolchinski.s3_vs_s1_ricci_lsi_gap
