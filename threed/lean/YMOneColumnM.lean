import Mathlib

/-
A monotonicity statement for a ladder of coupled angular momenta. The step from three-dimensional SU(2) lattice gauge
theory on one column of squares to this ladder is on paper only and is not in this repository. The statement concerns one
column. For larger systems the corresponding inequality is open, and it fails on some small periodic boxes. It would give
an area law, not a mass gap.
-/

/-!
# Complete Full-Wilson + Heat-Kernel One-Column Theorem (`YMOneColumnM.lean`)

100% self-contained Lean 4 formalization of the one-column monotonicity theorem (M)
for height-1 Wilson loops `W(1,1)` at arbitrary column height `N ≥ 1`, with completely
inhomogeneous horizontal rung couplings `b_s ≥ 0` and arbitrary inhomogeneous mixtures of
Wilson (`I_k(v)`) and heat-kernel (`exp(-c k^2)`) vertical legs, together with the
all-order `(M*)` theorem at `N = 1`.

## Sections
1. Modified Bessel function `I_k(x)` from power series, recurrence, derivative,
   Vandermonde series for `Δ_k(x) = I_k(x)^2 - I_{k-1}(x) I_{k+1}(x)`, and Turán monotonicity.
2. Cone `(A1)` & `(A2)`, start state `v_k = k I_k(b)`, and General Farkas Leg Lemma
   covering both heat-kernel and arbitrary inhomogeneous Wilson products.
3. Closed-form kernel for `e^{bP}` on `k ≥ 1`, elementary `TP_2` proof via
   `(I + (b/n) P)^n → e^{bP}`, signed-sequence ratio preservation, commutator
   `K e^{bP} = e^{bP}(K + 4b(1 - P^2))`, and rung preservation of `(A1)` & `(A2)`.
4. `N`-layer column setup, Chebyshev `tsum` inequality, positive derivative in every
   rung coupling `b_s` (all 4 positions), global monotonicity `one_column_inequality_m`
   on `[0, ∞)^{N+1}`, and all-order `(M*)` at `N = 1` (`one_layer_mstar_monotone`).
-/

namespace YMOneColumnM

open scoped BigOperators
open Filter Topology

/-! ## Section 1: Modified Bessel Function `I_k(x)` & Vandermonde Turán Monotonicity -/

/-- `m`-th power-series term of the modified Bessel function `I_k(x)`. -/
noncomputable def besselTerm (k : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  (x / 2) ^ (2 * m + k) / ((Nat.factorial m : ℝ) * (Nat.factorial (m + k) : ℝ))

/-- Modified Bessel function of the first kind `I_k(x)` defined from its power series. -/
noncomputable def besselI (k : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, besselTerm k x m

private lemma factorial_mul_factorial_le_add (m k : ℕ) :
    m.factorial * k.factorial ≤ (m + k).factorial := by
  have h1 : 1 ≤ (m + k).choose m := Nat.choose_pos (Nat.le_add_right m k)
  have h2 : (m + k).choose m * m.factorial * k.factorial = (m + k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m k)
    simpa [Nat.add_sub_cancel_left] using this
  nlinarith [Nat.factorial_pos m, Nat.factorial_pos k]

private lemma besselTerm_abs_le (k : ℕ) (x : ℝ) (m : ℕ) :
    |besselTerm k x m| ≤
      ((|x| / 2) ^ k / (k.factorial : ℝ)) * (((|x| / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
  unfold besselTerm
  have hmf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hmkf : (0 : ℝ) < ((m + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + k)
  have hmf1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hfac : (m.factorial : ℝ) * (k.factorial : ℝ) ≤ ((m + k).factorial : ℝ) := by
    exact_mod_cast factorial_mul_factorial_le_add m k
  have hden : (k.factorial : ℝ) * (m.factorial : ℝ) ≤
      (m.factorial : ℝ) * ((m + k).factorial : ℝ) := by
    nlinarith
  have hpow : |(x / 2) ^ (2 * m + k)| = (|x| / 2) ^ k * ((|x| / 2) ^ 2) ^ m := by
    rw [abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_add, pow_mul, mul_comm]
  rw [abs_div, abs_of_pos (mul_pos hmf hmkf), hpow]
  have hnum : 0 ≤ (|x| / 2) ^ k * ((|x| / 2) ^ 2) ^ m := by positivity
  calc
    (|x| / 2) ^ k * ((|x| / 2) ^ 2) ^ m / ((m.factorial : ℝ) * ((m + k).factorial : ℝ))
        ≤ (|x| / 2) ^ k * ((|x| / 2) ^ 2) ^ m / ((k.factorial : ℝ) * (m.factorial : ℝ)) := by
          exact div_le_div_of_nonneg_left hnum (mul_pos hkf hmf) hden
    _ = ((|x| / 2) ^ k / (k.factorial : ℝ)) * (((|x| / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
          ring

lemma besselI_summable_abs (k : ℕ) (x : ℝ) : Summable (fun m : ℕ => |besselTerm k x m|) := by
  refine Summable.of_nonneg_of_le (fun m => abs_nonneg _) (besselTerm_abs_le k x) ?_
  exact (Real.summable_pow_div_factorial ((|x| / 2) ^ 2)).mul_left _

lemma besselI_summable (k : ℕ) (x : ℝ) : Summable (besselTerm k x) :=
  (besselI_summable_abs k x).of_abs

lemma real_exp_eq_tsum (y : ℝ) : Real.exp y = ∑' m : ℕ, y ^ m / (m.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma besselI_abs_le (k : ℕ) (x : ℝ) :
    |besselI k x| ≤ ((|x| / 2) ^ k / (k.factorial : ℝ)) * Real.exp ((|x| / 2) ^ 2) := by
  have h1 : |besselI k x| ≤ ∑' m : ℕ, |besselTerm k x m| := by
    simpa [besselI, Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := besselTerm k x) (by simpa [Real.norm_eq_abs] using besselI_summable_abs k x)
  have h2 : ∑' m : ℕ, |besselTerm k x m| ≤
      ∑' m : ℕ, ((|x| / 2) ^ k / (k.factorial : ℝ)) * (((|x| / 2) ^ 2) ^ m / (m.factorial : ℝ)) :=
    (besselI_summable_abs k x).tsum_le_tsum (besselTerm_abs_le k x)
      ((Real.summable_pow_div_factorial ((|x| / 2) ^ 2)).mul_left _)
  rw [tsum_mul_left, ← real_exp_eq_tsum] at h2
  exact le_trans h1 h2

lemma besselTerm_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : 0 ≤ besselTerm k x m := by
  unfold besselTerm
  positivity

lemma besselI_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI k x :=
  tsum_nonneg (besselTerm_nonneg k hx)

lemma besselI_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselI k x ≤ ((x / 2) ^ k / (k.factorial : ℝ)) * Real.exp ((x / 2) ^ 2) := by
  have h := besselI_abs_le k x
  rw [abs_of_nonneg (besselI_nonneg k hx), abs_of_nonneg hx] at h
  exact h

lemma besselI_le_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselI k x ≤ Real.exp (x / 2) * Real.exp ((x / 2) ^ 2) := by
  have h1 := besselI_le k hx
  have h2 : (x / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (x / 2) := by
    rw [real_exp_eq_tsum]
    exact (Real.summable_pow_div_factorial (x / 2)).le_tsum k (fun m _ => by positivity)
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))

lemma besselI_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < besselI k x := by
  have h0 : 0 < besselTerm k x 0 := by
    unfold besselTerm
    positivity
  have hle : besselTerm k x 0 ≤ besselI k x :=
    (besselI_summable k x).le_tsum 0 (fun m _ => besselTerm_nonneg k hx.le m)
  exact lt_of_lt_of_le h0 hle

lemma besselI_zero_zero : besselI 0 0 = 1 := by
  unfold besselI
  rw [Summable.tsum_eq_zero_add (besselI_summable 0 0)]
  have hrest : (∑' m : ℕ, besselTerm 0 0 (m + 1)) = 0 := by
    have : (fun m : ℕ => besselTerm 0 0 (m + 1)) = fun _ => 0 := by
      ext m
      unfold besselTerm
      simp
    rw [this, tsum_zero]
  rw [hrest, add_zero]
  unfold besselTerm
  simp

lemma besselI_succ_zero (k : ℕ) : besselI (k + 1) 0 = 0 := by
  unfold besselI
  have : (fun m : ℕ => besselTerm (k + 1) 0 m) = fun _ => 0 := by
    ext m
    unfold besselTerm
    simp
  rw [this, tsum_zero]

/-- Exact modified Bessel recurrence (cleared of division by `x`). -/
theorem besselI_recurrence_mul (k : ℕ) (x : ℝ) :
    x * (besselI k x - besselI (k + 2) x) = 2 * ((k : ℝ) + 1) * besselI (k + 1) x := by
  have hk := besselI_summable k x
  have hk2 := besselI_summable (k + 2) x
  have hk1 := besselI_summable (k + 1) x
  have hshift : Summable (fun m : ℕ => besselTerm k x (m + 1)) :=
    (summable_nat_add_iff 1).2 hk
  have hsplit : besselI k x = besselTerm k x 0 + ∑' m : ℕ, besselTerm k x (m + 1) := by
    unfold besselI
    exact hk.tsum_eq_zero_add
  have hdiff : besselI k x - besselI (k + 2) x =
      besselTerm k x 0 + ∑' m : ℕ, (besselTerm k x (m + 1) - besselTerm (k + 2) x m) := by
    rw [hsplit, besselI, add_sub_assoc, hshift.tsum_sub hk2]
  have hterm0 : x * besselTerm k x 0 = 2 * ((k : ℝ) + 1) * besselTerm (k + 1) x 0 := by
    unfold besselTerm
    have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    simp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [hfac, pow_succ]
    field_simp
  have hterm : ∀ m : ℕ,
      x * (besselTerm k x (m + 1) - besselTerm (k + 2) x m) =
        2 * ((k : ℝ) + 1) * besselTerm (k + 1) x (m + 1) := by
    intro m
    unfold besselTerm
    have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    have hmk1 : ((m + k + 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (m + k + 1)).ne'
    have hfac1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((m + (k + 2)).factorial : ℝ) =
        ((m : ℝ) + (k : ℝ) + 2) * ((m + k + 1).factorial : ℝ) := by
      have heq : m + (k + 2) = (m + k + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ]; push_cast; ring
    have hidx1 : m + 1 + k = m + k + 1 := by omega
    have hidx2 : m + 1 + (k + 1) = m + (k + 2) := by omega
    have hexp1 : 2 * (m + 1) + k = 2 * m + (k + 2) := by omega
    have hexp2 : 2 * (m + 1) + (k + 1) = (2 * m + (k + 2)) + 1 := by omega
    rw [hidx1, hidx2, hexp1, hexp2, pow_succ, hfac1, hfac2]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hmk2 : ((m : ℝ) + (k : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  rw [hdiff, mul_add, ← tsum_mul_left, hterm0]
  simp_rw [hterm]
  rw [tsum_mul_left, ← mul_add, ← hk1.tsum_eq_zero_add]
  rfl

/-- Exact modified Bessel recurrence: `I_{k-1}(x) - I_{k+1}(x) = (2k/x) I_k(x)` for `k ≥ 1, x > 0`. -/
theorem besselI_recurrence {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    besselI (k - 1) x - besselI (k + 1) x = (2 * (k : ℝ) / x) * besselI k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := besselI_recurrence_mul m x
  have hxne : x ≠ 0 := hx.ne'
  have h1 : m + 1 - 1 = m := by omega
  have h2 : m + 1 + 1 = m + 2 := by omega
  rw [h1, h2]
  push_cast
  field_simp
  linarith

private lemma besselTerm_deriv_formula_succ (k m : ℕ) (x : ℝ) :
    HasDerivAt (fun y => besselTerm (k + 1) y m)
      (((2 * (m : ℝ) + (k : ℝ) + 1) / 2) * (x / 2) ^ (2 * m + k) /
        ((m.factorial : ℝ) * ((m + k + 1).factorial : ℝ))) x := by
  unfold besselTerm
  have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have h2 : HasDerivAt (fun y : ℝ => (y / 2) ^ (2 * m + (k + 1)))
      (((2 * m + (k + 1) : ℕ) : ℝ) * (x / 2) ^ (2 * m + (k + 1) - 1) * (1 / 2)) x :=
    h1.pow (2 * m + (k + 1))
  have h3 := h2.div_const ((m.factorial : ℝ) * ((m + (k + 1)).factorial : ℝ))
  convert h3 using 1
  have hsub : 2 * m + (k + 1) - 1 = 2 * m + k := by omega
  have hadd : m + (k + 1) = m + k + 1 := by omega
  rw [hsub, hadd]
  push_cast
  ring

private lemma besselTerm_deriv_split (k m : ℕ) (x : ℝ) :
    ((2 * (m : ℝ) + (k : ℝ) + 1) / 2) * (x / 2) ^ (2 * m + k) /
        ((m.factorial : ℝ) * ((m + k + 1).factorial : ℝ)) =
      besselTerm k x m / 2 +
        (if m = 0 then 0 else besselTerm (k + 2) x (m - 1) / 2) := by
  cases m with
  | zero =>
    unfold besselTerm
    simp only [Nat.cast_zero, mul_zero, zero_add, ↓reduceIte, add_zero, Nat.factorial_zero,
      Nat.cast_one, one_mul]
    have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac]
    field_simp
  | succ m =>
    unfold besselTerm
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    have hmk1 : ((m + k + 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (m + k + 1)).ne'
    have hfac1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (((m + k + 1) + 1).factorial : ℝ) =
        ((m : ℝ) + (k : ℝ) + 2) * ((m + k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hidx1 : m + 1 + k = m + k + 1 := by omega
    have hidx2 : m + (k + 2) = (m + k + 1) + 1 := by omega
    have hexp : 2 * (m + 1) + k = 2 * m + (k + 2) := by omega
    rw [hidx1, hidx2, hexp, hfac1, hfac2]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hmk2 : ((m : ℝ) + (k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Exact derivative of `I_{k+1}(x)`: `I_{k+1}'(x) = (I_k(x) + I_{k+2}(x)) / 2`. -/
theorem besselI_hasDerivAt_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (besselI (k + 1)) ((besselI k x + besselI (k + 2) x) / 2) x := by
  let R : ℝ := |x| + 1
  have hR : 0 ≤ R := by positivity
  let g : ℕ → ℝ → ℝ := fun m y => besselTerm (k + 1) y m
  let g' : ℕ → ℝ → ℝ := fun m y =>
    besselTerm k y m / 2 + (if m = 0 then 0 else besselTerm (k + 2) y (m - 1) / 2)
  let u : ℕ → ℝ := fun m =>
    |besselTerm k R m| / 2 + (if m = 0 then 0 else |besselTerm (k + 2) R (m - 1)| / 2)
  have hu : Summable u := by
    have h1 : Summable (fun m => |besselTerm k R m| / 2) :=
      (besselI_summable_abs k R).div_const 2
    have h2 : Summable (fun m => if m = 0 then (0 : ℝ) else |besselTerm (k + 2) R (m - 1)| / 2) := by
      rw [← summable_nat_add_iff 1]
      simpa using (besselI_summable_abs (k + 2) R).div_const 2
    exact h1.add h2
  have hderiv : ∀ m : ℕ, ∀ y ∈ Metric.ball x 1, HasDerivAt (g m) (g' m y) y := by
    intro m y _
    simpa [g, g', besselTerm_deriv_split] using besselTerm_deriv_formula_succ k m y
  have hbound : ∀ m : ℕ, ∀ y ∈ Metric.ball x 1, ‖g' m y‖ ≤ u m := by
    intro m y hy
    have hyR : |y| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have : |y| - |x| ≤ |y - x| := abs_sub_abs_le_abs_sub y x
      linarith
    have hmon : ∀ p q : ℕ, |besselTerm p y q| ≤ |besselTerm p R q| := by
      intro p q
      unfold besselTerm
      have hden : 0 < (q.factorial : ℝ) * ((q + p).factorial : ℝ) := by positivity
      rw [abs_div, abs_div, abs_of_pos hden, abs_pow, abs_pow,
        abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hR]
      gcongr
    rw [Real.norm_eq_abs]
    dsimp only [g', u]
    refine le_trans (abs_add_le _ _) ?_
    have hA : |besselTerm k y m / 2| ≤ |besselTerm k R m| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hmon k m) (by norm_num)
    have hB : |(if m = 0 then (0 : ℝ) else besselTerm (k + 2) y (m - 1) / 2)| ≤
        (if m = 0 then 0 else |besselTerm (k + 2) R (m - 1)| / 2) := by
      split_ifs
      · simp
      · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (hmon (k + 2) (m - 1)) (by norm_num)
    linarith
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball x 1).isPreconnected hderiv hbound (Metric.mem_ball_self zero_lt_one)
    (besselI_summable (k + 1) x) (Metric.mem_ball_self zero_lt_one)
  have hsum : (∑' m : ℕ, g' m x) = (besselI k x + besselI (k + 2) x) / 2 := by
    have hs1 : Summable (fun m => besselTerm k x m / 2) := (besselI_summable k x).div_const 2
    have hs2 : Summable (fun m => if m = 0 then (0 : ℝ) else besselTerm (k + 2) x (m - 1) / 2) := by
      rw [← summable_nat_add_iff 1]
      simpa using (besselI_summable (k + 2) x).div_const 2
    have hsplit : (∑' m : ℕ, g' m x) =
        (∑' m : ℕ, besselTerm k x m / 2) +
          ∑' m : ℕ, (if m = 0 then (0 : ℝ) else besselTerm (k + 2) x (m - 1) / 2) :=
      hs1.tsum_add hs2
    have hshift : (∑' m : ℕ, (if m = 0 then (0 : ℝ) else besselTerm (k + 2) x (m - 1) / 2)) =
        ∑' m : ℕ, besselTerm (k + 2) x m / 2 := by
      rw [hs2.tsum_eq_zero_add]
      simp
    rw [hsplit, hshift, tsum_div_const, tsum_div_const]
    unfold besselI
    ring
  rw [hsum] at hmain
  exact hmain

/-- Exact derivative of `I_k(x)` for all `k ≥ 1`. -/
theorem besselI_deriv_eq {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (besselI k) ((besselI (k - 1) x + besselI (k + 1) x) / 2) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : m + 1 - 1 = m := by omega
  have h2 : m + 1 + 1 = m + 2 := by omega
  rw [h1, h2]
  exact besselI_hasDerivAt_succ m x

/-- Exact derivative of `I_0(x)`: `I_0'(x) = I_1(x)`. -/
theorem besselI_hasDerivAt_zero (x : ℝ) : HasDerivAt (besselI 0) (besselI 1 x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 ≤ R := by positivity
  let g : ℕ → ℝ → ℝ := fun m y => besselTerm 0 y m
  let g' : ℕ → ℝ → ℝ := fun m y => if m = 0 then 0 else besselTerm 1 y (m - 1)
  let u : ℕ → ℝ := fun m => if m = 0 then 0 else |besselTerm 1 R (m - 1)|
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using besselI_summable_abs 1 R
  have hderiv : ∀ m : ℕ, ∀ y ∈ Metric.ball x 1, HasDerivAt (g m) (g' m y) y := by
    intro m y _
    cases m with
    | zero =>
      have hconst : g 0 = fun _ => (1 : ℝ) := by
        ext z; unfold g besselTerm; simp
      rw [hconst]
      simpa [g'] using hasDerivAt_const y (1 : ℝ)
    | succ m =>
      unfold g besselTerm
      have h1 : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) y := by
        simpa using (hasDerivAt_id y).div_const 2
      have h2 : HasDerivAt (fun z : ℝ => (z / 2) ^ (2 * (m + 1) + 0))
          (((2 * (m + 1) + 0 : ℕ) : ℝ) * (y / 2) ^ (2 * (m + 1) + 0 - 1) * (1 / 2)) y :=
        h1.pow _
      have h3 := h2.div_const (((m + 1).factorial : ℝ) * (((m + 1) + 0).factorial : ℝ))
      convert h3 using 1
      simp only [g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, besselTerm]
      have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      have hm1f : ((m + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m + 1)).ne'
      have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hexp : 2 * (m + 1) + 0 - 1 = 2 * m + 1 := by omega
      rw [hexp, add_zero]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      rw [hfac]
      field_simp
  have hbound : ∀ m : ℕ, ∀ y ∈ Metric.ball x 1, ‖g' m y‖ ≤ u m := by
    intro m y hy
    have hyR : |y| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have : |y| - |x| ≤ |y - x| := abs_sub_abs_le_abs_sub y x
      linarith
    rw [Real.norm_eq_abs]
    cases m with
    | zero => simp [g', u]
    | succ m =>
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      unfold besselTerm
      have hden : 0 < (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := by positivity
      rw [abs_div, abs_div, abs_of_pos hden, abs_pow, abs_pow,
        abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hR]
      gcongr
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball x 1).isPreconnected hderiv hbound (Metric.mem_ball_self zero_lt_one)
    (besselI_summable 0 x) (Metric.mem_ball_self zero_lt_one)
  have hsum : (∑' m : ℕ, g' m x) = besselI 1 x := by
    have hs : Summable (fun m => g' m x) := by
      rw [← summable_nat_add_iff 1]
      simpa [g'] using besselI_summable 1 x
    rw [hs.tsum_eq_zero_add]
    simp [g', besselI]
  rw [hsum] at hmain
  exact hmain

/-! ### Vandermonde Cauchy-Product Identities for `I_k^2` and `Δ_k` -/

/-- Vandermonde factorial sum identity:
`∑_{i+j=n} 1 / (i! (i+a)! j! (j+b)!) = (2n + a + b)! / ((n+a)! (n+b)! n! (n+a+b)!)`. -/
private lemma vandermonde_factorial_sum (a b n : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (1 : ℝ) / ((ij.1.factorial : ℝ) * ((ij.1 + a).factorial : ℝ) *
        (ij.2.factorial : ℝ) * ((ij.2 + b).factorial : ℝ))) =
    ((2 * n + a + b).factorial : ℝ) /
      (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) *
        (n.factorial : ℝ) * ((n + a + b).factorial : ℝ)) := by
  have hna : ((n + a).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + a)).ne'
  have hnb : ((n + b).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + b)).ne'
  have hnn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hnab : ((n + a + b).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (n + a + b)).ne'
  have hV : ((n + b) + (n + a)).choose n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (n + b).choose ij.1 * (n + a).choose ij.2 :=
    Nat.add_choose_eq (n + b) (n + a) n
  have hV_real : (((n + b) + (n + a)).choose n : ℝ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((n + b).choose ij.1 : ℝ) * ((n + a).choose ij.2 : ℝ) := by
    exact_mod_cast hV
  have hLHS_choose : (((n + b) + (n + a)).choose n : ℝ) =
      ((2 * n + a + b).factorial : ℝ) / ((n.factorial : ℝ) * ((n + a + b).factorial : ℝ)) := by
    have hle : n ≤ (n + b) + (n + a) := by omega
    have h1 := Nat.choose_mul_factorial_mul_factorial hle
    have h2 : (n + b) + (n + a) - n = n + a + b := by omega
    have h3 : (n + b) + (n + a) = 2 * n + a + b := by omega
    rw [h2, h3] at h1
    have h1r : (((2 * n + a + b).choose n : ℝ) * (n.factorial : ℝ) * ((n + a + b).factorial : ℝ)) =
        ((2 * n + a + b).factorial : ℝ) := by exact_mod_cast h1
    rw [h3, eq_div_iff (mul_ne_zero hnn hnab)]
    linarith
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((n + b).choose ij.1 : ℝ) * ((n + a).choose ij.2 : ℝ) =
        ((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) *
          ((1 : ℝ) / ((ij.1.factorial : ℝ) * ((ij.1 + a).factorial : ℝ) *
            (ij.2.factorial : ℝ) * ((ij.2 + b).factorial : ℝ))) := by
    intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have h1le : ij.1 ≤ n + b := by omega
    have h2le : ij.2 ≤ n + a := by omega
    have hs1 : n + b - ij.1 = ij.2 + b := by omega
    have hs2 : n + a - ij.2 = ij.1 + a := by omega
    have hc1 := Nat.choose_mul_factorial_mul_factorial h1le
    have hc2 := Nat.choose_mul_factorial_mul_factorial h2le
    rw [hs1] at hc1
    rw [hs2] at hc2
    have hc1r : ((n + b).choose ij.1 : ℝ) * (ij.1.factorial : ℝ) * ((ij.2 + b).factorial : ℝ) =
        ((n + b).factorial : ℝ) := by exact_mod_cast hc1
    have hc2r : ((n + a).choose ij.2 : ℝ) * (ij.2.factorial : ℝ) * ((ij.1 + a).factorial : ℝ) =
        ((n + a).factorial : ℝ) := by exact_mod_cast hc2
    have hd1 : (ij.1.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos ij.1).ne'
    have hd2 : ((ij.1 + a).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (ij.1 + a)).ne'
    have hd3 : (ij.2.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos ij.2).ne'
    have hd4 : ((ij.2 + b).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (ij.2 + b)).ne'
    field_simp
    have hmul : (((n + b).choose ij.1 : ℝ) * (ij.1.factorial : ℝ) * ((ij.2 + b).factorial : ℝ)) *
        (((n + a).choose ij.2 : ℝ) * (ij.2.factorial : ℝ) * ((ij.1 + a).factorial : ℝ)) =
        ((n + b).factorial : ℝ) * ((n + a).factorial : ℝ) := by
      rw [hc1r, hc2r]
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hLHS_choose] at hV_real
  have hprod : ((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) ≠ 0 := mul_ne_zero hna hnb
  have hdiv : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (1 : ℝ) / ((ij.1.factorial : ℝ) * ((ij.1 + a).factorial : ℝ) *
        (ij.2.factorial : ℝ) * ((ij.2 + b).factorial : ℝ))) =
      (((2 * n + a + b).factorial : ℝ) / ((n.factorial : ℝ) * ((n + a + b).factorial : ℝ))) /
        (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ)) := by
    rw [eq_div_iff hprod]
    linarith
  rw [hdiv]
  field_simp

/-- General Cauchy product of two modified Bessel functions `I_a(x) * I_b(x)`. -/
theorem besselI_mul_eq_tsum (a b : ℕ) (x : ℝ) :
    besselI a x * besselI b x =
      ∑' n : ℕ, (((2 * n + a + b).factorial : ℝ) /
        (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) *
          (n.factorial : ℝ) * ((n + a + b).factorial : ℝ))) *
        (x / 2) ^ (2 * n + a + b) := by
  have ha := besselI_summable a x
  have hb := besselI_summable b x
  have hab : Summable (fun p : ℕ × ℕ => besselTerm a x p.1 * besselTerm b x p.2) :=
    summable_mul_of_summable_norm
      (by simpa [Real.norm_eq_abs] using besselI_summable_abs a x)
      (by simpa [Real.norm_eq_abs] using besselI_summable_abs b x)
  unfold besselI
  rw [ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb hab]
  congr 1
  ext n
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      besselTerm a x ij.1 * besselTerm b x ij.2 =
        ((1 : ℝ) / ((ij.1.factorial : ℝ) * ((ij.1 + a).factorial : ℝ) *
          (ij.2.factorial : ℝ) * ((ij.2 + b).factorial : ℝ))) *
          (x / 2) ^ (2 * n + a + b) := by
    intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    unfold besselTerm
    have hexp : (2 * ij.1 + a) + (2 * ij.2 + b) = 2 * n + a + b := by omega
    rw [div_mul_div_comm, ← pow_add, hexp]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, vandermonde_factorial_sum]

/-- Exact power series of `I_k(x)^2`, indexed by `m` (with `m < k` terms zero). -/
theorem besselI_sq_eq_tsum (k : ℕ) (x : ℝ) :
    besselI k x ^ 2 =
      ∑' m : ℕ, if m < k then 0 else
        (((2 * m).factorial : ℝ) /
          ((m.factorial : ℝ) * (m.factorial : ℝ) *
            ((m - k).factorial : ℝ) * ((m + k).factorial : ℝ))) *
          (x / 2) ^ (2 * m) := by
  rw [sq, besselI_mul_eq_tsum k k x]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun n : Function.support _ => (n : ℕ) + k) ?_ ?_ ?_
  · intro a b hab
    dsimp at hab
    exact Subtype.ext (by omega)
  · intro m hm
    have hmk : ¬ m < k := by
      intro hlt
      exact hm (by simp [hlt])
    refine ⟨⟨m - k, ?_⟩, ?_⟩
    · intro hzero
      apply hm
      have h1 : 2 * (m - k) + k + k = 2 * m := by omega
      have h2 : m - k + k = m := by omega
      have h3 : m - k + k + k = m + k := by omega
      simpa [hmk, h1, h2, h3] using hzero
    · dsimp; omega
  · intro ⟨n, _⟩
    have hnk : ¬ n + k < k := by omega
    have h1 : 2 * (n + k) = 2 * n + k + k := by omega
    have h2 : n + k - k = n := by omega
    simp only [hnk, ↓reduceIte, h1, h2]

/-- Turán functional `Δ_k(x) = I_k(x)^2 - I_{k-1}(x) I_{k+1}(x)`. -/
noncomputable def besselDelta (k : ℕ) (x : ℝ) : ℝ :=
  besselI k x ^ 2 - besselI (k - 1) x * besselI (k + 1) x

/-- Term of the Vandermonde series for `Δ_k(x)`. -/
noncomputable def besselDeltaTerm (k : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  if m < k then 0 else
    (((2 * m).factorial : ℝ) /
      ((m.factorial : ℝ) * ((m + 1).factorial : ℝ) *
        ((m - k).factorial : ℝ) * ((m + k).factorial : ℝ))) *
      (x / 2) ^ (2 * m)

private lemma besselMul_term_summable (a b : ℕ) (x : ℝ) :
    Summable (fun n : ℕ =>
      (((2 * n + a + b).factorial : ℝ) /
        (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) *
          (n.factorial : ℝ) * ((n + a + b).factorial : ℝ))) *
        (x / 2) ^ (2 * n + a + b)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ =>
      |x| ^ (a + b) * ((|x| ^ 2) ^ n / (n.factorial : ℝ))) ?_ ?_
  · exact (Real.summable_pow_div_factorial (|x| ^ 2)).mul_left _
  · intro n
    have hna : (0 : ℝ) < ((n + a).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + a)
    have hnb : (0 : ℝ) < ((n + b).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + b)
    have hnn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hnab : (0 : ℝ) < ((n + a + b).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + a + b)
    have hpos : (0 : ℝ) ≤ ((2 * n + a + b).factorial : ℝ) /
        (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) *
          (n.factorial : ℝ) * ((n + a + b).factorial : ℝ)) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, abs_pow, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hchoose : ((2 * n + a + b).factorial : ℝ) /
        (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ)) =
        (((2 * n + a + b).choose (n + a) : ℕ) : ℝ) := by
      have hle : n + a ≤ 2 * n + a + b := by omega
      have h1 := Nat.choose_mul_factorial_mul_factorial hle
      have hsub : 2 * n + a + b - (n + a) = n + b := by omega
      rw [hsub] at h1
      have h1r : ((2 * n + a + b).choose (n + a) : ℝ) *
          ((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) =
          ((2 * n + a + b).factorial : ℝ) := by exact_mod_cast h1
      rw [div_eq_iff (mul_ne_zero hna.ne' hnb.ne')]
      linarith
    have hchoose_le : (((2 * n + a + b).choose (n + a) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * n + a + b) := by
      exact_mod_cast Nat.choose_le_two_pow (2 * n + a + b) (n + a)
    have hnab_ge : (1 : ℝ) ≤ ((n + a + b).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + a + b)
    have hsplit : ((2 * n + a + b).factorial : ℝ) /
        (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) *
          (n.factorial : ℝ) * ((n + a + b).factorial : ℝ)) =
        (((2 * n + a + b).factorial : ℝ) /
          (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ))) /
          ((n.factorial : ℝ) * ((n + a + b).factorial : ℝ)) := by ring
    rw [hsplit, hchoose]
    have hpow : (|x| / 2) ^ (2 * n + a + b) =
        (|x| ^ (a + b) * (|x| ^ 2) ^ n) / (2 : ℝ) ^ (2 * n + a + b) := by
      rw [div_pow, show 2 * n + a + b = (a + b) + 2 * n by omega, pow_add, pow_mul]
    rw [hpow]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n + a + b) := by positivity
    have hnum_nn : (0 : ℝ) ≤ |x| ^ (a + b) * (|x| ^ 2) ^ n := by positivity
    have hden_ge : (n.factorial : ℝ) ≤ (n.factorial : ℝ) * ((n + a + b).factorial : ℝ) :=
      le_mul_of_one_le_right hnn.le hnab_ge
    calc
      (((2 * n + a + b).choose (n + a) : ℕ) : ℝ) /
          ((n.factorial : ℝ) * ((n + a + b).factorial : ℝ)) *
          ((|x| ^ (a + b) * (|x| ^ 2) ^ n) / (2 : ℝ) ^ (2 * n + a + b))
          ≤ ((2 : ℝ) ^ (2 * n + a + b) / (n.factorial : ℝ)) *
            ((|x| ^ (a + b) * (|x| ^ 2) ^ n) / (2 : ℝ) ^ (2 * n + a + b)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div₀ (by positivity) hchoose_le hnn hden_ge
      _ = |x| ^ (a + b) * ((|x| ^ 2) ^ n / (n.factorial : ℝ)) := by
            field_simp

lemma besselDeltaTerm_summable (k : ℕ) (x : ℝ) : Summable (besselDeltaTerm k x) := by
  rw [← summable_nat_add_iff k]
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (besselMul_term_summable k k |x|)
  · unfold besselDeltaTerm
    have hnk : ¬ n + k < k := by omega
    simp only [hnk, ↓reduceIte]
    have h1 : (0 : ℝ) ≤ (x / 2) ^ (2 * (n + k)) := by
      rw [pow_mul]; positivity
    positivity
  · unfold besselDeltaTerm
    have hnk : ¬ n + k < k := by omega
    simp only [hnk, ↓reduceIte]
    have h1 : 2 * (n + k) = 2 * n + k + k := by omega
    have h2 : n + k - k = n := by omega
    have h3 : n + k + k = n + k + k := rfl
    rw [h1, h2]
    have hpow : (x / 2) ^ (2 * n + k + k) = (|x| / 2) ^ (2 * n + k + k) := by
      have heven : 2 * n + k + k = 2 * (n + k) := by omega
      rw [heven, pow_mul, pow_mul]
      congr 1
      rw [div_pow, div_pow, sq_abs]
    rw [hpow]
    have hfac : ((n + k).factorial : ℝ) ≤ ((n + k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ (n + k))
    have hden_pos : (0 : ℝ) < ((n + k).factorial : ℝ) * ((n + k).factorial : ℝ) *
        (n.factorial : ℝ) * ((n + k + k).factorial : ℝ) := by positivity
    have hden_le : ((n + k).factorial : ℝ) * ((n + k).factorial : ℝ) *
        (n.factorial : ℝ) * ((n + k + k).factorial : ℝ) ≤
        ((n + k).factorial : ℝ) * ((n + k + 1).factorial : ℝ) *
        (n.factorial : ℝ) * ((n + k + k).factorial : ℝ) := by
      gcongr
    gcongr

/-- Exact Vandermonde series identity for `Δ_k(x) = I_k(x)^2 - I_{k-1}(x) I_{k+1}(x)`. -/
theorem besselDelta_eq_tsum {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    besselDelta k x = ∑' m : ℕ, besselDeltaTerm k x m := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub1 : k' + 1 - 1 = k' := by omega
  have hadd1 : k' + 1 + 1 = k' + 2 := by omega
  unfold besselDelta
  rw [hsub1, hadd1, sq, besselI_mul_eq_tsum (k' + 1) (k' + 1) x,
    besselI_mul_eq_tsum k' (k' + 2) x]
  have hs1 := besselMul_term_summable (k' + 1) (k' + 1) x
  have hs2 := besselMul_term_summable k' (k' + 2) x
  rw [← hs1.tsum_sub hs2]
  have hterm : ∀ n : ℕ,
      (((2 * n + (k' + 1) + (k' + 1)).factorial : ℝ) /
        (((n + (k' + 1)).factorial : ℝ) * ((n + (k' + 1)).factorial : ℝ) *
          (n.factorial : ℝ) * ((n + (k' + 1) + (k' + 1)).factorial : ℝ))) *
        (x / 2) ^ (2 * n + (k' + 1) + (k' + 1)) -
      (((2 * n + k' + (k' + 2)).factorial : ℝ) /
        (((n + k').factorial : ℝ) * ((n + (k' + 2)).factorial : ℝ) *
          (n.factorial : ℝ) * ((n + k' + (k' + 2)).factorial : ℝ))) *
        (x / 2) ^ (2 * n + k' + (k' + 2)) =
      besselDeltaTerm (k' + 1) x (n + (k' + 1)) := by
    intro n
    unfold besselDeltaTerm
    have hnk : ¬ n + (k' + 1) < k' + 1 := by omega
    simp only [hnk, ↓reduceIte]
    have e1 : 2 * n + (k' + 1) + (k' + 1) = 2 * (n + (k' + 1)) := by omega
    have e2 : 2 * n + k' + (k' + 2) = 2 * (n + (k' + 1)) := by omega
    have e3 : n + (k' + 1) - (k' + 1) = n := by omega
    have e4 : n + (k' + 1) + (k' + 1) = n + k' + (k' + 2) := by omega
    have e5 : n + (k' + 2) = (n + (k' + 1)) + 1 := by omega
    rw [e1, e2, e3, ← e4, e5]
    have hfac1 : ((n + (k' + 1)).factorial : ℝ) =
        ((n + k' : ℕ) + 1 : ℝ) * ((n + k').factorial : ℝ) := by
      have : n + (k' + 1) = (n + k') + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    have hfac2 : (((n + (k' + 1)) + 1).factorial : ℝ) =
        ((n + k' : ℕ) + 2 : ℝ) * ((n + (k' + 1)).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h0 : ((n + k').factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + k')).ne'
    have h1 : ((n + (k' + 1)).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (n + (k' + 1))).ne'
    have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have h3 : ((n + (k' + 1) + (k' + 1)).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (n + (k' + 1) + (k' + 1))).ne'
    have h4 : ((n + k' : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    have h5 : ((n + k' : ℕ) + 2 : ℝ) ≠ 0 := by positivity
    rw [hfac2, hfac1]
    field_simp
    ring
  simp_rw [hterm]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun n : Function.support _ => (n : ℕ) + (k' + 1)) ?_ ?_ ?_
  · intro a b hab
    dsimp at hab
    exact Subtype.ext (by omega)
  · intro m hm
    have hmk : ¬ m < k' + 1 := by
      intro hlt
      exact hm (by simp [besselDeltaTerm, hlt])
    refine ⟨⟨m - (k' + 1), ?_⟩, ?_⟩
    · intro hzero
      apply hm
      have : m - (k' + 1) + (k' + 1) = m := by omega
      simpa [this] using hzero
    · dsimp; omega
  · intro ⟨n, _⟩
    rfl

lemma besselDeltaTerm_nonneg (k : ℕ) (x : ℝ) (m : ℕ) : 0 ≤ besselDeltaTerm k x m := by
  unfold besselDeltaTerm
  split_ifs
  · exact le_rfl
  · have hpow : 0 ≤ (x / 2) ^ (2 * m) := by rw [pow_mul]; positivity
    positivity

lemma besselDeltaTerm_pos {k m : ℕ} (hkm : k ≤ m) {x : ℝ} (hx : 0 < x) :
    0 < besselDeltaTerm k x m := by
  unfold besselDeltaTerm
  have hlt : ¬ m < k := Nat.not_lt.mpr hkm
  simp only [hlt, ↓reduceIte]
  positivity

/-- Turán positivity: `Δ_k(x) = I_k(x)^2 - I_{k-1}(x) I_{k+1}(x) > 0` for all `k ≥ 1, x > 0`. -/
theorem besselDelta_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    0 < besselDelta k x := by
  rw [besselDelta_eq_tsum hk x]
  have h0 : 0 < besselDeltaTerm k x k := besselDeltaTerm_pos le_rfl hx
  have hle : besselDeltaTerm k x k ≤ ∑' m : ℕ, besselDeltaTerm k x m :=
    (besselDeltaTerm_summable k x).le_tsum k (fun m _ => besselDeltaTerm_nonneg k x m)
  exact lt_of_lt_of_le h0 hle

/-- Strict Turán monotonicity: `Δ_{k+1}(x) < Δ_k(x)` for all `k ≥ 1, x > 0`. -/
theorem besselDelta_strictAnti {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    besselDelta (k + 1) x < besselDelta k x := by
  rw [besselDelta_eq_tsum (by omega : 1 ≤ k + 1) x, besselDelta_eq_tsum hk x]
  refine (besselDeltaTerm_summable (k + 1) x).tsum_lt_tsum (i := k) ?_ ?_
    (besselDeltaTerm_summable k x)
  · intro m
    by_cases hm : m < k + 1
    · simp only [besselDeltaTerm, hm, ↓reduceIte]
      exact besselDeltaTerm_nonneg k x m
    · have hge : k + 1 ≤ m := Nat.le_of_not_lt hm
      have hnk : ¬ m < k := by omega
      unfold besselDeltaTerm
      simp only [hm, hnk, ↓reduceIte]
      have hden_le : (((m - k).factorial : ℝ) * ((m + k).factorial : ℝ)) ≤
          (((m - (k + 1)).factorial : ℝ) * ((m + (k + 1)).factorial : ℝ)) := by
        have h1 : m - k = (m - (k + 1)) + 1 := by omega
        have h2 : m + (k + 1) = (m + k) + 1 := by omega
        rw [h1, h2, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        have hlt_nat : ((m - (k + 1) : ℕ) : ℝ) + 1 ≤ (m : ℝ) + (k : ℝ) + 1 := by
          have : m - (k + 1) ≤ m + k := by omega
          have h1' : ((m - (k + 1) : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at h1'
          linarith
        have hp1 : (0 : ℝ) < ((m - (k + 1)).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        have hp2 : (0 : ℝ) < ((m + k).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        nlinarith [mul_pos hp1 hp2]
      have hpow : 0 ≤ (x / 2) ^ (2 * m) := by rw [pow_mul]; positivity
      have hden1 : 0 < (m.factorial : ℝ) * ((m + 1).factorial : ℝ) *
          ((m - k).factorial : ℝ) * ((m + k).factorial : ℝ) := by positivity
      have hden_full : (m.factorial : ℝ) * ((m + 1).factorial : ℝ) *
          ((m - k).factorial : ℝ) * ((m + k).factorial : ℝ) ≤
          (m.factorial : ℝ) * ((m + 1).factorial : ℝ) *
          ((m - (k + 1)).factorial : ℝ) * ((m + (k + 1)).factorial : ℝ) := by
        have hmp : 0 < (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hden1 hden_full) hpow
  · have hlt : k < k + 1 := Nat.lt_succ_self k
    have hzero : besselDeltaTerm (k + 1) x k = 0 := by simp [besselDeltaTerm, hlt]
    rw [hzero]
    exact besselDeltaTerm_pos le_rfl hx

/-- Modified Bessel ratio `R_k(x) = I_{k+1}(x) / I_k(x)`. -/
noncomputable def besselRatio (k : ℕ) (x : ℝ) : ℝ :=
  besselI (k + 1) x / besselI k x

lemma besselRatio_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < besselRatio k x :=
  div_pos (besselI_pos (k + 1) hx) (besselI_pos k hx)

/-- Strict monotonicity of the Bessel ratio: `R_{k+1}(x) < R_k(x)` for all `k ≥ 0, x > 0`. -/
theorem besselRatio_strictAnti (k : ℕ) {x : ℝ} (hx : 0 < x) :
    besselRatio (k + 1) x < besselRatio k x := by
  unfold besselRatio
  have h0 : 0 < besselI k x := besselI_pos k hx
  have h1 : 0 < besselI (k + 1) x := besselI_pos (k + 1) hx
  rw [div_lt_div_iff₀ h1 h0]
  have hd := besselDelta_pos (k := k + 1) (by omega) hx
  unfold besselDelta at hd
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub] at hd
  nlinarith

lemma besselRatio_recurrence {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    1 / besselRatio (k - 1) x - besselRatio k x = 2 * (k : ℝ) / x := by
  unfold besselRatio
  have hsub : k - 1 + 1 = k := by omega
  rw [hsub]
  have hkpos : 0 < besselI k x := besselI_pos k hx
  have hkmpos : 0 < besselI (k - 1) x := besselI_pos (k - 1) hx
  have hrec := besselI_recurrence hk hx
  field_simp [hkpos.ne', hkmpos.ne', hx.ne']
  have hmul : (besselI (k - 1) x - besselI (k + 1) x) * x = 2 * (k : ℝ) * besselI k x := by
    rw [hrec]; field_simp [hx.ne']
  linarith

lemma besselRatio_mul_lt_one {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    besselRatio (k - 1) x * besselRatio k x < 1 := by
  have hrec := besselRatio_recurrence hk hx
  have h1 : 0 < besselRatio (k - 1) x := besselRatio_pos (k - 1) hx
  have h2 : 0 < 2 * (k : ℝ) / x := by positivity
  have hlt : besselRatio k x < 1 / besselRatio (k - 1) x := by linarith
  rwa [lt_div_iff₀ h1, mul_comm] at hlt

lemma besselRatio_lt_one {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    besselRatio k x < 1 := by
  have hanti : besselRatio k x < besselRatio (k - 1) x := by
    have hsub : k - 1 + 1 = k := by omega
    simpa [hsub] using besselRatio_strictAnti (k - 1) hx
  have hmul := besselRatio_mul_lt_one hk hx
  have hpos := besselRatio_pos k hx
  nlinarith

/-- Wilson loop factor `ρ_W(k, x) = I_k'(x) / I_k(x) - 1 / x` for `k ≥ 1`. -/
noncomputable def besselLogDeriv (k : ℕ) (x : ℝ) : ℝ :=
  (besselI (k - 1) x + besselI (k + 1) x) / (2 * besselI k x) - 1 / x

lemma besselLogDeriv_eq_recurrence {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    besselLogDeriv k x = ((k : ℝ) - 1) / x + besselRatio k x := by
  unfold besselLogDeriv besselRatio
  have hkpos : 0 < besselI k x := besselI_pos k hx
  have hrec := besselI_recurrence hk hx
  have h1 : besselI (k - 1) x = besselI (k + 1) x + (2 * (k : ℝ) / x) * besselI k x := by linarith
  rw [h1]
  field_simp [hkpos.ne', hx.ne']
  ring

lemma besselLogDeriv_eq_weighted {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    besselLogDeriv k x =
      (((k : ℝ) + 1) * besselI (k + 1) x + ((k : ℝ) - 1) * besselI (k - 1) x) /
        (2 * (k : ℝ) * besselI k x) := by
  unfold besselLogDeriv
  have hkpos : 0 < besselI k x := besselI_pos k hx
  have hkn : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrec := besselI_recurrence hk hx
  have h1 : (besselI (k - 1) x - besselI (k + 1) x) * x = 2 * (k : ℝ) * besselI k x := by
    rw [hrec]; field_simp [hx.ne']
  field_simp [hkpos.ne', hkn.ne', hx.ne']
  nlinarith

lemma besselLogDeriv_diff_eq_ratio {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    besselLogDeriv (k + 1) x - besselLogDeriv k x =
      1 / x - (besselRatio k x - besselRatio (k + 1) x) := by
  rw [besselLogDeriv_eq_recurrence (by omega : 1 ≤ k + 1) hx,
    besselLogDeriv_eq_recurrence hk hx]
  push_cast
  ring

lemma besselLogDeriv_diff_eq_delta {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    besselLogDeriv (k + 1) x - besselLogDeriv k x =
      (besselDelta k x - besselDelta (k + 1) x) / (2 * besselI k x * besselI (k + 1) x) := by
  unfold besselLogDeriv besselDelta
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  have hk0 : 0 < besselI k x := besselI_pos k hx
  have hk1 : 0 < besselI (k + 1) x := besselI_pos (k + 1) hx
  field_simp [hk0.ne', hk1.ne']
  ring

/-- Strict monotonicity of `ρ_W(k, x) = I_k'(x)/I_k(x) - 1/x` in `k ≥ 1`. -/
theorem besselLogDeriv_strictMono {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    besselLogDeriv k x < besselLogDeriv (k + 1) x := by
  have hdiff := besselLogDeriv_diff_eq_delta hk hx
  have hpos : 0 < (besselDelta k x - besselDelta (k + 1) x) /
      (2 * besselI k x * besselI (k + 1) x) := by
    apply div_pos
    · linarith [besselDelta_strictAnti hk hx]
    · exact mul_pos (mul_pos (by norm_num) (besselI_pos k hx)) (besselI_pos (k + 1) hx)
  linarith

/-- Key Wilson Farkas strict inequality: `1/x - (R_k(x) - R_{k+1}(x)) > 0`. -/
lemma bessel_inv_sub_ratio_diff_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    0 < 1 / x - (besselRatio k x - besselRatio (k + 1) x) := by
  rw [← besselLogDeriv_diff_eq_ratio hk hx]
  linarith [besselLogDeriv_strictMono hk hx]

/-! ## Section 2: Cone `(A1)` & `(A2)`, Start State, and General Farkas Leg Lemma -/

/-- Half-line Dirichlet rung generator `P v k = (v (k+1) + v (k-1)) / 2` for `k ≥ 1`, `0` at `0`. -/
noncomputable def P_op (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (v (k + 2) + v k) / 2

/-- Commutator generator `K v k = (2k+1) v (k+1) - (2k-1) v (k-1)` for `k ≥ 1`, `0` at `0`. -/
noncomputable def K_op (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (2 * ((k + 1 : ℕ) : ℝ) + 1) * v (k + 2) - (2 * ((k + 1 : ℕ) : ℝ) - 1) * v k

lemma P_op_apply {v : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    P_op v k = (v (k + 1) + v (k - 1)) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [P_op]

lemma K_op_apply {v : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    K_op v k = (2 * (k : ℝ) + 1) * v (k + 1) - (2 * (k : ℝ) - 1) * v (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [K_op]

/-- `ℓ¹` summability on `ℕ`. -/
def IsL1 (v : ℕ → ℝ) : Prop := Summable (fun k : ℕ => |v k|)

/-- Weighted `ℓ¹(k)` summability on `ℕ`. -/
def IsL1k (v : ℕ → ℝ) : Prop := Summable (fun k : ℕ => (k : ℝ) * |v k|)

lemma IsL1k.isL1 {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1k v) : IsL1 v := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hv
  cases k with
  | zero => simp [hv0]
  | succ k =>
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact le_mul_of_one_le_left (abs_nonneg _) hk

lemma IsL1.summable {v : ℕ → ℝ} (hv : IsL1 v) : Summable v :=
  hv.of_abs

/-- Positive spin state with `v 0 = 0` and `ℓ¹(k)` decay. -/
def IsState (v : ℕ → ℝ) : Prop :=
  v 0 = 0 ∧ (∀ k : ℕ, 1 ≤ k → 0 < v k) ∧ IsL1k v

/-- Cone condition `(A1)`: `(P v)_k / v_k` is nondecreasing for `k ≥ 1`. -/
def SatisfiesA1 (v : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → P_op v k / v k ≤ P_op v (k + 1) / v (k + 1)

/-- Cone condition `(A2)`: `(K v)_k / v_k` is nonincreasing for `k ≥ 1`. -/
def SatisfiesA2 (v : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → K_op v (k + 1) / v (k + 1) ≤ K_op v k / v k

/-- Combined invariant cone `IsState ∧ SatisfiesA1 ∧ SatisfiesA2`. -/
def InCone (v : ℕ → ℝ) : Prop :=
  IsState v ∧ SatisfiesA1 v ∧ SatisfiesA2 v

lemma IsState.scale {v : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hv : IsState v) :
    IsState (fun k => c * v k) := by
  refine ⟨by simp [hv.1], fun k hk => mul_pos hc (hv.2.1 k hk), ?_⟩
  have : (fun k : ℕ => (k : ℝ) * |c * v k|) = fun k : ℕ => c * ((k : ℝ) * |v k|) := by
    ext k; rw [abs_mul, abs_of_pos hc]; ring
  rw [IsL1k, this]
  exact hv.2.2.mul_left c

lemma InCone.scale {v : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hv : InCone v) :
    InCone (fun k => c * v k) := by
  refine ⟨hv.1.scale hc, ?_, ?_⟩
  · intro k hk
    have hP1 : P_op (fun j => c * v j) k = c * P_op v k := by
      rw [P_op_apply hk, P_op_apply hk]; ring
    have hP2 : P_op (fun j => c * v j) (k + 1) = c * P_op v (k + 1) := by
      rw [P_op_apply (by omega), P_op_apply (by omega)]; ring
    rw [hP1, hP2, mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne']
    exact hv.2.1 k hk
  · intro k hk
    have hK1 : K_op (fun j => c * v j) k = c * K_op v k := by
      rw [K_op_apply hk, K_op_apply hk]; ring
    have hK2 : K_op (fun j => c * v j) (k + 1) = c * K_op v (k + 1) := by
      rw [K_op_apply (by omega), K_op_apply (by omega)]; ring
    rw [hK1, hK2, mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne']
    exact hv.2.2 k hk

/-! ### Start state `v_start b k = k * I_k(b)` -/

/-- Bottom/top rung start state `v_k = k * I_k(b)` (proportional to `e^{bP} e_1`). -/
noncomputable def v_start (b : ℝ) (k : ℕ) : ℝ := (k : ℝ) * besselI k b

private lemma nat_sq_le_four_mul_two_pow (k : ℕ) : (k : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k =>
      cases k with
      | zero => norm_num
      | succ k =>
        cases k with
        | zero => norm_num
        | succ k =>
          have hstep : (((k + 3) + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
          have hpow : 4 * (2 : ℝ) ^ (k + 4) = 2 * (4 * (2 : ℝ) ^ (k + 3)) := by
            rw [pow_succ]; ring
          rw [hpow]
          linarith

lemma v_start_isState {b : ℝ} (hb : 0 < b) : IsState (v_start b) := by
  refine ⟨by simp [v_start], fun k hk => mul_pos (by exact_mod_cast hk) (besselI_pos k hb), ?_⟩
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((Real.summable_pow_div_factorial b).mul_left (4 * Real.exp ((b / 2) ^ 2)))
  unfold v_start
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (besselI_nonneg k hb.le)]
  have h1 := besselI_le k hb.le
  have h2 := nat_sq_le_four_mul_two_pow k
  have h3 : (k : ℝ) * ((k : ℝ) * besselI k b) = (k : ℝ) ^ 2 * besselI k b := by ring
  rw [h3]
  calc
    (k : ℝ) ^ 2 * besselI k b
        ≤ (4 * (2 : ℝ) ^ k) * (((b / 2) ^ k / (k.factorial : ℝ)) * Real.exp ((b / 2) ^ 2)) := by
          exact mul_le_mul h2 h1 (besselI_nonneg k hb.le) (by positivity)
    _ = 4 * Real.exp ((b / 2) ^ 2) * (b ^ k / (k.factorial : ℝ)) := by
          have hpow : (2 : ℝ) ^ k * (b / 2) ^ k = b ^ k := by
            rw [← mul_pow]; ring_nf
          calc
            4 * (2 : ℝ) ^ k * ((b / 2) ^ k / (k.factorial : ℝ) * Real.exp ((b / 2) ^ 2))
                = 4 * Real.exp ((b / 2) ^ 2) * (((2 : ℝ) ^ k * (b / 2) ^ k) / (k.factorial : ℝ)) := by
                  ring
            _ = 4 * Real.exp ((b / 2) ^ 2) * (b ^ k / (k.factorial : ℝ)) := by rw [hpow]

lemma v_start_P_div {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    P_op (v_start b) k / v_start b k = besselLogDeriv k b := by
  rw [P_op_apply hk, besselLogDeriv_eq_weighted hk hb]
  unfold v_start
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
  have hadd : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hsub, hadd]
  ring

lemma v_start_K_div {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    K_op (v_start b) k / v_start b k =
      -(4 * (k : ℝ) ^ 2 + 2) / b + 6 * ((k : ℝ) / b + besselRatio k b) := by
  rw [K_op_apply hk]
  unfold v_start besselRatio
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
  have hadd : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hsub, hadd]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hIpos : 0 < besselI k b := besselI_pos k hb
  have hrec := besselI_recurrence hk hb
  have hIm : besselI (k - 1) b = besselI (k + 1) b + (2 * (k : ℝ) / b) * besselI k b := by linarith
  rw [hIm]
  field_simp [hkpos.ne', hIpos.ne', hb.ne']
  ring

/-- The start state `v_start b k = k I_k(b)` lies in the invariant cone `(A1)+(A2)` for all `b > 0`. -/
theorem start_state_A1_A2 {b : ℝ} (hb : 0 < b) : InCone (v_start b) := by
  refine ⟨v_start_isState hb, ?_, ?_⟩
  · intro k hk
    rw [v_start_P_div hb hk, v_start_P_div hb (by omega)]
    exact (besselLogDeriv_strictMono hk hb).le
  · intro k hk
    rw [v_start_K_div hb hk, v_start_K_div hb (by omega)]
    have hanti := besselRatio_strictAnti k hb
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiff :
        (-(4 * ((k + 1 : ℕ) : ℝ) ^ 2 + 2) / b + 6 * (((k + 1 : ℕ) : ℝ) / b + besselRatio (k + 1) b)) -
        (-(4 * (k : ℝ) ^ 2 + 2) / b + 6 * ((k : ℝ) / b + besselRatio k b)) =
        -(8 * (k : ℝ) - 2) / b + 6 * (besselRatio (k + 1) b - besselRatio k b) := by
      push_cast; ring
    have hneg1 : -(8 * (k : ℝ) - 2) / b < 0 := by
      rw [div_lt_iff₀ hb]
      linarith
    have hneg2 : 6 * (besselRatio (k + 1) b - besselRatio k b) < 0 := by linarith
    linarith

/-! ### General Farkas Leg Preservation Lemma (`gen_leg_A1`, `gen_leg_A2`) -/

private lemma cone_star {n r r' q t : ℝ} (hn : 2 ≤ n)
    (h1 : r + q ≤ r' + t) (h2 : (n + 2) * r' + (n - 2) * q ≤ n * t + n * r) :
    r + n * q ≤ (n + 1) * t := by
  have hmul : (n + 2) * (r + q) ≤ (n + 2) * (r' + t) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

/-- General Farkas Leg Lemma for `(A1)`. -/
theorem gen_leg_A1 {n r r' q t α β γ : ℝ} (hn : 2 ≤ n)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hα : 1 ≤ α) (_hγ : 1 ≤ γ)
    (hC1a : (n + 1) * α - n ≤ β) (hC1c : (n + 1) * γ - 1 ≤ n * β)
    (h1 : r + q ≤ r' + t) (h2 : (n + 2) * r' + (n - 2) * q ≤ n * t + n * r) :
    α * r + γ * q ≤ r' + β * t := by
  have hstar := cone_star hn h1 h2
  set c : ℝ := max (α - 1) ((γ - 1) / n) with hc_def
  have hn_pos : 0 < n := by linarith
  have hc0 : 0 ≤ c := le_trans (by linarith) (le_max_left _ _)
  have hcα : α ≤ 1 + c := by
    have : α - 1 ≤ c := le_max_left _ _
    linarith
  have hcγ : γ ≤ 1 + n * c := by
    have hle : (γ - 1) / n ≤ c := le_max_right _ _
    have hmul : γ - 1 ≤ n * c := (div_le_iff₀ hn_pos).mp hle |>.trans_eq (mul_comm c n)
    linarith
  have hcβ : 1 + (n + 1) * c ≤ β := by
    rcases max_cases (α - 1) ((γ - 1) / n) with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rw [hc_def, hEq]; linarith
    · rw [hc_def, hEq]
      have hmul : n * (1 + (n + 1) * ((γ - 1) / n)) ≤ n * β := by
        have hsimp : n * (1 + (n + 1) * ((γ - 1) / n)) = (n + 1) * γ - 1 := by
          field_simp [hn_pos.ne']
          ring
        rw [hsimp]
        exact hC1c
      exact le_of_mul_le_mul_left hmul hn_pos
  have hcomb : (1 + c) * r + (1 + n * c) * q ≤ r' + (1 + (n + 1) * c) * t := by
    nlinarith [mul_le_mul_of_nonneg_left hstar hc0]
  have hleft : α * r + γ * q ≤ (1 + c) * r + (1 + n * c) * q := by
    nlinarith
  have hright : r' + (1 + (n + 1) * c) * t ≤ r' + β * t := by
    nlinarith
  linarith

/-- General Farkas Leg Lemma for `(A2)`. -/
theorem gen_leg_A2 {n r r' q t α β γ : ℝ} (hn : 2 ≤ n)
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hα : 1 ≤ α) (hγ : 1 ≤ γ)
    (hC1c : (n + 1) * γ - 1 ≤ n * β)
    (h1 : r + q ≤ r' + t) (h2 : (n + 2) * r' + (n - 2) * q ≤ n * t + n * r) :
    (n + 2) * r' + (n - 2) * γ * q ≤ n * β * t + n * α * r := by
  have hstar := cone_star hn h1 h2
  have hn_pos : 0 < n := by linarith
  set c' : ℝ := (n - 2) * (γ - 1) / n
  have hc'0 : 0 ≤ c' := by
    apply div_nonneg
    · exact mul_nonneg (by linarith) (by linarith)
    · linarith
  have hmul_star : c' * r + c' * n * q ≤ c' * (n + 1) * t := by
    have := mul_le_mul_of_nonneg_left hstar hc'0
    linarith
  have hc'n : c' * n = (n - 2) * (γ - 1) := by
    dsimp only [c']
    field_simp [hn_pos.ne']
  have hcoeff_t : n + c' * (n + 1) ≤ n * β := by
    have hmul_n : n * (n + c' * (n + 1)) ≤ n * (n * β) := by
      have hsimp : n * (n + c' * (n + 1)) = (n - 2) * (n + 1) * γ + (n + 2) := by
        dsimp only [c']
        field_simp [hn_pos.ne']
        ring
      have hgap : (n - 2) * (n + 1) * γ + (n + 2) ≤ n * ((n + 1) * γ - 1) := by
        nlinarith
      have hC1c_mul : n * ((n + 1) * γ - 1) ≤ n * (n * β) :=
        mul_le_mul_of_nonneg_left hC1c hn_pos.le
      linarith
    exact le_of_mul_le_mul_left hmul_n hn_pos
  have hcr_nn : 0 ≤ c' * r := mul_nonneg hc'0 hr
  have hnr_le : n * r ≤ n * α * r := by
    have h1 : (n * r) * 1 ≤ (n * r) * α := mul_le_mul_of_nonneg_left hα (mul_nonneg hn_pos.le hr)
    linarith
  have hnt_le : (n + c' * (n + 1)) * t ≤ n * β * t := by nlinarith
  rw [hc'n] at hmul_star
  linarith

/-- Admissibility condition for a multiplicative vertical leg weight `w : ℕ → ℝ`
to preserve `InCone = IsState ∧ SatisfiesA1 ∧ SatisfiesA2`. -/
def LegAdmissible (w : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → 0 < w k) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, 1 ≤ k → w k ≤ M) ∧
  (∀ k : ℕ, 1 ≤ k →
    let a : ℕ → ℝ := fun j => w (j + 1) / w j
    let n : ℝ := 2 * (k : ℝ) + 1
    let α : ℝ := a k / a (k + 1)
    let β : ℝ := 1 / (a k * a (k + 1))
    let γ : ℝ := if k = 1 then 1 else 1 / (a (k - 1) * a (k + 1))
    1 ≤ α ∧ 1 ≤ γ ∧ (n + 1) * α - n ≤ β ∧ (n + 1) * γ - 1 ≤ n * β)

/-- Any `LegAdmissible` vertical weight preserves `InCone` (positivity, `ℓ¹(k)`, `(A1)`, `(A2)`). -/
theorem leg_preserves_cone {w v : ℕ → ℝ} (hw : LegAdmissible w) (hv : InCone v) :
    InCone (fun k => w k * v k) := by
  rcases hw with ⟨hw_pos, ⟨M, hM0, hw_le⟩, hw_farkas⟩
  rcases hv with ⟨⟨hv0, hv_pos, hv_l1k⟩, hA1, hA2⟩
  refine ⟨⟨by simp [hv0], fun k hk => mul_pos (hw_pos k hk) (hv_pos k hk), ?_⟩, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hv_l1k.mul_left M)
    cases k with
    | zero => simp [hv0]
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_pos k
      rw [abs_mul, abs_of_pos (hw_pos (k + 1) hk)]
      have h1 : w (k + 1) ≤ M := hw_le (k + 1) hk
      have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * |v (k + 1)| := by positivity
      calc
        ((k + 1 : ℕ) : ℝ) * (w (k + 1) * |v (k + 1)|)
            = w (k + 1) * (((k + 1 : ℕ) : ℝ) * |v (k + 1)|) := by ring
        _ ≤ M * (((k + 1 : ℕ) : ℝ) * |v (k + 1)|) := mul_le_mul_of_nonneg_right h1 hnn
  · -- Preserve (A1)
    intro k hk
    have hfk := hw_farkas k hk
    dsimp only at hfk
    rcases hfk with ⟨hα, hγ, hC1a, hC1c⟩
    set a : ℕ → ℝ := fun j => w (j + 1) / w j
    set n : ℝ := 2 * (k : ℝ) + 1
    set r : ℝ := v (k + 1) / v k
    set r' : ℝ := v (k + 2) / v (k + 1)
    set t : ℝ := v k / v (k + 1)
    set q : ℝ := v (k - 1) / v k
    have hvk : 0 < v k := hv_pos k hk
    have hvk1 : 0 < v (k + 1) := hv_pos (k + 1) (by omega)
    have hwk : 0 < w k := hw_pos k hk
    have hwk1 : 0 < w (k + 1) := hw_pos (k + 1) (by omega)
    have hwk2 : 0 < w (k + 2) := hw_pos (k + 2) (by omega)
    have hak : 0 < a k := div_pos hwk1 hwk
    have hak1 : 0 < a (k + 1) := div_pos hwk2 hwk1
    have hr : 0 ≤ r := div_nonneg hvk1.le hvk.le
    have ht : 0 ≤ t := div_nonneg hvk.le hvk1.le
    have hq : 0 ≤ q := by
      by_cases hk1 : k = 1
      · simp [q, hk1, hv0]
      · exact div_nonneg (hv_pos (k - 1) (by omega)).le hvk.le
    have h1 : r + q ≤ r' + t := by
      have ha1 := hA1 k hk
      rw [P_op_apply hk, P_op_apply (by omega : 1 ≤ k + 1)] at ha1
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at ha1
      have e1 : (v (k + 1) + v (k - 1)) / 2 / v k = (r + q) / 2 := by
        dsimp only [r, q]; ring
      have e2 : (v (k + 2) + v k) / 2 / v (k + 1) = (r' + t) / 2 := by
        dsimp only [r', t]; ring
      linarith
    have h2 : (n + 2) * r' + (n - 2) * q ≤ n * t + n * r := by
      have ha2 := hA2 k hk
      rw [K_op_apply hk, K_op_apply (by omega : 1 ≤ k + 1)] at ha2
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at ha2
      have e1 : ((2 * (k : ℝ) + 1) * v (k + 1) - (2 * (k : ℝ) - 1) * v (k - 1)) / v k =
          n * r - (n - 2) * q := by
        dsimp only [n, r, q]; ring
      have e2 : ((2 * ((k + 1 : ℕ) : ℝ) + 1) * v (k + 2) - (2 * ((k + 1 : ℕ) : ℝ) - 1) * v k) /
          v (k + 1) = (n + 2) * r' - n * t := by
        dsimp only [n, r', t]; push_cast; ring
      linarith
    have hn : 2 ≤ n := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp only [n]; linarith
    have hres := gen_leg_A1 hn hr hq ht hα hγ hC1a hC1c h1 h2
    have hmul : a (k + 1) * ((a k / a (k + 1)) * r +
        (if k = 1 then 1 else 1 / (a (k - 1) * a (k + 1))) * q) ≤
        a (k + 1) * (r' + (1 / (a k * a (k + 1))) * t) :=
      mul_le_mul_of_nonneg_left hres hak1.le
    rw [P_op_apply hk, P_op_apply (by omega : 1 ≤ k + 1)]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have hL : (w (k + 1) * v (k + 1) + w (k - 1) * v (k - 1)) / 2 / (w k * v k) =
        (a (k + 1) * ((a k / a (k + 1)) * r +
          (if k = 1 then 1 else 1 / (a (k - 1) * a (k + 1))) * q)) / 2 := by
      by_cases hk1 : k = 1
      · subst hk1
        simp only [↓reduceIte, Nat.sub_self, hv0, mul_zero, add_zero, q, zero_div]
        dsimp only [a, r]
        field_simp [hwk.ne', hwk1.ne', hwk2.ne', hvk.ne']
      · have hwkm : 0 < w (k - 1) := hw_pos (k - 1) (by omega)
        have hkm1 : k - 1 + 1 = k := by omega
        simp only [hk1, ↓reduceIte]
        dsimp only [a, r, q]
        rw [hkm1]
        field_simp [hwk.ne', hwk1.ne', hwk2.ne', hwkm.ne', hvk.ne']
    have hR : (w (k + 2) * v (k + 2) + w k * v k) / 2 / (w (k + 1) * v (k + 1)) =
        (a (k + 1) * (r' + (1 / (a k * a (k + 1))) * t)) / 2 := by
      dsimp only [a, r', t]
      field_simp [hwk.ne', hwk1.ne', hwk2.ne', hvk1.ne']
    rw [hL, hR]
    linarith
  · -- Preserve (A2)
    intro k hk
    have hfk := hw_farkas k hk
    dsimp only at hfk
    rcases hfk with ⟨hα, hγ, _, hC1c⟩
    set a : ℕ → ℝ := fun j => w (j + 1) / w j
    set n : ℝ := 2 * (k : ℝ) + 1
    set r : ℝ := v (k + 1) / v k
    set r' : ℝ := v (k + 2) / v (k + 1)
    set t : ℝ := v k / v (k + 1)
    set q : ℝ := v (k - 1) / v k
    have hvk : 0 < v k := hv_pos k hk
    have hvk1 : 0 < v (k + 1) := hv_pos (k + 1) (by omega)
    have hwk : 0 < w k := hw_pos k hk
    have hwk1 : 0 < w (k + 1) := hw_pos (k + 1) (by omega)
    have hwk2 : 0 < w (k + 2) := hw_pos (k + 2) (by omega)
    have hak1 : 0 < a (k + 1) := div_pos hwk2 hwk1
    have hr : 0 ≤ r := div_nonneg hvk1.le hvk.le
    have ht : 0 ≤ t := div_nonneg hvk.le hvk1.le
    have h1 : r + q ≤ r' + t := by
      have ha1 := hA1 k hk
      rw [P_op_apply hk, P_op_apply (by omega : 1 ≤ k + 1)] at ha1
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at ha1
      have e1 : (v (k + 1) + v (k - 1)) / 2 / v k = (r + q) / 2 := by
        dsimp only [r, q]; ring
      have e2 : (v (k + 2) + v k) / 2 / v (k + 1) = (r' + t) / 2 := by
        dsimp only [r', t]; ring
      linarith
    have h2 : (n + 2) * r' + (n - 2) * q ≤ n * t + n * r := by
      have ha2 := hA2 k hk
      rw [K_op_apply hk, K_op_apply (by omega : 1 ≤ k + 1)] at ha2
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at ha2
      have e1 : ((2 * (k : ℝ) + 1) * v (k + 1) - (2 * (k : ℝ) - 1) * v (k - 1)) / v k =
          n * r - (n - 2) * q := by
        dsimp only [n, r, q]; ring
      have e2 : ((2 * ((k + 1 : ℕ) : ℝ) + 1) * v (k + 2) - (2 * ((k + 1 : ℕ) : ℝ) - 1) * v k) /
          v (k + 1) = (n + 2) * r' - n * t := by
        dsimp only [n, r', t]; push_cast; ring
      linarith
    have hn : 2 ≤ n := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp only [n]; linarith
    have hres := gen_leg_A2 hn hr ht hα hγ hC1c h1 h2
    have hmul := mul_le_mul_of_nonneg_left hres hak1.le
    rw [K_op_apply hk, K_op_apply (by omega : 1 ≤ k + 1)]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have hK_k : ((2 * (k : ℝ) + 1) * (w (k + 1) * v (k + 1)) -
        (2 * (k : ℝ) - 1) * (w (k - 1) * v (k - 1))) / (w k * v k) =
        a (k + 1) * (n * (a k / a (k + 1)) * r -
          (n - 2) * (if k = 1 then 1 else 1 / (a (k - 1) * a (k + 1))) * q) := by
      by_cases hk1 : k = 1
      · subst hk1
        simp only [↓reduceIte, Nat.sub_self, hv0, mul_zero, sub_zero, q, zero_div]
        dsimp only [a, n, r]
        field_simp [hwk.ne', hwk1.ne', hwk2.ne', hvk.ne']
      · have hwkm : 0 < w (k - 1) := hw_pos (k - 1) (by omega)
        have hkm1 : k - 1 + 1 = k := by omega
        simp only [hk1, ↓reduceIte]
        dsimp only [a, n, r, q]
        rw [hkm1]
        field_simp [hwk.ne', hwk1.ne', hwk2.ne', hwkm.ne', hvk.ne']
        ring
    have hK_k1 : ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (w (k + 2) * v (k + 2)) -
        (2 * ((k + 1 : ℕ) : ℝ) - 1) * (w k * v k)) / (w (k + 1) * v (k + 1)) =
        a (k + 1) * ((n + 2) * r' - n * (1 / (a k * a (k + 1))) * t) := by
      dsimp only [a, n, r', t]
      push_cast
      field_simp [hwk.ne', hwk1.ne', hwk2.ne', hvk1.ne']
      ring
    rw [hK_k, hK_k1]
    change a (k + 1) * ((n + 2) * r' - n * (1 / (a k * a (k + 1))) * t) ≤
        a (k + 1) * (n * (a k / a (k + 1)) * r -
          (n - 2) * (if k = 1 then 1 else 1 / (a (k - 1) * a (k + 1))) * q)
    dsimp only [a] at hmul ⊢
    linarith

private lemma geom_sum_ge_nat {u : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    (m : ℝ) ≤ ∑ i ∈ Finset.range m, u ^ i := by
  have : ∑ _i ∈ Finset.range m, (1 : ℝ) ≤ ∑ i ∈ Finset.range m, u ^ i :=
    Finset.sum_le_sum fun i _ => one_le_pow₀ hu
  simpa using this

private lemma geom_sum_le_nat {u : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    (∑ i ∈ Finset.range m, u ^ i) ≤ (m : ℝ) * u ^ m := by
  have : (∑ i ∈ Finset.range m, u ^ i) ≤ ∑ _i ∈ Finset.range m, u ^ m :=
    Finset.sum_le_sum fun i hi => pow_le_pow_right₀ hu (Finset.mem_range.mp hi).le
  simpa using this

/-- Heat-kernel vertical link weight `w_k = exp(-c k^2)` (`c ≥ 0`) is `LegAdmissible`. -/
theorem heat_kernel_leg_admissible {c : ℝ} (hc : 0 ≤ c) :
    LegAdmissible (fun k : ℕ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  refine ⟨fun k _ => Real.exp_pos _, ⟨1, zero_le_one, fun k _ => ?_⟩, ?_⟩
  · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (k : ℝ)])
  · intro k hk
    dsimp only
    set u : ℝ := Real.exp (2 * c)
    have hu : 1 ≤ u := Real.one_le_exp (by linarith)
    have ha_eq : ∀ j : ℕ,
        Real.exp (-c * ((j + 1 : ℕ) : ℝ) ^ 2) / Real.exp (-c * (j : ℝ) ^ 2) =
          Real.exp (-c * (2 * (j : ℝ) + 1)) := by
      intro j
      rw [← Real.exp_sub]
      congr 1
      push_cast
      ring
    have hα_eq : (Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) / Real.exp (-c * (k : ℝ) ^ 2)) /
        (Real.exp (-c * ((k + 1 + 1 : ℕ) : ℝ) ^ 2) / Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)) = u := by
      rw [ha_eq k, ha_eq (k + 1), ← Real.exp_sub]
      dsimp only [u]
      congr 1
      push_cast
      ring
    have hβ_eq : 1 / ((Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) / Real.exp (-c * (k : ℝ) ^ 2)) *
        (Real.exp (-c * ((k + 1 + 1 : ℕ) : ℝ) ^ 2) / Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2))) =
        u ^ (2 * k + 2) := by
      rw [ha_eq k, ha_eq (k + 1), ← Real.exp_add, one_div, ← Real.exp_neg]
      dsimp only [u]
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hα_eq, hβ_eq]
    have hC1a : (2 * (k : ℝ) + 1 + 1) * u - (2 * (k : ℝ) + 1) ≤ u ^ (2 * k + 2) := by
      have hS := geom_sum_ge_nat hu (2 * k + 2)
      have hmul : (u - 1) * ∑ i ∈ Finset.range (2 * k + 2), u ^ i = u ^ (2 * k + 2) - 1 := by
        rw [mul_comm]; exact geom_sum_mul u (2 * k + 2)
      have hge : (u - 1) * ((2 * k + 2 : ℕ) : ℝ) ≤ u ^ (2 * k + 2) - 1 := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hS (by linarith)
      push_cast at hge
      linarith
    refine ⟨hu, ?_, hC1a, ?_⟩
    · split_ifs with hk1
      · exact le_rfl
      · have hγ_eq : 1 / ((Real.exp (-c * ((k - 1 + 1 : ℕ) : ℝ) ^ 2) /
            Real.exp (-c * ((k - 1 : ℕ) : ℝ) ^ 2)) *
            (Real.exp (-c * ((k + 1 + 1 : ℕ) : ℝ) ^ 2) /
              Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2))) = u ^ (2 * k + 1) := by
          rw [ha_eq (k - 1), ha_eq (k + 1), ← Real.exp_add, one_div, ← Real.exp_neg]
          dsimp only [u]
          rw [← Real.exp_natCast_mul]
          congr 1
          have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
          push_cast
          rw [hsub]
          ring
        rw [hγ_eq]
        exact one_le_pow₀ hu
    · split_ifs with hk1
      · subst hk1
        have : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ hu
        norm_num
        linarith
      · have hγ_eq : 1 / ((Real.exp (-c * ((k - 1 + 1 : ℕ) : ℝ) ^ 2) /
            Real.exp (-c * ((k - 1 : ℕ) : ℝ) ^ 2)) *
            (Real.exp (-c * ((k + 1 + 1 : ℕ) : ℝ) ^ 2) /
              Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2))) = u ^ (2 * k + 1) := by
          rw [ha_eq (k - 1), ha_eq (k + 1), ← Real.exp_add, one_div, ← Real.exp_neg]
          dsimp only [u]
          rw [← Real.exp_natCast_mul]
          congr 1
          have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
          push_cast
          rw [hsub]
          ring
        rw [hγ_eq]
        have hS := geom_sum_le_nat hu (2 * k + 1)
        have hmul : (u - 1) * ∑ i ∈ Finset.range (2 * k + 1), u ^ i = u ^ (2 * k + 1) - 1 := by
          rw [mul_comm]; exact geom_sum_mul u (2 * k + 1)
        have hle : u ^ (2 * k + 1) - 1 ≤ (u - 1) * (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k + 1)) := by
          rw [← hmul]
          exact mul_le_mul_of_nonneg_left hS (by linarith)
        have hpow : u ^ (2 * k + 2) = u * u ^ (2 * k + 1) := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]
        push_cast at hle
        linarith

/-- Heat-kernel vertical link preserves `(A1)` and `(A2)`. -/
theorem heat_kernel_leg_preserves_A1_A2 {c : ℝ} (hc : 0 ≤ c) {v : ℕ → ℝ} (hv : InCone v) :
    InCone (fun k => Real.exp (-c * (k : ℝ) ^ 2) * v k) :=
  leg_preserves_cone (heat_kernel_leg_admissible hc) hv

/-- Single Wilson vertical link weight `w_k = I_k(x)` (`x > 0`) is `LegAdmissible`. -/
theorem wilson_leg_admissible {x : ℝ} (hx : 0 < x) :
    LegAdmissible (fun k : ℕ => besselI k x) := by
  refine ⟨fun k _ => besselI_pos k hx,
    ⟨Real.exp (x / 2) * Real.exp ((x / 2) ^ 2), by positivity,
      fun k _ => besselI_le_exp k hx.le⟩, ?_⟩
  intro k hk
  dsimp only
  have hR_def : ∀ j : ℕ, besselI (j + 1) x / besselI j x = besselRatio j x := fun _ => rfl
  simp_rw [hR_def]
  have hRk : 0 < besselRatio k x := besselRatio_pos k hx
  have hRk1 : 0 < besselRatio (k + 1) x := besselRatio_pos (k + 1) hx
  have hanti : besselRatio (k + 1) x < besselRatio k x := besselRatio_strictAnti k hx
  have hkey : 0 < 1 / x - (besselRatio k x - besselRatio (k + 1) x) :=
    bessel_inv_sub_ratio_diff_pos hk hx
  have hrec_k1 : 1 / besselRatio k x - besselRatio (k + 1) x = 2 * ((k : ℝ) + 1) / x := by
    have h := besselRatio_recurrence (k := k + 1) (by omega) hx
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at h
    push_cast at h
    exact h
  have hα : 1 ≤ besselRatio k x / besselRatio (k + 1) x := (one_le_div hRk1).mpr hanti.le
  have hC1a : (2 * (k : ℝ) + 1 + 1) * (besselRatio k x / besselRatio (k + 1) x) -
      (2 * (k : ℝ) + 1) ≤ 1 / (besselRatio k x * besselRatio (k + 1) x) := by
    have hdiff :
        1 / (besselRatio k x * besselRatio (k + 1) x) -
          ((2 * (k : ℝ) + 1 + 1) * (besselRatio k x / besselRatio (k + 1) x) -
            (2 * (k : ℝ) + 1)) =
        ((2 * (k : ℝ) + 2) / besselRatio (k + 1) x) *
          (1 / x - (besselRatio k x - besselRatio (k + 1) x)) := by
      have hinv : 1 / besselRatio k x = besselRatio (k + 1) x + 2 * ((k : ℝ) + 1) / x := by
        linarith
      have h1 : 1 / (besselRatio k x * besselRatio (k + 1) x) =
          (1 / besselRatio k x) / besselRatio (k + 1) x := by
        field_simp [hRk.ne', hRk1.ne']
      rw [h1, hinv]
      field_simp [hRk1.ne', hx.ne']
      ring
    have hpos : 0 < ((2 * (k : ℝ) + 2) / besselRatio (k + 1) x) *
        (1 / x - (besselRatio k x - besselRatio (k + 1) x)) :=
      mul_pos (div_pos (by positivity) hRk1) hkey
    linarith
  refine ⟨hα, ?_, hC1a, ?_⟩
  · split_ifs with hk1
    · exact le_rfl
    · have hRkm : 0 < besselRatio (k - 1) x := besselRatio_pos (k - 1) hx
      have hmul_lt : besselRatio (k - 1) x * besselRatio (k + 1) x < 1 := by
        have h1 := besselRatio_mul_lt_one hk hx
        have h2 : besselRatio (k - 1) x * besselRatio (k + 1) x <
            besselRatio (k - 1) x * besselRatio k x :=
          mul_lt_mul_of_pos_left hanti hRkm
        linarith
      exact (one_le_div (mul_pos hRkm hRk1)).mpr hmul_lt.le
  · split_ifs with hk1
    · subst hk1
      have hR1_lt : besselRatio 1 x < 1 := besselRatio_lt_one (by omega) hx
      have hR2_lt : besselRatio 2 x < 1 := besselRatio_lt_one (by omega) hx
      have hprod : besselRatio 1 x * besselRatio 2 x < 1 := by
        nlinarith [besselRatio_pos 1 hx, besselRatio_pos 2 hx]
      have hβ1 : 1 ≤ 1 / (besselRatio 1 x * besselRatio (1 + 1) x) :=
        (one_le_div (mul_pos (besselRatio_pos 1 hx) (besselRatio_pos 2 hx))).mpr hprod.le
      push_cast
      linarith
    · have hRkm : 0 < besselRatio (k - 1) x := besselRatio_pos (k - 1) hx
      have hrec_k : 1 / besselRatio (k - 1) x - besselRatio k x = 2 * (k : ℝ) / x :=
        besselRatio_recurrence hk hx
      have hdiff :
          (2 * (k : ℝ) + 1) * (1 / (besselRatio k x * besselRatio (k + 1) x)) -
            ((2 * (k : ℝ) + 1 + 1) * (1 / (besselRatio (k - 1) x * besselRatio (k + 1) x)) - 1) =
          ((2 * (k : ℝ) + 2) / besselRatio (k + 1) x) *
            (1 / x - (besselRatio k x - besselRatio (k + 1) x)) := by
        have hinv1 : 1 / besselRatio k x = besselRatio (k + 1) x + 2 * ((k : ℝ) + 1) / x := by
          linarith
        have hinv2 : 1 / besselRatio (k - 1) x = besselRatio k x + 2 * (k : ℝ) / x := by
          linarith
        have e1 : 1 / (besselRatio k x * besselRatio (k + 1) x) =
            (1 / besselRatio k x) / besselRatio (k + 1) x := by
          field_simp [hRk.ne', hRk1.ne']
        have e2 : 1 / (besselRatio (k - 1) x * besselRatio (k + 1) x) =
            (1 / besselRatio (k - 1) x) / besselRatio (k + 1) x := by
          field_simp [hRkm.ne', hRk1.ne']
        rw [e1, e2, hinv1, hinv2]
        field_simp [hRk1.ne', hx.ne']
        ring
      have hpos : 0 < ((2 * (k : ℝ) + 2) / besselRatio (k + 1) x) *
          (1 / x - (besselRatio k x - besselRatio (k + 1) x)) :=
        mul_pos (div_pos (by positivity) hRk1) hkey
      linarith

/-- Single Wilson vertical link preserves `(A1)` and `(A2)`. -/
theorem wilson_single_link_preserves_A1_A2 {x : ℝ} (hx : 0 < x) {v : ℕ → ℝ} (hv : InCone v) :
    InCone (fun k => besselI k x * v k) :=
  leg_preserves_cone (wilson_leg_admissible hx) hv

/-- Any finite list of `LegAdmissible` weights preserves `InCone`. -/
theorem leg_list_preserves_cone :
    ∀ (ws : List (ℕ → ℝ)), (∀ w ∈ ws, LegAdmissible w) →
      ∀ {v : ℕ → ℝ}, InCone v → InCone (fun k => (ws.map (fun w => w k)).prod * v k)
  | [], _, _, hv => by simpa using hv
  | w :: ws, hws, v, hv => by
    have hw : LegAdmissible w := hws w (List.mem_cons_self ..)
    have hrest : ∀ u ∈ ws, LegAdmissible u := fun u hu => hws u (List.mem_cons_of_mem w hu)
    have ih := leg_list_preserves_cone ws hrest hv
    have hstep := leg_preserves_cone hw ih
    simpa [mul_assoc] using hstep

/-- Any finite product of inhomogeneous Wilson links `∏_{i} I_k(x_i)` preserves `(A1)` and `(A2)`. -/
theorem wilson_inhomog_product_preserves_A1_A2 {xs : List ℝ} (hxs : ∀ x ∈ xs, 0 < x)
    {v : ℕ → ℝ} (hv : InCone v) :
    InCone (fun k => (xs.map (fun x => besselI k x)).prod * v k) := by
  have h := leg_list_preserves_cone (xs.map (fun x k => besselI k x)) ?_ hv
  · simpa [List.map_map, Function.comp_def] using h
  · intro w hw
    rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩
    exact wilson_leg_admissible (hxs x hx)

/-! ### Unified Link Type (Heat-Kernel and Wilson) & Loop Factor `ρ` -/

/-- A vertical link weight in the column: either heat-kernel (`exp(-c k^2)`) or Wilson (`I_k(v)`). -/
inductive LinkType where
  | heatKernel (c : ℝ) (hc : 0 ≤ c)
  | wilson (v : ℝ) (hv : 0 < v)

/-- Spin-basis convolution weight of a single vertical link. -/
noncomputable def linkWeight : LinkType → ℕ → ℝ
  | LinkType.heatKernel c _ => fun k => Real.exp (-c * (k : ℝ) ^ 2)
  | LinkType.wilson v _ => fun k => besselI k v

/-- Loop observable factor `ρ(k)` for a charged vertical link (`k ≥ 1`, `0` at `k = 0`). -/
noncomputable def linkLoopFactor : LinkType → ℕ → ℝ
  | LinkType.heatKernel c _ => fun k =>
      if k = 0 then 0 else
        Real.exp (-c) *
          (((k : ℝ) + 1) * Real.exp (-2 * c * (k : ℝ)) +
            ((k : ℝ) - 1) * Real.exp (2 * c * (k : ℝ))) / (2 * (k : ℝ))
  | LinkType.wilson v _ => fun k =>
      if k = 0 then 0 else besselLogDeriv k v

lemma linkWeight_admissible (L : LinkType) : LegAdmissible (linkWeight L) := by
  cases L with
  | heatKernel c hc => exact heat_kernel_leg_admissible hc
  | wilson v hv => exact wilson_leg_admissible hv

lemma linkWeight_pos (L : LinkType) {k : ℕ} (hk : 1 ≤ k) : 0 < linkWeight L k :=
  (linkWeight_admissible L).1 k hk

lemma linkWeight_bounded (L : LinkType) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, 1 ≤ k → linkWeight L k ≤ M :=
  (linkWeight_admissible L).2.1

/-- Heat-kernel loop factor is nondecreasing in `k ≥ 1`. -/
theorem rho_hk_mono {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    linkLoopFactor (LinkType.heatKernel c hc) k ≤
      linkLoopFactor (LinkType.heatKernel c hc) (k + 1) := by
  have hk0 : k ≠ 0 := by omega
  have hk10 : k + 1 ≠ 0 := by omega
  simp only [linkLoopFactor, hk0, hk10, ↓reduceIte]
  set u : ℝ := Real.exp (2 * c)
  have hu : 1 ≤ u := Real.one_le_exp (by linarith)
  have hu_pos : 0 < u := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hrec_alg :
      ((k : ℝ) + 1) ^ 2 * u + ((k : ℝ) ^ 2 - 1) * u ^ (2 * k + 1) ≤
        (k : ℝ) * ((k : ℝ) + 2) + (k : ℝ) ^ 2 * u ^ (2 * k + 2) := by
    have h1 : (1 : ℝ) ≤ u ^ (2 * k + 1) := one_le_pow₀ hu
    have h2 := geom_sum_ge_nat hu (2 * k + 1)
    push_cast at h2
    have h3 : (u - 1) * ∑ i ∈ Finset.range (2 * k + 1), u ^ i = u ^ (2 * k + 1) - 1 := by
      rw [mul_comm]; exact geom_sum_mul u (2 * k + 1)
    have hkey : 0 ≤ (k : ℝ) ^ 2 * u ^ (2 * k + 1) +
        (∑ i ∈ Finset.range (2 * k + 1), u ^ i) - ((k : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (k : ℝ)]
    have hmul := mul_nonneg (by linarith : (0 : ℝ) ≤ u - 1) hkey
    have h4 : u ^ (2 * k + 2) = u * u ^ (2 * k + 1) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ, mul_comm]
    rw [h4]
    nlinarith
  have hpos_scale : 0 < 2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ) * u ^ (k + 1) := by positivity
  have hexp_pos : 0 < Real.exp (-c) := Real.exp_pos _
  have he1 : Real.exp (-2 * c * (k : ℝ)) = (u ^ k)⁻¹ := by
    dsimp only [u]; rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; ring
  have he2 : Real.exp (2 * c * (k : ℝ)) = u ^ k := by
    dsimp only [u]; rw [← Real.exp_natCast_mul]; congr 1; ring
  have he3 : Real.exp (-2 * c * ((k + 1 : ℕ) : ℝ)) = (u ^ (k + 1))⁻¹ := by
    dsimp only [u]; rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have he4 : Real.exp (2 * c * ((k + 1 : ℕ) : ℝ)) = u ^ (k + 1) := by
    dsimp only [u]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [he1, he2, he3, he4]
  have hgoal_core :
      (((k : ℝ) + 1) * (u ^ k)⁻¹ + ((k : ℝ) - 1) * u ^ k) / (2 * (k : ℝ)) ≤
      ((((k + 1 : ℕ) : ℝ) + 1) * (u ^ (k + 1))⁻¹ + (((k + 1 : ℕ) : ℝ) - 1) * u ^ (k + 1)) /
        (2 * ((k + 1 : ℕ) : ℝ)) := by
    have hmul_le :
        ((((k : ℝ) + 1) * (u ^ k)⁻¹ + ((k : ℝ) - 1) * u ^ k) / (2 * (k : ℝ))) *
          (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ) * u ^ (k + 1)) ≤
        (((((k + 1 : ℕ) : ℝ) + 1) * (u ^ (k + 1))⁻¹ + (((k + 1 : ℕ) : ℝ) - 1) * u ^ (k + 1)) /
          (2 * ((k + 1 : ℕ) : ℝ))) *
          (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ) * u ^ (k + 1)) := by
      have huk_ne : u ^ k ≠ 0 := (pow_pos hu_pos k).ne'
      have huk1_ne : u ^ (k + 1) ≠ 0 := (pow_pos hu_pos (k + 1)).ne'
      have hL : ((((k : ℝ) + 1) * (u ^ k)⁻¹ + ((k : ℝ) - 1) * u ^ k) / (2 * (k : ℝ))) *
          (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ) * u ^ (k + 1)) =
          ((k : ℝ) + 1) ^ 2 * u + ((k : ℝ) ^ 2 - 1) * u ^ (2 * k + 1) := by
        have hp1 : u ^ (k + 1) = u ^ k * u := pow_succ u k
        have hp2 : u ^ (2 * k + 1) = u ^ k * u ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        push_cast
        rw [hp2]
        field_simp [hkpos.ne', huk_ne]
        rw [hp1]
        ring
      have hR : (((((k + 1 : ℕ) : ℝ) + 1) * (u ^ (k + 1))⁻¹ +
            (((k + 1 : ℕ) : ℝ) - 1) * u ^ (k + 1)) / (2 * ((k + 1 : ℕ) : ℝ))) *
          (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ) * u ^ (k + 1)) =
          (k : ℝ) * ((k : ℝ) + 2) + (k : ℝ) ^ 2 * u ^ (2 * k + 2) := by
        have hp3 : u ^ (2 * k + 2) = u ^ (k + 1) * u ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        push_cast
        rw [hp3]
        field_simp [hk1pos.ne', huk1_ne]
        ring
      rw [hL, hR]
      exact hrec_alg
    exact le_of_mul_le_mul_right hmul_le hpos_scale
  have hmul_e := mul_le_mul_of_nonneg_left hgoal_core hexp_pos.le
  simpa [mul_div_assoc] using hmul_e

/-- Every `LinkType` has a nondecreasing loop factor `ρ(k)` on `k ≥ 1`. -/
theorem linkLoopFactor_mono (L : LinkType) {k : ℕ} (hk : 1 ≤ k) :
    linkLoopFactor L k ≤ linkLoopFactor L (k + 1) := by
  cases L with
  | heatKernel c hc => exact rho_hk_mono hc hk
  | wilson v hv =>
    have hk0 : k ≠ 0 := by omega
    have hk10 : k + 1 ≠ 0 := by omega
    simp only [linkLoopFactor, hk0, hk10, ↓reduceIte]
    exact (besselLogDeriv_strictMono hk hv).le

/-- Uniform bound on `|linkWeight L k * linkLoopFactor L k|` over all `k : ℕ`. -/
theorem linkWeight_mul_loopFactor_bounded (L : LinkType) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, |linkWeight L k * linkLoopFactor L k| ≤ M := by
  cases L with
  | heatKernel c hc =>
    refine ⟨1, zero_le_one, fun k => ?_⟩
    cases k with
    | zero => simp [linkLoopFactor]
    | succ k =>
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      simp only [linkWeight, linkLoopFactor, Nat.succ_ne_zero, ↓reduceIte]
      have hcomb :
          Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) *
            (Real.exp (-c) * ((((k + 1 : ℕ) : ℝ) + 1) * Real.exp (-2 * c * ((k + 1 : ℕ) : ℝ)) +
              (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (2 * c * ((k + 1 : ℕ) : ℝ))) /
              (2 * ((k + 1 : ℕ) : ℝ))) =
          ((((k + 1 : ℕ) : ℝ) + 1) * Real.exp (-c * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) +
            (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-c * (((k + 1 : ℕ) : ℝ) - 1) ^ 2)) /
            (2 * ((k + 1 : ℕ) : ℝ)) := by
        have e1 : Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) *
            (Real.exp (-c) * Real.exp (-2 * c * ((k + 1 : ℕ) : ℝ))) =
            Real.exp (-c * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) *
            (Real.exp (-c) * Real.exp (2 * c * ((k + 1 : ℕ) : ℝ))) =
            Real.exp (-c * (((k + 1 : ℕ) : ℝ) - 1) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hLHS :
            Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) *
              (Real.exp (-c) * ((((k + 1 : ℕ) : ℝ) + 1) * Real.exp (-2 * c * ((k + 1 : ℕ) : ℝ)) +
                (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (2 * c * ((k + 1 : ℕ) : ℝ))) /
                (2 * ((k + 1 : ℕ) : ℝ))) =
            ((((k + 1 : ℕ) : ℝ) + 1) *
                (Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) *
                  (Real.exp (-c) * Real.exp (-2 * c * ((k + 1 : ℕ) : ℝ)))) +
              (((k + 1 : ℕ) : ℝ) - 1) *
                (Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) *
                  (Real.exp (-c) * Real.exp (2 * c * ((k + 1 : ℕ) : ℝ))))) /
              (2 * ((k + 1 : ℕ) : ℝ)) := by ring
        rw [hLHS, e1, e2]
      rw [hcomb]
      have hkm_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hnn : 0 ≤ ((((k + 1 : ℕ) : ℝ) + 1) * Real.exp (-c * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) +
          (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-c * (((k + 1 : ℕ) : ℝ) - 1) ^ 2)) /
          (2 * ((k + 1 : ℕ) : ℝ)) := by positivity
      rw [abs_of_nonneg hnn, div_le_one (by positivity)]
      have he1 : Real.exp (-c * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (((k + 1 : ℕ) : ℝ) + 1)])
      have he2 : Real.exp (-c * (((k + 1 : ℕ) : ℝ) - 1) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (((k + 1 : ℕ) : ℝ) - 1)])
      nlinarith
  | wilson v hv =>
    refine ⟨Real.exp (v / 2) * Real.exp ((v / 2) ^ 2), by positivity, fun k => ?_⟩
    cases k with
    | zero => simp [linkLoopFactor]; positivity
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_pos k
      simp only [linkWeight, linkLoopFactor, Nat.succ_ne_zero, ↓reduceIte]
      rw [besselLogDeriv_eq_weighted hk hv]
      have hIk_pos : 0 < besselI (k + 1) v := besselI_pos (k + 1) hv
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsimp : besselI (k + 1) v *
          ((((k + 1 : ℕ) : ℝ) + 1) * besselI (k + 1 + 1) v +
            (((k + 1 : ℕ) : ℝ) - 1) * besselI (k + 1 - 1) v) /
          (2 * ((k + 1 : ℕ) : ℝ) * besselI (k + 1) v) =
          ((((k + 1 : ℕ) : ℝ) + 1) * besselI (k + 1 + 1) v +
            (((k + 1 : ℕ) : ℝ) - 1) * besselI (k + 1 - 1) v) /
          (2 * ((k + 1 : ℕ) : ℝ)) := by
        field_simp [hIk_pos.ne', hkpos.ne']
      rw [mul_div_assoc', hsimp]
      have hkm_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hnn : 0 ≤ ((((k + 1 : ℕ) : ℝ) + 1) * besselI (k + 1 + 1) v +
          (((k + 1 : ℕ) : ℝ) - 1) * besselI (k + 1 - 1) v) /
          (2 * ((k + 1 : ℕ) : ℝ)) := by
        have h1 := besselI_nonneg (k + 1 + 1) hv.le
        have h2 := besselI_nonneg (k + 1 - 1) hv.le
        positivity
      rw [abs_of_nonneg hnn, div_le_iff₀ (by positivity)]
      have hb1 := besselI_le_exp (k + 1 + 1) hv.le
      have hb2 := besselI_le_exp (k + 1 - 1) hv.le
      nlinarith

/-- Product of spin weights for a list of vertical links on a single layer. -/
noncomputable def layerWeight (links : List LinkType) (k : ℕ) : ℝ :=
  (links.map (fun L => linkWeight L k)).prod

lemma layerWeight_pos (links : List LinkType) {k : ℕ} (hk : 1 ≤ k) :
    0 < layerWeight links k := by
  induction links with
  | nil => simp [layerWeight]
  | cons L ls ih =>
    simpa [layerWeight] using mul_pos (linkWeight_pos L hk) ih

lemma layerWeight_bounded (links : List LinkType) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, 1 ≤ k → layerWeight links k ≤ M := by
  induction links with
  | nil => exact ⟨1, zero_le_one, fun _ _ => by simp [layerWeight]⟩
  | cons L ls ih =>
    rcases linkWeight_bounded L with ⟨M1, hM1, hL⟩
    rcases ih with ⟨M2, hM2, hls⟩
    refine ⟨M1 * M2, mul_nonneg hM1 hM2, fun k hk => ?_⟩
    simpa [layerWeight] using mul_le_mul (hL k hk) (hls k hk) (layerWeight_pos ls hk).le hM1

lemma layerWeight_preserves_cone (links : List LinkType) {v : ℕ → ℝ} (hv : InCone v) :
    InCone (fun k => layerWeight links k * v k) := by
  have h := leg_list_preserves_cone (links.map linkWeight) ?_ hv
  · simpa [layerWeight, List.map_map, Function.comp_def] using h
  · intro w hw
    rcases List.mem_map.mp hw with ⟨L, _, rfl⟩
    exact linkWeight_admissible L

/-! ## Section 3: Closed-Form Kernel, Elementary `TP_2` for `e^{bP}`, Commutator, and Rung Preservation -/

lemma P_op_zero (v : ℕ → ℝ) : P_op v 0 = 0 := rfl
lemma K_op_zero (v : ℕ → ℝ) : K_op v 0 = 0 := rfl

lemma P_op_add (u v : ℕ → ℝ) : P_op (fun k => u k + v k) = fun k => P_op u k + P_op v k := by
  ext k; cases k with | zero => simp [P_op] | succ k => simp [P_op]; ring

lemma P_op_sub (u v : ℕ → ℝ) : P_op (fun k => u k - v k) = fun k => P_op u k - P_op v k := by
  ext k; cases k with | zero => simp [P_op] | succ k => simp [P_op]; ring

lemma P_op_smul (c : ℝ) (v : ℕ → ℝ) : P_op (fun k => c * v k) = fun k => c * P_op v k := by
  ext k; cases k with | zero => simp [P_op] | succ k => simp [P_op]; ring

lemma P_op_iter_zero (n : ℕ) {v : ℕ → ℝ} (hv0 : v 0 = 0) : P_op^[n] v 0 = 0 := by
  cases n with
  | zero => exact hv0
  | succ n => rw [Function.iterate_succ_apply']; rfl

lemma P_op_iter_add (n : ℕ) (u v : ℕ → ℝ) :
    P_op^[n] (fun k => u k + v k) = fun k => P_op^[n] u k + P_op^[n] v k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, P_op_add]

lemma P_op_iter_sub (n : ℕ) (u v : ℕ → ℝ) :
    P_op^[n] (fun k => u k - v k) = fun k => P_op^[n] u k - P_op^[n] v k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, P_op_sub]

lemma P_op_iter_smul (n : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    P_op^[n] (fun k => c * v k) = fun k => c * P_op^[n] v k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, P_op_smul]

lemma P_op_iter_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (n : ℕ) :
    P_op^[n] (fun k => ∑ i ∈ s, f i k) = fun k => ∑ i ∈ s, P_op^[n] (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : P_op^[n] (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
      have := P_op_iter_smul n 0 (fun _ => (0 : ℝ))
      simpa using this
    simpa using h0
  | insert a s ha ih =>
    have hfun : (fun k => ∑ i ∈ insert a s, f i k) = fun k => f a k + ∑ i ∈ s, f i k := by
      ext k; rw [Finset.sum_insert ha]
    rw [hfun, P_op_iter_add, ih]
    ext k; rw [Finset.sum_insert ha]

lemma P_op_isL1_and_le {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1 v) :
    IsL1 (P_op v) ∧ (∑' k : ℕ, |P_op v k|) ≤ ∑' k : ℕ, |v k| := by
  have hshift1 : Summable (fun k : ℕ => |v (k + 1)| / 2) :=
    ((summable_nat_add_iff 1).2 hv).div_const 2
  have hshift2 : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else |v (k - 1)| / 2) := by
    rw [← summable_nat_add_iff 1]
    simpa using hv.div_const 2
  have hbound : ∀ k : ℕ, |P_op v k| ≤
      (if k = 0 then 0 else |v (k + 1)| / 2) + (if k = 0 then 0 else |v (k - 1)| / 2) := by
    intro k
    cases k with
    | zero => simp [P_op]
    | succ k =>
      simp only [P_op, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := abs_add_le (v (k + 2)) (v k)
      linarith
  have hsA : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else |v (k + 1)| / 2) := by
    rw [← summable_nat_add_iff 1]
    simpa using (summable_nat_add_iff 2).2 (hv.div_const 2)
  have hL1 : IsL1 (P_op v) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbound (hsA.add hshift2)
  refine ⟨hL1, ?_⟩
  have hle1 : (∑' k : ℕ, |P_op v k|) ≤
      (∑' k : ℕ, (if k = 0 then (0 : ℝ) else |v (k + 1)| / 2)) +
      (∑' k : ℕ, (if k = 0 then (0 : ℝ) else |v (k - 1)| / 2)) := by
    rw [← hsA.tsum_add hshift2]
    exact hL1.tsum_le_tsum hbound (hsA.add hshift2)
  have hsumA : (∑' k : ℕ, (if k = 0 then (0 : ℝ) else |v (k + 1)| / 2)) ≤ (∑' k : ℕ, |v k|) / 2 := by
    rw [hsA.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.succ_ne_zero, zero_add]
    have hfull : (∑' k : ℕ, |v k| / 2) =
        |v 0| / 2 + (|v 1| / 2 + ∑' k : ℕ, |v (k + 2)| / 2) := by
      have hs := hv.div_const 2
      rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hs).tsum_eq_zero_add]
    rw [← tsum_div_const, hfull]
    have h0 : 0 ≤ |v 0| / 2 := by positivity
    have h1 : 0 ≤ |v 1| / 2 := by positivity
    have heq : (∑' k : ℕ, |v (k + 1 + 1)| / 2) = ∑' k : ℕ, |v (k + 2)| / 2 := rfl
    linarith
  have hsumB : (∑' k : ℕ, (if k = 0 then (0 : ℝ) else |v (k - 1)| / 2)) = (∑' k : ℕ, |v k|) / 2 := by
    rw [hshift2.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, zero_add, tsum_div_const]
  have _ := hv0
  linarith

lemma P_op_isL1k_and_le {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1k v) :
    IsL1k (P_op v) ∧ (∑' k : ℕ, (k : ℝ) * |P_op v k|) ≤ ∑' k : ℕ, (k : ℝ) * |v k| := by
  have hvL1 : IsL1 v := hv.isL1 hv0
  have hA_sum : Summable (fun k : ℕ => ((k : ℝ) * |v (k + 1)|) / 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (((summable_nat_add_iff 1).2 hv).div_const 2)
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have := mul_le_mul_of_nonneg_right hle (abs_nonneg (v (k + 1)))
    linarith
  have hB_sum : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else ((k : ℝ) * |v (k - 1)|) / 2) := by
    rw [← summable_nat_add_iff 1]
    have hEq : (fun k : ℕ => if k + 1 = 0 then (0 : ℝ) else (((k + 1 : ℕ) : ℝ) * |v (k + 1 - 1)|) / 2) =
        fun k : ℕ => ((k : ℝ) * |v k| + |v k|) / 2 := by
      ext k; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
    rw [hEq]
    exact (hv.add hvL1).div_const 2
  have hbound : ∀ k : ℕ, (k : ℝ) * |P_op v k| ≤
      ((k : ℝ) * |v (k + 1)|) / 2 + (if k = 0 then 0 else ((k : ℝ) * |v (k - 1)|) / 2) := by
    intro k
    cases k with
    | zero => simp [P_op]
    | succ k =>
      simp only [P_op, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := abs_add_le (v (k + 2)) (v k)
      have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
  have hL1k : IsL1k (P_op v) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbound (hA_sum.add hB_sum)
  refine ⟨hL1k, ?_⟩
  have hle1 : (∑' k : ℕ, (k : ℝ) * |P_op v k|) ≤
      (∑' k : ℕ, ((k : ℝ) * |v (k + 1)|) / 2) +
      (∑' k : ℕ, (if k = 0 then (0 : ℝ) else ((k : ℝ) * |v (k - 1)|) / 2)) := by
    rw [← hA_sum.tsum_add hB_sum]
    exact hL1k.tsum_le_tsum hbound (hA_sum.add hB_sum)
  have hsumA : (∑' k : ℕ, ((k : ℝ) * |v (k + 1)|) / 2) =
      (∑' k : ℕ, (k : ℝ) * |v k|) / 2 - (∑' k : ℕ, |v k|) / 2 := by
    have hsplit : (fun k : ℕ => ((k : ℝ) * |v (k + 1)|) / 2) =
        fun k => (((k + 1 : ℕ) : ℝ) * |v (k + 1)|) / 2 - |v (k + 1)| / 2 := by
      ext k; push_cast; ring
    have hs1 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * |v (k + 1)|) / 2) :=
      ((summable_nat_add_iff 1).2 hv).div_const 2
    have hs2 : Summable (fun k : ℕ => |v (k + 1)| / 2) :=
      ((summable_nat_add_iff 1).2 hvL1).div_const 2
    rw [hsplit, hs1.tsum_sub hs2]
    have e1 : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * |v (k + 1)|) / 2) = (∑' k : ℕ, (k : ℝ) * |v k|) / 2 := by
      rw [← tsum_div_const, (hv.div_const 2).tsum_eq_zero_add]
      simp
    have e2 : (∑' k : ℕ, |v (k + 1)| / 2) = (∑' k : ℕ, |v k|) / 2 := by
      rw [← tsum_div_const, (hvL1.div_const 2).tsum_eq_zero_add]
      simp [hv0]
    rw [e1, e2]
  have hsumB : (∑' k : ℕ, (if k = 0 then (0 : ℝ) else ((k : ℝ) * |v (k - 1)|) / 2)) =
      (∑' k : ℕ, (k : ℝ) * |v k|) / 2 + (∑' k : ℕ, |v k|) / 2 := by
    rw [hB_sum.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, zero_add]
    have hsplit : (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * |v k|) / 2) =
        fun k : ℕ => ((k : ℝ) * |v k|) / 2 + |v k| / 2 := by
      ext k; push_cast; ring
    rw [hsplit, (hv.div_const 2).tsum_add (hvL1.div_const 2), tsum_div_const, tsum_div_const]
  linarith

lemma P_op_iter_isL1_and_le (n : ℕ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1 v) :
    IsL1 (P_op^[n] v) ∧ (∑' k : ℕ, |P_op^[n] v k|) ≤ ∑' k : ℕ, |v k| := by
  induction n with
  | zero => exact ⟨hv, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := P_op_isL1_and_le (P_op_iter_zero n hv0) ih.1
    exact ⟨hstep.1, le_trans hstep.2 ih.2⟩

lemma P_op_iter_isL1k_and_le (n : ℕ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1k v) :
    IsL1k (P_op^[n] v) ∧ (∑' k : ℕ, (k : ℝ) * |P_op^[n] v k|) ≤ ∑' k : ℕ, (k : ℝ) * |v k| := by
  induction n with
  | zero => exact ⟨hv, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := P_op_isL1k_and_le (P_op_iter_zero n hv0) ih.1
    exact ⟨hstep.1, le_trans hstep.2 ih.2⟩

lemma P_op_iter_abs_le (n : ℕ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1 v) (k : ℕ) :
    |P_op^[n] v k| ≤ ∑' j : ℕ, |v j| := by
  have h := P_op_iter_isL1_and_le n hv0 hv
  have hle : |P_op^[n] v k| ≤ ∑' j : ℕ, |P_op^[n] v j| :=
    h.1.le_tsum k (fun _ _ => abs_nonneg _)
  exact le_trans hle h.2

lemma K_op_isL1 {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1k v) : IsL1 (K_op v) := by
  have hvL1 : IsL1 v := hv.isL1 hv0
  have hA : Summable (fun k : ℕ => (2 * (k : ℝ) + 1) * |v (k + 1)|) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (((summable_nat_add_iff 1).2 hv).mul_left 2)
    have hle : 2 * (k : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := mul_le_mul_of_nonneg_right hle (abs_nonneg (v (k + 1)))
    linarith
  have hB : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else (2 * (k : ℝ) - 1) * |v (k - 1)|) := by
    rw [← summable_nat_add_iff 1]
    have hEq : (fun k : ℕ => if k + 1 = 0 then (0 : ℝ) else (2 * ((k + 1 : ℕ) : ℝ) - 1) * |v (k + 1 - 1)|) =
        fun k : ℕ => 2 * ((k : ℝ) * |v k|) + |v k| := by
      ext k; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
    rw [hEq]
    exact (hv.mul_left 2).add hvL1
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (hA.add hB)
  cases k with
  | zero => simp [K_op]
  | succ k =>
    simp only [K_op, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    calc
      |(2 * ((k + 1 : ℕ) : ℝ) + 1) * v (k + 2) - (2 * ((k + 1 : ℕ) : ℝ) - 1) * v k|
          ≤ |(2 * ((k + 1 : ℕ) : ℝ) + 1) * v (k + 2)| + |(2 * ((k + 1 : ℕ) : ℝ) - 1) * v k| :=
            abs_sub _ _
      _ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * |v (k + 2)| + (2 * ((k + 1 : ℕ) : ℝ) - 1) * |v k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]

/-! ### Operator Exponential `e^{bP}` and Exact Closed-Form Reflection Kernel -/

/-- Operator exponential `e^{bP} v = ∑' n, (b^n / n!) * (P^[n] v)`. -/
noncomputable def expP_op (b : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, (b ^ n / (n.factorial : ℝ)) * (P_op^[n] v k)

/-- Closed-form Dirichlet heat kernel of `e^{bP}` on `k ≥ 1`:
`K_b(i, j) = I_{|i - j|}(b) - I_{i + j}(b)` for `i, j ≥ 1`, and `0` if `i = 0` or `j = 0`. -/
noncomputable def expP_kernel (b : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 then 0
  else besselI (Int.natAbs ((i : ℤ) - (j : ℤ))) b - besselI (i + j) b

/-- Kernel application `(T v)_i = ∑' j, T i j * v j`. -/
noncomputable def applyKernel (T : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑' j : ℕ, T i j * v j

/-- `n`-step kernel of `P_op` on `ℕ`: `P_pow_kernel n i j = (P^[n] e_j)_i` for `j ≥ 1`, `0` at `j = 0`. -/
noncomputable def P_pow_kernel (n i j : ℕ) : ℝ :=
  if j = 0 then 0 else P_op^[n] (fun k => if k = j then 1 else 0) i

/-- Free `n`-step simple random walk transition probability at distance `d` on `ℤ`. -/
noncomputable def freeWalk (n d : ℕ) : ℝ :=
  if n < d ∨ (n - d) % 2 ≠ 0 then 0
  else (Nat.choose n ((n - d) / 2) : ℝ) / (2 : ℝ) ^ n

lemma freeWalk_zero (d : ℕ) : freeWalk 0 d = if d = 0 then 1 else 0 := by
  unfold freeWalk
  cases d with
  | zero => simp
  | succ d => simp

private lemma freeWalk_step_zero (n : ℕ) :
    freeWalk (n + 1) 0 = freeWalk n 1 := by
  unfold freeWalk
  simp only [Nat.sub_zero, Nat.not_lt_zero, false_or]
  cases n with
  | zero => simp
  | succ n =>
    by_cases hp : n % 2 = 0
    · have h1 : (n + 1 + 1) % 2 = 0 := by omega
      have h2 : ¬ (n + 1 < 1) := by omega
      have h3 : (n + 1 - 1) % 2 = 0 := by omega
      simp only [h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte, or_self]
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have hd2 : (2 * m + 1 - 1) / 2 = m := by omega
      rw [hd1, hd2]
      have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rw [hsub] at this
        exact this
      have hpascal : (2 * m + 1 + 1).choose (m + 1) = 2 * (2 * m + 1).choose m := by
        rw [Nat.choose_succ_succ, hsymm]; ring
      have hpr : (((2 * m + 1 + 1).choose (m + 1) : ℕ) : ℝ) =
          2 * (((2 * m + 1).choose m : ℕ) : ℝ) := by exact_mod_cast hpascal
      rw [hpr, pow_succ]
      ring
    · have h1 : (n + 1 + 1) % 2 ≠ 0 := by omega
      have h2 : n + 1 < 1 ∨ (n + 1 - 1) % 2 ≠ 0 := Or.inr (by omega)
      split_ifs
      rfl

private lemma freeWalk_step_pos (n d : ℕ) (hd : 1 ≤ d) :
    freeWalk (n + 1) d = (freeWalk n (d + 1) + freeWalk n (d - 1)) / 2 := by
  unfold freeWalk
  by_cases hlt : n + 1 < d
  · have h1 : n < d + 1 := by omega
    have h2 : n < d - 1 := by omega
    simp [hlt, h1, h2]
  · by_cases heq : n + 1 = d
    · subst heq
      have h4 : n + 1 - 1 = n := by omega
      split_ifs <;> first
        | omega
        | (simp only [h4, Nat.sub_self, Nat.zero_div, Nat.choose_zero_right, Nat.cast_one, zero_add];
            rw [pow_succ]; ring)
    · have hgt : d ≤ n := by omega
      by_cases hp : (n + 1 - d) % 2 = 0
      · have h1 : ¬ (n + 1 < d) := by omega
        have h2 : ¬ (n < d - 1) := by omega
        have h3 : (n - (d - 1)) % 2 = 0 := by omega
        have h4 : ¬ (n < d + 1) := by omega
        have h5 : (n - (d + 1)) % 2 = 0 := by omega
        simp only [h1, h2, h3, h4, h5, hp, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
        set m : ℕ := (n - (d + 1)) / 2
        have hm1 : (n + 1 - d) / 2 = m + 1 := by omega
        have hm2 : (n - (d - 1)) / 2 = m + 1 := by omega
        rw [hm1, hm2]
        have hpascal : (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) :=
          Nat.choose_succ_succ n m
        have hpr : (((n + 1).choose (m + 1) : ℕ) : ℝ) =
            ((n.choose m : ℕ) : ℝ) + ((n.choose (m + 1) : ℕ) : ℝ) := by exact_mod_cast hpascal
        rw [hpr, pow_succ]
        ring
      · have h1 : n + 1 < d ∨ (n + 1 - d) % 2 ≠ 0 := Or.inr hp
        have h2 : n < d + 1 ∨ (n - (d + 1)) % 2 ≠ 0 := by omega
        have h3 : n < d - 1 ∨ (n - (d - 1)) % 2 ≠ 0 := Or.inr (by omega)
        simp only [h1, h2, h3, ↓reduceIte]
        norm_num

lemma freeWalk_step_int (n : ℕ) (z : ℤ) :
    freeWalk (n + 1) z.natAbs =
      (freeWalk n (z + 1).natAbs + freeWalk n (z - 1).natAbs) / 2 := by
  by_cases hz : z = 0
  · subst hz
    simp only [Int.natAbs_zero, zero_add, zero_sub, Int.natAbs_one, Int.natAbs_neg]
    rw [freeWalk_step_zero]
    ring
  · have hd : 1 ≤ z.natAbs := Int.natAbs_pos.mpr hz
    rw [freeWalk_step_pos n z.natAbs hd]
    by_cases hpos : 0 < z
    · have e1 : (z + 1).natAbs = z.natAbs + 1 := by omega
      have e2 : (z - 1).natAbs = z.natAbs - 1 := by omega
      rw [e1, e2]
    · have hneg : z < 0 := by omega
      have e1 : (z + 1).natAbs = z.natAbs - 1 := by omega
      have e2 : (z - 1).natAbs = z.natAbs + 1 := by omega
      rw [e1, e2, add_comm]

/-- Reflection-principle closed form for `P_pow_kernel n i j`. -/
theorem P_pow_kernel_eq_freeWalk (n i j : ℕ) :
    P_pow_kernel n i j =
      if i = 0 ∨ j = 0 then 0
      else freeWalk n (Int.natAbs ((i : ℤ) - (j : ℤ))) - freeWalk n (i + j) := by
  induction n generalizing i with
  | zero =>
    unfold P_pow_kernel
    simp only [Function.iterate_zero, id_eq]
    by_cases hj : j = 0
    · simp [hj]
    · by_cases hi : i = 0
      · simp [hi, hj, Ne.symm hj]
      · simp only [hi, hj, or_self, ↓reduceIte, freeWalk_zero]
        have hij_pos : i + j ≠ 0 := by omega
        simp only [hij_pos, ↓reduceIte, sub_zero]
        by_cases heq : i = j
        · subst heq; simp
        · have hne : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
          simp [heq, hne]
  | succ n ih =>
    by_cases hj : j = 0
    · simp [P_pow_kernel, hj]
    · cases i with
      | zero =>
        simp [P_pow_kernel, hj, Function.iterate_succ_apply', P_op]
      | succ i =>
        have hi1 : i + 1 ≠ 0 := Nat.succ_ne_zero i
        simp only [P_pow_kernel, hj, hi1, or_self, ↓reduceIte]
        rw [Function.iterate_succ_apply', P_op]
        have h1 : P_op^[n] (fun k => if k = j then 1 else 0) (i + 2) = P_pow_kernel n (i + 2) j := by
          simp [P_pow_kernel, hj]
        have h2 : P_op^[n] (fun k => if k = j then 1 else 0) i = P_pow_kernel n i j := by
          simp [P_pow_kernel, hj]
        rw [h1, h2, ih (i + 2), ih i]
        have hi2 : i + 2 ≠ 0 := by omega
        simp only [hi2, hj, or_self, ↓reduceIte]
        have hstep1 := freeWalk_step_int n (((i + 1 : ℕ) : ℤ) - (j : ℤ))
        have hstep2 := freeWalk_step_pos n ((i + 1) + j) (by omega)
        have ha1 : (((i + 1 : ℕ) : ℤ) - (j : ℤ)) + 1 = ((i + 2 : ℕ) : ℤ) - (j : ℤ) := by
          push_cast; ring
        have ha2 : (((i + 1 : ℕ) : ℤ) - (j : ℤ)) - 1 = (i : ℤ) - (j : ℤ) := by
          push_cast; ring
        have hb1 : (i + 1) + j + 1 = (i + 2) + j := by omega
        have hb2 : (i + 1) + j - 1 = i + j := by omega
        rw [ha1, ha2] at hstep1
        rw [hb1, hb2] at hstep2
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte, true_or, Nat.zero_add, Int.natCast_zero, zero_sub,
            Int.natAbs_neg, Int.natAbs_natCast] at hstep1 hstep2 ⊢
          linarith
        · simp only [hi0, or_self, ↓reduceIte]
          linarith

lemma P_pow_kernel_nonneg (n i j : ℕ) : 0 ≤ P_pow_kernel n i j := by
  induction n generalizing i with
  | zero =>
    unfold P_pow_kernel
    simp only [Function.iterate_zero, id_eq]
    split_ifs <;> norm_num
  | succ n ih =>
    unfold P_pow_kernel
    split_ifs with hj
    · exact le_rfl
    · cases i with
      | zero => rw [Function.iterate_succ_apply']; simp [P_op]
      | succ i =>
        rw [Function.iterate_succ_apply', P_op]
        have h1 : 0 ≤ P_pow_kernel n (i + 2) j := ih (i + 2)
        have h2 : 0 ≤ P_pow_kernel n i j := ih i
        simp only [P_pow_kernel, hj, ↓reduceIte] at h1 h2
        linarith

lemma P_pow_kernel_support (n i j : ℕ) (hgt : i + n < j) : P_pow_kernel n i j = 0 := by
  rw [P_pow_kernel_eq_freeWalk]
  split_ifs
  · rfl
  · have h1 : n < Int.natAbs ((i : ℤ) - (j : ℤ)) := by omega
    have h2 : n < i + j := by omega
    simp [freeWalk, h1, h2]

lemma P_pow_kernel_row_sum_le_one (n i : ℕ) :
    ∀ M : ℕ, (∑ j ∈ Finset.range M, P_pow_kernel n i j) ≤ 1 := by
  induction n generalizing i with
  | zero =>
    intro M
    by_cases hi : i = 0
    · subst hi
      have : ∀ j ∈ Finset.range M, P_pow_kernel 0 0 j = 0 := by
        intro j _; rw [P_pow_kernel_eq_freeWalk]; simp
      rw [Finset.sum_eq_zero this]; norm_num
    · have hle : (∑ j ∈ Finset.range M, P_pow_kernel 0 i j) ≤
          ∑ j ∈ Finset.range M, (if j = i then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold P_pow_kernel
        simp only [Function.iterate_zero, id_eq]
        split_ifs <;> first | omega | norm_num
      have hsum : (∑ j ∈ Finset.range M, (if j = i then (1 : ℝ) else 0)) ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num
      exact le_trans hle hsum
  | succ n ih =>
    intro M
    cases i with
    | zero =>
      have : ∀ j ∈ Finset.range M, P_pow_kernel (n + 1) 0 j = 0 := by
        intro j _; rw [P_pow_kernel_eq_freeWalk]; simp
      rw [Finset.sum_eq_zero this]; norm_num
    | succ i =>
      have hterm : ∀ j : ℕ, P_pow_kernel (n + 1) (i + 1) j =
          (P_pow_kernel n (i + 2) j + P_pow_kernel n i j) / 2 := by
        intro j
        by_cases hj : j = 0
        · simp [P_pow_kernel, hj]
        · simp only [P_pow_kernel, hj, ↓reduceIte, Function.iterate_succ_apply', P_op]
      simp_rw [hterm, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      linarith [ih (i + 2) M, ih i M]

lemma P_pow_kernel_le_one (n i j : ℕ) : P_pow_kernel n i j ≤ 1 := by
  have h1 := P_pow_kernel_row_sum_le_one n i (j + 1)
  have hmem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
  have hle : P_pow_kernel n i j ≤ ∑ k ∈ Finset.range (j + 1), P_pow_kernel n i k :=
    Finset.single_le_sum (fun k _ => P_pow_kernel_nonneg n i k) hmem
  exact le_trans hle h1

/-- Linearity of `P^[n]` in terms of `P_pow_kernel` as a finite sum. -/
lemma P_op_iter_eq_finset_sum (n : ℕ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (i : ℕ) :
    P_op^[n] v i = ∑ j ∈ Finset.range (i + n + 1), P_pow_kernel n i j * v j := by
  induction n generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    cases i with
    | zero =>
      rw [hv0]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [P_pow_kernel_eq_freeWalk]; simp
    | succ i =>
      have hterm : ∀ j ∈ Finset.range (i + 1 + 1),
          P_pow_kernel 0 (i + 1) j * v j = if j = i + 1 then v (i + 1) else 0 := by
        intro j _
        unfold P_pow_kernel
        simp only [Function.iterate_zero, id_eq]
        by_cases hj : j = i + 1
        · subst hj; simp
        · split_ifs <;> simp_all
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp
  | succ n ih =>
    cases i with
    | zero =>
      rw [P_op_iter_zero (n + 1) hv0]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [P_pow_kernel_eq_freeWalk]; simp
    | succ i =>
      rw [Function.iterate_succ_apply', P_op, ih (i + 2), ih i]
      have hsum1 : (∑ j ∈ Finset.range (i + 2 + n + 1), P_pow_kernel n (i + 2) j * v j) =
          ∑ j ∈ Finset.range (i + 1 + (n + 1) + 1), P_pow_kernel n (i + 2) j * v j := by
        rw [show i + 2 + n + 1 = i + 1 + (n + 1) + 1 by omega]
      have hsum2 : (∑ j ∈ Finset.range (i + n + 1), P_pow_kernel n i j * v j) =
          ∑ j ∈ Finset.range (i + 1 + (n + 1) + 1), P_pow_kernel n i j * v j := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not => ?_
        have hgt : i + n < j := by
          rw [Finset.mem_range, not_lt] at hj_not
          omega
        rw [P_pow_kernel_support n i j hgt, zero_mul]
      rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = 0
      · subst hj; simp [P_pow_kernel, hv0]
      · simp only [P_pow_kernel, hj, ↓reduceIte, Function.iterate_succ_apply', P_op]
        ring

lemma P_op_iter_eq_tsum (n : ℕ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (i : ℕ) :
    P_op^[n] v i = ∑' j : ℕ, P_pow_kernel n i j * v j := by
  rw [P_op_iter_eq_finset_sum n hv0 i]
  symm
  refine tsum_eq_sum fun j hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [P_pow_kernel_support n i j (by omega), zero_mul]

/-- Exact Bessel generating series of `freeWalk n d`:
`∑' n, (b^n / n!) * freeWalk n d = I_d(b)`. -/
theorem tsum_freeWalk_eq_besselI (b : ℝ) (d : ℕ) :
    (∑' n : ℕ, (b ^ n / (n.factorial : ℝ)) * freeWalk n d) = besselI d b := by
  unfold besselI
  refine tsum_eq_tsum_of_ne_zero_bij (fun m : Function.support _ => 2 * (m : ℕ) + d) ?_ ?_ ?_
  · intro x y hxy
    dsimp at hxy
    exact Subtype.ext (by omega)
  · intro n hn
    have hnot : ¬ (n < d ∨ (n - d) % 2 ≠ 0) := by
      intro hbad
      have hfw : freeWalk n d = 0 := by unfold freeWalk; simp only [hbad, ↓reduceIte]
      exact hn (by change (b ^ n / (n.factorial : ℝ)) * freeWalk n d = 0; rw [hfw, mul_zero])
    have hge : d ≤ n ∧ (n - d) % 2 = 0 := by omega
    refine ⟨⟨(n - d) / 2, ?_⟩, ?_⟩
    · intro hzero
      apply hn
      have hn_eq : 2 * ((n - d) / 2) + d = n := by omega
      have hterm : (b ^ n / (n.factorial : ℝ)) * freeWalk n d = besselTerm d b ((n - d) / 2) := by
        unfold freeWalk besselTerm
        have hcond : ¬ (n < d ∨ (n - d) % 2 ≠ 0) := by omega
        simp only [hcond, ↓reduceIte]
        set m : ℕ := (n - d) / 2
        have hle : m ≤ n := by omega
        have hsub : n - m = m + d := by omega
        have hc := Nat.choose_mul_factorial_mul_factorial hle
        rw [hsub] at hc
        have hcr : (n.choose m : ℝ) * (m.factorial : ℝ) * ((m + d).factorial : ℝ) =
            (n.factorial : ℝ) := by exact_mod_cast hc
        have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
        have hmdf : ((m + d).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m + d)).ne'
        have h2p : (2 : ℝ) ^ n ≠ 0 := by positivity
        rw [hn_eq, div_pow]
        field_simp
        rw [← hcr]
        ring
      change (b ^ n / (n.factorial : ℝ)) * freeWalk n d = 0
      rw [hterm]
      exact hzero
    · dsimp; omega
  · intro ⟨m, _⟩
    dsimp only
    unfold freeWalk besselTerm
    have h1 : ¬ (2 * m + d < d ∨ (2 * m + d - d) % 2 ≠ 0) := by omega
    simp only [h1, ↓reduceIte]
    have h2 : (2 * m + d - d) / 2 = m := by omega
    rw [h2]
    have hle : m ≤ 2 * m + d := by omega
    have hsub : 2 * m + d - m = m + d := by omega
    have hc := Nat.choose_mul_factorial_mul_factorial hle
    rw [hsub] at hc
    have hcr : ((2 * m + d).choose m : ℝ) * (m.factorial : ℝ) * ((m + d).factorial : ℝ) =
        ((2 * m + d).factorial : ℝ) := by exact_mod_cast hc
    have hnf : ((2 * m + d).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (2 * m + d)).ne'
    have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    have hmdf : ((m + d).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m + d)).ne'
    have h2p : (2 : ℝ) ^ (2 * m + d) ≠ 0 := by positivity
    rw [div_pow]
    field_simp
    rw [← hcr]
    ring

private lemma freeWalk_abs_le_one (n d : ℕ) : |freeWalk n d| ≤ 1 := by
  unfold freeWalk
  split_ifs
  · simp
  · have hnn : 0 ≤ (Nat.choose n ((n - d) / 2) : ℝ) / (2 : ℝ) ^ n := by positivity
    rw [abs_of_nonneg hnn, div_le_one (by positivity)]
    exact_mod_cast Nat.choose_le_two_pow n ((n - d) / 2)

private lemma summable_freeWalk_series (b : ℝ) (d : ℕ) :
    Summable (fun n : ℕ => (b ^ n / (n.factorial : ℝ)) * freeWalk n d) := by
  refine Summable.of_norm_bounded (g := fun n => |b| ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial |b|) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))]
  calc
    |b| ^ n / (n.factorial : ℝ) * |freeWalk n d|
        ≤ |b| ^ n / (n.factorial : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (freeWalk_abs_le_one n d) (by positivity)
    _ = |b| ^ n / (n.factorial : ℝ) := mul_one _

theorem tsum_P_pow_kernel_eq_expP_kernel (b : ℝ) (i j : ℕ) :
    (∑' n : ℕ, (b ^ n / (n.factorial : ℝ)) * P_pow_kernel n i j) = expP_kernel b i j := by
  unfold expP_kernel
  by_cases h0 : i = 0 ∨ j = 0
  · simp only [h0, ↓reduceIte]
    have hzero : (fun n : ℕ => (b ^ n / (n.factorial : ℝ)) * P_pow_kernel n i j) = fun _ => 0 := by
      ext n; rw [P_pow_kernel_eq_freeWalk]; simp [h0]
    rw [hzero, tsum_zero]
  · simp only [h0, ↓reduceIte]
    have hterm : (fun n : ℕ => (b ^ n / (n.factorial : ℝ)) * P_pow_kernel n i j) =
        fun n => (b ^ n / (n.factorial : ℝ)) * freeWalk n (Int.natAbs ((i : ℤ) - (j : ℤ))) -
          (b ^ n / (n.factorial : ℝ)) * freeWalk n (i + j) := by
      ext n; rw [P_pow_kernel_eq_freeWalk]; simp only [h0, ↓reduceIte]; ring
    rw [hterm, (summable_freeWalk_series b _).tsum_sub (summable_freeWalk_series b _),
      tsum_freeWalk_eq_besselI, tsum_freeWalk_eq_besselI]

lemma expP_kernel_nonneg {b : ℝ} (hb : 0 ≤ b) (i j : ℕ) : 0 ≤ expP_kernel b i j := by
  rw [← tsum_P_pow_kernel_eq_expP_kernel]
  exact tsum_nonneg fun n => mul_nonneg (by positivity) (P_pow_kernel_nonneg n i j)

lemma expP_kernel_le_exp (b : ℝ) (i j : ℕ) : |expP_kernel b i j| ≤ Real.exp |b| := by
  rw [← tsum_P_pow_kernel_eq_expP_kernel, real_exp_eq_tsum]
  have hs : Summable (fun n : ℕ => ‖(b ^ n / (n.factorial : ℝ)) * P_pow_kernel n i j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (Real.summable_pow_div_factorial |b|)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ)),
      abs_of_nonneg (P_pow_kernel_nonneg n i j)]
    exact mul_le_of_le_one_right (by positivity) (P_pow_kernel_le_one n i j)
  have h1 := norm_tsum_le_tsum_norm hs
  rw [Real.norm_eq_abs] at h1
  refine le_trans h1 (hs.tsum_le_tsum (fun n => ?_) (Real.summable_pow_div_factorial |b|))
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ)),
    abs_of_nonneg (P_pow_kernel_nonneg n i j)]
  exact mul_le_of_le_one_right (by positivity) (P_pow_kernel_le_one n i j)

lemma expP_kernel_pos {b : ℝ} (hb : 0 < b) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    0 < expP_kernel b i j := by
  rw [← tsum_P_pow_kernel_eq_expP_kernel]
  set d : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))
  have hs : Summable (fun n : ℕ => (b ^ n / (n.factorial : ℝ)) * P_pow_kernel n i j) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (by positivity) (P_pow_kernel_nonneg n i j)) (fun n => ?_)
      (Real.summable_pow_div_factorial b)
    exact mul_le_of_le_one_right (by positivity) (P_pow_kernel_le_one n i j)
  have hterm_pos : 0 < (b ^ d / (d.factorial : ℝ)) * P_pow_kernel d i j := by
    have hP : P_pow_kernel d i j = 1 / (2 : ℝ) ^ d := by
      rw [P_pow_kernel_eq_freeWalk]
      have h0 : ¬ (i = 0 ∨ j = 0) := by omega
      simp only [h0, ↓reduceIte]
      have hfw1 : freeWalk d d = 1 / (2 : ℝ) ^ d := by
        simp [freeWalk]
      have hfw2 : freeWalk d (i + j) = 0 := by
        have hlt : d < i + j := by omega
        simp [freeWalk, hlt]
      change freeWalk d d - freeWalk d (i + j) = 1 / (2 : ℝ) ^ d
      rw [hfw1, hfw2, sub_zero]
    rw [hP]
    positivity
  have hle := hs.le_tsum d (fun n _ => mul_nonneg (by positivity) (P_pow_kernel_nonneg n i j))
  exact lt_of_lt_of_le hterm_pos hle

lemma expP_kernel_one_one_ge_one {b : ℝ} (hb : 0 ≤ b) : 1 ≤ expP_kernel b 1 1 := by
  rw [← tsum_P_pow_kernel_eq_expP_kernel]
  have hs : Summable (fun n : ℕ => (b ^ n / (n.factorial : ℝ)) * P_pow_kernel n 1 1) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (by positivity) (P_pow_kernel_nonneg n 1 1)) (fun n => ?_)
      (Real.summable_pow_div_factorial b)
    exact mul_le_of_le_one_right (by positivity) (P_pow_kernel_le_one n 1 1)
  have h0 : (b ^ 0 / ((0 : ℕ).factorial : ℝ)) * P_pow_kernel 0 1 1 = 1 := by
    simp [P_pow_kernel]
  rw [← h0]
  exact hs.le_tsum 0 (fun n _ => mul_nonneg (by positivity) (P_pow_kernel_nonneg n 1 1))

private lemma summable_prod_mul_of_nonneg {f g : ℕ → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ m, 0 ≤ g m) :
    Summable (fun p : ℕ × ℕ => f p.1 * g p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))]
  refine ⟨fun n => hg.mul_left (f n), ?_⟩
  have hEq : (fun n => ∑' m, f n * g m) = fun n => f n * ∑' m, g m := by
    ext n; exact tsum_mul_left
  rw [hEq]
  exact hf.mul_right _

private lemma tsum_mul_tsum_of_abs {f g : ℕ → ℝ}
    (hf : Summable (fun n => |f n|)) (hg : Summable (fun m => |g m|)) :
    (∑' n, f n) * (∑' m, g m) = ∑' p : ℕ × ℕ, f p.1 * g p.2 := by
  have hprod_abs := summable_prod_mul_of_nonneg hf hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hprod : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) :=
    hprod_abs.of_norm_bounded fun p => by rw [Real.norm_eq_abs, abs_mul]
  rw [hprod.tsum_prod]
  have h1 : (∑' n, ∑' m, f n * g m) = ∑' n, f n * ∑' m, g m := by
    congr 1; ext n; exact tsum_mul_left
  rw [h1, tsum_mul_right]

/-- Exact equivalence between the operator exponential `e^{bP} v` and the closed-form Bessel kernel
`applyKernel (expP_kernel b) v` for every `v ∈ ℓ¹` with `v 0 = 0`. -/
theorem expP_op_eq_applyKernel (b : ℝ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1 v) (i : ℕ) :
    expP_op b v i = applyKernel (expP_kernel b) v i := by
  unfold expP_op applyKernel
  let F : ℕ → ℕ → ℝ := fun n j => (b ^ n / (n.factorial : ℝ)) * (P_pow_kernel n i j * v j)
  have hfub : Summable (Function.uncurry F) := by
    have hprod : Summable (fun p : ℕ × ℕ => (|b| ^ p.1 / (p.1.factorial : ℝ)) * |v p.2|) :=
      summable_prod_mul_of_nonneg (f := fun n => |b| ^ n / (n.factorial : ℝ)) (g := fun j => |v j|)
        (Real.summable_pow_div_factorial |b|) hv (fun _ => by positivity) (fun _ => abs_nonneg _)
    refine Summable.of_norm_bounded hprod fun p => ?_
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow,
      abs_of_pos (by exact_mod_cast Nat.factorial_pos p.1 : (0 : ℝ) < (p.1.factorial : ℝ)),
      abs_of_nonneg (P_pow_kernel_nonneg p.1 i p.2)]
    have h1 : P_pow_kernel p.1 i p.2 * |v p.2| ≤ |v p.2| :=
      mul_le_of_le_one_left (abs_nonneg _) (P_pow_kernel_le_one p.1 i p.2)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h1 : (∑' n : ℕ, (b ^ n / (n.factorial : ℝ)) * P_op^[n] v i) =
      ∑' n : ℕ, ∑' j : ℕ, F n j := by
    congr 1; ext n
    dsimp only [F]
    rw [P_op_iter_eq_tsum n hv0 i, tsum_mul_left]
  rw [h1, ← hfub.tsum_comm]
  congr 1; ext j
  dsimp only [F]
  have hassoc : (fun n : ℕ => (b ^ n / (n.factorial : ℝ)) * (P_pow_kernel n i j * v j)) =
      fun n => ((b ^ n / (n.factorial : ℝ)) * P_pow_kernel n i j) * v j := by
    ext n; ring
  rw [hassoc, tsum_mul_right, tsum_P_pow_kernel_eq_expP_kernel]

/-- Standard basis state `e₁ = δ_{k, 1}` at the open top/bottom boundary. -/
def e1 (k : ℕ) : ℝ := if k = 1 then 1 else 0

lemma e1_zero : e1 0 = 0 := rfl

lemma e1_isL1 : IsL1 e1 := by
  refine summable_of_ne_finset_zero (s := {1}) fun k hk => ?_
  simp only [Finset.mem_singleton] at hk
  simp [e1, hk]

lemma e1_isL1k : IsL1k e1 := by
  refine summable_of_ne_finset_zero (s := {1}) fun k hk => ?_
  simp only [Finset.mem_singleton] at hk
  simp [e1, hk]

/-- Bottom/top rung applied to `e₁`: `(e^{bP} e₁)_k = (2 / b) * k * I_k(b)` for `b > 0`. -/
theorem expP_op_e1 {b : ℝ} (hb : 0 < b) (k : ℕ) :
    expP_op b e1 k = (2 / b) * v_start b k := by
  rw [expP_op_eq_applyKernel b e1_zero e1_isL1 k]
  unfold applyKernel
  have hsum : (∑' j : ℕ, expP_kernel b k j * e1 j) = expP_kernel b k 1 := by
    rw [tsum_eq_single 1]
    · simp [e1]
    · intro j hj; simp [e1, hj]
  rw [hsum]
  cases k with
  | zero => simp [expP_kernel, v_start]
  | succ k =>
    have hk : 1 ≤ k + 1 := Nat.succ_pos k
    simp only [expP_kernel, Nat.succ_ne_zero, one_ne_zero, or_self, ↓reduceIte]
    have habs : Int.natAbs (((k + 1 : ℕ) : ℤ) - (1 : ℕ)) = k := by omega
    rw [habs]
    have hrec := besselI_recurrence hk hb
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hrec
    rw [hrec]
    unfold v_start
    ring

lemma expP_op_zero_time {v : ℕ → ℝ} (_hv0 : v 0 = 0) (k : ℕ) : expP_op 0 v k = v k := by
  unfold expP_op
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

lemma expP_op_zero_index (b : ℝ) {v : ℕ → ℝ} (hv0 : v 0 = 0) : expP_op b v 0 = 0 := by
  unfold expP_op
  have : (fun n : ℕ => (b ^ n / (n.factorial : ℝ)) * P_op^[n] v 0) = fun _ => 0 := by
    ext n; rw [P_op_iter_zero n hv0, mul_zero]
  rw [this, tsum_zero]

lemma expP_op_summable_series (b : ℝ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1 v) (k : ℕ) :
    Summable (fun n : ℕ => (b ^ n / (n.factorial : ℝ)) * P_op^[n] v k) := by
  refine Summable.of_norm_bounded
    (g := fun n => (|b| ^ n / (n.factorial : ℝ)) * ∑' j : ℕ, |v j|)
    ((Real.summable_pow_div_factorial |b|).mul_right _) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))]
  exact mul_le_mul_of_nonneg_left (P_op_iter_abs_le n hv0 hv k) (by positivity)

lemma expP_op_add (b : ℝ) {u v : ℕ → ℝ} (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hu : IsL1 u) (hv : IsL1 v) (k : ℕ) :
    expP_op b (fun j => u j + v j) k = expP_op b u k + expP_op b v k := by
  unfold expP_op
  simp_rw [P_op_iter_add, mul_add]
  exact (expP_op_summable_series b hu0 hu k).tsum_add (expP_op_summable_series b hv0 hv k)

lemma expP_op_smul (b c : ℝ) (v : ℕ → ℝ) (k : ℕ) :
    expP_op b (fun j => c * v j) k = c * expP_op b v k := by
  unfold expP_op
  have h : (fun n : ℕ => (b ^ n / (n.factorial : ℝ)) * P_op^[n] (fun j => c * v j) k) =
      fun n => c * ((b ^ n / (n.factorial : ℝ)) * P_op^[n] v k) := by
    ext n; rw [P_op_iter_smul]; ring
  rw [h, tsum_mul_left]

lemma expP_op_isL1_and_le (b : ℝ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1 v) :
    IsL1 (expP_op b v) ∧ (∑' k : ℕ, |expP_op b v k|) ≤ Real.exp |b| * ∑' k : ℕ, |v k| := by
  let F : ℕ × ℕ → ℝ := fun p => (|b| ^ p.1 / (p.1.factorial : ℝ)) * |P_op^[p.1] v p.2|
  have hF0 : ∀ p, 0 ≤ F p := fun _ => by positivity
  have hfub : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    refine ⟨fun n => Summable.mul_left (|b| ^ n / (n.factorial : ℝ)) (P_op_iter_isL1_and_le n hv0 hv).1, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial |b|).mul_right (∑' j : ℕ, |v j|))
    dsimp only [F]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (P_op_iter_isL1_and_le n hv0 hv).2 (by positivity)
  have hsymm : Summable (fun p : ℕ × ℕ => F p.swap) := hfub.prod_symm
  have hcol_pair := (summable_prod_of_nonneg (fun p => hF0 p.swap)).mp hsymm
  have hrow_pair := (summable_prod_of_nonneg hF0).mp hfub
  have hcol : Summable (fun k : ℕ => ∑' n : ℕ, (|b| ^ n / (n.factorial : ℝ)) * |P_op^[n] v k|) :=
    hcol_pair.2
  have hpt : ∀ k : ℕ, |expP_op b v k| ≤
      ∑' n : ℕ, (|b| ^ n / (n.factorial : ℝ)) * |P_op^[n] v k| := by
    intro k
    have hsn : Summable (fun n : ℕ => ‖(b ^ n / (n.factorial : ℝ)) * P_op^[n] v k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hcol_pair.1 k)
      dsimp only [F, Prod.swap]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))]
    have h1 := norm_tsum_le_tsum_norm hsn
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 (le_of_eq ?_)
    congr 1; ext n
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))]
  have hL1 : IsL1 (expP_op b v) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hcol
  refine ⟨hL1, ?_⟩
  have hle1 := hL1.tsum_le_tsum hpt hcol
  have hcomm : (∑' k : ℕ, ∑' n : ℕ, (|b| ^ n / (n.factorial : ℝ)) * |P_op^[n] v k|) =
      ∑' n : ℕ, ∑' k : ℕ, (|b| ^ n / (n.factorial : ℝ)) * |P_op^[n] v k| :=
    hfub.tsum_comm
  rw [hcomm] at hle1
  have hle2 : (∑' n : ℕ, ∑' k : ℕ, (|b| ^ n / (n.factorial : ℝ)) * |P_op^[n] v k|) ≤
      ∑' n : ℕ, (|b| ^ n / (n.factorial : ℝ)) * (∑' j : ℕ, |v j|) := by
    refine Summable.tsum_le_tsum (fun n => ?_) hrow_pair.2
      ((Real.summable_pow_div_factorial |b|).mul_right _)
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (P_op_iter_isL1_and_le n hv0 hv).2 (by positivity)
  rw [tsum_mul_right, ← real_exp_eq_tsum] at hle2
  exact le_trans hle1 hle2

lemma expP_op_isL1k_and_le (b : ℝ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1k v) :
    IsL1k (expP_op b v) ∧
      (∑' k : ℕ, (k : ℝ) * |expP_op b v k|) ≤ Real.exp |b| * ∑' k : ℕ, (k : ℝ) * |v k| := by
  have hvL1 : IsL1 v := hv.isL1 hv0
  let F : ℕ × ℕ → ℝ := fun p => (|b| ^ p.1 / (p.1.factorial : ℝ)) * ((p.2 : ℝ) * |P_op^[p.1] v p.2|)
  have hF0 : ∀ p, 0 ≤ F p := fun _ => by positivity
  have hfub : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    refine ⟨fun n => Summable.mul_left (|b| ^ n / (n.factorial : ℝ)) (P_op_iter_isL1k_and_le n hv0 hv).1, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial |b|).mul_right (∑' j : ℕ, (j : ℝ) * |v j|))
    dsimp only [F]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (P_op_iter_isL1k_and_le n hv0 hv).2 (by positivity)
  have hsymm : Summable (fun p : ℕ × ℕ => F p.swap) := hfub.prod_symm
  have hcol_pair := (summable_prod_of_nonneg (fun p => hF0 p.swap)).mp hsymm
  have hrow_pair := (summable_prod_of_nonneg hF0).mp hfub
  have hcol : Summable (fun k : ℕ =>
      ∑' n : ℕ, (|b| ^ n / (n.factorial : ℝ)) * ((k : ℝ) * |P_op^[n] v k|)) :=
    hcol_pair.2
  have hpt : ∀ k : ℕ, (k : ℝ) * |expP_op b v k| ≤
      ∑' n : ℕ, (|b| ^ n / (n.factorial : ℝ)) * ((k : ℝ) * |P_op^[n] v k|) := by
    intro k
    have hsn : Summable (fun n : ℕ => (|b| ^ n / (n.factorial : ℝ)) * |P_op^[n] v k|) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        ((Real.summable_pow_div_factorial |b|).mul_right (∑' j : ℕ, |v j|))
      exact mul_le_mul_of_nonneg_left (P_op_iter_abs_le n hv0 hvL1 k) (by positivity)
    have hnorm : |expP_op b v k| ≤ ∑' n : ℕ, (|b| ^ n / (n.factorial : ℝ)) * |P_op^[n] v k| := by
      have h1 := norm_tsum_le_tsum_norm (f := fun n => (b ^ n / (n.factorial : ℝ)) * P_op^[n] v k)
        (by
          refine hsn.congr fun n => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
            abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))])
      rw [Real.norm_eq_abs] at h1
      refine le_trans h1 (le_of_eq ?_)
      congr 1; ext n
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg k)
    rw [← tsum_mul_left] at hmul
    refine le_trans hmul (le_of_eq ?_)
    congr 1; ext n; ring
  have hL1k : IsL1k (expP_op b v) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hcol
  refine ⟨hL1k, ?_⟩
  have hle1 := hL1k.tsum_le_tsum hpt hcol
  rw [hfub.tsum_comm] at hle1
  have hle2 : (∑' n : ℕ, ∑' k : ℕ, (|b| ^ n / (n.factorial : ℝ)) * ((k : ℝ) * |P_op^[n] v k|)) ≤
      ∑' n : ℕ, (|b| ^ n / (n.factorial : ℝ)) * (∑' j : ℕ, (j : ℝ) * |v j|) := by
    refine Summable.tsum_le_tsum (fun n => ?_) hrow_pair.2
      ((Real.summable_pow_div_factorial |b|).mul_right _)
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (P_op_iter_isL1k_and_le n hv0 hv).2 (by positivity)
  rw [tsum_mul_right, ← real_exp_eq_tsum] at hle2
  exact le_trans hle1 hle2

lemma expP_op_comm_P (b : ℝ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1 v) (k : ℕ) :
    P_op (expP_op b v) k = expP_op b (P_op v) k := by
  cases k with
  | zero => rw [P_op_zero, expP_op_zero_index b (P_op_zero v)]
  | succ k =>
    rw [P_op]
    unfold expP_op
    have hs1 := expP_op_summable_series b hv0 hv (k + 2)
    have hs2 := expP_op_summable_series b hv0 hv k
    rw [← hs1.tsum_add hs2, ← tsum_div_const]
    congr 1; ext n
    have hcomm : P_op (P_op^[n] v) = P_op^[n] (P_op v) := by
      rw [← Function.iterate_succ_apply' P_op n v, Function.iterate_succ_apply]
    have hpt : (P_op^[n] v (k + 2) + P_op^[n] v k) / 2 = P_op^[n] (P_op v) (k + 1) := by
      change P_op (P_op^[n] v) (k + 1) = P_op^[n] (P_op v) (k + 1)
      rw [hcomm]
    rw [← mul_add, mul_div_assoc, hpt]

/-- Derivative of `b ↦ expP_op b v k` is `expP_op b (P_op v) k = P_op (expP_op b v) k`. -/
theorem expP_op_hasDerivAt {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1 v) (k : ℕ) (b : ℝ) :
    HasDerivAt (fun x => expP_op x v k) (expP_op b (P_op v) k) b := by
  let R : ℝ := |b| + 1
  have hR : 0 ≤ R := by positivity
  let M : ℝ := ∑' j : ℕ, |v j|
  have hM : 0 ≤ M := tsum_nonneg fun _ => abs_nonneg _
  let g : ℕ → ℝ → ℝ := fun n x => (x ^ n / (n.factorial : ℝ)) * P_op^[n] v k
  let g' : ℕ → ℝ → ℝ := fun n x =>
    if n = 0 then 0 else (x ^ (n - 1) / ((n - 1).factorial : ℝ)) * P_op^[n] v k
  let u : ℕ → ℝ := fun n =>
    if n = 0 then 0 else (R ^ (n - 1) / ((n - 1).factorial : ℝ)) * M
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using (Real.summable_pow_div_factorial R).mul_right M
  have hderiv : ∀ n : ℕ, ∀ y ∈ Metric.ball b 1, HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
      have hconst : g 0 = fun _ => P_op^[0] v k := by ext z; simp [g]
      rw [hconst]
      simpa [g'] using hasDerivAt_const y (P_op^[0] v k)
    | succ n =>
      have h1 : HasDerivAt (fun z : ℝ => z ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y := by
        simpa using hasDerivAt_pow (n + 1) y
      have h2 := (h1.div_const ((n + 1).factorial : ℝ)).mul_const (P_op^[n + 1] v k)
      convert h2 using 1
      simp only [g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      push_cast
      rw [hfac]
      field_simp
  have hbound : ∀ n : ℕ, ∀ y ∈ Metric.ball b 1, ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hyR : |y| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have : |y| - |b| ≤ |y - b| := abs_sub_abs_le_abs_sub y b
      linarith
    rw [Real.norm_eq_abs]
    cases n with
    | zero => simp [g', u]
    | succ n =>
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [abs_mul, abs_div, abs_pow,
        abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))]
      have h1 : |y| ^ n / (n.factorial : ℝ) ≤ R ^ n / (n.factorial : ℝ) := by
        gcongr
      have h2 : |P_op^[n + 1] v k| ≤ M := P_op_iter_abs_le (n + 1) hv0 hv k
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball b 1).isPreconnected hderiv hbound (Metric.mem_ball_self zero_lt_one)
    (expP_op_summable_series b hv0 hv k) (Metric.mem_ball_self zero_lt_one)
  have hsum : (∑' n : ℕ, g' n b) = expP_op b (P_op v) k := by
    have hsg' : Summable (fun n : ℕ => g' n b) := by
      rw [← summable_nat_add_iff 1]
      have hEq : (fun n : ℕ => g' (n + 1) b) =
          fun n => (b ^ n / (n.factorial : ℝ)) * P_op^[n] (P_op v) k := by
        ext n
        simp only [g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Function.iterate_succ_apply]
      rw [hEq]
      exact expP_op_summable_series b (P_op_zero v) (P_op_isL1_and_le hv0 hv).1 k
    rw [hsg'.tsum_eq_zero_add]
    simp only [g', ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, zero_add]
    unfold expP_op
    rfl
  rw [hsum] at hmain
  exact hmain

/-! ### Elementary `TP_2` Proof for `e^{bP}` via `(I + (b/N) P)^N → e^{bP}` -/

/-- Total positivity of order 2 (`TP_2`) on `k ≥ 1`. -/
def IsTP2 (T : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j : ℕ, 0 ≤ T i j) ∧
  ∀ i₁ i₂ j₁ j₂ : ℕ, 1 ≤ i₁ → i₁ < i₂ → 1 ≤ j₁ → j₁ < j₂ →
    T i₁ j₂ * T i₂ j₁ ≤ T i₁ j₁ * T i₂ j₂

/-- Tridiagonal step kernel `I + h P` on `k ≥ 1`, zero on index `0`. -/
noncomputable def stepKernel (h : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 then 0
  else (if i = j then 1 else 0) +
    (h / 2) * ((if i + 1 = j then 1 else 0) + (if j + 1 = i then 1 else 0))

/-- `I + h P` is `TP_2` on `k ≥ 1` for all `0 ≤ h ≤ 2`. -/
theorem step_I_plus_hP_TP2 {h : ℝ} (hh0 : 0 ≤ h) (hh2 : h ≤ 2) :
    IsTP2 (stepKernel h) := by
  constructor
  · intro i j
    unfold stepKernel
    split_ifs <;> linarith
  · intro i₁ i₂ j₁ j₂ hi₁ hi hj₁ hj
    by_cases h12 : stepKernel h i₁ j₂ = 0
    · rw [h12, zero_mul]
      exact mul_nonneg (by unfold stepKernel; split_ifs <;> linarith)
        (by unfold stepKernel; split_ifs <;> linarith)
    · by_cases h21 : stepKernel h i₂ j₁ = 0
      · rw [h21, mul_zero]
        exact mul_nonneg (by unfold stepKernel; split_ifs <;> linarith)
          (by unfold stepKernel; split_ifs <;> linarith)
      · have hdist12 : j₂ ≤ i₁ + 1 := by
          by_contra hgt
          apply h12
          unfold stepKernel
          have hne1 : i₁ ≠ j₂ := by omega
          have hne2 : i₁ + 1 ≠ j₂ := by omega
          have hne3 : j₂ + 1 ≠ i₁ := by omega
          simp [hne1, hne2, hne3]
        have hdist21 : i₂ ≤ j₁ + 1 := by
          by_contra hgt
          apply h21
          unfold stepKernel
          have hne1 : i₂ ≠ j₁ := by omega
          have hne2 : i₂ + 1 ≠ j₁ := by omega
          have hne3 : j₁ + 1 ≠ i₂ := by omega
          simp [hne1, hne2, hne3]
        have heq_ij : i₁ = j₁ ∧ i₂ = i₁ + 1 ∧ j₂ = i₁ + 1 := by omega
        rcases heq_ij with ⟨rfl, rfl, rfl⟩
        have h0a : ¬ (i₁ = 0 ∨ i₁ = 0) := by omega
        have h0b : ¬ (i₁ = 0 ∨ i₁ + 1 = 0) := by omega
        have h0c : ¬ (i₁ + 1 = 0 ∨ i₁ = 0) := by omega
        have h0d : ¬ (i₁ + 1 = 0 ∨ i₁ + 1 = 0) := by omega
        unfold stepKernel
        simp only [h0a, h0b, h0c, h0d, ↓reduceIte,
          show i₁ ≠ i₁ + 1 by omega, show i₁ + 1 ≠ i₁ by omega,
          show ¬ (i₁ + 1 + 1 = i₁) by omega]
        norm_num
        nlinarith

/-- Finite-sum Cauchy–Binet composition preserves `TP_2` (for kernels vanishing at index `0`). -/
theorem cauchy_binet_TP2 {A B : ℕ → ℕ → ℝ} (M : ℕ → ℕ → ℕ)
    (hA0 : ∀ i, A i 0 = 0) (hA : IsTP2 A) (hB : IsTP2 B)
    (hM : ∀ i j k, M i j ≤ k → A i k * B k j = 0) :
    IsTP2 (fun i j => ∑ k ∈ Finset.range (M i j), A i k * B k j) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j)
  · intro i₁ i₂ j₁ j₂ hi₁ hi hj₁ hj
    set N : ℕ := max (max (M i₁ j₁) (M i₁ j₂)) (max (M i₂ j₁) (M i₂ j₂))
    have hgrow : ∀ i j, M i j ≤ N →
        (∑ k ∈ Finset.range (M i j), A i k * B k j) =
          ∑ k ∈ Finset.range N, A i k * B k j := by
      intro i j hle
      refine Finset.sum_subset (Finset.range_mono hle) fun k _ hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      exact hM i j k hk
    dsimp only
    rw [hgrow i₁ j₂ (le_trans (le_max_right _ _) (le_max_left _ _)),
      hgrow i₂ j₁ (le_trans (le_max_left _ _) (le_max_right _ _)),
      hgrow i₁ j₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
      hgrow i₂ j₂ (le_trans (le_max_right _ _) (le_max_right _ _))]
    have hdiff :
        2 * ((∑ k ∈ Finset.range N, A i₁ k * B k j₁) * (∑ l ∈ Finset.range N, A i₂ l * B l j₂) -
             (∑ k ∈ Finset.range N, A i₁ k * B k j₂) * (∑ l ∈ Finset.range N, A i₂ l * B l j₁)) =
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          (A i₁ k * A i₂ l - A i₁ l * A i₂ k) * (B k j₁ * B l j₂ - B k j₂ * B l j₁) := by
      have h1 : (∑ k ∈ Finset.range N, A i₁ k * B k j₁) * (∑ l ∈ Finset.range N, A i₂ l * B l j₂) =
          ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, A i₁ k * B k j₁ * (A i₂ l * B l j₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.mul_sum ..
      have h2 : (∑ k ∈ Finset.range N, A i₁ k * B k j₂) * (∑ l ∈ Finset.range N, A i₂ l * B l j₁) =
          ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, A i₁ k * B k j₂ * (A i₂ l * B l j₁) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.mul_sum ..
      have hswap : (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          (A i₁ k * B k j₁ * (A i₂ l * B l j₂) - A i₁ k * B k j₂ * (A i₂ l * B l j₁))) =
          ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          (A i₁ l * B l j₁ * (A i₂ k * B k j₂) - A i₁ l * B l j₂ * (A i₂ k * B k j₁)) :=
        Finset.sum_comm
      rw [h1, h2, ← Finset.sum_sub_distrib]
      have hsub : ∀ k ∈ Finset.range N,
          (∑ l ∈ Finset.range N, A i₁ k * B k j₁ * (A i₂ l * B l j₂)) -
            (∑ l ∈ Finset.range N, A i₁ k * B k j₂ * (A i₂ l * B l j₁)) =
          ∑ l ∈ Finset.range N,
            (A i₁ k * B k j₁ * (A i₂ l * B l j₂) - A i₁ k * B k j₂ * (A i₂ l * B l j₁)) :=
        fun k _ => (Finset.sum_sub_distrib ..).symm
      rw [Finset.sum_congr rfl hsub]
      calc
        2 * (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
            (A i₁ k * B k j₁ * (A i₂ l * B l j₂) - A i₁ k * B k j₂ * (A i₂ l * B l j₁)))
            = (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
                (A i₁ k * B k j₁ * (A i₂ l * B l j₂) - A i₁ k * B k j₂ * (A i₂ l * B l j₁))) +
              (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
                (A i₁ l * B l j₁ * (A i₂ k * B k j₂) - A i₁ l * B l j₂ * (A i₂ k * B k j₁))) := by
              nth_rw 1 [two_mul]; rw [hswap]
        _ = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
              (A i₁ k * A i₂ l - A i₁ l * A i₂ k) * (B k j₁ * B l j₂ - B k j₂ * B l j₁) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => by ring
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (A i₁ k * A i₂ l - A i₁ l * A i₂ k) * (B k j₁ * B l j₂ - B k j₂ * B l j₁) := by
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
      by_cases hk0 : k = 0
      · subst hk0; simp [hA0]
      · by_cases hl0 : l = 0
        · subst hl0; simp [hA0]
        · rcases lt_trichotomy k l with hkl | rfl | hlk
          · have h1 : 0 ≤ A i₁ k * A i₂ l - A i₁ l * A i₂ k := by
              linarith [hA.2 i₁ i₂ k l hi₁ hi (by omega) hkl]
            have h2 : 0 ≤ B k j₁ * B l j₂ - B k j₂ * B l j₁ := by
              linarith [hB.2 k l j₁ j₂ (by omega) hkl hj₁ hj]
            exact mul_nonneg h1 h2
          · simp
          · have h1 : A i₁ k * A i₂ l - A i₁ l * A i₂ k ≤ 0 := by
              linarith [hA.2 i₁ i₂ l k hi₁ hi (by omega) hlk]
            have h2 : B k j₁ * B l j₂ - B k j₂ * B l j₁ ≤ 0 := by
              linarith [hB.2 l k j₁ j₂ (by omega) hlk hj₁ hj]
            exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    linarith

/-- Iterated finite-sum power `(I + h P)^N` of `stepKernel h`. -/
noncomputable def stepPow (h : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => if i = 0 ∨ j = 0 then 0 else if i = j then 1 else 0
  | N + 1, i, j => ∑ k ∈ Finset.range (i + 2), stepKernel h i k * stepPow h N k j

lemma stepKernel_zero_col (h : ℝ) (i : ℕ) : stepKernel h i 0 = 0 := by
  simp [stepKernel]

lemma stepKernel_support (h : ℝ) (i k : ℕ) (hk : i + 2 ≤ k) : stepKernel h i k = 0 := by
  unfold stepKernel
  have h1 : i ≠ k := by omega
  have h2 : i + 1 ≠ k := by omega
  have h3 : k + 1 ≠ i := by omega
  simp [h1, h2, h3]

lemma stepPow_TP2 {h : ℝ} (hh0 : 0 ≤ h) (hh2 : h ≤ 2) (N : ℕ) : IsTP2 (stepPow h N) := by
  induction N with
  | zero =>
    constructor
    · intro i j; unfold stepPow; split_ifs <;> norm_num
    · intro i₁ i₂ j₁ j₂ hi₁ hi hj₁ hj
      unfold stepPow
      split_ifs <;> first | omega | norm_num
  | succ N ih =>
    exact cauchy_binet_TP2 (fun i _ => i + 2) (stepKernel_zero_col h)
      (step_I_plus_hP_TP2 hh0 hh2) ih (fun i _ k hk => by rw [stepKernel_support h i k hk, zero_mul])

lemma stepPow_zero_row (h : ℝ) (N j : ℕ) : stepPow h N 0 j = 0 := by
  cases N with
  | zero => simp [stepPow]
  | succ N =>
    rw [stepPow]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [stepKernel]

lemma stepPow_succ_eq (h : ℝ) (N i j : ℕ) :
    stepPow h (N + 1) i j =
      if i = 0 then 0
      else stepPow h N i j + h * P_op (fun k => stepPow h N k j) i := by
  cases i with
  | zero => simp [stepPow_zero_row]
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [stepPow]
    have hsplit : ∀ k ∈ Finset.range (i + 1 + 2),
        stepKernel h (i + 1) k * stepPow h N k j =
          (if k = i + 1 then stepPow h N (i + 1) j else 0) +
          (h / 2) * (if k = i + 2 then stepPow h N (i + 2) j else 0) +
          (h / 2) * (if k = i then stepPow h N i j else 0) := by
      intro k _
      by_cases hk0 : k = 0
      · subst hk0
        rcases eq_or_ne i 0 with rfl | hne
        · simp [stepKernel, stepPow_zero_row]
        · simp [stepKernel, hne.symm]
      · unfold stepKernel
        have h0 : ¬ (i + 1 = 0 ∨ k = 0) := by omega
        simp only [h0, ↓reduceIte]
        by_cases h1 : k = i + 1
        · subst h1
          have e1 : ¬ (i + 1 + 1 = i + 1) := by omega
          have e2 : ¬ (i + 1 = i + 2) := by omega
          have e3 : ¬ (i + 1 = i) := by omega
          simp only [↓reduceIte, e1, e2, e3]
          ring
        · by_cases h2 : k = i + 2
          · subst h2
            have e1 : i + 1 ≠ i + 2 := by omega
            have e2 : ¬ (i + 2 + 1 = i + 1) := by omega
            have e3 : i + 2 ≠ i := by omega
            simp only [↓reduceIte, h1, e1, e2, e3]
            ring
          · by_cases h3 : k = i
            · rw [h3]
              have e1 : i + 1 ≠ i := by omega
              have e2 : ¬ (i + 1 + 1 = i) := by omega
              have e3 : i ≠ i + 2 := by omega
              have e4 : i ≠ i + 1 := by omega
              simp only [↓reduceIte, e1, e2, e3, e4]
              ring
            · have e1 : i + 1 ≠ k := by omega
              have e2 : i + 1 + 1 ≠ k := by omega
              have e3 : k + 1 ≠ i + 1 := by omega
              simp only [↓reduceIte, e1, e2, e3, h1, h2, h3]
              ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    have m1 : i + 1 ∈ Finset.range (i + 1 + 2) := Finset.mem_range.mpr (by omega)
    have m2 : i + 2 ∈ Finset.range (i + 1 + 2) := Finset.mem_range.mpr (by omega)
    have m3 : i ∈ Finset.range (i + 1 + 2) := Finset.mem_range.mpr (by omega)
    simp only [m1, m2, m3, ↓reduceIte, P_op]
    ring

/-- Exact binomial expansion of `(I + h P)^N` in terms of `P_pow_kernel`. -/
theorem stepPow_eq_binomial (h : ℝ) (N i j : ℕ) :
    stepPow h N i j =
      ∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * h ^ m * P_pow_kernel m i j := by
  induction N generalizing i with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      pow_zero, mul_one, one_mul]
    unfold stepPow P_pow_kernel
    simp only [Function.iterate_zero, id_eq]
    by_cases hj : j = 0
    · simp [hj]
    · by_cases hi : i = 0
      · simp [hi, hj, Ne.symm hj]
      · simp only [hi, hj, or_self, ↓reduceIte]
  | succ N ih =>
    rw [stepPow_succ_eq]
    cases i with
    | zero =>
      simp only [↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [P_pow_kernel_eq_freeWalk]; simp
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, P_op]
      rw [ih (i + 1), ih (i + 2), ih i]
      have hP_sum : (∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * h ^ m * P_pow_kernel m (i + 2) j +
          ∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * h ^ m * P_pow_kernel m i j) / 2 =
          ∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * h ^ m * P_pow_kernel (m + 1) (i + 1) j := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hstep : P_pow_kernel (m + 1) (i + 1) j =
            (P_pow_kernel m (i + 2) j + P_pow_kernel m i j) / 2 := by
          by_cases hj : j = 0
          · simp [P_pow_kernel, hj]
          · simp only [P_pow_kernel, hj, ↓reduceIte, Function.iterate_succ_apply', P_op]
        rw [hstep]; ring
      rw [hP_sum, Finset.mul_sum]
      have hshift : (∑ m ∈ Finset.range (N + 1),
          h * ((N.choose m : ℝ) * h ^ m * P_pow_kernel (m + 1) (i + 1) j)) =
          ∑ m ∈ Finset.range (N + 1),
            (N.choose m : ℝ) * h ^ (m + 1) * P_pow_kernel (m + 1) (i + 1) j := by
        refine Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
      rw [hshift]
      have hA : (∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * h ^ m * P_pow_kernel m (i + 1) j) =
          (N.choose 0 : ℝ) * h ^ 0 * P_pow_kernel 0 (i + 1) j +
          ∑ m ∈ Finset.range N, (N.choose (m + 1) : ℝ) * h ^ (m + 1) * P_pow_kernel (m + 1) (i + 1) j := by
        rw [Finset.sum_range_succ']
        ring
      have hB : (∑ m ∈ Finset.range (N + 1),
          (N.choose m : ℝ) * h ^ (m + 1) * P_pow_kernel (m + 1) (i + 1) j) =
          (∑ m ∈ Finset.range N, (N.choose m : ℝ) * h ^ (m + 1) * P_pow_kernel (m + 1) (i + 1) j) +
          (N.choose N : ℝ) * h ^ (N + 1) * P_pow_kernel (N + 1) (i + 1) j :=
        Finset.sum_range_succ _ N
      have hRHS : (∑ m ∈ Finset.range (N + 1 + 1),
          ((N + 1).choose m : ℝ) * h ^ m * P_pow_kernel m (i + 1) j) =
          ((N + 1).choose 0 : ℝ) * h ^ 0 * P_pow_kernel 0 (i + 1) j +
          (∑ m ∈ Finset.range N,
            ((N + 1).choose (m + 1) : ℝ) * h ^ (m + 1) * P_pow_kernel (m + 1) (i + 1) j) +
          ((N + 1).choose (N + 1) : ℝ) * h ^ (N + 1) * P_pow_kernel (N + 1) (i + 1) j := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        ring
      rw [hA, hB, hRHS]
      have hmid : (∑ m ∈ Finset.range N,
          ((N + 1).choose (m + 1) : ℝ) * h ^ (m + 1) * P_pow_kernel (m + 1) (i + 1) j) =
          (∑ m ∈ Finset.range N,
            (N.choose (m + 1) : ℝ) * h ^ (m + 1) * P_pow_kernel (m + 1) (i + 1) j) +
          (∑ m ∈ Finset.range N,
            (N.choose m : ℝ) * h ^ (m + 1) * P_pow_kernel (m + 1) (i + 1) j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hp : ((N + 1).choose (m + 1) : ℝ) = (N.choose m : ℝ) + (N.choose (m + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ N m
        rw [hp]; ring
      rw [hmid]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
      ring

private lemma choose_div_pow_le_inv_fact (N m : ℕ) :
    (N.choose m : ℝ) / (N : ℝ) ^ m ≤ 1 / (m.factorial : ℝ) := by
  by_cases hN : N = 0
  · subst hN
    cases m with
    | zero => simp
    | succ m => simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [div_le_div_iff₀ (pow_pos hNpos m) hmf, one_mul]
    have h1 : (N.choose m : ℝ) * (m.factorial : ℝ) = (N.descFactorial m : ℝ) := by
      have := Nat.descFactorial_eq_factorial_mul_choose N m
      have h' : (N.descFactorial m : ℝ) = (m.factorial : ℝ) * (N.choose m : ℝ) := by
        exact_mod_cast this
      linarith
    rw [h1]
    have hle : N.descFactorial m ≤ N ^ m := Nat.descFactorial_le_pow N m
    exact_mod_cast hle

private lemma tendsto_choose_div_pow (m : ℕ) :
    Tendsto (fun N : ℕ => (N.choose m : ℝ) / (N : ℝ) ^ m) atTop (nhds (1 / (m.factorial : ℝ))) := by
  have hprod : Tendsto (fun N : ℕ => ∏ r ∈ Finset.range m, (1 - (r : ℝ) / (N : ℝ)))
      atTop (nhds 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.prod_range_succ]
      have h0 : Tendsto (fun N : ℕ => (m : ℝ) / (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
      have h1 : Tendsto (fun N : ℕ => 1 - (m : ℝ) / (N : ℝ)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub h0
      simpa using ih.mul h1
  have hdiv : Tendsto (fun N : ℕ => (∏ r ∈ Finset.range m, (1 - (r : ℝ) / (N : ℝ))) / (m.factorial : ℝ))
      atTop (nhds (1 / (m.factorial : ℝ))) :=
    hprod.div_const (m.factorial : ℝ)
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max m 1)] with N hN
  have hNm : m ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hdesc_eq : (∏ r ∈ Finset.range m, ((N : ℝ) - (r : ℝ))) = (N.descFactorial m : ℝ) := by
    clear hdiv hprod hN hN1 hNpos hmf
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ]
      have hsub : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
      push_cast
      rw [hsub]
      ring
  have hprod_eq : (∏ r ∈ Finset.range m, (1 - (r : ℝ) / (N : ℝ))) =
      (N.descFactorial m : ℝ) / (N : ℝ) ^ m := by
    rw [← hdesc_eq]
    have hpow : (N : ℝ) ^ m = ∏ _x ∈ Finset.range m, (N : ℝ) := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    field_simp [hNpos.ne']
  have hch : (N.descFactorial m : ℝ) = (m.factorial : ℝ) * (N.choose m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N m
  rw [hprod_eq, hch]
  field_simp [hmf, (pow_pos hNpos m).ne']

/-- Entrywise convergence `(I + (b/N) P)^N → e^{bP}`. -/
theorem tendsto_stepPow_expP_kernel (b : ℝ) (i j : ℕ) :
    Tendsto (fun N : ℕ => stepPow (b / (N : ℝ)) N i j) atTop (nhds (expP_kernel b i j)) := by
  rw [← tsum_P_pow_kernel_eq_expP_kernel]
  let f : ℕ → ℕ → ℝ := fun N m =>
    if m ≤ N then ((N.choose m : ℝ) / (N : ℝ) ^ m) * b ^ m * P_pow_kernel m i j else 0
  have hEq : ∀ N : ℕ, stepPow (b / (N : ℝ)) N i j = ∑' m : ℕ, f N m := by
    intro N
    rw [stepPow_eq_binomial]
    symm
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hle : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [f, hle, ↓reduceIte, div_pow]
      ring
    · intro m hm
      have hgt : ¬ m ≤ N := by
        rw [Finset.mem_range] at hm; omega
      simp [f, hgt]
  simp_rw [hEq]
  refine tendsto_tsum_of_dominated_convergence (bound := fun m => |b| ^ m / (m.factorial : ℝ))
    (Real.summable_pow_div_factorial |b|) ?_ ?_
  · intro m
    have h1 := ((tendsto_choose_div_pow m).mul_const (b ^ m)).mul_const (P_pow_kernel m i j)
    have hlim : 1 / (m.factorial : ℝ) * b ^ m * P_pow_kernel m i j =
        (b ^ m / (m.factorial : ℝ)) * P_pow_kernel m i j := by ring
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m] with N hN
    simp [f, hN]
  · filter_upwards with N
    intro m
    rw [Real.norm_eq_abs]
    dsimp only [f]
    split_ifs with hle
    · rw [abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (P_pow_kernel_nonneg m i j)]
      have h1 := choose_div_pow_le_inv_fact N m
      have h2 := P_pow_kernel_le_one m i j
      have hnn : 0 ≤ (N.choose m : ℝ) / (N : ℝ) ^ m * |b| ^ m := by positivity
      calc
        (N.choose m : ℝ) / (N : ℝ) ^ m * |b| ^ m * P_pow_kernel m i j
            ≤ (N.choose m : ℝ) / (N : ℝ) ^ m * |b| ^ m * 1 :=
              mul_le_mul_of_nonneg_left h2 hnn
        _ ≤ (1 / (m.factorial : ℝ)) * |b| ^ m * 1 := by
              rw [mul_one, mul_one]
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = |b| ^ m / (m.factorial : ℝ) := by ring
    · rw [abs_zero]; positivity

/-- **`expP_TP2`**: The heat kernel `e^{bP}` is `TP_2` on `k ≥ 1` for all `b ≥ 0`. -/
theorem expP_TP2 {b : ℝ} (hb : 0 ≤ b) : IsTP2 (expP_kernel b) := by
  refine ⟨expP_kernel_nonneg hb, ?_⟩
  intro i₁ i₂ j₁ j₂ hi₁ hi hj₁ hj
  have hL := (tendsto_stepPow_expP_kernel b i₁ j₂).mul (tendsto_stepPow_expP_kernel b i₂ j₁)
  have hR := (tendsto_stepPow_expP_kernel b i₁ j₁).mul (tendsto_stepPow_expP_kernel b i₂ j₂)
  refine le_of_tendsto_of_tendsto hL hR ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge b
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNb : b ≤ (N : ℝ) := le_trans hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hh0 : 0 ≤ b / (N : ℝ) := div_nonneg hb (by linarith)
  have hh2 : b / (N : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact (stepPow_TP2 hh0 hh2 N).2 i₁ i₂ j₁ j₂ hi₁ hi hj₁ hj

/-! ### Signed-Sequence `TP_2` Ratio Preservation, Commutator `K e^{bP}`, `A3_of_A1`, and Rung Preservation -/

/-- **Signed-sequence `TP_2` ratio preservation (nondecreasing order):**
For any bounded `TP_2` kernel `T` with `T i 0 = 0`, any `u, v ∈ ℓ¹` (`u` may be signed!)
with `u 0 = v 0 = 0` and `u j₁ * v j₂ ≤ u j₂ * v j₁` for all `1 ≤ j₁ < j₂`,
we have `(T u)_{i₁} * (T v)_{i₂} ≤ (T u)_{i₂} * (T v)_{i₁}` for all `1 ≤ i₁ < i₂`. -/
theorem signed_TP2_preserves_ratio_inc {T : ℕ → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hT_le : ∀ i j, T i j ≤ M) (hT0 : ∀ i, T i 0 = 0) (hT : IsTP2 T)
    {u v : ℕ → ℝ} (hu : IsL1 u) (hv : IsL1 v)
    (hord : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ < j₂ → u j₁ * v j₂ ≤ u j₂ * v j₁)
    {i₁ i₂ : ℕ} (hi₁ : 1 ≤ i₁) (hi : i₁ < i₂) :
    applyKernel T u i₁ * applyKernel T v i₂ ≤ applyKernel T u i₂ * applyKernel T v i₁ := by
  have hsum_abs : ∀ i (w : ℕ → ℝ), IsL1 w → Summable (fun j => |T i j * w j|) := by
    intro i w hw
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) (hw.mul_left M)
    rw [abs_mul, abs_of_nonneg (hT.1 i j)]
    exact mul_le_mul_of_nonneg_right (hT_le i j) (abs_nonneg _)
  have hprod_eq : ∀ a b : ℕ,
      applyKernel T u a * applyKernel T v b =
        ∑' p : ℕ × ℕ, (T a p.1 * u p.1) * (T b p.2 * v p.2) := by
    intro a b
    exact tsum_mul_tsum_of_abs (hsum_abs a u hu) (hsum_abs b v hv)
  have hs1 : Summable (fun p : ℕ × ℕ => (T i₂ p.1 * u p.1) * (T i₁ p.2 * v p.2)) :=
    (summable_prod_mul_of_nonneg (f := fun j => |T i₂ j * u j|) (g := fun j => |T i₁ j * v j|)
      (hsum_abs i₂ u hu) (hsum_abs i₁ v hv)
      (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_norm_bounded fun p => by
        rw [Real.norm_eq_abs, abs_mul]
  have hs2 : Summable (fun p : ℕ × ℕ => (T i₁ p.1 * u p.1) * (T i₂ p.2 * v p.2)) :=
    (summable_prod_mul_of_nonneg (f := fun j => |T i₁ j * u j|) (g := fun j => |T i₂ j * v j|)
      (hsum_abs i₁ u hu) (hsum_abs i₂ v hv)
      (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_norm_bounded fun p => by
        rw [Real.norm_eq_abs, abs_mul]
  have hsub := hs1.sub hs2
  have hswap : (∑' p : ℕ × ℕ,
      ((T i₂ p.1 * u p.1) * (T i₁ p.2 * v p.2) - (T i₁ p.1 * u p.1) * (T i₂ p.2 * v p.2))) =
      ∑' p : ℕ × ℕ,
      ((T i₂ p.2 * u p.2) * (T i₁ p.1 * v p.1) - (T i₁ p.2 * u p.2) * (T i₂ p.1 * v p.1)) := by
    let F : ℕ × ℕ → ℝ := fun p =>
      (T i₂ p.1 * u p.1) * (T i₁ p.2 * v p.2) - (T i₁ p.1 * u p.1) * (T i₂ p.2 * v p.2)
    exact ((Equiv.prodComm ℕ ℕ).tsum_eq F).symm
  have hsub_swap : Summable (fun p : ℕ × ℕ =>
      (T i₂ p.2 * u p.2) * (T i₁ p.1 * v p.1) - (T i₁ p.2 * u p.2) * (T i₂ p.1 * v p.1)) :=
    hsub.prod_symm
  have h2diff :
      2 * (applyKernel T u i₂ * applyKernel T v i₁ - applyKernel T u i₁ * applyKernel T v i₂) =
      ∑' p : ℕ × ℕ,
        (T i₁ p.1 * T i₂ p.2 - T i₁ p.2 * T i₂ p.1) * (u p.2 * v p.1 - u p.1 * v p.2) := by
    rw [hprod_eq i₂ i₁, hprod_eq i₁ i₂, ← hs1.tsum_sub hs2]
    calc
      2 * (∑' p : ℕ × ℕ, ((T i₂ p.1 * u p.1) * (T i₁ p.2 * v p.2) -
            (T i₁ p.1 * u p.1) * (T i₂ p.2 * v p.2)))
          = (∑' p : ℕ × ℕ, ((T i₂ p.1 * u p.1) * (T i₁ p.2 * v p.2) -
              (T i₁ p.1 * u p.1) * (T i₂ p.2 * v p.2))) +
            (∑' p : ℕ × ℕ, ((T i₂ p.2 * u p.2) * (T i₁ p.1 * v p.1) -
              (T i₁ p.2 * u p.2) * (T i₂ p.1 * v p.1))) := by
            nth_rw 1 [two_mul]; rw [hswap]
      _ = ∑' p : ℕ × ℕ,
            (((T i₂ p.1 * u p.1) * (T i₁ p.2 * v p.2) - (T i₁ p.1 * u p.1) * (T i₂ p.2 * v p.2)) +
             ((T i₂ p.2 * u p.2) * (T i₁ p.1 * v p.1) - (T i₁ p.2 * u p.2) * (T i₂ p.1 * v p.1))) :=
            (hsub.tsum_add hsub_swap).symm
      _ = ∑' p : ℕ × ℕ,
            (T i₁ p.1 * T i₂ p.2 - T i₁ p.2 * T i₂ p.1) * (u p.2 * v p.1 - u p.1 * v p.2) := by
            congr 1; ext p; ring
  have hnn : 0 ≤ ∑' p : ℕ × ℕ,
      (T i₁ p.1 * T i₂ p.2 - T i₁ p.2 * T i₂ p.1) * (u p.2 * v p.1 - u p.1 * v p.2) := by
    refine tsum_nonneg fun ⟨j₁, j₂⟩ => ?_
    by_cases hj1 : j₁ = 0
    · subst hj1; simp [hT0]
    · by_cases hj2 : j₂ = 0
      · subst hj2; simp [hT0]
      · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · have h1 : 0 ≤ T i₁ j₁ * T i₂ j₂ - T i₁ j₂ * T i₂ j₁ := by
            linarith [hT.2 i₁ i₂ j₁ j₂ hi₁ hi (by omega) hlt]
          have h2 : 0 ≤ u j₂ * v j₁ - u j₁ * v j₂ := by
            linarith [hord j₁ j₂ (by omega) hlt]
          exact mul_nonneg h1 h2
        · simp
        · have h1 : T i₁ j₁ * T i₂ j₂ - T i₁ j₂ * T i₂ j₁ ≤ 0 := by
            linarith [hT.2 i₁ i₂ j₂ j₁ hi₁ hi (by omega) hgt]
          have h2 : u j₂ * v j₁ - u j₁ * v j₂ ≤ 0 := by
            linarith [hord j₂ j₁ (by omega) hgt]
          exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have _ := hM
  linarith

/-- **Signed-sequence `TP_2` ratio preservation (nonincreasing order):**
obtained from `signed_TP2_preserves_ratio_inc` by negating `u`. -/
theorem signed_TP2_preserves_ratio_dec {T : ℕ → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hT_le : ∀ i j, T i j ≤ M) (hT0 : ∀ i, T i 0 = 0) (hT : IsTP2 T)
    {u v : ℕ → ℝ} (hu : IsL1 u) (hv : IsL1 v)
    (hord : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ < j₂ → u j₂ * v j₁ ≤ u j₁ * v j₂)
    {i₁ i₂ : ℕ} (hi₁ : 1 ≤ i₁) (hi : i₁ < i₂) :
    applyKernel T u i₂ * applyKernel T v i₁ ≤ applyKernel T u i₁ * applyKernel T v i₂ := by
  have hu_neg : IsL1 (fun j => -u j) := by simpa [IsL1, abs_neg] using hu
  have hord_neg : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ < j₂ → (-u j₁) * v j₂ ≤ (-u j₂) * v j₁ := by
    intro j₁ j₂ hj₁ hlt; linarith [hord j₁ j₂ hj₁ hlt]
  have hres := signed_TP2_preserves_ratio_inc hM hT_le hT0 hT hu_neg hv hord_neg hi₁ hi
  have hneg : ∀ i, applyKernel T (fun j => -u j) i = -applyKernel T u i := by
    intro i; unfold applyKernel; simp_rw [mul_neg]; exact tsum_neg
  rw [hneg i₁, hneg i₂] at hres
  linarith

/-- Exact commutator identity `[K, P] = 4 (1 - P^2)` on half-line sequences with `v 0 = 0`. -/
theorem comm_K_P {v : ℕ → ℝ} (hv0 : v 0 = 0) (k : ℕ) :
    K_op (P_op v) k - P_op (K_op v) k = 4 * (v k - P_op (P_op v) k) := by
  cases k with
  | zero => simp [K_op, P_op, hv0]
  | succ k =>
    cases k with
    | zero =>
      simp only [K_op, P_op]
      norm_num
      ring
    | succ k =>
      simp only [K_op, P_op]
      push_cast
      ring

private lemma K_op_P_op_iter (n : ℕ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (k : ℕ) :
    K_op (P_op^[n] v) k =
      P_op^[n] (K_op v) k +
        4 * (n : ℝ) * P_op^[n - 1] (fun j => v j - P_op (P_op v) j) k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hcomm := comm_K_P (P_op_iter_zero n hv0) k
    have hK_eq : K_op (P_op (P_op^[n] v)) k =
        P_op (K_op (P_op^[n] v)) k + 4 * (P_op^[n] v k - P_op (P_op (P_op^[n] v)) k) := by
      linarith
    rw [hK_eq]
    have hP_ih : P_op (K_op (P_op^[n] v)) k =
        P_op (P_op^[n] (K_op v)) k +
          4 * (n : ℝ) * P_op (P_op^[n - 1] (fun j => v j - P_op (P_op v) j)) k := by
      have hfun : K_op (P_op^[n] v) = fun j =>
          P_op^[n] (K_op v) j + 4 * (n : ℝ) * P_op^[n - 1] (fun m => v m - P_op (P_op v) m) j := by
        ext j; exact ih j
      rw [hfun, P_op_add, P_op_smul]
    rw [hP_ih]
    have hP_sub : P_op^[n] v k - P_op (P_op (P_op^[n] v)) k =
        P_op^[n] (fun j => v j - P_op (P_op v) j) k := by
      rw [P_op_iter_sub]
      have hcomm2 : P_op (P_op (P_op^[n] v)) = P_op^[n] (P_op (P_op v)) := by
        have h1 : P_op (P_op^[n] v) = P_op^[n] (P_op v) := by
          rw [← Function.iterate_succ_apply' P_op n v, Function.iterate_succ_apply]
        rw [h1, ← Function.iterate_succ_apply' P_op n (P_op v), Function.iterate_succ_apply]
      rw [hcomm2]
    rw [hP_sub]
    have hstep1 : P_op (P_op^[n] (K_op v)) k = P_op^[n + 1] (K_op v) k := by
      rw [← Function.iterate_succ_apply' P_op n (K_op v)]
    rw [hstep1, Nat.add_sub_cancel]
    cases n with
    | zero =>
      simp
    | succ n =>
      have hstep2 : P_op (P_op^[n + 1 - 1] (fun j => v j - P_op (P_op v) j)) k =
          P_op^[n + 1] (fun j => v j - P_op (P_op v) j) k := by
        rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply' P_op n (fun j => v j - P_op (P_op v) j)]
      rw [hstep2]
      push_cast
      ring

/-- Exact commutator with the heat semigroup on `ℓ¹(k)`:
`K (e^{bP} v) = e^{bP} (K v + 4 b (v - P^2 v))`. -/
theorem K_expP_comm (b : ℝ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1k v) (k : ℕ) :
    K_op (expP_op b v) k =
      expP_op b (fun j => K_op v j + 4 * b * (v j - P_op (P_op v) j)) k := by
  have hvL1 : IsL1 v := hv.isL1 hv0
  have hPvL1 : IsL1 (P_op v) := (P_op_isL1_and_le hv0 hvL1).1
  have hP2vL1 : IsL1 (P_op (P_op v)) := (P_op_isL1_and_le (P_op_zero v) hPvL1).1
  have hKvL1 : IsL1 (K_op v) := K_op_isL1 hv0 hv
  have hdiff0 : (fun j => v j - P_op (P_op v) j) 0 = 0 := by simp [hv0, P_op_zero]
  have hdiffL1 : IsL1 (fun j => v j - P_op (P_op v) j) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun j => abs_sub (v j) (P_op (P_op v) j)) (hvL1.add hP2vL1)
  have hscaled0 : (fun j => 4 * b * (v j - P_op (P_op v) j)) 0 = 0 := by simp [hdiff0]
  have hscaledL1 : IsL1 (fun j => 4 * b * (v j - P_op (P_op v) j)) := by
    have : (fun j => |4 * b * (v j - P_op (P_op v) j)|) =
        fun j => |4 * b| * |v j - P_op (P_op v) j| := by ext j; rw [abs_mul]
    rw [IsL1, this]
    exact hdiffL1.mul_left _
  rw [expP_op_add b (K_op_zero v) hscaled0 hKvL1 hscaledL1 k, expP_op_smul]
  cases k with
  | zero =>
    rw [K_op_zero, expP_op_zero_index b (K_op_zero v), expP_op_zero_index b hdiff0]
    ring
  | succ k =>
    rw [K_op]
    unfold expP_op
    have hs1 := (expP_op_summable_series b hv0 hvL1 (k + 2)).mul_left (2 * ((k + 1 : ℕ) : ℝ) + 1)
    have hs2 := (expP_op_summable_series b hv0 hvL1 k).mul_left (2 * ((k + 1 : ℕ) : ℝ) - 1)
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_sub hs2]
    have hK_term : ∀ n : ℕ,
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((b ^ n / (n.factorial : ℝ)) * P_op^[n] v (k + 2)) -
        (2 * ((k + 1 : ℕ) : ℝ) - 1) * ((b ^ n / (n.factorial : ℝ)) * P_op^[n] v k) =
        (b ^ n / (n.factorial : ℝ)) * K_op (P_op^[n] v) (k + 1) := by
      intro n; simp only [K_op]; ring
    simp_rw [hK_term, K_op_P_op_iter _ hv0, mul_add]
    have hsA := expP_op_summable_series b (K_op_zero v) hKvL1 (k + 1)
    have hsB : Summable (fun n : ℕ =>
        (b ^ n / (n.factorial : ℝ)) *
          (4 * (n : ℝ) * P_op^[n - 1] (fun j => v j - P_op (P_op v) j) (k + 1))) := by
      rw [← summable_nat_add_iff 1]
      have hEq : (fun n : ℕ =>
          (b ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            (4 * ((n + 1 : ℕ) : ℝ) * P_op^[n + 1 - 1] (fun j => v j - P_op (P_op v) j) (k + 1))) =
          fun n => (4 * b) *
            ((b ^ n / (n.factorial : ℝ)) * P_op^[n] (fun j => v j - P_op (P_op v) j) (k + 1)) := by
        ext n
        rw [Nat.add_sub_cancel, pow_succ]
        have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        rw [hfac]
        field_simp
      rw [hEq]
      exact (expP_op_summable_series b hdiff0 hdiffL1 (k + 1)).mul_left (4 * b)
    rw [hsA.tsum_add hsB]
    congr 1
    rw [hsB.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    have hEq : (fun n : ℕ =>
        (b ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          (4 * ((n + 1 : ℕ) : ℝ) * P_op^[n + 1 - 1] (fun j => v j - P_op (P_op v) j) (k + 1))) =
        fun n => (4 * b) *
          ((b ^ n / (n.factorial : ℝ)) * P_op^[n] (fun j => v j - P_op (P_op v) j) (k + 1)) := by
      ext n
      rw [Nat.add_sub_cancel, pow_succ]
      have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      rw [hfac]
      field_simp
    rw [hEq, tsum_mul_left]

/-! ### `(A1) ⟹ (A3)`: `P^2 v / v` is nondecreasing for all `k ≥ 1` -/

private lemma A3_first_alg {c d e f : ℝ} (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h2 : d / c ≤ (e + c) / d) (h3 : (e + c) / d ≤ (f + d) / e) :
    (e + c) / c ≤ (f + 2 * d) / d := by
  rw [div_le_div_iff₀ hc hd] at h2 ⊢
  rw [div_le_div_iff₀ hd he] at h3
  have hf' : e ^ 2 + c * e - d ^ 2 ≤ f * d := by nlinarith
  have hcd : 0 < c * d := mul_pos hc hd
  have e2 : (e ^ 2 + c * e - d ^ 2) * c ^ 2 ≤ (f * d) * c ^ 2 :=
    mul_le_mul_of_nonneg_right hf' (by positivity)
  have key : 0 ≤ (e * c + c ^ 2 - d ^ 2) * (e * c) := by
    apply mul_nonneg <;> nlinarith [mul_pos he hc]
  have hprod : 0 ≤ (c * d) * ((f + 2 * d) * c - (e + c) * d) := by nlinarith
  have := nonneg_of_mul_nonneg_right hprod hcd
  linarith

private lemma A3_second_alg {b c d e f : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h1 : c / b ≤ (d + b) / c) (h2 : (d + b) / c ≤ (e + c) / d) (h3 : (e + c) / d ≤ (f + d) / e) :
    (e + 2 * c) / c ≤ (f + 2 * d + b) / d := by
  rw [div_le_div_iff₀ hb hc] at h1
  rw [div_le_div_iff₀ hc hd] at h2 ⊢
  rw [div_le_div_iff₀ hd he] at h3
  have ha' : 0 ≤ d * b + b ^ 2 - c ^ 2 := by nlinarith
  have hf' : e ^ 2 + c * e - d ^ 2 ≤ f * d := by nlinarith
  have hcd : 0 < c * d := mul_pos hc hd
  have key : 0 ≤ (e * c + c ^ 2 - d ^ 2 - b * d) * (e * c + b * d) := by
    apply mul_nonneg <;> nlinarith [mul_pos he hc, mul_pos hb hd]
  have e1 : 0 ≤ (d * b + b ^ 2 - c ^ 2) * d ^ 2 := mul_nonneg ha' (by positivity)
  have e2 : (e ^ 2 + c * e - d ^ 2) * c ^ 2 ≤ (f * d) * c ^ 2 :=
    mul_le_mul_of_nonneg_right hf' (by positivity)
  have hprod : 0 ≤ (c * d) * ((f + 2 * d + b) * c - (e + 2 * c) * d) := by nlinarith
  have := nonneg_of_mul_nonneg_right hprod hcd
  linarith

private lemma A3_bulk_alg {a b c d e f : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h1 : (c + a) / b ≤ (d + b) / c) (h2 : (d + b) / c ≤ (e + c) / d)
    (h3 : (e + c) / d ≤ (f + d) / e) :
    (e + 2 * c + a) / c ≤ (f + 2 * d + b) / d := by
  rw [div_le_div_iff₀ hb hc] at h1
  rw [div_le_div_iff₀ hc hd] at h2 ⊢
  rw [div_le_div_iff₀ hd he] at h3
  have ha' : a * c ≤ d * b + b ^ 2 - c ^ 2 := by nlinarith
  have hf' : e ^ 2 + c * e - d ^ 2 ≤ f * d := by nlinarith
  have key : 0 ≤ (e * c + c ^ 2 - d ^ 2 - b * d) * (e * c + b * d) := by
    apply mul_nonneg <;> nlinarith [mul_pos he hc, mul_pos hb hd]
  have hcd : 0 < c * d := mul_pos hc hd
  have e1 : (a * c) * d ^ 2 ≤ (d * b + b ^ 2 - c ^ 2) * d ^ 2 :=
    mul_le_mul_of_nonneg_right ha' (by positivity)
  have e2 : (e ^ 2 + c * e - d ^ 2) * c ^ 2 ≤ (f * d) * c ^ 2 :=
    mul_le_mul_of_nonneg_right hf' (by positivity)
  have hprod : 0 ≤ (c * d) * ((f + 2 * d + b) * c - (e + 2 * c + a) * d) := by nlinarith
  have := nonneg_of_mul_nonneg_right hprod hcd
  linarith

/-- **`A3_of_A1`**: `(A1)` alone implies `(P^2 v)_k / v_k` is nondecreasing for ALL `k ≥ 1`
(including the boundary cases `k = 1` and `k = 2`). -/
theorem A3_of_A1 {v : ℕ → ℝ} (hv0 : v 0 = 0) (hvpos : ∀ k, 1 ≤ k → 0 < v k)
    (hA1 : SatisfiesA1 v) {k : ℕ} (hk : 1 ≤ k) :
    P_op (P_op v) k / v k ≤ P_op (P_op v) (k + 1) / v (k + 1) := by
  have hA1_2 : ∀ j : ℕ, 1 ≤ j →
      (v (j + 1) + v (j - 1)) / v j ≤ (v (j + 2) + v j) / v (j + 1) := by
    intro j hj
    have h := hA1 j hj
    rw [P_op_apply hj, P_op_apply (by omega : 1 ≤ j + 1)] at h
    have hsub : j + 1 - 1 = j := by omega
    have hadd : j + 1 + 1 = j + 2 := by omega
    rw [hsub, hadd] at h
    have e1 : (v (j + 1) + v (j - 1)) / 2 / v j = ((v (j + 1) + v (j - 1)) / v j) / 2 := by ring
    have e2 : (v (j + 2) + v j) / 2 / v (j + 1) = ((v (j + 2) + v j) / v (j + 1)) / 2 := by ring
    rw [e1, e2] at h
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero =>
    have h2 : v 2 / v 1 ≤ (v 3 + v 1) / v 2 := by
      simpa [hv0] using hA1_2 1 (by omega)
    have h3 : (v 3 + v 1) / v 2 ≤ (v 4 + v 2) / v 3 := hA1_2 2 (by omega)
    have hres := A3_first_alg (hvpos 1 (by omega)) (hvpos 2 (by omega)) (hvpos 3 (by omega)) h2 h3
    simp only [Nat.zero_add, P_op, hv0]
    have eL : ((v 3 + v 1) / 2 + 0) / 2 / v 1 = ((v 3 + v 1) / v 1) / 4 := by ring
    have eR : ((v 4 + v 2) / 2 + (v 2 + 0) / 2) / 2 / v 2 = ((v 4 + 2 * v 2) / v 2) / 4 := by ring
    change ((v 3 + v 1) / 2 + 0) / 2 / v 1 ≤ ((v 4 + v 2) / 2 + (v 2 + 0) / 2) / 2 / v 2
    rw [eL, eR]
    linarith
  | succ m =>
    cases m with
    | zero =>
      have h1 : v 2 / v 1 ≤ (v 3 + v 1) / v 2 := by
        simpa [hv0] using hA1_2 1 (by omega)
      have h2 : (v 3 + v 1) / v 2 ≤ (v 4 + v 2) / v 3 := hA1_2 2 (by omega)
      have h3 : (v 4 + v 2) / v 3 ≤ (v 5 + v 3) / v 4 := hA1_2 3 (by omega)
      have hres := A3_second_alg (hvpos 1 (by omega)) (hvpos 2 (by omega))
        (hvpos 3 (by omega)) (hvpos 4 (by omega)) h1 h2 h3
      simp only [Nat.zero_add, P_op, hv0]
      have eL : ((v 4 + v 2) / 2 + (v 2 + 0) / 2) / 2 / v 2 = ((v 4 + 2 * v 2) / v 2) / 4 := by ring
      have eR : ((v 5 + v 3) / 2 + (v 3 + v 1) / 2) / 2 / v 3 =
          ((v 5 + 2 * v 3 + v 1) / v 3) / 4 := by ring
      change ((v 4 + v 2) / 2 + (v 2 + 0) / 2) / 2 / v 2 ≤
          ((v 5 + v 3) / 2 + (v 3 + v 1) / 2) / 2 / v 3
      rw [eL, eR]
      linarith
    | succ m =>
      have h1 := hA1_2 (m + 2) (by omega)
      have h2 := hA1_2 (m + 3) (by omega)
      have h3 := hA1_2 (m + 4) (by omega)
      have hs1 : m + 2 - 1 = m + 1 := by omega
      have hs2 : m + 3 - 1 = m + 2 := by omega
      have hs3 : m + 4 - 1 = m + 3 := by omega
      rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3
      have hres := A3_bulk_alg (hvpos (m + 2) (by omega)) (hvpos (m + 3) (by omega))
        (hvpos (m + 4) (by omega)) (hvpos (m + 5) (by omega)) h1 h2 h3
      simp only [P_op]
      have eL : ((v (m + 5) + v (m + 3)) / 2 + (v (m + 3) + v (m + 1)) / 2) / 2 / v (m + 3) =
          ((v (m + 5) + 2 * v (m + 3) + v (m + 1)) / v (m + 3)) / 4 := by ring
      have eR : ((v (m + 6) + v (m + 4)) / 2 + (v (m + 4) + v (m + 2)) / 2) / 2 / v (m + 4) =
          ((v (m + 6) + 2 * v (m + 4) + v (m + 2)) / v (m + 4)) / 4 := by ring
      change ((v (m + 5) + v (m + 3)) / 2 + (v (m + 3) + v (m + 1)) / 2) / 2 / v (m + 3) ≤
        ((v (m + 6) + v (m + 4)) / 2 + (v (m + 4) + v (m + 2)) / 2) / 2 / v (m + 4)
      rw [eL, eR]
      linarith

private lemma monotone_of_step {f : ℕ → ℝ} (hstep : ∀ k, 1 ≤ k → f k ≤ f (k + 1))
    {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hlt : j₁ ≤ j₂) : f j₁ ≤ f j₂ := by
  induction hlt with
  | refl => exact le_rfl
  | step hle ih => exact le_trans ih (hstep _ (le_trans hj₁ hle))

private lemma antitone_of_step {f : ℕ → ℝ} (hstep : ∀ k, 1 ≤ k → f (k + 1) ≤ f k)
    {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hlt : j₁ ≤ j₂) : f j₂ ≤ f j₁ := by
  induction hlt with
  | refl => exact le_rfl
  | step hle ih => exact le_trans (hstep _ (le_trans hj₁ hle)) ih

/-- **`rung_preserves_A1_A2`**: For every `b ≥ 0`, applying the rung operator `e^{bP}` preserves
`InCone = IsState ∧ SatisfiesA1 ∧ SatisfiesA2`. -/
theorem rung_preserves_A1_A2 {b : ℝ} (hb : 0 ≤ b) {v : ℕ → ℝ} (hv : InCone v) :
    InCone (expP_op b v) := by
  by_cases hb0 : b = 0
  · subst hb0
    have hEq : expP_op 0 v = v := by ext k; exact expP_op_zero_time hv.1.1 k
    rw [hEq]; exact hv
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    rcases hv with ⟨⟨hv0, hvpos, hvl1k⟩, hA1, hA2⟩
    have hvL1 : IsL1 v := hvl1k.isL1 hv0
    have hPvL1 : IsL1 (P_op v) := (P_op_isL1_and_le hv0 hvL1).1
    have hP2vL1 : IsL1 (P_op (P_op v)) := (P_op_isL1_and_le (P_op_zero v) hPvL1).1
    have hKvL1 : IsL1 (K_op v) := K_op_isL1 hv0 hvl1k
    have hT_le : ∀ i j, expP_kernel b i j ≤ Real.exp |b| := fun i j =>
      le_trans (le_abs_self _) (expP_kernel_le_exp b i j)
    have hT0 : ∀ i, expP_kernel b i 0 = 0 := fun i => by simp [expP_kernel]
    have hT_tp2 : IsTP2 (expP_kernel b) := expP_TP2 hb
    have hexp_pos : ∀ k, 1 ≤ k → 0 < expP_op b v k := by
      intro k hk
      rw [expP_op_eq_applyKernel b hv0 hvL1 k]
      unfold applyKernel
      have hs : Summable (fun j => expP_kernel b k j * v j) := by
        refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (hvL1.mul_left (Real.exp |b|))
        · cases j with
          | zero => simp [hv0]
          | succ j => exact mul_nonneg (expP_kernel_nonneg hb k (j + 1)) (hvpos (j + 1) (by omega)).le
        · cases j with
          | zero => simp [hv0]
          | succ j =>
            rw [abs_of_pos (hvpos (j + 1) (by omega))]
            exact mul_le_mul_of_nonneg_right (hT_le k (j + 1)) (hvpos (j + 1) (by omega)).le
      have h1 : 0 < expP_kernel b k 1 * v 1 :=
        mul_pos (expP_kernel_pos hbpos hk (by omega)) (hvpos 1 (by omega))
      have hle := hs.le_tsum 1 fun j _ => by
        cases j with
        | zero => simp [hv0]
        | succ j => exact mul_nonneg (expP_kernel_nonneg hb k (j + 1)) (hvpos (j + 1) (by omega)).le
      exact lt_of_lt_of_le h1 hle
    refine ⟨⟨expP_op_zero_index b hv0, hexp_pos, (expP_op_isL1k_and_le b hv0 hvl1k).1⟩, ?_, ?_⟩
    · -- Preserve (A1)
      intro k hk
      rw [expP_op_comm_P b hv0 hvL1 k, expP_op_comm_P b hv0 hvL1 (k + 1),
        expP_op_eq_applyKernel b (P_op_zero v) hPvL1 k,
        expP_op_eq_applyKernel b (P_op_zero v) hPvL1 (k + 1),
        expP_op_eq_applyKernel b hv0 hvL1 k,
        expP_op_eq_applyKernel b hv0 hvL1 (k + 1)]
      have hord : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → P_op v j₁ * v j₂ ≤ P_op v j₂ * v j₁ := by
        intro j₁ j₂ hj₁ hlt
        have hmono := monotone_of_step hA1 hj₁ hlt.le
        exact (div_le_div_iff₀ (hvpos j₁ hj₁) (hvpos j₂ (by omega))).mp hmono
      have htp := signed_TP2_preserves_ratio_inc (Real.exp_nonneg _) hT_le hT0 hT_tp2
        hPvL1 hvL1 hord hk (Nat.lt_succ_self k)
      have hp1 : 0 < applyKernel (expP_kernel b) v k := by
        rw [← expP_op_eq_applyKernel b hv0 hvL1 k]; exact hexp_pos k hk
      have hp2 : 0 < applyKernel (expP_kernel b) v (k + 1) := by
        rw [← expP_op_eq_applyKernel b hv0 hvL1 (k + 1)]; exact hexp_pos (k + 1) (by omega)
      exact (div_le_div_iff₀ hp1 hp2).mpr htp
    · -- Preserve (A2)
      intro k hk
      let u : ℕ → ℝ := fun j => K_op v j + 4 * b * (v j - P_op (P_op v) j)
      have hu0 : u 0 = 0 := by simp [u, K_op_zero, hv0, P_op_zero]
      have huL1 : IsL1 u := by
        have hdiffL1 : IsL1 (fun j => v j - P_op (P_op v) j) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
            (fun j => abs_sub (v j) (P_op (P_op v) j)) (hvL1.add hP2vL1)
        have hscL1 : IsL1 (fun j => 4 * b * (v j - P_op (P_op v) j)) := by
          have : (fun j => |4 * b * (v j - P_op (P_op v) j)|) =
              fun j => |4 * b| * |v j - P_op (P_op v) j| := by ext j; rw [abs_mul]
          rw [IsL1, this]; exact hdiffL1.mul_left _
        exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun j => abs_add_le _ _) (hKvL1.add hscL1)
      have hstep_dec : ∀ j, 1 ≤ j → u (j + 1) / v (j + 1) ≤ u j / v j := by
        intro j hj
        have h1 := hA2 j hj
        have h2 := A3_of_A1 hv0 hvpos hA1 hj
        have hvj : (v j) ≠ 0 := (hvpos j hj).ne'
        have hvj1 : (v (j + 1)) ≠ 0 := (hvpos (j + 1) (by omega)).ne'
        have e1 : u j / v j = K_op v j / v j + 4 * b * (1 - P_op (P_op v) j / v j) := by
          dsimp only [u]; field_simp [hvj]
        have e2 : u (j + 1) / v (j + 1) =
            K_op v (j + 1) / v (j + 1) + 4 * b * (1 - P_op (P_op v) (j + 1) / v (j + 1)) := by
          dsimp only [u]; field_simp [hvj1]
        rw [e1, e2]
        nlinarith
      have hord : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → u j₂ * v j₁ ≤ u j₁ * v j₂ := by
        intro j₁ j₂ hj₁ hlt
        have hanti := antitone_of_step hstep_dec hj₁ hlt.le
        exact (div_le_div_iff₀ (hvpos j₂ (by omega)) (hvpos j₁ hj₁)).mp hanti
      have htp := signed_TP2_preserves_ratio_dec (Real.exp_nonneg _) hT_le hT0 hT_tp2
        huL1 hvL1 hord hk (Nat.lt_succ_self k)
      rw [K_expP_comm b hv0 hvl1k k, K_expP_comm b hv0 hvl1k (k + 1),
        expP_op_eq_applyKernel b hu0 huL1 k, expP_op_eq_applyKernel b hu0 huL1 (k + 1),
        expP_op_eq_applyKernel b hv0 hvL1 k, expP_op_eq_applyKernel b hv0 hvL1 (k + 1)]
      have hp1 : 0 < applyKernel (expP_kernel b) v k := by
        rw [← expP_op_eq_applyKernel b hv0 hvL1 k]; exact hexp_pos k hk
      have hp2 : 0 < applyKernel (expP_kernel b) v (k + 1) := by
        rw [← expP_op_eq_applyKernel b hv0 hvL1 (k + 1)]; exact hexp_pos (k + 1) (by omega)
      exact (div_le_div_iff₀ hp2 hp1).mpr htp

/-! ## Section 4: Chebyshev Inequality, Complete One-Column Theorem `(M)`, and `N = 1` `(M*)` -/

/-- **Infinite-series Chebyshev ratio inequality**:
If `p 0 = q 0 = 0`, `p, q, p*ρ, q*ρ ∈ ℓ¹`, `q/p` is nondecreasing (`q k * p l ≤ q l * p k` for `1 ≤ k < l`),
and `ρ` is nondecreasing on `k ≥ 1`, then `(∑ p k * ρ k)(∑ q k) ≤ (∑ q k * ρ k)(∑ p k)`. -/
theorem chebyshev_tsum_ratio {p q ρ : ℕ → ℝ}
    (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hp : IsL1 p) (hq : IsL1 q)
    (hpρ : IsL1 (fun k => p k * ρ k)) (hqρ : IsL1 (fun k => q k * ρ k))
    (hord : ∀ k l : ℕ, 1 ≤ k → k < l → q k * p l ≤ q l * p k)
    (hρ : ∀ k l : ℕ, 1 ≤ k → k < l → ρ k ≤ ρ l) :
    (∑' k : ℕ, p k * ρ k) * (∑' k : ℕ, q k) ≤
      (∑' k : ℕ, q k * ρ k) * (∑' k : ℕ, p k) := by
  have hprod1 : (∑' k : ℕ, q k * ρ k) * (∑' l : ℕ, p l) =
      ∑' x : ℕ × ℕ, (q x.1 * ρ x.1) * p x.2 :=
    tsum_mul_tsum_of_abs hqρ hp
  have hprod2 : (∑' k : ℕ, p k * ρ k) * (∑' l : ℕ, q l) =
      ∑' x : ℕ × ℕ, (p x.1 * ρ x.1) * q x.2 :=
    tsum_mul_tsum_of_abs hpρ hq
  have hs1 : Summable (fun x : ℕ × ℕ => (q x.1 * ρ x.1) * p x.2) :=
    (summable_prod_mul_of_nonneg (f := fun k => |q k * ρ k|) (g := fun l => |p l|)
      hqρ hp (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_norm_bounded fun x => by
        rw [Real.norm_eq_abs, abs_mul]
  have hs2 : Summable (fun x : ℕ × ℕ => (p x.1 * ρ x.1) * q x.2) :=
    (summable_prod_mul_of_nonneg (f := fun k => |p k * ρ k|) (g := fun l => |q l|)
      hpρ hq (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_norm_bounded fun x => by
        rw [Real.norm_eq_abs, abs_mul]
  have hsub := hs1.sub hs2
  have hsub_swap : Summable (fun x : ℕ × ℕ =>
      (q x.2 * ρ x.2) * p x.1 - (p x.2 * ρ x.2) * q x.1) :=
    hsub.prod_symm
  have hswap : (∑' x : ℕ × ℕ, ((q x.1 * ρ x.1) * p x.2 - (p x.1 * ρ x.1) * q x.2)) =
      ∑' x : ℕ × ℕ, ((q x.2 * ρ x.2) * p x.1 - (p x.2 * ρ x.2) * q x.1) := by
    let F : ℕ × ℕ → ℝ := fun x => (q x.1 * ρ x.1) * p x.2 - (p x.1 * ρ x.1) * q x.2
    exact ((Equiv.prodComm ℕ ℕ).tsum_eq F).symm
  have h2diff :
      2 * ((∑' k : ℕ, q k * ρ k) * (∑' l : ℕ, p l) - (∑' k : ℕ, p k * ρ k) * (∑' l : ℕ, q l)) =
      ∑' x : ℕ × ℕ, (q x.1 * p x.2 - q x.2 * p x.1) * (ρ x.1 - ρ x.2) := by
    rw [hprod1, hprod2, ← hs1.tsum_sub hs2]
    calc
      2 * (∑' x : ℕ × ℕ, ((q x.1 * ρ x.1) * p x.2 - (p x.1 * ρ x.1) * q x.2))
          = (∑' x : ℕ × ℕ, ((q x.1 * ρ x.1) * p x.2 - (p x.1 * ρ x.1) * q x.2)) +
            (∑' x : ℕ × ℕ, ((q x.2 * ρ x.2) * p x.1 - (p x.2 * ρ x.2) * q x.1)) := by
            nth_rw 1 [two_mul]; rw [hswap]
      _ = ∑' x : ℕ × ℕ,
            (((q x.1 * ρ x.1) * p x.2 - (p x.1 * ρ x.1) * q x.2) +
             ((q x.2 * ρ x.2) * p x.1 - (p x.2 * ρ x.2) * q x.1)) :=
            (hsub.tsum_add hsub_swap).symm
      _ = ∑' x : ℕ × ℕ, (q x.1 * p x.2 - q x.2 * p x.1) * (ρ x.1 - ρ x.2) := by
            congr 1; ext x; ring
  have hnn : 0 ≤ ∑' x : ℕ × ℕ, (q x.1 * p x.2 - q x.2 * p x.1) * (ρ x.1 - ρ x.2) := by
    refine tsum_nonneg fun ⟨k, l⟩ => ?_
    by_cases hk0 : k = 0
    · subst hk0; simp [hp0, hq0]
    · by_cases hl0 : l = 0
      · subst hl0; simp [hp0, hq0]
      · rcases lt_trichotomy k l with hlt | rfl | hgt
        · have h1 : q k * p l - q l * p k ≤ 0 := by linarith [hord k l (by omega) hlt]
          have h2 : ρ k - ρ l ≤ 0 := by linarith [hρ k l (by omega) hlt]
          exact mul_nonneg_of_nonpos_of_nonpos h1 h2
        · simp
        · have h1 : 0 ≤ q k * p l - q l * p k := by linarith [hord l k (by omega) hgt]
          have h2 : 0 ≤ ρ k - ρ l := by linarith [hρ l k (by omega) hgt]
          exact mul_nonneg h1 h2
  linarith

/-! ### Uniform `ℓ¹` Domination, Continuity, and Differentiation Lemmas for `expP_op` -/

private lemma P_op_nonneg {G : ℕ → ℝ} (hG : ∀ k, 0 ≤ G k) (k : ℕ) : 0 ≤ P_op G k := by
  cases k with
  | zero => simp [P_op]
  | succ k => simp only [P_op]; linarith [hG (k + 2), hG k]

private lemma P_op_iter_nonneg (n : ℕ) {G : ℕ → ℝ} (hG : ∀ k, 0 ≤ G k) (k : ℕ) :
    0 ≤ P_op^[n] G k := by
  induction n generalizing k with
  | zero => exact hG k
  | succ n ih => rw [Function.iterate_succ_apply']; exact P_op_nonneg ih k

private lemma P_op_abs_le {u G : ℕ → ℝ} (hle : ∀ k, |u k| ≤ G k) (k : ℕ) :
    |P_op u k| ≤ P_op G k := by
  cases k with
  | zero => simp [P_op]
  | succ k =>
    simp only [P_op]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (u (k + 2)) (u k), hle (k + 2), hle k]

private lemma P_op_iter_abs_le_iter (n : ℕ) {u G : ℕ → ℝ} (hle : ∀ k, |u k| ≤ G k) (k : ℕ) :
    |P_op^[n] u k| ≤ P_op^[n] G k := by
  induction n generalizing k with
  | zero => exact hle k
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact P_op_abs_le ih k

private lemma expP_op_nonneg_of_nonneg {R : ℝ} (hR : 0 ≤ R) {G : ℕ → ℝ} (hG : ∀ k, 0 ≤ G k) (k : ℕ) :
    0 ≤ expP_op R G k := by
  unfold expP_op
  exact tsum_nonneg fun n => mul_nonneg (by positivity) (P_op_iter_nonneg n hG k)

private lemma expP_op_abs_le_dom {c R : ℝ} (hcR : |c| ≤ R)
    {u G : ℕ → ℝ} (_hu0 : u 0 = 0) (hG0 : G 0 = 0) (hGnn : ∀ k, 0 ≤ G k)
    (hGsum : Summable G) (hle : ∀ k, |u k| ≤ G k) (k : ℕ) :
    |expP_op c u k| ≤ expP_op R G k := by
  have hGL1 : IsL1 G := by
    refine hGsum.congr fun j => ?_
    rw [abs_of_nonneg (hGnn j)]
  have hR0 : 0 ≤ R := le_trans (abs_nonneg c) hcR
  have hsG := expP_op_summable_series R hG0 hGL1 k
  have hsn : Summable (fun n : ℕ => ‖(c ^ n / (n.factorial : ℝ)) * P_op^[n] u k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsG
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))]
    have hp1 : |c| ^ n / (n.factorial : ℝ) ≤ R ^ n / (n.factorial : ℝ) := by gcongr
    have hp2 : |P_op^[n] u k| ≤ P_op^[n] G k := P_op_iter_abs_le_iter n hle k
    exact mul_le_mul hp1 hp2 (abs_nonneg _) (by positivity)
  have h1 := norm_tsum_le_tsum_norm hsn
  rw [Real.norm_eq_abs] at h1
  refine le_trans h1 (hsn.tsum_le_tsum (fun n => ?_) hsG)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))]
  have hp1 : |c| ^ n / (n.factorial : ℝ) ≤ R ^ n / (n.factorial : ℝ) := by gcongr
  have hp2 : |P_op^[n] u k| ≤ P_op^[n] G k := P_op_iter_abs_le_iter n hle k
  exact mul_le_mul hp1 hp2 (abs_nonneg _) (by positivity)

private lemma expP_op_continuous_in_param {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : IsL1 v) (k : ℕ) :
    Continuous (fun x : ℝ => expP_op x v k) :=
  continuous_iff_continuousAt.mpr fun x => (expP_op_hasDerivAt hv0 hv k x).continuousAt

/-- Propagating `HasDerivAt` and a uniform `ℓ¹` dominating bound through a fixed rung `expP_op c`. -/
private lemma hasDerivAt_expP_op_comp {c : ℝ} {t : Set ℝ} {x₀ : ℝ}
    (ht_open : IsOpen t) (ht_conn : IsPreconnected t) (hx₀ : x₀ ∈ t)
    {f f' : ℝ → ℕ → ℝ} {G : ℕ → ℝ}
    (hf0 : ∀ x, f x 0 = 0) (hf'0 : ∀ x, f' x 0 = 0)
    (hf_l1 : ∀ x ∈ t, IsL1 (f x))
    (hG0 : G 0 = 0) (hGnn : ∀ j, 0 ≤ G j) (hGsum : Summable G)
    (hderiv : ∀ x ∈ t, ∀ j, HasDerivAt (fun z => f z j) (f' x j) x)
    (hbound : ∀ x ∈ t, ∀ j, |f' x j| ≤ G j) :
    (∀ x ∈ t, ∀ k, HasDerivAt (fun z => expP_op c (f z) k) (expP_op c (f' x) k) x) ∧
    (∀ x ∈ t, ∀ k, |expP_op c (f' x) k| ≤ expP_op |c| G k) := by
  have hGL1 : IsL1 G := hGsum.congr fun j => (abs_of_nonneg (hGnn j)).symm
  have hf'L1 : ∀ x ∈ t, IsL1 (f' x) := fun x hx =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hbound x hx) hGsum
  constructor
  · intro x hx k
    have hEq : (fun z => expP_op c (f z) k) =ᶠ[nhds x]
        fun z => ∑' j : ℕ, expP_kernel c k j * f z j := by
      filter_upwards [ht_open.mem_nhds hx] with z hz
      exact expP_op_eq_applyKernel c (hf0 z) (hf_l1 z hz) k
    rw [expP_op_eq_applyKernel c (hf'0 x) (hf'L1 x hx) k]
    refine (HasDerivAt.congr_of_eventuallyEq ?_ hEq)
    have hmain := hasDerivAt_tsum_of_isPreconnected (u := fun j => Real.exp |c| * G j)
      (hGsum.mul_left (Real.exp |c|)) ht_open ht_conn
      (fun j y hy => (hderiv y hy j).const_mul (expP_kernel c k j))
      (fun j y hy => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (expP_kernel_le_exp c k j) (hbound y hy j) (abs_nonneg _) (Real.exp_nonneg _))
      hx₀
      (by
        refine Summable.of_norm_bounded ((hf_l1 x₀ hx₀).mul_left (Real.exp |c|)) fun j => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (expP_kernel_le_exp c k j) (abs_nonneg _))
      hx
    exact hmain
  · intro x hx k
    exact expP_op_abs_le_dom le_rfl (hf'0 x) hG0 hGnn hGsum (hbound x hx) k

/-- Propagating `ContinuousOn` and a uniform `ℓ¹` dominating bound through a moving rung
`x ↦ expP_op (c x) (f x) k`. -/
private lemma continuousOn_expP_op_comp {s : Set ℝ} {c : ℝ → ℝ} {R : ℝ}
    (hc_cont : ContinuousOn c s) (hc_le : ∀ x ∈ s, |c x| ≤ R)
    {f : ℝ → ℕ → ℝ} {G : ℕ → ℝ}
    (hf0 : ∀ x, f x 0 = 0)
    (hG0 : G 0 = 0) (hGnn : ∀ j, 0 ≤ G j) (hGsum : Summable G)
    (hf_cont : ∀ j, ContinuousOn (fun x => f x j) s)
    (hf_bound : ∀ x ∈ s, ∀ j, |f x j| ≤ G j) :
    (∀ k, ContinuousOn (fun x => expP_op (c x) (f x) k) s) ∧
    (∀ x ∈ s, ∀ k, |expP_op (c x) (f x) k| ≤ expP_op R G k) := by
  have hGL1 : IsL1 G := hGsum.congr fun j => (abs_of_nonneg (hGnn j)).symm
  constructor
  · intro k x hx
    have hR0' : 0 ≤ R := le_trans (abs_nonneg (c x)) (hc_le x hx)
    have hEq_mem : ∀ y ∈ s, expP_op (c y) (f y) k =
        ∑' j : ℕ, expP_kernel (c y) k j * f y j := fun y hy =>
      expP_op_eq_applyKernel (c y) (hf0 y)
        (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hf_bound y hy) hGsum) k
    have hker_cont : ∀ j, ContinuousOn (fun y => expP_kernel (c y) k j) s := by
      intro j
      unfold expP_kernel
      by_cases h0 : k = 0 ∨ j = 0
      · simp only [h0, ↓reduceIte]; exact continuousOn_const
      · simp only [h0, ↓reduceIte]
        have hbcont : ∀ d : ℕ, Continuous (besselI d) := fun d => by
          cases d with
          | zero => exact continuous_iff_continuousAt.mpr fun y => (besselI_hasDerivAt_zero y).continuousAt
          | succ d => exact continuous_iff_continuousAt.mpr fun y => (besselI_hasDerivAt_succ d y).continuousAt
        exact ((hbcont _).comp_continuousOn hc_cont).sub ((hbcont _).comp_continuousOn hc_cont)
    have htend : Tendsto (fun y => ∑' j : ℕ, expP_kernel (c y) k j * f y j) (nhdsWithin x s)
        (nhds (∑' j : ℕ, expP_kernel (c x) k j * f x j)) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun j => Real.exp R * G j)
        (hGsum.mul_left (Real.exp R)) ?_ ?_
      · intro j
        exact ((hker_cont j) x hx).mul (hf_cont j x hx)
      · filter_upwards [self_mem_nhdsWithin] with y hy j
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |expP_kernel (c y) k j| ≤ Real.exp R :=
          le_trans (expP_kernel_le_exp (c y) k j) (Real.exp_le_exp.mpr (hc_le y hy))
        exact mul_le_mul h1 (hf_bound y hy j) (abs_nonneg _) (Real.exp_nonneg _)
    rw [ContinuousWithinAt, hEq_mem x hx]
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hEq_mem y hy).symm
  · intro x hx k
    exact expP_op_abs_le_dom (hc_le x hx) (hf0 x) hG0 hGnn hGsum (hf_bound x hx) k

/-! ### `N`-Layer Column States, Reversal Symmetry, and Step 3 -/

/-- Forward spin state up to rung `m` (`0 ≤ m ≤ N`) starting from open boundary `e₁` at bottom. -/
noncomputable def vBelowAux {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType) :
    (m : ℕ) → m ≤ N → ℕ → ℝ
  | 0, _ => expP_op (b ⟨0, Nat.zero_lt_succ N⟩) e1
  | m + 1, hm =>
      expP_op (b ⟨m + 1, Nat.lt_succ_of_le hm⟩)
        (fun k => layerWeight (legs ⟨m, hm⟩) k * vBelowAux b legs m (Nat.le_of_succ_le hm) k)

/-- Bottom-up state immediately below layer `j : Fin N` (includes rungs `b 0, …, b j` and legs `0, …, j-1`). -/
noncomputable def vBelow {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (j : Fin N) : ℕ → ℝ :=
  vBelowAux b legs j.1 (Nat.le_of_lt j.2)

/-- Reversed rung couplings `b_N, b_{N-1}, …, b_0`. -/
def revB {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ := b i.rev

/-- Reversed layer leg specifications `legs (N-1), …, legs 0`. -/
def revLegs {N : ℕ} (legs : Fin N → List LinkType) (l : Fin N) : List LinkType := legs l.rev

/-- Top-down state immediately above layer `j : Fin N` (by vertical reversal symmetry). -/
noncomputable def vAbove {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (j : Fin N) : ℕ → ℝ :=
  vBelow (revB b) (revLegs legs) j.rev

/-- Unnormalized spin weight `p_k = v^below_k * v^above_k * d_{j,k}` at layer `j`. -/
noncomputable def spinWeight {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (j : Fin N) (k : ℕ) : ℝ :=
  vBelow b legs j k * vAbove b legs j k * layerWeight (legs j) k

/-- Partition function `Z = ∑' k, p_k` of the `N`-layer column evaluated at layer `j`. -/
noncomputable def Z_col {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (j : Fin N) : ℝ :=
  ∑' k : ℕ, spinWeight b legs j k

/-- Loop numerator `Z_W = ∑' k, p_k * ρ_a(k)` for a height-1 loop at layer `j` with charged link `charged`. -/
noncomputable def Z_W {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (j : Fin N) (charged : LinkType) : ℝ :=
  ∑' k : ℕ, spinWeight b legs j k * linkLoopFactor charged k

/-- Height-1 Wilson loop expectation `W(1,1) = Z_W / Z` at layer `j` in an `N`-layer column. -/
noncomputable def W_col {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (j : Fin N) (charged : LinkType) : ℝ :=
  Z_W b legs j charged / Z_col b legs j

lemma revB_revB {N : ℕ} (b : Fin (N + 1) → ℝ) : revB (revB b) = b := by
  ext i; simp [revB]

lemma revLegs_revLegs {N : ℕ} (legs : Fin N → List LinkType) : revLegs (revLegs legs) = legs := by
  ext l; simp [revLegs]

lemma revB_update {N : ℕ} (b : Fin (N + 1) → ℝ) (s : Fin (N + 1)) (x : ℝ) :
    revB (Function.update b s x) = Function.update (revB b) s.rev x := by
  ext i
  simp only [revB, Function.update]
  by_cases h : i.rev = s
  · have h' : i = s.rev := by rw [← h, Fin.rev_rev]
    simp [h']
  · have h' : i ≠ s.rev := by
      intro heq; apply h; rw [heq, Fin.rev_rev]
    simp [h, h']

lemma spinWeight_rev {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (j : Fin N) (k : ℕ) :
    spinWeight (revB b) (revLegs legs) j.rev k = spinWeight b legs j k := by
  unfold spinWeight vAbove
  rw [revB_revB, revLegs_revLegs, Fin.rev_rev]
  simp only [revLegs, Fin.rev_rev]
  ring

lemma W_col_rev {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (j : Fin N) (charged : LinkType) :
    W_col (revB b) (revLegs legs) j.rev charged = W_col b legs j charged := by
  unfold W_col Z_W Z_col
  simp_rw [spinWeight_rev]

lemma vBelowAux_zero {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (m : ℕ) (hm : m ≤ N) : vBelowAux b legs m hm 0 = 0 := by
  cases m with
  | zero => exact expP_op_zero_index _ e1_zero
  | succ m =>
    exact expP_op_zero_index _ (by simp [vBelowAux_zero b legs m (Nat.le_of_succ_le hm)])

lemma vBelowAux_isL1 {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (m : ℕ) (hm : m ≤ N) : IsL1 (vBelowAux b legs m hm) := by
  induction m with
  | zero => exact (expP_op_isL1_and_le _ e1_zero e1_isL1).1
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le hm)
    rcases layerWeight_bounded (legs ⟨m, hm⟩) with ⟨M, hM0, hMle⟩
    have hmul0 : (fun k => layerWeight (legs ⟨m, hm⟩) k * vBelowAux b legs m (Nat.le_of_succ_le hm) k) 0 = 0 := by
      simp [vBelowAux_zero]
    have hmulL1 : IsL1 (fun k => layerWeight (legs ⟨m, hm⟩) k * vBelowAux b legs m (Nat.le_of_succ_le hm) k) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (ih'.mul_left M)
      cases k with
      | zero => simp [vBelowAux_zero]
      | succ k =>
        rw [abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
        exact mul_le_mul_of_nonneg_right (hMle (k + 1) (Nat.succ_pos k)) (abs_nonneg _)
    exact (expP_op_isL1_and_le _ hmul0 hmulL1).1

lemma vBelowAux_nonneg {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ r, 0 ≤ b r)
    (legs : Fin N → List LinkType) (m : ℕ) (hm : m ≤ N) (k : ℕ) :
    0 ≤ vBelowAux b legs m hm k := by
  induction m generalizing k with
  | zero =>
    unfold vBelowAux
    exact expP_op_nonneg_of_nonneg (hb _) (fun j => by unfold e1; split_ifs <;> norm_num) k
  | succ m ih =>
    unfold vBelowAux
    refine expP_op_nonneg_of_nonneg (hb _) (fun j => ?_) k
    cases j with
    | zero => simp [vBelowAux_zero]
    | succ j =>
      exact mul_nonneg (layerWeight_pos _ (Nat.succ_pos j)).le (ih (Nat.le_of_succ_le hm) (j + 1))

lemma vBelowAux_one_pos {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ r, 0 ≤ b r)
    (legs : Fin N → List LinkType) (m : ℕ) (hm : m ≤ N) :
    0 < vBelowAux b legs m hm 1 := by
  induction m with
  | zero =>
    unfold vBelowAux
    rw [expP_op_eq_applyKernel _ e1_zero e1_isL1 1]
    unfold applyKernel
    rw [tsum_eq_single 1]
    · simp only [e1, ↓reduceIte, mul_one]
      linarith [expP_kernel_one_one_ge_one (hb ⟨0, Nat.zero_lt_succ N⟩)]
    · intro j hj; simp [e1, hj]
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le hm)
    unfold vBelowAux
    let w : ℕ → ℝ := fun k => layerWeight (legs ⟨m, hm⟩) k * vBelowAux b legs m (Nat.le_of_succ_le hm) k
    have hw0 : w 0 = 0 := by simp [w, vBelowAux_zero]
    rcases layerWeight_bounded (legs ⟨m, hm⟩) with ⟨M, hM0, hMle⟩
    have hwL1 : IsL1 w := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
        ((vBelowAux_isL1 b legs m (Nat.le_of_succ_le hm)).mul_left M)
      cases k with
      | zero => simp [w, vBelowAux_zero]
      | succ k =>
        dsimp only [w]
        rw [abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
        exact mul_le_mul_of_nonneg_right (hMle (k + 1) (Nat.succ_pos k)) (abs_nonneg _)
    rw [expP_op_eq_applyKernel _ hw0 hwL1 1]
    unfold applyKernel
    have hwnn : ∀ j, 0 ≤ w j := fun j => by
      cases j with
      | zero => simp [hw0]
      | succ j =>
        exact mul_nonneg (layerWeight_pos _ (Nat.succ_pos j)).le
          (vBelowAux_nonneg hb legs m (Nat.le_of_succ_le hm) (j + 1))
    have hs : Summable (fun j => expP_kernel (b ⟨m + 1, Nat.lt_succ_of_le hm⟩) 1 j * w j) := by
      refine Summable.of_nonneg_of_le
        (fun j => mul_nonneg (expP_kernel_nonneg (hb _) 1 j) (hwnn j)) (fun j => ?_)
        (hwL1.mul_left (Real.exp |b ⟨m + 1, Nat.lt_succ_of_le hm⟩|))
      rw [abs_of_nonneg (hwnn j)]
      exact mul_le_mul_of_nonneg_right
        (le_trans (le_abs_self _) (expP_kernel_le_exp _ 1 j)) (hwnn j)
    have h1 : 0 < expP_kernel (b ⟨m + 1, Nat.lt_succ_of_le hm⟩) 1 1 * w 1 :=
      mul_pos (lt_of_lt_of_le zero_lt_one (expP_kernel_one_one_ge_one (hb _)))
        (mul_pos (layerWeight_pos _ le_rfl) ih')
    exact lt_of_lt_of_le h1 (hs.le_tsum 1 fun j _ =>
      mul_nonneg (expP_kernel_nonneg (hb _) 1 j) (hwnn j))

/-- Every intermediate state `vBelowAux` in a strictly positive column lies in `InCone`. -/
theorem vBelowAux_inCone {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ r, 0 < b r)
    (legs : Fin N → List LinkType) (m : ℕ) (hm : m ≤ N) :
    InCone (vBelowAux b legs m hm) := by
  induction m with
  | zero =>
    have hb0 : 0 < b ⟨0, Nat.zero_lt_succ N⟩ := hb _
    have hEq : vBelowAux b legs 0 hm = fun k => (2 / b ⟨0, Nat.zero_lt_succ N⟩) * v_start (b ⟨0, Nat.zero_lt_succ N⟩) k := by
      ext k; exact expP_op_e1 hb0 k
    rw [hEq]
    exact (start_state_A1_A2 hb0).scale (by positivity)
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le hm)
    have hleg := layerWeight_preserves_cone (legs ⟨m, hm⟩) ih'
    exact rung_preserves_A1_A2 (hb ⟨m + 1, Nat.lt_succ_of_le hm⟩).le hleg

/-- Derivative sequence of `vBelowAux` with respect to rung coupling `b s` (for `s ≤ m`). -/
noncomputable def vBelowDerivAux {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (s : Fin (N + 1)) : (m : ℕ) → m ≤ N → ℕ → ℝ
  | 0, hm =>
      if s.1 = 0 then P_op (vBelowAux b legs 0 hm) else fun _ => 0
  | m + 1, hm =>
      if s.1 = m + 1 then P_op (vBelowAux b legs (m + 1) hm)
      else if s.1 ≤ m then
        expP_op (b ⟨m + 1, Nat.lt_succ_of_le hm⟩)
          (fun k => layerWeight (legs ⟨m, hm⟩) k * vBelowDerivAux b legs s m (Nat.le_of_succ_le hm) k)
      else fun _ => 0

lemma vBelowDerivAux_zero {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (s : Fin (N + 1)) (m : ℕ) (hm : m ≤ N) :
    vBelowDerivAux b legs s m hm 0 = 0 := by
  induction m with
  | zero =>
    unfold vBelowDerivAux
    split_ifs
    · exact P_op_zero _
    · rfl
  | succ m ih =>
    unfold vBelowDerivAux
    split_ifs
    · exact P_op_zero _
    · exact expP_op_zero_index _ (by simp [ih (Nat.le_of_succ_le hm)])
    · rfl

lemma vBelowDerivAux_isL1 {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (s : Fin (N + 1)) (m : ℕ) (hm : m ≤ N) :
    IsL1 (vBelowDerivAux b legs s m hm) := by
  induction m with
  | zero =>
    unfold vBelowDerivAux
    split_ifs
    · exact (P_op_isL1_and_le (vBelowAux_zero b legs 0 hm) (vBelowAux_isL1 b legs 0 hm)).1
    · simp [IsL1]
  | succ m ih =>
    unfold vBelowDerivAux
    split_ifs
    · exact (P_op_isL1_and_le (vBelowAux_zero b legs (m + 1) hm) (vBelowAux_isL1 b legs (m + 1) hm)).1
    · have ih' := ih (Nat.le_of_succ_le hm)
      rcases layerWeight_bounded (legs ⟨m, hm⟩) with ⟨M, hM0, hMle⟩
      have hw0 : (fun k => layerWeight (legs ⟨m, hm⟩) k * vBelowDerivAux b legs s m (Nat.le_of_succ_le hm) k) 0 = 0 := by
        simp [vBelowDerivAux_zero]
      have hwL1 : IsL1 (fun k => layerWeight (legs ⟨m, hm⟩) k * vBelowDerivAux b legs s m (Nat.le_of_succ_le hm) k) := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (ih'.mul_left M)
        cases k with
        | zero => simp [vBelowDerivAux_zero]
        | succ k =>
          rw [abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
          exact mul_le_mul_of_nonneg_right (hMle (k + 1) (Nat.succ_pos k)) (abs_nonneg _)
      exact (expP_op_isL1_and_le _ hw0 hwL1).1
    · simp [IsL1]

lemma vBelowAux_update_indep {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (s : Fin (N + 1)) (x : ℝ) (m : ℕ) (hm : m ≤ N) (hgt : m < s.1) :
    vBelowAux (Function.update b s x) legs m hm = vBelowAux b legs m hm := by
  induction m with
  | zero =>
    unfold vBelowAux
    have hne : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) ≠ s := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne]
  | succ m ih =>
    unfold vBelowAux
    have hne : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (N + 1)) ≠ s := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne, ih (Nat.le_of_succ_le hm) (by omega)]

/-- Exact `HasDerivAt` and uniform `ℓ¹` dominating bound for `x ↦ vBelowAux (update b s x) legs m hm k`
on `Metric.ball (b s) 1`. -/
lemma vBelowAux_hasDerivAt_and_bound {N : ℕ} (b : Fin (N + 1) → ℝ) (legs : Fin N → List LinkType)
    (s : Fin (N + 1)) (m : ℕ) (hm : m ≤ N) :
    (∀ x ∈ Metric.ball (b s) 1, ∀ k,
      HasDerivAt (fun z => vBelowAux (Function.update b s z) legs m hm k)
        (vBelowDerivAux (Function.update b s x) legs s m hm k) x) ∧
    (∃ G : ℕ → ℝ, G 0 = 0 ∧ (∀ k, 0 ≤ G k) ∧ Summable G ∧
      ∀ x ∈ Metric.ball (b s) 1, ∀ k,
        |vBelowDerivAux (Function.update b s x) legs s m hm k| ≤ G k) := by
  induction m with
  | zero =>
    by_cases hs0 : s.1 = 0
    · have hs_eq : s = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hs0
      refine ⟨?_, ?_⟩
      · intro x _ k
        have hEq : (fun z => vBelowAux (Function.update b s z) legs 0 hm k) =
            fun z => expP_op z e1 k := by
          ext z; unfold vBelowAux; rw [← hs_eq, Function.update_self]
        have hD : vBelowDerivAux (Function.update b s x) legs s 0 hm k = expP_op x (P_op e1) k := by
          simp only [vBelowDerivAux, hs0, ↓reduceIte, vBelowAux, ← hs_eq, Function.update_self]
          exact expP_op_comm_P x e1_zero e1_isL1 k
        rw [hEq, hD]
        exact expP_op_hasDerivAt e1_zero e1_isL1 k x
      · let R : ℝ := |b s| + 1
        let G0 : ℕ → ℝ := fun k => |P_op e1 k|
        have hG00 : G0 0 = 0 := by simp [G0, P_op_zero]
        have hG0nn : ∀ k, 0 ≤ G0 k := fun _ => abs_nonneg _
        have hG0sum : Summable G0 := (P_op_isL1_and_le e1_zero e1_isL1).1
        let G : ℕ → ℝ := expP_op R G0
        refine ⟨G, expP_op_zero_index R hG00, expP_op_nonneg_of_nonneg (by positivity) hG0nn, ?_, ?_⟩
        · have hGL1 : IsL1 G := (expP_op_isL1_and_le R hG00 (hG0sum.congr fun j => (abs_of_nonneg (hG0nn j)).symm)).1
          exact hGL1.of_abs
        · intro x hx k
          have hxR : |x| ≤ R := by
            rw [Metric.mem_ball, Real.dist_eq] at hx
            have : |x| - |b s| ≤ |x - b s| := abs_sub_abs_le_abs_sub x (b s)
            linarith
          have hD : vBelowDerivAux (Function.update b s x) legs s 0 hm k = expP_op x (P_op e1) k := by
            simp only [vBelowDerivAux, hs0, ↓reduceIte, vBelowAux, ← hs_eq, Function.update_self]
            exact expP_op_comm_P x e1_zero e1_isL1 k
          rw [hD]
          exact expP_op_abs_le_dom hxR (P_op_zero e1) hG00 hG0nn hG0sum (fun _ => le_rfl) k
    · refine ⟨?_, ⟨fun _ => 0, rfl, fun _ => le_rfl, summable_zero, ?_⟩⟩
      · intro x _ k
        have hconst : (fun z => vBelowAux (Function.update b s z) legs 0 hm k) =
            fun _ => vBelowAux b legs 0 hm k := by
          ext z; rw [vBelowAux_update_indep b legs s z 0 hm (by omega)]
        rw [hconst]
        simpa [vBelowDerivAux, hs0] using hasDerivAt_const x (vBelowAux b legs 0 hm k)
      · intro x _ k; simp [vBelowDerivAux, hs0]
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hm) with ⟨ih_deriv, ⟨G_prev, hGp0, hGpnn, hGpsum, hGpbound⟩⟩
    by_cases hsm : s.1 = m + 1
    · have hs_eq : s = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext hsm
      let w : ℕ → ℝ := fun k => layerWeight (legs ⟨m, hm⟩) k * vBelowAux b legs m (Nat.le_of_succ_le hm) k
      have hw0 : w 0 = 0 := by simp [w, vBelowAux_zero]
      rcases layerWeight_bounded (legs ⟨m, hm⟩) with ⟨M, hM0, hMle⟩
      have hwL1 : IsL1 w := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
          ((vBelowAux_isL1 b legs m (Nat.le_of_succ_le hm)).mul_left M)
        cases k with
        | zero => simp [w, vBelowAux_zero]
        | succ k =>
          dsimp only [w]
          rw [abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
          exact mul_le_mul_of_nonneg_right (hMle (k + 1) (Nat.succ_pos k)) (abs_nonneg _)
      have hupd : ∀ z k, vBelowAux (Function.update b s z) legs (m + 1) hm k = expP_op z w k := by
        intro z k
        unfold vBelowAux
        rw [← hs_eq, Function.update_self, vBelowAux_update_indep b legs s z m (Nat.le_of_succ_le hm) (by omega)]
      refine ⟨?_, ?_⟩
      · intro x _ k
        have hEq : (fun z => vBelowAux (Function.update b s z) legs (m + 1) hm k) =
            fun z => expP_op z w k := by ext z; exact hupd z k
        have hD : vBelowDerivAux (Function.update b s x) legs s (m + 1) hm k = expP_op x (P_op w) k := by
          simp only [vBelowDerivAux, hsm, ↓reduceIte]
          have hfun : vBelowAux (Function.update b s x) legs (m + 1) hm = expP_op x w := by
            ext j; exact hupd x j
          rw [hfun]
          exact expP_op_comm_P x hw0 hwL1 k
        rw [hEq, hD]
        exact expP_op_hasDerivAt hw0 hwL1 k x
      · let R : ℝ := |b s| + 1
        let G0 : ℕ → ℝ := fun k => |P_op w k|
        have hG00 : G0 0 = 0 := by simp [G0, P_op_zero]
        have hG0nn : ∀ k, 0 ≤ G0 k := fun _ => abs_nonneg _
        have hG0sum : Summable G0 := (P_op_isL1_and_le hw0 hwL1).1
        let G : ℕ → ℝ := expP_op R G0
        refine ⟨G, expP_op_zero_index R hG00, expP_op_nonneg_of_nonneg (by positivity) hG0nn, ?_, ?_⟩
        · exact (expP_op_isL1_and_le R hG00 (hG0sum.congr fun j => (abs_of_nonneg (hG0nn j)).symm)).1.of_abs
        · intro x hx k
          have hxR : |x| ≤ R := by
            rw [Metric.mem_ball, Real.dist_eq] at hx
            have : |x| - |b s| ≤ |x - b s| := abs_sub_abs_le_abs_sub x (b s)
            linarith
          have hD : vBelowDerivAux (Function.update b s x) legs s (m + 1) hm k = expP_op x (P_op w) k := by
            simp only [vBelowDerivAux, hsm, ↓reduceIte]
            have hfun : vBelowAux (Function.update b s x) legs (m + 1) hm = expP_op x w := by
              ext j; exact hupd x j
            rw [hfun]
            exact expP_op_comm_P x hw0 hwL1 k
          rw [hD]
          exact expP_op_abs_le_dom hxR (P_op_zero w) hG00 hG0nn hG0sum (fun _ => le_rfl) k
    · by_cases hslt : s.1 ≤ m
      · have hne : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (N + 1)) ≠ s := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        set c : ℝ := b ⟨m + 1, Nat.lt_succ_of_le hm⟩
        rcases layerWeight_bounded (legs ⟨m, hm⟩) with ⟨M, hM0, hMle⟩
        let f : ℝ → ℕ → ℝ := fun z k =>
          layerWeight (legs ⟨m, hm⟩) k * vBelowAux (Function.update b s z) legs m (Nat.le_of_succ_le hm) k
        let f' : ℝ → ℕ → ℝ := fun z k =>
          layerWeight (legs ⟨m, hm⟩) k * vBelowDerivAux (Function.update b s z) legs s m (Nat.le_of_succ_le hm) k
        let G1 : ℕ → ℝ := fun k => M * G_prev k
        have hG10 : G1 0 = 0 := by simp [G1, hGp0]
        have hG1nn : ∀ k, 0 ≤ G1 k := fun k => mul_nonneg hM0 (hGpnn k)
        have hG1sum : Summable G1 := hGpsum.mul_left M
        have hstep := hasDerivAt_expP_op_comp (c := c) (t := Metric.ball (b s) 1)
          (x₀ := b s) Metric.isOpen_ball (convex_ball (b s) 1).isPreconnected
          (Metric.mem_ball_self zero_lt_one) (f := f) (f' := f') (G := G1)
          (fun z => by simp [f, vBelowAux_zero])
          (fun z => by simp [f', vBelowDerivAux_zero])
          (fun z _ => by
            refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
              ((vBelowAux_isL1 (Function.update b s z) legs m (Nat.le_of_succ_le hm)).mul_left M)
            cases k with
            | zero => simp [f, vBelowAux_zero]
            | succ k =>
              dsimp only [f]
              rw [abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
              exact mul_le_mul_of_nonneg_right (hMle (k + 1) (Nat.succ_pos k)) (abs_nonneg _))
          hG10 hG1nn hG1sum
          (fun z hz k => (ih_deriv z hz k).const_mul (layerWeight (legs ⟨m, hm⟩) k))
          (fun z hz k => by
            cases k with
            | zero =>
              have h0 := hGpbound z hz 0
              rw [hGp0, abs_nonpos_iff] at h0
              simp [f', G1, h0, hGp0]
            | succ k =>
              dsimp only [f', G1]
              rw [abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
              exact mul_le_mul (hMle (k + 1) (Nat.succ_pos k)) (hGpbound z hz (k + 1)) (abs_nonneg _) hM0)
        refine ⟨?_, ⟨expP_op |c| G1, expP_op_zero_index |c| hG10,
          expP_op_nonneg_of_nonneg (abs_nonneg c) hG1nn, ?_, ?_⟩⟩
        · intro x hx k
          have hEq : (fun z => vBelowAux (Function.update b s z) legs (m + 1) hm k) =
              fun z => expP_op c (f z) k := by
            ext z; unfold vBelowAux; rw [Function.update_of_ne hne]
          have hD : vBelowDerivAux (Function.update b s x) legs s (m + 1) hm k =
              expP_op c (f' x) k := by
            simp only [vBelowDerivAux, hsm, hslt, ↓reduceIte, Function.update_of_ne hne]; rfl
          rw [hEq, hD]
          exact hstep.1 x hx k
        · exact (expP_op_isL1_and_le |c| hG10 (hG1sum.congr fun j => (abs_of_nonneg (hG1nn j)).symm)).1.of_abs
        · intro x hx k
          have hD : vBelowDerivAux (Function.update b s x) legs s (m + 1) hm k =
              expP_op c (f' x) k := by
            simp only [vBelowDerivAux, hsm, hslt, ↓reduceIte, Function.update_of_ne hne]; rfl
          rw [hD]
          exact hstep.2 x hx k
      · refine ⟨?_, ⟨fun _ => 0, rfl, fun _ => le_rfl, summable_zero, ?_⟩⟩
        · intro x _ k
          have hconst : (fun z => vBelowAux (Function.update b s z) legs (m + 1) hm k) =
              fun _ => vBelowAux b legs (m + 1) hm k := by
            ext z; rw [vBelowAux_update_indep b legs s z (m + 1) hm (by omega)]
          rw [hconst]
          simpa [vBelowDerivAux, hsm, hslt] using hasDerivAt_const x (vBelowAux b legs (m + 1) hm k)
        · intro x _ k; simp [vBelowDerivAux, hsm, hslt]

/-- Likelihood-ratio monotonicity of `∂_{b_s} vBelowAux / vBelowAux` for all `s ≤ m` in a positive column. -/
lemma vBelowDerivAux_ratio_inc {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ r, 0 < b r)
    (legs : Fin N → List LinkType) (s : Fin (N + 1)) (m : ℕ) (hm : m ≤ N) (hsm : s.1 ≤ m) :
    ∀ k l : ℕ, 1 ≤ k → k < l →
      vBelowDerivAux b legs s m hm k * vBelowAux b legs m hm l ≤
        vBelowDerivAux b legs s m hm l * vBelowAux b legs m hm k := by
  induction m with
  | zero =>
    have hs0 : s.1 = 0 := by omega
    intro k l hk hkl
    simp only [vBelowDerivAux, hs0, ↓reduceIte]
    have hcone := vBelowAux_inCone hb legs 0 hm
    have hmono := monotone_of_step hcone.2.1 hk hkl.le
    exact (div_le_div_iff₀ (hcone.1.2.1 k hk) (hcone.1.2.1 l (by omega))).mp hmono
  | succ m ih =>
    by_cases heq : s.1 = m + 1
    · intro k l hk hkl
      simp only [vBelowDerivAux, heq, ↓reduceIte]
      have hcone := vBelowAux_inCone hb legs (m + 1) hm
      have hmono := monotone_of_step hcone.2.1 hk hkl.le
      exact (div_le_div_iff₀ (hcone.1.2.1 k hk) (hcone.1.2.1 l (by omega))).mp hmono
    · have hslt : s.1 ≤ m := by omega
      have ih' := ih (Nat.le_of_succ_le hm) hslt
      intro k l hk hkl
      simp only [vBelowDerivAux, heq, hslt, ↓reduceIte]
      unfold vBelowAux
      let c : ℝ := b ⟨m + 1, Nat.lt_succ_of_le hm⟩
      have hc : 0 < c := hb _
      let u : ℕ → ℝ := fun j => layerWeight (legs ⟨m, hm⟩) j * vBelowDerivAux b legs s m (Nat.le_of_succ_le hm) j
      let v : ℕ → ℝ := fun j => layerWeight (legs ⟨m, hm⟩) j * vBelowAux b legs m (Nat.le_of_succ_le hm) j
      have hu0 : u 0 = 0 := by simp [u, vBelowDerivAux_zero]
      have hv0 : v 0 = 0 := by simp [v, vBelowAux_zero]
      rcases layerWeight_bounded (legs ⟨m, hm⟩) with ⟨M, hM0, hMle⟩
      have huL1 : IsL1 u := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
          ((vBelowDerivAux_isL1 b legs s m (Nat.le_of_succ_le hm)).mul_left M)
        cases j with
        | zero => simp [u, vBelowDerivAux_zero]
        | succ j =>
          dsimp only [u]
          rw [abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos j))]
          exact mul_le_mul_of_nonneg_right (hMle (j + 1) (Nat.succ_pos j)) (abs_nonneg _)
      have hvL1 : IsL1 v := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
          ((vBelowAux_isL1 b legs m (Nat.le_of_succ_le hm)).mul_left M)
        cases j with
        | zero => simp [v, vBelowAux_zero]
        | succ j =>
          dsimp only [v]
          rw [abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos j))]
          exact mul_le_mul_of_nonneg_right (hMle (j + 1) (Nat.succ_pos j)) (abs_nonneg _)
      have hord : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ < j₂ → u j₁ * v j₂ ≤ u j₂ * v j₁ := by
        intro j₁ j₂ hj₁ hlt
        dsimp only [u, v]
        have hw1 : 0 < layerWeight (legs ⟨m, hm⟩) j₁ := layerWeight_pos _ hj₁
        have hw2 : 0 < layerWeight (legs ⟨m, hm⟩) j₂ := layerWeight_pos _ (by omega)
        have hbase := ih' j₁ j₂ hj₁ hlt
        have hmul := mul_le_mul_of_nonneg_left hbase (mul_pos hw1 hw2).le
        linarith
      rw [expP_op_eq_applyKernel c hu0 huL1 k, expP_op_eq_applyKernel c hu0 huL1 l,
        expP_op_eq_applyKernel c hv0 hvL1 k, expP_op_eq_applyKernel c hv0 hvL1 l]
      exact signed_TP2_preserves_ratio_inc (Real.exp_nonneg _)
        (fun i j => le_trans (le_abs_self _) (expP_kernel_le_exp c i j))
        (fun i => by simp [expP_kernel]) (expP_TP2 hc.le) huL1 hvL1 hord hk hkl

private lemma layerWeight_split_of_mem {links : List LinkType} {charged : LinkType}
    (hmem : charged ∈ links) :
    ∃ rest : List LinkType, ∀ k : ℕ, layerWeight links k = linkWeight charged k * layerWeight rest k := by
  induction links with
  | nil => cases hmem
  | cons L ls ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨ls, fun k => by simp [layerWeight]⟩
    · rcases ih hmem' with ⟨rest, hrest⟩
      refine ⟨L :: rest, fun k => ?_⟩
      change linkWeight L k * layerWeight ls k = linkWeight charged k * (linkWeight L k * layerWeight rest k)
      rw [hrest k]
      ring

lemma Z_col_pos {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ r, 0 ≤ b r)
    (legs : Fin N → List LinkType) (j : Fin N) :
    0 < Z_col b legs j := by
  unfold Z_col spinWeight
  have hvB_nn : ∀ k, 0 ≤ vBelow b legs j k := vBelowAux_nonneg hb legs j.1 (Nat.le_of_lt j.2)
  have hvA_nn : ∀ k, 0 ≤ vAbove b legs j k :=
    vBelowAux_nonneg (fun r => hb r.rev) (revLegs legs) j.rev.1 (Nat.le_of_lt j.rev.2)
  have hterm_nn : ∀ k, 0 ≤ vBelow b legs j k * vAbove b legs j k * layerWeight (legs j) k := by
    intro k
    cases k with
    | zero => simp [vBelow, vBelowAux_zero]
    | succ k => exact mul_nonneg (mul_nonneg (hvB_nn _) (hvA_nn _)) (layerWeight_pos _ (Nat.succ_pos k)).le
  rcases layerWeight_bounded (legs j) with ⟨M_leg, hMleg0, hMleg⟩
  have hA_l1 : IsL1 (vAbove b legs j) := vBelowAux_isL1 _ _ _ _
  have hA_le : ∀ k, vAbove b legs j k ≤ ∑' m : ℕ, |vAbove b legs j m| := fun k =>
    le_trans (le_abs_self _) (hA_l1.le_tsum k fun _ _ => abs_nonneg _)
  set M_A : ℝ := ∑' m : ℕ, |vAbove b legs j m|
  have hMA0 : 0 ≤ M_A := tsum_nonneg fun _ => abs_nonneg _
  have hB_l1 : IsL1 (vBelow b legs j) := vBelowAux_isL1 _ _ _ _
  have hsum : Summable (fun k => vBelow b legs j k * vAbove b legs j k * layerWeight (legs j) k) := by
    refine Summable.of_nonneg_of_le hterm_nn (fun k => ?_) (hB_l1.mul_left (M_A * M_leg))
    cases k with
    | zero => simp [vBelow, vBelowAux_zero]
    | succ k =>
      have h1 : vBelow b legs j (k + 1) * vAbove b legs j (k + 1) ≤
          |vBelow b legs j (k + 1)| * M_A := by
        rw [abs_of_nonneg (hvB_nn _)]
        exact mul_le_mul_of_nonneg_left (hA_le _) (hvB_nn _)
      have h2 := mul_le_mul h1 (hMleg (k + 1) (Nat.succ_pos k))
        (layerWeight_pos _ (Nat.succ_pos k)).le (by positivity)
      linarith
  have h1 : 0 < vBelow b legs j 1 * vAbove b legs j 1 * layerWeight (legs j) 1 :=
    mul_pos (mul_pos (vBelowAux_one_pos hb legs j.1 (Nat.le_of_lt j.2))
      (vBelowAux_one_pos (fun r => hb r.rev) (revLegs legs) j.rev.1 (Nat.le_of_lt j.rev.2)))
      (layerWeight_pos _ le_rfl)
  exact lt_of_lt_of_le h1 (hsum.le_tsum 1 fun k _ => hterm_nn k)

/-- Step 3 (first half `s ≤ j`): exact positive derivative of `W_col` in rung `b s`. -/
private lemma one_column_deriv_W_nonneg_le {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ r, 0 < b r)
    (legs : Fin N → List LinkType) (j : Fin N) {charged : LinkType} (hch : charged ∈ legs j)
    (s : Fin (N + 1)) (hsj : s.1 ≤ j.1) :
    ∃ dW : ℝ, HasDerivAt (fun x => W_col (Function.update b s x) legs j charged) dW (b s) ∧ 0 ≤ dW := by
  have hAbove_indep : ∀ z, vAbove (Function.update b s z) legs j = vAbove b legs j := by
    intro z
    unfold vAbove vBelow
    rw [revB_update]
    exact vBelowAux_update_indep (revB b) (revLegs legs) s.rev z j.rev.1 (Nat.le_of_lt j.rev.2)
      (by simp [Fin.val_rev]; omega)
  rcases vBelowAux_hasDerivAt_and_bound b legs s j.1 (Nat.le_of_lt j.2) with
    ⟨hB_deriv, ⟨G, hG0, hGnn, hGsum, hGbound⟩⟩
  rcases layerWeight_split_of_mem hch with ⟨rest, hrest_eq⟩
  rcases layerWeight_bounded (legs j) with ⟨M_leg, hMleg0, hMleg⟩
  rcases layerWeight_bounded rest with ⟨M_rest, hMrest0, hMrest⟩
  rcases linkWeight_mul_loopFactor_bounded charged with ⟨M_ρ, hMρ0, hMρ⟩
  have hA_l1 : IsL1 (vAbove b legs j) := vBelowAux_isL1 _ _ _ _
  set M_A : ℝ := ∑' m : ℕ, |vAbove b legs j m|
  have hMA0 : 0 ≤ M_A := tsum_nonneg fun _ => abs_nonneg _
  have hA_le : ∀ k, |vAbove b legs j k| ≤ M_A := fun k =>
    hA_l1.le_tsum k fun _ _ => abs_nonneg _
  let p : ℕ → ℝ := spinWeight b legs j
  let q : ℕ → ℝ := fun k =>
    vBelowDerivAux b legs s j.1 (Nat.le_of_lt j.2) k * vAbove b legs j k * layerWeight (legs j) k
  have hp0 : p 0 = 0 := by simp [p, spinWeight, vBelow, vBelowAux_zero]
  have hq0 : q 0 = 0 := by simp [q, vBelowDerivAux_zero]
  have hZ_deriv : HasDerivAt (fun x => Z_col (Function.update b s x) legs j) (∑' k, q k) (b s) := by
    have hEq : (fun x => Z_col (Function.update b s x) legs j) =
        fun x => ∑' k : ℕ, vBelowAux (Function.update b s x) legs j.1 (Nat.le_of_lt j.2) k *
          (vAbove b legs j k * layerWeight (legs j) k) := by
      ext x; unfold Z_col spinWeight vBelow
      congr 1; ext k; rw [hAbove_indep x]; ring
    rw [hEq]
    have hmain := hasDerivAt_tsum_of_isPreconnected (u := fun k => M_A * M_leg * G k)
      (hGsum.mul_left (M_A * M_leg)) Metric.isOpen_ball (convex_ball (b s) 1).isPreconnected
      (fun k y hy => (hB_deriv y hy k).mul_const (vAbove b legs j k * layerWeight (legs j) k))
      (fun k y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        cases k with
        | zero =>
          have h0 := hGbound y hy 0
          rw [hG0, abs_nonpos_iff] at h0
          simp [h0, hG0]
        | succ k =>
          rw [abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
          have h1 : |vBelowDerivAux (Function.update b s y) legs s j.1 (Nat.le_of_lt j.2) (k + 1)| *
              |vAbove b legs j (k + 1)| ≤ G (k + 1) * M_A :=
            mul_le_mul (hGbound y hy (k + 1)) (hA_le (k + 1)) (abs_nonneg _) (hGnn (k + 1))
          have h2 := mul_le_mul h1 (hMleg (k + 1) (Nat.succ_pos k))
            (layerWeight_pos _ (Nat.succ_pos k)).le (mul_nonneg (hGnn (k + 1)) hMA0)
          linarith)
      (Metric.mem_ball_self zero_lt_one)
      (by
        refine Summable.of_norm_bounded ((vBelowAux_isL1 b legs j.1 (Nat.le_of_lt j.2)).mul_left (M_A * M_leg)) fun k => ?_
        rw [Function.update_eq_self, Real.norm_eq_abs, abs_mul, abs_mul]
        cases k with
        | zero => simp [vBelowAux_zero]
        | succ k =>
          rw [abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
          have h1 : |vBelowAux b legs j.1 (Nat.le_of_lt j.2) (k + 1)| * |vAbove b legs j (k + 1)| ≤
              |vBelowAux b legs j.1 (Nat.le_of_lt j.2) (k + 1)| * M_A :=
            mul_le_mul_of_nonneg_left (hA_le (k + 1)) (abs_nonneg _)
          have h2 := mul_le_mul h1 (hMleg (k + 1) (Nat.succ_pos k))
            (layerWeight_pos _ (Nat.succ_pos k)).le (by positivity)
          linarith)
      (Metric.mem_ball_self zero_lt_one)
    convert hmain using 1
    congr 1; ext k; rw [Function.update_eq_self]; dsimp only [q]; ring
  have hZW_deriv : HasDerivAt (fun x => Z_W (Function.update b s x) legs j charged)
      (∑' k, q k * linkLoopFactor charged k) (b s) := by
    have hEq : (fun x => Z_W (Function.update b s x) legs j charged) =
        fun x => ∑' k : ℕ, vBelowAux (Function.update b s x) legs j.1 (Nat.le_of_lt j.2) k *
          (vAbove b legs j k * (layerWeight (legs j) k * linkLoopFactor charged k)) := by
      ext x; unfold Z_W spinWeight vBelow
      congr 1; ext k; rw [hAbove_indep x]; ring
    rw [hEq]
    have hprod_le : ∀ k, |layerWeight (legs j) k * linkLoopFactor charged k| ≤ M_ρ * M_rest := by
      intro k
      cases k with
      | zero =>
        rw [hrest_eq 0]
        have h0 : linkLoopFactor charged 0 = 0 := by cases charged <;> simp [linkLoopFactor]
        simp [h0]; positivity
      | succ k =>
        rw [hrest_eq (k + 1), mul_comm (linkWeight charged (k + 1)), mul_assoc,
          abs_mul, abs_of_pos (layerWeight_pos rest (Nat.succ_pos k))]
        have h1 := mul_le_mul (hMrest (k + 1) (Nat.succ_pos k)) (hMρ (k + 1)) (abs_nonneg _) hMrest0
        linarith
    have hmain := hasDerivAt_tsum_of_isPreconnected (u := fun k => M_A * (M_ρ * M_rest) * G k)
      (hGsum.mul_left (M_A * (M_ρ * M_rest))) Metric.isOpen_ball (convex_ball (b s) 1).isPreconnected
      (fun k y hy => (hB_deriv y hy k).mul_const (vAbove b legs j k * (layerWeight (legs j) k * linkLoopFactor charged k)))
      (fun k y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |vBelowDerivAux (Function.update b s y) legs s j.1 (Nat.le_of_lt j.2) k| *
            |vAbove b legs j k| ≤ G k * M_A :=
          mul_le_mul (hGbound y hy k) (hA_le k) (abs_nonneg _) (hGnn k)
        have h2 := mul_le_mul h1 (hprod_le k) (abs_nonneg _) (mul_nonneg (hGnn k) hMA0)
        linarith)
      (Metric.mem_ball_self zero_lt_one)
      (by
        refine Summable.of_norm_bounded
          ((vBelowAux_isL1 b legs j.1 (Nat.le_of_lt j.2)).mul_left (M_A * (M_ρ * M_rest))) fun k => ?_
        rw [Function.update_eq_self, Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |vBelowAux b legs j.1 (Nat.le_of_lt j.2) k| * |vAbove b legs j k| ≤
            |vBelowAux b legs j.1 (Nat.le_of_lt j.2) k| * M_A :=
          mul_le_mul_of_nonneg_left (hA_le k) (abs_nonneg _)
        have h2 := mul_le_mul h1 (hprod_le k) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMA0)
        linarith)
      (Metric.mem_ball_self zero_lt_one)
    convert hmain using 1
    congr 1; ext k; rw [Function.update_eq_self]; dsimp only [q]; ring
  have hZpos : 0 < Z_col b legs j := Z_col_pos (fun r => (hb r).le) legs j
  have hZne : Z_col (Function.update b s (b s)) legs j ≠ 0 := by
    rw [Function.update_eq_self]; exact hZpos.ne'
  have hW_deriv := hZW_deriv.div hZ_deriv hZne
  rw [Function.update_eq_self] at hW_deriv
  refine ⟨((∑' k, q k * linkLoopFactor charged k) * Z_col b legs j -
      Z_W b legs j charged * (∑' k, q k)) / Z_col b legs j ^ 2, hW_deriv, ?_⟩
  apply div_nonneg _ (sq_nonneg _)
  have hp_l1 : IsL1 p := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
      ((vBelowAux_isL1 b legs j.1 (Nat.le_of_lt j.2)).mul_left (M_A * M_leg))
    cases k with
    | zero => simp [p, spinWeight, vBelow, vBelowAux_zero]
    | succ k =>
      dsimp only [p, spinWeight, vBelow]
      rw [abs_mul, abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
      have h1 : |vBelowAux b legs j.1 (Nat.le_of_lt j.2) (k + 1)| * |vAbove b legs j (k + 1)| ≤
          |vBelowAux b legs j.1 (Nat.le_of_lt j.2) (k + 1)| * M_A :=
        mul_le_mul_of_nonneg_left (hA_le _) (abs_nonneg _)
      have h2 := mul_le_mul h1 (hMleg (k + 1) (Nat.succ_pos k))
        (layerWeight_pos _ (Nat.succ_pos k)).le (by positivity)
      linarith
  have hq_l1 : IsL1 q := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
      ((vBelowDerivAux_isL1 b legs s j.1 (Nat.le_of_lt j.2)).mul_left (M_A * M_leg))
    cases k with
    | zero => simp [q, vBelowDerivAux_zero]
    | succ k =>
      dsimp only [q]
      rw [abs_mul, abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
      have h1 : |vBelowDerivAux b legs s j.1 (Nat.le_of_lt j.2) (k + 1)| * |vAbove b legs j (k + 1)| ≤
          |vBelowDerivAux b legs s j.1 (Nat.le_of_lt j.2) (k + 1)| * M_A :=
        mul_le_mul_of_nonneg_left (hA_le _) (abs_nonneg _)
      have h2 := mul_le_mul h1 (hMleg (k + 1) (Nat.succ_pos k))
        (layerWeight_pos _ (Nat.succ_pos k)).le (by positivity)
      linarith
  have hprod_le : ∀ k, |layerWeight (legs j) k * linkLoopFactor charged k| ≤ M_ρ * M_rest := by
    intro k
    cases k with
    | zero =>
      rw [hrest_eq 0]
      have h0 : linkLoopFactor charged 0 = 0 := by cases charged <;> simp [linkLoopFactor]
      simp [h0]; positivity
    | succ k =>
      rw [hrest_eq (k + 1), mul_comm (linkWeight charged (k + 1)), mul_assoc,
        abs_mul, abs_of_pos (layerWeight_pos rest (Nat.succ_pos k))]
      have h1 := mul_le_mul (hMrest (k + 1) (Nat.succ_pos k)) (hMρ (k + 1)) (abs_nonneg _) hMrest0
      linarith
  have hpρ_l1 : IsL1 (fun k => p k * linkLoopFactor charged k) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
      ((vBelowAux_isL1 b legs j.1 (Nat.le_of_lt j.2)).mul_left (M_A * (M_ρ * M_rest)))
    have hEq : p k * linkLoopFactor charged k =
        vBelowAux b legs j.1 (Nat.le_of_lt j.2) k * vAbove b legs j k *
          (layerWeight (legs j) k * linkLoopFactor charged k) := by
      dsimp only [p, spinWeight, vBelow]; ring
    dsimp only
    rw [hEq, abs_mul, abs_mul]
    have h1 : |vBelowAux b legs j.1 (Nat.le_of_lt j.2) k| * |vAbove b legs j k| ≤
        |vBelowAux b legs j.1 (Nat.le_of_lt j.2) k| * M_A :=
      mul_le_mul_of_nonneg_left (hA_le k) (abs_nonneg _)
    have h2 := mul_le_mul h1 (hprod_le k) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMA0)
    linarith
  have hqρ_l1 : IsL1 (fun k => q k * linkLoopFactor charged k) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
      ((vBelowDerivAux_isL1 b legs s j.1 (Nat.le_of_lt j.2)).mul_left (M_A * (M_ρ * M_rest)))
    have hEq : q k * linkLoopFactor charged k =
        vBelowDerivAux b legs s j.1 (Nat.le_of_lt j.2) k * vAbove b legs j k *
          (layerWeight (legs j) k * linkLoopFactor charged k) := by
      dsimp only [q]; ring
    dsimp only
    rw [hEq, abs_mul, abs_mul]
    have h1 : |vBelowDerivAux b legs s j.1 (Nat.le_of_lt j.2) k| * |vAbove b legs j k| ≤
        |vBelowDerivAux b legs s j.1 (Nat.le_of_lt j.2) k| * M_A :=
      mul_le_mul_of_nonneg_left (hA_le k) (abs_nonneg _)
    have h2 := mul_le_mul h1 (hprod_le k) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMA0)
    linarith
  have hord : ∀ k l : ℕ, 1 ≤ k → k < l → q k * p l ≤ q l * p k := by
    intro k l hk hkl
    dsimp only [p, q, spinWeight, vBelow]
    have hbase := vBelowDerivAux_ratio_inc hb legs s j.1 (Nat.le_of_lt j.2) hsj k l hk hkl
    have hposA : 0 ≤ vAbove b legs j k * vAbove b legs j l :=
      mul_nonneg (vBelowAux_nonneg (fun r => (hb r.rev).le) (revLegs legs) j.rev.1 (Nat.le_of_lt j.rev.2) k)
        (vBelowAux_nonneg (fun r => (hb r.rev).le) (revLegs legs) j.rev.1 (Nat.le_of_lt j.rev.2) l)
    have hposL : 0 ≤ layerWeight (legs j) k * layerWeight (legs j) l :=
      mul_nonneg (layerWeight_pos _ hk).le (layerWeight_pos _ (by omega)).le
    have hmul := mul_le_mul_of_nonneg_left hbase (mul_nonneg hposA hposL)
    linarith
  have hρ_mono : ∀ k l : ℕ, 1 ≤ k → k < l → linkLoopFactor charged k ≤ linkLoopFactor charged l :=
    fun k l hk hkl =>
      monotone_of_step (f := linkLoopFactor charged) (fun m hm => linkLoopFactor_mono charged hm) hk hkl.le
  have hcheb := chebyshev_tsum_ratio hp0 hq0 hp_l1 hq_l1 hpρ_l1 hqρ_l1 hord hρ_mono
  unfold Z_col Z_W
  linarith

/-- **`one_column_deriv_W_nonneg`**: For EVERY rung position `s : Fin (N + 1)`
(covering ALL 4 cases `s < j`, `s = j`, `s = j + 1`, `s > j + 1`), EVERY height `N ≥ 1`,
EVERY inhomogeneous Wilson and/or heat-kernel leg configuration, and EVERY strictly positive
rung coupling vector `b ∈ (0, ∞)^{N+1}`, the Wilson loop `W(1,1)` at layer `j` has a
nonnegative partial derivative with respect to `b_s`. -/
theorem one_column_deriv_W_nonneg {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ r, 0 < b r)
    (legs : Fin N → List LinkType) (j : Fin N) {charged : LinkType} (hch : charged ∈ legs j)
    (s : Fin (N + 1)) :
    ∃ dW : ℝ, HasDerivAt (fun x => W_col (Function.update b s x) legs j charged) dW (b s) ∧ 0 ≤ dW := by
  by_cases hsj : s.1 ≤ j.1
  · exact one_column_deriv_W_nonneg_le hb legs j hch s hsj
  · have hrev_le : s.rev.1 ≤ j.rev.1 := by simp [Fin.val_rev]; omega
    have hch_rev : charged ∈ revLegs legs j.rev := by simpa [revLegs] using hch
    rcases one_column_deriv_W_nonneg_le (b := revB b) (fun r => hb r.rev)
        (revLegs legs) j.rev hch_rev s.rev hrev_le with ⟨dW, hderiv, hdW⟩
    refine ⟨dW, ?_, hdW⟩
    have hEq : (fun x => W_col (Function.update b s x) legs j charged) =
        fun x => W_col (Function.update (revB b) s.rev x) (revLegs legs) j.rev charged := by
      ext x
      rw [← revB_update, W_col_rev]
    have hbs : revB b s.rev = b s := by simp [revB]
    rw [hEq, ← hbs]
    exact hderiv

/-! ### Continuity on `[0, ∞)^{N+1}` and Global One-Column Monotonicity Theorem `(M)` -/

private lemma vBelowAux_shift_continuousOn {N : ℕ} (b : Fin (N + 1) → ℝ)
    (legs : Fin N → List LinkType) (m : ℕ) (hm : m ≤ N) :
    (∀ k, ContinuousOn (fun ε : ℝ => vBelowAux (fun r => b r + ε) legs m hm k) (Set.Icc 0 1)) ∧
    (∃ G : ℕ → ℝ, G 0 = 0 ∧ (∀ k, 0 ≤ G k) ∧ Summable G ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ k, |vBelowAux (fun r => b r + ε) legs m hm k| ≤ G k) := by
  induction m with
  | zero =>
    let R : ℝ := |b ⟨0, Nat.zero_lt_succ N⟩| + 1
    let G0 : ℕ → ℝ := fun k => |e1 k|
    have hG00 : G0 0 = 0 := by simp [G0, e1]
    have hG0nn : ∀ k, 0 ≤ G0 k := fun _ => abs_nonneg _
    have hG0sum : Summable G0 := e1_isL1
    have hstep := continuousOn_expP_op_comp (s := Set.Icc (0 : ℝ) 1)
      (c := fun ε => b ⟨0, Nat.zero_lt_succ N⟩ + ε) (R := R)
      (continuous_const.add continuous_id).continuousOn
      (fun ε hε => by
        have h1 := abs_add_le (b ⟨0, Nat.zero_lt_succ N⟩) ε
        have h2 : |ε| ≤ 1 := by rw [abs_of_nonneg hε.1]; exact hε.2
        linarith)
      (f := fun _ => e1) (G := G0) (fun _ => e1_zero) hG00 hG0nn hG0sum
      (fun _ => continuousOn_const) (fun _ _ _ => le_rfl)
    refine ⟨hstep.1, ⟨expP_op R G0, expP_op_zero_index R hG00,
      expP_op_nonneg_of_nonneg (by positivity) hG0nn, ?_, hstep.2⟩⟩
    exact (expP_op_isL1_and_le R hG00 (hG0sum.congr fun j => (abs_of_nonneg (hG0nn j)).symm)).1.of_abs
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hm) with ⟨ih_cont, ⟨G_prev, hGp0, hGpnn, hGpsum, hGpbound⟩⟩
    rcases layerWeight_bounded (legs ⟨m, hm⟩) with ⟨M, hM0, hMle⟩
    let R : ℝ := |b ⟨m + 1, Nat.lt_succ_of_le hm⟩| + 1
    let G1 : ℕ → ℝ := fun k => M * G_prev k
    have hG10 : G1 0 = 0 := by simp [G1, hGp0]
    have hG1nn : ∀ k, 0 ≤ G1 k := fun k => mul_nonneg hM0 (hGpnn k)
    have hG1sum : Summable G1 := hGpsum.mul_left M
    have hstep := continuousOn_expP_op_comp (s := Set.Icc (0 : ℝ) 1)
      (c := fun ε => b ⟨m + 1, Nat.lt_succ_of_le hm⟩ + ε) (R := R)
      (continuous_const.add continuous_id).continuousOn
      (fun ε hε => by
        have h1 := abs_add_le (b ⟨m + 1, Nat.lt_succ_of_le hm⟩) ε
        have h2 : |ε| ≤ 1 := by rw [abs_of_nonneg hε.1]; exact hε.2
        linarith)
      (f := fun ε k => layerWeight (legs ⟨m, hm⟩) k * vBelowAux (fun r => b r + ε) legs m (Nat.le_of_succ_le hm) k)
      (G := G1)
      (fun ε => by simp [vBelowAux_zero])
      hG10 hG1nn hG1sum
      (fun k => continuousOn_const.mul (ih_cont k))
      (fun ε hε k => by
        cases k with
        | zero => simp [vBelowAux_zero, G1, hGp0]
        | succ k =>
          rw [abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
          exact mul_le_mul (hMle (k + 1) (Nat.succ_pos k)) (hGpbound ε hε (k + 1)) (abs_nonneg _) hM0)
    refine ⟨hstep.1, ⟨expP_op R G1, expP_op_zero_index R hG10,
      expP_op_nonneg_of_nonneg (by positivity) hG1nn, ?_, hstep.2⟩⟩
    exact (expP_op_isL1_and_le R hG10 (hG1sum.congr fun j => (abs_of_nonneg (hG1nn j)).symm)).1.of_abs

private lemma W_col_shift_continuousOn {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ r, 0 ≤ b r)
    (legs : Fin N → List LinkType) (j : Fin N) {charged : LinkType} (hch : charged ∈ legs j) :
    ContinuousOn (fun ε : ℝ => W_col (fun r => b r + ε) legs j charged) (Set.Icc 0 1) := by
  rcases vBelowAux_shift_continuousOn b legs j.1 (Nat.le_of_lt j.2) with
    ⟨hB_cont, ⟨GB, hGB0, hGBnn, hGBsum, hGBbound⟩⟩
  rcases vBelowAux_shift_continuousOn (revB b) (revLegs legs) j.rev.1 (Nat.le_of_lt j.rev.2) with
    ⟨hA_cont, ⟨GA, hGA0, hGAnn, hGAsum, hGAbound⟩⟩
  rcases layerWeight_split_of_mem hch with ⟨rest, hrest_eq⟩
  rcases layerWeight_bounded (legs j) with ⟨M_leg, hMleg0, hMleg⟩
  rcases layerWeight_bounded rest with ⟨M_rest, hMrest0, hMrest⟩
  rcases linkWeight_mul_loopFactor_bounded charged with ⟨M_ρ, hMρ0, hMρ⟩
  set M_A : ℝ := ∑' k : ℕ, GA k
  have hMA0 : 0 ≤ M_A := tsum_nonneg hGAnn
  have hGA_le : ∀ k, GA k ≤ M_A := fun k => hGAsum.le_tsum k fun m _ => hGAnn m
  have hA_eq : ∀ ε k, vAbove (fun r => b r + ε) legs j k =
      vBelowAux (fun r => revB b r + ε) (revLegs legs) j.rev.1 (Nat.le_of_lt j.rev.2) k := fun _ _ => rfl
  have hZ_cont : ContinuousOn (fun ε : ℝ => Z_col (fun r => b r + ε) legs j) (Set.Icc 0 1) := by
    intro ε hε
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => M_A * M_leg * GB k)
      (hGBsum.mul_left (M_A * M_leg)) ?_ ?_
    · intro k
      have h1 := ((hB_cont k ε hε).tendsto.mul (hA_cont k ε hε).tendsto).mul
        (tendsto_const_nhds (x := layerWeight (legs j) k))
      simpa [spinWeight, vBelow, hA_eq] using h1
    · filter_upwards [self_mem_nhdsWithin] with y hy k
      rw [Real.norm_eq_abs]
      cases k with
      | zero => simp [spinWeight, vBelow, vBelowAux_zero, hGB0]
      | succ k =>
        dsimp only [spinWeight, vBelow]
        rw [hA_eq, abs_mul, abs_mul, abs_of_pos (layerWeight_pos _ (Nat.succ_pos k))]
        have h1 : |vBelowAux (fun r => b r + y) legs j.1 (Nat.le_of_lt j.2) (k + 1)| *
            |vBelowAux (fun r => revB b r + y) (revLegs legs) j.rev.1 (Nat.le_of_lt j.rev.2) (k + 1)| ≤
            GB (k + 1) * M_A :=
          mul_le_mul (hGBbound y hy (k + 1)) (le_trans (hGAbound y hy (k + 1)) (hGA_le (k + 1)))
            (abs_nonneg _) (hGBnn (k + 1))
        have h2 := mul_le_mul h1 (hMleg (k + 1) (Nat.succ_pos k))
          (layerWeight_pos _ (Nat.succ_pos k)).le (mul_nonneg (hGBnn (k + 1)) hMA0)
        linarith
  have hprod_le : ∀ k, |layerWeight (legs j) k * linkLoopFactor charged k| ≤ M_ρ * M_rest := by
    intro k
    cases k with
    | zero =>
      rw [hrest_eq 0]
      have h0 : linkLoopFactor charged 0 = 0 := by cases charged <;> simp [linkLoopFactor]
      simp [h0]; positivity
    | succ k =>
      rw [hrest_eq (k + 1), mul_comm (linkWeight charged (k + 1)), mul_assoc,
        abs_mul, abs_of_pos (layerWeight_pos rest (Nat.succ_pos k))]
      have h1 := mul_le_mul (hMrest (k + 1) (Nat.succ_pos k)) (hMρ (k + 1)) (abs_nonneg _) hMrest0
      linarith
  have hZW_cont : ContinuousOn (fun ε : ℝ => Z_W (fun r => b r + ε) legs j charged) (Set.Icc 0 1) := by
    intro ε hε
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => M_A * (M_ρ * M_rest) * GB k)
      (hGBsum.mul_left (M_A * (M_ρ * M_rest))) ?_ ?_
    · intro k
      have h1 := (((hB_cont k ε hε).tendsto.mul (hA_cont k ε hε).tendsto).mul
        (tendsto_const_nhds (x := layerWeight (legs j) k))).mul
        (tendsto_const_nhds (x := linkLoopFactor charged k))
      simpa [spinWeight, vBelow, hA_eq] using h1
    · filter_upwards [self_mem_nhdsWithin] with y hy k
      rw [Real.norm_eq_abs]
      have hEq : spinWeight (fun r => b r + y) legs j k * linkLoopFactor charged k =
          vBelowAux (fun r => b r + y) legs j.1 (Nat.le_of_lt j.2) k *
            vBelowAux (fun r => revB b r + y) (revLegs legs) j.rev.1 (Nat.le_of_lt j.rev.2) k *
            (layerWeight (legs j) k * linkLoopFactor charged k) := by
        dsimp only [spinWeight, vBelow]; rw [hA_eq]; ring
      rw [hEq, abs_mul, abs_mul]
      have h1 : |vBelowAux (fun r => b r + y) legs j.1 (Nat.le_of_lt j.2) k| *
          |vBelowAux (fun r => revB b r + y) (revLegs legs) j.rev.1 (Nat.le_of_lt j.rev.2) k| ≤
          GB k * M_A :=
        mul_le_mul (hGBbound y hy k) (le_trans (hGAbound y hy k) (hGA_le k))
          (abs_nonneg _) (hGBnn k)
      have h2 := mul_le_mul h1 (hprod_le k) (abs_nonneg _) (mul_nonneg (hGBnn k) hMA0)
      linarith
  exact hZW_cont.div hZ_cont fun ε hε =>
    (Z_col_pos (fun r => add_nonneg (hb r) hε.1) legs j).ne'

/-- Strictly positive orthant monotonicity of `W_col` in every rung coupling `b_s`. -/
theorem one_column_inequality_m_pos {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ r, 0 < b r)
    (legs : Fin N → List LinkType) (j : Fin N) {charged : LinkType} (hch : charged ∈ legs j)
    (s : Fin (N + 1)) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂) :
    W_col (Function.update b s x₁) legs j charged ≤
      W_col (Function.update b s x₂) legs j charged := by
  let f : ℝ → ℝ := fun x => W_col (Function.update b s x) legs j charged
  have hdiff : ∀ x ∈ Set.Ioi (0 : ℝ), ∃ dW, HasDerivAt f dW x ∧ 0 ≤ dW := by
    intro x hx
    have hbx : ∀ r, 0 < Function.update b s x r := fun r => by
      by_cases hr : r = s
      · subst hr; simpa using hx
      · simpa [hr] using hb r
    rcases one_column_deriv_W_nonneg hbx legs j hch s with ⟨dW, hderiv, hdW⟩
    refine ⟨dW, ?_, hdW⟩
    have hEq : (fun z => W_col (Function.update (Function.update b s x) s z) legs j charged) = f := by
      ext z; simp [f]
    rw [hEq, Function.update_self] at hderiv
    exact hderiv
  have hmono : MonotoneOn f (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun x hx => (hdiff x hx).choose_spec.1.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hdiff x hx).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rcases hdiff x hx with ⟨dW, hderiv, hdW⟩
      rw [hderiv.deriv]
      exact hdW
  exact hmono hx₁ (lt_of_lt_of_le hx₁ hle) hle

/-- **`one_column_inequality_m` (Master One-Column Monotonicity Theorem `(M)`):**
For EVERY column height `N ≥ 1`, EVERY inhomogeneous combination of Wilson and/or heat-kernel
vertical legs on every layer, EVERY height-1 loop `W(1,1)` at any layer `j : Fin N`
(charged link `charged ∈ legs j`), EVERY rung `s : Fin (N + 1)`, and EVERY nonnegative
rung coupling configuration `b : Fin (N + 1) → ℝ` (`∀ r, 0 ≤ b r`), raising `b_s` from
`x₁` to `x₂` (`0 ≤ x₁ ≤ x₂`) cannot decrease `W(1,1)`. -/
theorem one_column_inequality_m {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ r, 0 ≤ b r)
    (legs : Fin N → List LinkType) (j : Fin N) {charged : LinkType} (hch : charged ∈ legs j)
    (s : Fin (N + 1)) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) :
    W_col (Function.update b s x₁) legs j charged ≤
      W_col (Function.update b s x₂) legs j charged := by
  let b1 : Fin (N + 1) → ℝ := Function.update b s x₁
  let b2 : Fin (N + 1) → ℝ := Function.update b s x₂
  have hb1 : ∀ r, 0 ≤ b1 r := fun r => by
    by_cases hr : r = s
    · subst hr; simpa [b1] using hx₁
    · simpa [b1, hr] using hb r
  have hb2 : ∀ r, 0 ≤ b2 r := fun r => by
    by_cases hr : r = s
    · subst hr; simpa [b2] using le_trans hx₁ hle
    · simpa [b2, hr] using hb r
  have hc1 := (W_col_shift_continuousOn hb1 legs j hch) 0 ⟨le_rfl, zero_le_one⟩
  have hc2 := (W_col_shift_continuousOn hb2 legs j hch) 0 ⟨le_rfl, zero_le_one⟩
  have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhdsWithin 0 (Set.Icc 0 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => ⟨by positivity, ?_⟩⟩
    · have h0 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
      refine h0.congr fun n => ?_
      simp
    · rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1_tend : Tendsto (fun n : ℕ => W_col (fun r => b1 r + 1 / ((n : ℝ) + 2)) legs j charged)
      atTop (nhds (W_col b1 legs j charged)) := by
    have hc1' := hc1.tendsto.comp hseq
    have hEq0 : (fun r => b1 r + (0 : ℝ)) = b1 := by ext r; simp
    rw [hEq0] at hc1'
    exact hc1'
  have h2_tend : Tendsto (fun n : ℕ => W_col (fun r => b2 r + 1 / ((n : ℝ) + 2)) legs j charged)
      atTop (nhds (W_col b2 legs j charged)) := by
    have hc2' := hc2.tendsto.comp hseq
    have hEq0 : (fun r => b2 r + (0 : ℝ)) = b2 := by ext r; simp
    rw [hEq0] at hc2'
    exact hc2'
  refine le_of_tendsto_of_tendsto h1_tend h2_tend (Filter.Eventually.of_forall fun n => ?_)
  dsimp only
  set ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε : 0 < ε := by positivity
  let bε : Fin (N + 1) → ℝ := fun r => b r + ε
  have hbε : ∀ r, 0 < bε r := fun r => by dsimp only [bε]; linarith [hb r]
  have e1 : (fun r => b1 r + ε) = Function.update bε s (x₁ + ε) := by
    ext r; by_cases hr : r = s <;> simp [b1, bε, hr]
  have e2 : (fun r => b2 r + ε) = Function.update bε s (x₂ + ε) := by
    ext r; by_cases hr : r = s <;> simp [b2, bε, hr]
  rw [e1, e2]
  exact one_column_inequality_m_pos hbε legs j hch s (by linarith) (by linarith)

/-! ### `N = 1` All-Order `(M*)` Monotonicity (Both Wilson and Heat-Kernel Legs) -/

/-- Unnormalized fixed-order spin weight at order `b^{2M}` for a 1-layer column (`N = 1`):
`w_M(k) = k^2 d_k / ((M - k)! (M + k)!)` for `1 ≤ k ≤ M`, `0` otherwise. -/
noncomputable def mstarWeight (M : ℕ) (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ M < k then 0
  else ((k : ℝ) ^ 2 * d k) / (((M - k).factorial : ℝ) * ((M + k).factorial : ℝ))

/-- Exact link between `N = 1` spin weight `(k I_k(b))^2 d_k` and its `b^{2M}` expansion `mstarWeight M d k`. -/
theorem one_layer_spinWeight_eq_tsum (b : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    (v_start b k) ^ 2 * d k =
      ∑' M : ℕ, ((((2 * M).factorial : ℝ) / ((M.factorial : ℝ) * (M.factorial : ℝ))) *
        (b / 2) ^ (2 * M)) * mstarWeight M d k := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [v_start, Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mstarWeight, true_or, ↓reduceIte, mul_zero, tsum_zero]
  · unfold v_start
    rw [mul_pow, besselI_sq_eq_tsum k b, ← tsum_mul_left, ← tsum_mul_right]
    congr 1; ext M
    unfold mstarWeight
    by_cases hlt : M < k
    · simp only [hlt, or_true, ↓reduceIte]
      ring
    · simp only [hlt, hk0, or_self, ↓reduceIte]
      ring

/-- Fixed-order `N = 1` Wilson loop expectation `W_M` at order `b^{2M}`. -/
noncomputable def W_mstar (M : ℕ) (d ρ : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 M, mstarWeight M d k * ρ k) /
    (∑ k ∈ Finset.Icc 1 M, mstarWeight M d k)

/-- One-step `(M*)` inequality for `N = 1`: `W_M ≤ W_{M+1}` for all `M ≥ 1`, any positive `d`,
and any nondecreasing `ρ` on `k ≥ 1`. -/
theorem one_layer_mstar_step {M : ℕ} (hM : 1 ≤ M) {d ρ : ℕ → ℝ}
    (hd : ∀ k : ℕ, 1 ≤ k → 0 < d k)
    (hρ : ∀ k l : ℕ, 1 ≤ k → k < l → ρ k ≤ ρ l) :
    W_mstar M d ρ ≤ W_mstar (M + 1) d ρ := by
  unfold W_mstar
  have hpos : ∀ N : ℕ, 1 ≤ N → 0 < ∑ k ∈ Finset.Icc 1 N, mstarWeight N d k := by
    intro N hN
    have h1 : 0 < mstarWeight N d 1 := by
      unfold mstarWeight
      have hcond : ¬ (1 = 0 ∨ N < 1) := by omega
      simp only [hcond, ↓reduceIte]
      have hd1 := hd 1 le_rfl
      positivity
    have hle : mstarWeight N d 1 ≤ ∑ k ∈ Finset.Icc 1 N, mstarWeight N d k :=
      Finset.single_le_sum (fun k hk => by
        unfold mstarWeight
        split_ifs
        · exact le_rfl
        · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hdk := hd k hk1
          positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
    exact lt_of_lt_of_le h1 hle
  have hD1 : 0 < ∑ k ∈ Finset.Icc 1 M, mstarWeight M d k := hpos M hM
  have hD2 : 0 < ∑ k ∈ Finset.Icc 1 (M + 1), mstarWeight (M + 1) d k := hpos (M + 1) (by omega)
  rw [div_le_div_iff₀ hD1 hD2]
  have hgrow1 : (∑ k ∈ Finset.Icc 1 M, mstarWeight M d k * ρ k) =
      ∑ k ∈ Finset.Icc 1 (M + 1), mstarWeight M d k * ρ k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ M)) fun k hk hnot => ?_
    have hgt : M < k := by
      rw [Finset.mem_Icc] at hk hnot; omega
    simp [mstarWeight, hgt]
  have hgrow2 : (∑ k ∈ Finset.Icc 1 M, mstarWeight M d k) =
      ∑ k ∈ Finset.Icc 1 (M + 1), mstarWeight M d k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ M)) fun k hk hnot => ?_
    have hgt : M < k := by
      rw [Finset.mem_Icc] at hk hnot; omega
    simp [mstarWeight, hgt]
  rw [hgrow1, hgrow2]
  set S := Finset.Icc 1 (M + 1)
  let p : ℕ → ℝ := mstarWeight M d
  let q : ℕ → ℝ := mstarWeight (M + 1) d
  have h2diff :
      2 * ((∑ k ∈ S, q k * ρ k) * (∑ l ∈ S, p l) - (∑ k ∈ S, p k * ρ k) * (∑ l ∈ S, q l)) =
      ∑ k ∈ S, ∑ l ∈ S, (q k * p l - q l * p k) * (ρ k - ρ l) := by
    have h1 : (∑ k ∈ S, q k * ρ k) * (∑ l ∈ S, p l) =
        ∑ k ∈ S, ∑ l ∈ S, (q k * ρ k) * p l := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => Finset.mul_sum ..
    have h2 : (∑ k ∈ S, p k * ρ k) * (∑ l ∈ S, q l) =
        ∑ k ∈ S, ∑ l ∈ S, (p k * ρ k) * q l := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => Finset.mul_sum ..
    have hswap : (∑ k ∈ S, ∑ l ∈ S, ((q k * ρ k) * p l - (p k * ρ k) * q l)) =
        ∑ k ∈ S, ∑ l ∈ S, ((q l * ρ l) * p k - (p l * ρ l) * q k) := Finset.sum_comm
    rw [h1, h2, ← Finset.sum_sub_distrib]
    have hsub : ∀ k ∈ S, (∑ l ∈ S, (q k * ρ k) * p l) - (∑ l ∈ S, (p k * ρ k) * q l) =
        ∑ l ∈ S, ((q k * ρ k) * p l - (p k * ρ k) * q l) :=
      fun k _ => (Finset.sum_sub_distrib ..).symm
    rw [Finset.sum_congr rfl hsub]
    calc
      2 * (∑ k ∈ S, ∑ l ∈ S, ((q k * ρ k) * p l - (p k * ρ k) * q l))
          = (∑ k ∈ S, ∑ l ∈ S, ((q k * ρ k) * p l - (p k * ρ k) * q l)) +
            (∑ k ∈ S, ∑ l ∈ S, ((q l * ρ l) * p k - (p l * ρ l) * q k)) := by
            nth_rw 1 [two_mul]; rw [hswap]
      _ = ∑ k ∈ S, ∑ l ∈ S, (q k * p l - q l * p k) * (ρ k - ρ l) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
  have hord : ∀ k ∈ S, ∀ l ∈ S, k < l → q k * p l ≤ q l * p k := by
    intro k hk l hl hkl
    have hk_b := Finset.mem_Icc.mp hk
    have hl_b := Finset.mem_Icc.mp hl
    by_cases hlM : M < l
    · have hpl : p l = 0 := by simp [p, mstarWeight, hlM]
      rw [hpl, mul_zero]
      have hql : 0 ≤ q l := by
        unfold q mstarWeight
        split_ifs
        · exact le_rfl
        · have := hd l hl_b.1; positivity
      have hpk : 0 ≤ p k := by
        unfold p mstarWeight
        split_ifs
        · exact le_rfl
        · have := hd k hk_b.1; positivity
      exact mul_nonneg hql hpk
    · have hl_le : l ≤ M := Nat.le_of_not_lt hlM
      have hk_le : k ≤ M := by omega
      have c1 : ¬ (k = 0 ∨ M < k) := by omega
      have c2 : ¬ (l = 0 ∨ M < l) := by omega
      have c3 : ¬ (k = 0 ∨ M + 1 < k) := by omega
      have c4 : ¬ (l = 0 ∨ M + 1 < l) := by omega
      dsimp only [p, q, mstarWeight]
      simp only [c1, c2, c3, c4, ↓reduceIte]
      have hfac_sub_k : ((M + 1 - k).factorial : ℝ) =
          (((M : ℝ) + 1) - (k : ℝ)) * ((M - k).factorial : ℝ) := by
        have heq : M + 1 - k = (M - k) + 1 := by omega
        rw [heq, Nat.factorial_succ]
        have hsub : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
        push_cast; rw [hsub]; ring
      have hfac_add_k : ((M + 1 + k).factorial : ℝ) =
          (((M : ℝ) + 1) + (k : ℝ)) * ((M + k).factorial : ℝ) := by
        have heq : M + 1 + k = (M + k) + 1 := by omega
        rw [heq, Nat.factorial_succ]; push_cast; ring
      have hfac_sub_l : ((M + 1 - l).factorial : ℝ) =
          (((M : ℝ) + 1) - (l : ℝ)) * ((M - l).factorial : ℝ) := by
        have heq : M + 1 - l = (M - l) + 1 := by omega
        rw [heq, Nat.factorial_succ]
        have hsub : ((M - l : ℕ) : ℝ) = (M : ℝ) - (l : ℝ) := Nat.cast_sub hl_le
        push_cast; rw [hsub]; ring
      have hfac_add_l : ((M + 1 + l).factorial : ℝ) =
          (((M : ℝ) + 1) + (l : ℝ)) * ((M + l).factorial : ℝ) := by
        have heq : M + 1 + l = (M + l) + 1 := by omega
        rw [heq, Nat.factorial_succ]; push_cast; ring
      rw [hfac_sub_k, hfac_add_k, hfac_sub_l, hfac_add_l]
      have hdk : 0 < d k := hd k hk_b.1
      have hdl : 0 < d l := hd l hl_b.1
      have hkl_r : (k : ℝ) < (l : ℝ) := by exact_mod_cast hkl
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_b.1
      have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_b.1
      have hM_le_l : (l : ℝ) ≤ (M : ℝ) := by exact_mod_cast hl_le
      have hden_k : 0 < (((M : ℝ) + 1) ^ 2 - (k : ℝ) ^ 2) := by nlinarith
      have hden_l : 0 < (((M : ℝ) + 1) ^ 2 - (l : ℝ) ^ 2) := by nlinarith
      have hA_pos : 0 < (((k : ℝ) ^ 2 * d k) * ((l : ℝ) ^ 2 * d l)) /
          (((M - k).factorial : ℝ) * ((M + k).factorial : ℝ) *
            ((M - l).factorial : ℝ) * ((M + l).factorial : ℝ)) := by positivity
      have hL : ((k : ℝ) ^ 2 * d k) /
          ((((M : ℝ) + 1 - (k : ℝ)) * ((M - k).factorial : ℝ)) *
            (((M : ℝ) + 1 + (k : ℝ)) * ((M + k).factorial : ℝ))) *
          (((l : ℝ) ^ 2 * d l) / (((M - l).factorial : ℝ) * ((M + l).factorial : ℝ))) =
          ((((k : ℝ) ^ 2 * d k) * ((l : ℝ) ^ 2 * d l)) /
            (((M - k).factorial : ℝ) * ((M + k).factorial : ℝ) *
              ((M - l).factorial : ℝ) * ((M + l).factorial : ℝ))) /
          (((M : ℝ) + 1) ^ 2 - (k : ℝ) ^ 2) := by
        have h1 : (M - k).factorial ≠ 0 := (Nat.factorial_pos _).ne'
        have h2 : (M + k).factorial ≠ 0 := (Nat.factorial_pos _).ne'
        have h3 : (M - l).factorial ≠ 0 := (Nat.factorial_pos _).ne'
        have h4 : (M + l).factorial ≠ 0 := (Nat.factorial_pos _).ne'
        have h5 : ((M : ℝ) + 1 - (k : ℝ)) ≠ 0 := by linarith
        have h6 : ((M : ℝ) + 1 + (k : ℝ)) ≠ 0 := by linarith
        field_simp [hden_k.ne']
        ring
      have hR : ((l : ℝ) ^ 2 * d l) /
          ((((M : ℝ) + 1 - (l : ℝ)) * ((M - l).factorial : ℝ)) *
            (((M : ℝ) + 1 + (l : ℝ)) * ((M + l).factorial : ℝ))) *
          (((k : ℝ) ^ 2 * d k) / (((M - k).factorial : ℝ) * ((M + k).factorial : ℝ))) =
          ((((k : ℝ) ^ 2 * d k) * ((l : ℝ) ^ 2 * d l)) /
            (((M - k).factorial : ℝ) * ((M + k).factorial : ℝ) *
              ((M - l).factorial : ℝ) * ((M + l).factorial : ℝ))) /
          (((M : ℝ) + 1) ^ 2 - (l : ℝ) ^ 2) := by
        have h1 : (M - k).factorial ≠ 0 := (Nat.factorial_pos _).ne'
        have h2 : (M + k).factorial ≠ 0 := (Nat.factorial_pos _).ne'
        have h3 : (M - l).factorial ≠ 0 := (Nat.factorial_pos _).ne'
        have h4 : (M + l).factorial ≠ 0 := (Nat.factorial_pos _).ne'
        have h5 : ((M : ℝ) + 1 - (l : ℝ)) ≠ 0 := by linarith
        have h6 : ((M : ℝ) + 1 + (l : ℝ)) ≠ 0 := by linarith
        field_simp [hden_l.ne']
        ring
      rw [hL, hR]
      exact div_le_div_of_nonneg_left hA_pos.le hden_l (by nlinarith)
  have hnn : 0 ≤ ∑ k ∈ S, ∑ l ∈ S, (q k * p l - q l * p k) * (ρ k - ρ l) := by
    refine Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun l hl => ?_
    have hk_b := Finset.mem_Icc.mp hk
    have hl_b := Finset.mem_Icc.mp hl
    rcases lt_trichotomy k l with hlt | rfl | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos
        (by linarith [hord k hk l hl hlt]) (by linarith [hρ k l hk_b.1 hlt])
    · simp
    · exact mul_nonneg
        (by linarith [hord l hl k hk hgt]) (by linarith [hρ l k hl_b.1 hgt])
  linarith

/-- **`one_layer_mstar_monotone` (All-Order `(M*)` Theorem at `N = 1`):**
For ANY single-layer column with arbitrary inhomogeneous Wilson and/or heat-kernel vertical legs
(`links : List LinkType`) and ANY charged link (`charged : LinkType`, Wilson or heat-kernel),
the fixed-order loop expectation `W_mstar M (layerWeight links) (linkLoopFactor charged)`
is monotone nondecreasing in the expansion order `M ≥ 1`. -/
theorem one_layer_mstar_monotone (links : List LinkType) (charged : LinkType)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hle : M₁ ≤ M₂) :
    W_mstar M₁ (layerWeight links) (linkLoopFactor charged) ≤
      W_mstar M₂ (layerWeight links) (linkLoopFactor charged) := by
  induction hle with
  | refl => exact le_rfl
  | step hle' ih =>
    exact le_trans ih (one_layer_mstar_step (le_trans hM₁ hle')
      (fun k hk => layerWeight_pos links hk)
      (fun k l hk hkl =>
        monotone_of_step (f := linkLoopFactor charged) (fun m hm => linkLoopFactor_mono charged hm) hk hkl.le))

/-! ## Axiom Verification -/

#print axioms besselI_recurrence
#print axioms besselI_deriv_eq
#print axioms besselDelta_eq_tsum
#print axioms besselDelta_pos
#print axioms besselDelta_strictAnti
#print axioms besselRatio_strictAnti
#print axioms besselLogDeriv_strictMono
#print axioms start_state_A1_A2
#print axioms gen_leg_A1
#print axioms gen_leg_A2
#print axioms heat_kernel_leg_preserves_A1_A2
#print axioms wilson_single_link_preserves_A1_A2
#print axioms wilson_inhomog_product_preserves_A1_A2
#print axioms expP_op_eq_applyKernel
#print axioms step_I_plus_hP_TP2
#print axioms cauchy_binet_TP2
#print axioms expP_TP2
#print axioms signed_TP2_preserves_ratio_inc
#print axioms signed_TP2_preserves_ratio_dec
#print axioms comm_K_P
#print axioms K_expP_comm
#print axioms A3_of_A1
#print axioms rung_preserves_A1_A2
#print axioms chebyshev_tsum_ratio
#print axioms one_column_deriv_W_nonneg
#print axioms one_column_inequality_m
#print axioms one_layer_spinWeight_eq_tsum
#print axioms one_layer_mstar_monotone

end YMOneColumnM


