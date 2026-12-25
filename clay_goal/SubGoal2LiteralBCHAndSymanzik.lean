import ClayMillenniumTargetHardened
import SubGoal1FaithfulSUNAndLiteralDobrushin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sub-Goal 2: Exact Non-Abelian `SU(2)` Plaquette BCH Bounds & `O(a²)` Symanzik Convergence

This standalone Lean 4 file (`0` `sorry`, `0` warnings under `-DwarningAsError=true`,
axioms strictly `[propext, Classical.choice, Quot.sound]`) establishes three exact,
non-Abelian theorems directly on `SU2Quat` and `ClayMillenniumTarget.plaqHolonomy`:

1. **Exact `SU(2)` Plaquette Exponential & Non-Abelian Cross-Product Commutator:**
   - `expSU2 : (Fin 3 → ℝ) → SU2Quat`, `su2Cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ` (exact `ℝ³`
     cross product = `su(2)` Lie bracket), `plaqLinCurv a₁ a₂ a₃ a₄ := a₁ + a₂ - a₃ - a₄`.
   - Exact closed-form formulas for the scalar and imaginary parts of the 4-link plaquette
     holonomy `U₁ * U₂ * U₃⁻¹ * U₄⁻¹` (`U_i = expSU2 a_i`), bridged directly to
     `ClayMillenniumTarget.plaqHolonomy` and `faithfulSU2Realization.plaqTrace`.
   - Exact all-orders pure-commutator identity (`expSU2_pure_commutator_one_sub_re`):
     `1 - (U₁ * U₂ * U₁⁻¹ * U₂⁻¹).1.re = 2 * su2Sinc (su2Norm a₁) ^ 2 * su2Sinc (su2Norm a₂) ^ 2 * su2NormSq (su2Cross a₁ a₂)`.

2. **Exact Non-Abelian Plaquette BCH Remainder Bounds:**
   - `plaqHolonomy_bch_remainder_bound`: for all `0 ≤ r ≤ 1 / 4` and `su2Norm a_i ≤ r`,
     `|1 - (U₁ * U₂ * U₃⁻¹ * U₄⁻¹).1.re - (1 / 2) * su2NormSq (plaqLinCurv a₁ a₂ a₃ a₄)| ≤ 16 * r ^ 3`
     (plus Mathlib sup-norm variant `plaqHolonomy_bch_remainder_bound_sup` and `plaqHolonomy` wrapper).
   - `expSU2_pure_commutator_bound`: sharp all-`r` `O(r⁶)` commutator bound with constant `4 / 3`:
     `|1 - (U₁ * U₂ * U₁⁻¹ * U₂⁻¹).1.re - 2 * su2NormSq (su2Cross a₁ a₂)| ≤ (4 / 3) * r ^ 6`.

3. **Exact Bare-Plaquette Symanzik Convergence (`O(a)` and `O(a²)`):**
   - `wilson_symanzik_a_error` and `wilson_symanzik_a_error_taylor`: explicit `O(a)` convergence of
     `a⁻¹ ^ 4 * (1 - (U₁ * U₂ * U₃⁻¹ * U₄⁻¹).1.re)` to `(1 / 2) * su2NormSq (F_abel + 2 • su2Cross A₁ A₂)`.
   - `wilson_symanzik_a_sq_error` (and `plaqHolonomy_symanzik_a_sq_error`): exact `O(a²)` Symanzik
     convergence in the parity-symmetric midpoint-sampled case, realizing the `O(a_k²)`
     lattice-to-continuum convergence rate directly on `faithfulSU2Realization.plaqTrace (plaqHolonomy L U p)`.
-/

open ClayMillenniumTarget ClayMillenniumTargetHardened SubGoal1FaithfulSUNAndLiteralDobrushin
open scoped BigOperators

namespace SubGoal2LiteralBCHAndSymanzik

/-! ## Section 1: Euclidean Geometry & `su(2)` Lie Bracket on `Fin 3 → ℝ` -/

/-- Euclidean inner product on `su(2) ≃ Fin 3 → ℝ`. -/
def su2Dot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean (Killing) norm on `su(2) ≃ Fin 3 → ℝ`. -/
def su2NormSq (u : Fin 3 → ℝ) : ℝ :=
  u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

/-- Euclidean (Killing) norm on `su(2) ≃ Fin 3 → ℝ`. -/
noncomputable def su2Norm (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (su2NormSq u)

/-- Exact `ℝ³` cross product (= `su(2)` Lie bracket). -/
def su2Cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Discrete linearized (Abelian) plaquette curvature `a₁ + a₂ - a₃ - a₄`. -/
def plaqLinCurv (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  a₁ + a₂ - a₃ - a₄

/-- Imaginary vector part of a quaternion in `Fin 3 → ℝ`. -/
def quatImVec (q : Quaternion ℝ) : Fin 3 → ℝ :=
  ![q.imI, q.imJ, q.imK]

lemma su2NormSq_eq_dot (u : Fin 3 → ℝ) : su2NormSq u = su2Dot u u := by
  simp only [su2NormSq, su2Dot]; ring

lemma su2NormSq_nonneg (u : Fin 3 → ℝ) : 0 ≤ su2NormSq u := by
  simp only [su2NormSq]; positivity

lemma su2Norm_nonneg (u : Fin 3 → ℝ) : 0 ≤ su2Norm u :=
  Real.sqrt_nonneg _

@[simp] lemma su2Norm_sq (u : Fin 3 → ℝ) : su2Norm u ^ 2 = su2NormSq u :=
  Real.sq_sqrt (su2NormSq_nonneg u)

@[simp] lemma su2NormSq_zero : su2NormSq 0 = 0 := by
  simp [su2NormSq]

@[simp] lemma su2Norm_zero : su2Norm 0 = 0 := by
  simp [su2Norm]

lemma su2NormSq_neg (u : Fin 3 → ℝ) : su2NormSq (-u) = su2NormSq u := by
  simp only [su2NormSq, Pi.neg_apply]; ring

lemma su2Norm_neg (u : Fin 3 → ℝ) : su2Norm (-u) = su2Norm u := by
  simp only [su2Norm, su2NormSq_neg]

lemma su2NormSq_smul (c : ℝ) (u : Fin 3 → ℝ) : su2NormSq (c • u) = c ^ 2 * su2NormSq u := by
  simp only [su2NormSq, Pi.smul_apply, smul_eq_mul]; ring

lemma su2Norm_smul (c : ℝ) (u : Fin 3 → ℝ) : su2Norm (c • u) = |c| * su2Norm u := by
  rw [su2Norm, su2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, su2Norm]

lemma su2Dot_comm (u v : Fin 3 → ℝ) : su2Dot u v = su2Dot v u := by
  simp only [su2Dot]; ring

lemma su2Dot_add_left (u v w : Fin 3 → ℝ) : su2Dot (u + v) w = su2Dot u w + su2Dot v w := by
  simp only [su2Dot, Pi.add_apply]; ring

lemma su2Dot_add_right (u v w : Fin 3 → ℝ) : su2Dot u (v + w) = su2Dot u v + su2Dot u w := by
  simp only [su2Dot, Pi.add_apply]; ring

lemma su2Dot_sub_left (u v w : Fin 3 → ℝ) : su2Dot (u - v) w = su2Dot u w - su2Dot v w := by
  simp only [su2Dot, Pi.sub_apply]; ring

lemma su2Dot_sub_right (u v w : Fin 3 → ℝ) : su2Dot u (v - w) = su2Dot u v - su2Dot u w := by
  simp only [su2Dot, Pi.sub_apply]; ring

lemma su2Dot_smul_left (c : ℝ) (u v : Fin 3 → ℝ) : su2Dot (c • u) v = c * su2Dot u v := by
  simp only [su2Dot, Pi.smul_apply, smul_eq_mul]; ring

lemma su2Dot_smul_right (c : ℝ) (u v : Fin 3 → ℝ) : su2Dot u (c • v) = c * su2Dot u v := by
  simp only [su2Dot, Pi.smul_apply, smul_eq_mul]; ring

lemma su2NormSq_add (u v : Fin 3 → ℝ) :
    su2NormSq (u + v) = su2NormSq u + 2 * su2Dot u v + su2NormSq v := by
  simp only [su2NormSq, su2Dot, Pi.add_apply]; ring

lemma su2NormSq_sub (u v : Fin 3 → ℝ) :
    su2NormSq (u - v) = su2NormSq u - 2 * su2Dot u v + su2NormSq v := by
  simp only [su2NormSq, su2Dot, Pi.sub_apply]; ring

lemma su2NormSq_sub_su2NormSq (u v : Fin 3 → ℝ) :
    su2NormSq u - su2NormSq v = su2Dot (u - v) (u + v) := by
  simp only [su2NormSq, su2Dot, Pi.sub_apply, Pi.add_apply]; ring

/-- Lagrange identity linking dot product and `su(2)` cross product. -/
lemma su2NormSq_cross_add_dot_sq (u v : Fin 3 → ℝ) :
    su2NormSq (su2Cross u v) + su2Dot u v ^ 2 = su2NormSq u * su2NormSq v := by
  simp only [su2NormSq, su2Dot, su2Cross, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma su2Dot_sq_le (u v : Fin 3 → ℝ) : su2Dot u v ^ 2 ≤ su2NormSq u * su2NormSq v := by
  linarith [su2NormSq_cross_add_dot_sq u v, su2NormSq_nonneg (su2Cross u v)]

lemma abs_su2Dot_le (u v : Fin 3 → ℝ) : |su2Dot u v| ≤ su2Norm u * su2Norm v := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (su2Norm_nonneg u) (su2Norm_nonneg v))
  rw [mul_pow, su2Norm_sq, su2Norm_sq]
  exact su2Dot_sq_le u v

lemma su2NormSq_cross_le (u v : Fin 3 → ℝ) :
    su2NormSq (su2Cross u v) ≤ su2NormSq u * su2NormSq v := by
  linarith [su2NormSq_cross_add_dot_sq u v, sq_nonneg (su2Dot u v)]

lemma su2Norm_cross_le (u v : Fin 3 → ℝ) : su2Norm (su2Cross u v) ≤ su2Norm u * su2Norm v := by
  rw [su2Norm]
  refine (Real.sqrt_le_iff).mpr ⟨mul_nonneg (su2Norm_nonneg u) (su2Norm_nonneg v), ?_⟩
  rw [mul_pow, su2Norm_sq, su2Norm_sq]
  exact su2NormSq_cross_le u v

lemma su2Norm_add_le (u v : Fin 3 → ℝ) : su2Norm (u + v) ≤ su2Norm u + su2Norm v := by
  rw [su2Norm]
  refine (Real.sqrt_le_iff).mpr ⟨add_nonneg (su2Norm_nonneg u) (su2Norm_nonneg v), ?_⟩
  rw [su2NormSq_add]
  have hd : su2Dot u v ≤ su2Norm u * su2Norm v := (le_abs_self _).trans (abs_su2Dot_le u v)
  nlinarith [su2Norm_sq u, su2Norm_sq v]

lemma su2Norm_sub_le (u v : Fin 3 → ℝ) : su2Norm (u - v) ≤ su2Norm u + su2Norm v := by
  have := su2Norm_add_le u (-v)
  rwa [← sub_eq_add_neg, su2Norm_neg] at this

lemma abs_su2Norm_sub_le (u v : Fin 3 → ℝ) : |su2Norm u - su2Norm v| ≤ su2Norm (u - v) := by
  rw [abs_le]
  constructor
  · have h := su2Norm_add_le (v - u) u
    have heq : v - u + u = v := by abel
    rw [heq] at h
    have hn : su2Norm (v - u) = su2Norm (u - v) := by
      have : v - u = -(u - v) := by abel
      rw [this, su2Norm_neg]
    linarith
  · have h := su2Norm_add_le (u - v) v
    have heq : u - v + v = u := by abel
    rw [heq] at h
    linarith

lemma su2Norm_le_sqrt3_mul_norm (u : Fin 3 → ℝ) : su2Norm u ≤ Real.sqrt 3 * ‖u‖ := by
  rw [su2Norm]
  have h0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
  have h1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
  have h2 : |u 2| ≤ ‖u‖ := norm_le_pi_norm u 2
  have hs0 : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_abs (u 0), abs_nonneg (u 0), norm_nonneg u]
  have hs1 : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_abs (u 1), abs_nonneg (u 1), norm_nonneg u]
  have hs2 : u 2 ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_abs (u 2), abs_nonneg (u 2), norm_nonneg u]
  refine (Real.sqrt_le_iff).mpr ⟨mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg u), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp only [su2NormSq]
  linarith

lemma su2Norm_le_two_mul_norm (u : Fin 3 → ℝ) : su2Norm u ≤ 2 * ‖u‖ := by
  have h3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  exact (su2Norm_le_sqrt3_mul_norm u).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg u))

lemma abs_su2NormSq_sub_le (u v : Fin 3 → ℝ) :
    |su2NormSq u - su2NormSq v| ≤ su2Norm (u - v) * (su2Norm u + su2Norm v) := by
  rw [su2NormSq_sub_su2NormSq]
  exact (abs_su2Dot_le (u - v) (u + v)).trans
    (mul_le_mul_of_nonneg_left (su2Norm_add_le u v) (su2Norm_nonneg _))

lemma abs_su2NormSq_add_sub_le (u e : Fin 3 → ℝ) :
    |su2NormSq (u + e) - su2NormSq u| ≤ 2 * su2Norm u * su2Norm e + su2Norm e ^ 2 := by
  have heq : su2NormSq (u + e) - su2NormSq u = 2 * su2Dot u e + su2NormSq e := by
    rw [su2NormSq_add]; ring
  rw [heq]
  have h1 := abs_add_le (2 * su2Dot u e) (su2NormSq e)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (su2NormSq_nonneg e)] at h1
  have h2 := abs_su2Dot_le u e
  nlinarith [su2Norm_sq e]

lemma su2Cross_antisymm (u v : Fin 3 → ℝ) : su2Cross v u = -su2Cross u v := by
  funext i; fin_cases i <;> simp [su2Cross] <;> ring

lemma su2Cross_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    su2Cross (u₁ + u₂) v = su2Cross u₁ v + su2Cross u₂ v := by
  funext i; fin_cases i <;> simp [su2Cross] <;> ring

lemma su2Cross_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    su2Cross u (v₁ + v₂) = su2Cross u v₁ + su2Cross u v₂ := by
  funext i; fin_cases i <;> simp [su2Cross] <;> ring

lemma su2Cross_sub_left (u₁ u₂ v : Fin 3 → ℝ) :
    su2Cross (u₁ - u₂) v = su2Cross u₁ v - su2Cross u₂ v := by
  funext i; fin_cases i <;> simp [su2Cross] <;> ring

lemma su2Cross_sub_right (u v₁ v₂ : Fin 3 → ℝ) :
    su2Cross u (v₁ - v₂) = su2Cross u v₁ - su2Cross u v₂ := by
  funext i; fin_cases i <;> simp [su2Cross] <;> ring

lemma su2Cross_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    su2Cross (c • u) v = c • su2Cross u v := by
  funext i; fin_cases i <;> simp [su2Cross] <;> ring

lemma su2Cross_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    su2Cross u (c • v) = c • su2Cross u v := by
  funext i; fin_cases i <;> simp [su2Cross] <;> ring

lemma su2Cross_self (u : Fin 3 → ℝ) : su2Cross u u = 0 := by
  funext i; fin_cases i <;> simp [su2Cross] <;> ring

/-! ## Section 2: Elementary `cos` & `su2Sinc` Taylor Remainder Bounds -/

/-- Smooth cardinal sine function `sinc(t) = sin(t) / t` (`sinc(0) = 1`). -/
noncomputable def su2Sinc (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin t / t

@[simp] lemma su2Sinc_zero : su2Sinc 0 = 1 := by
  simp [su2Sinc]

lemma su2Sinc_mul_self (t : ℝ) : su2Sinc t * t = Real.sin t := by
  by_cases ht : t = 0
  · subst ht; simp
  · simp [su2Sinc, ht]

lemma abs_sin_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) : |Real.sin t| ≤ t := by
  simpa [abs_of_nonneg ht] using Real.abs_sin_le_abs (x := t)

lemma abs_su2Sinc_le_one {t : ℝ} (ht : 0 ≤ t) : |su2Sinc t| ≤ 1 := by
  by_cases h0 : t = 0
  · subst h0; simp
  · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    simp only [su2Sinc, h0, ↓reduceIte, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_sin_le_of_nonneg ht

lemma abs_cos_sub_cos_le {θ φ : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) :
    |Real.cos θ - Real.cos φ| ≤ (1 / 2) * (θ + φ) * |θ - φ| := by
  rw [Real.cos_sub_cos]
  have hs1 : |Real.sin ((θ + φ) / 2)| ≤ |(θ + φ) / 2| := Real.abs_sin_le_abs
  have hs2 : |Real.sin ((θ - φ) / 2)| ≤ |(θ - φ) / 2| := Real.abs_sin_le_abs
  calc |(-2) * Real.sin ((θ + φ) / 2) * Real.sin ((θ - φ) / 2)|
      = 2 * (|Real.sin ((θ + φ) / 2)| * |Real.sin ((θ - φ) / 2)|) := by
        simp [abs_mul, mul_assoc]
    _ ≤ 2 * (|(θ + φ) / 2| * |(θ - φ) / 2|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hs1 hs2 (abs_nonneg _) (abs_nonneg _)) (by norm_num)
    _ = (1 / 2) * (θ + φ) * |θ - φ| := by
        rw [abs_of_nonneg (by linarith), abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring

lemma one_sub_cos_nonneg (t : ℝ) : 0 ≤ 1 - Real.cos t :=
  sub_nonneg.mpr (Real.cos_le_one t)

lemma one_sub_cos_le_sq_div_two {t : ℝ} (ht : 0 ≤ t) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ 2 / 2 - (1 - Real.cos x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - (1 - Real.cos x)) (x - Real.sin x) x := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        have h2 : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin x) x := by
          convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring
        exact h1.sub h2
      rw [hd.deriv]
      exact sub_nonneg.mpr (Real.sin_le hx')
  have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.cos_zero,
    sub_self] at h
  linarith

lemma sin_ge_sub_cube_div_six {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have hmono : MonotoneOn (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6))
          (Real.cos x - (1 - x ^ 2 / 2)) x := by
        have h1 := Real.hasDerivAt_sin x
        have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
          convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
        exact h1.sub ((hasDerivAt_id x).sub h2)
      rw [hd.deriv]
      linarith [one_sub_cos_le_sq_div_two hx']
  have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h
  linarith

lemma cos_le_taylor4 {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hmono : MonotoneOn (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
          (Real.sin x - (x - x ^ 3 / 6)) x := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
          simpa using (hasDerivAt_pow 2 x).div_const 2
        have h4 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (x ^ 3 / 6) x := by
          convert (hasDerivAt_pow 4 x).div_const 24 using 1; ring
        convert (((hasDerivAt_const x (1 : ℝ)).sub h2).add h4).sub (Real.hasDerivAt_cos x) using 1
        ring
      rw [hd.deriv]
      linarith [sin_ge_sub_cube_div_six hx']
  have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero,
    Real.cos_zero, sub_self] at h
  linarith

lemma sin_le_taylor5 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have hmono : MonotoneOn (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
          (1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) x := by
        have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
          convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
        have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 120) (x ^ 4 / 24) x := by
          convert (hasDerivAt_pow 5 x).div_const 120 using 1; ring
        have hpoly : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120)
            (1 - x ^ 2 / 2 + x ^ 4 / 24) x := ((hasDerivAt_id x).sub h3).add h5
        exact hpoly.sub (Real.hasDerivAt_sin x)
      rw [hd.deriv]
      linarith [cos_le_taylor4 hx']
  have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.sin_zero, sub_self] at h
  linarith

lemma abs_cos_sub_one_le {t : ℝ} (ht : 0 ≤ t) : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
  rw [abs_le]
  exact ⟨by linarith [one_sub_cos_le_sq_div_two ht],
    by linarith [one_sub_cos_nonneg t, sq_nonneg t]⟩

lemma abs_su2Sinc_sub_one_le {t : ℝ} (ht : 0 ≤ t) : |su2Sinc t - 1| ≤ t ^ 2 / 6 := by
  by_cases h0 : t = 0
  · subst h0; simp
  · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    simp only [su2Sinc, h0, ↓reduceIte]
    rw [abs_le]
    constructor
    · have h := sin_ge_sub_cube_div_six ht
      have hdiv := div_le_div_of_nonneg_right h hpos.le
      have heq : (t - t ^ 3 / 6) / t = 1 - t ^ 2 / 6 := by field_simp
      linarith
    · have h := Real.sin_le ht
      have hdiv := div_le_div_of_nonneg_right h hpos.le
      have heq : t / t = 1 := div_self h0
      linarith [sq_nonneg t]

lemma abs_cos_sub_quad_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 24 := by
  rw [abs_le]
  exact ⟨by linarith [one_sub_cos_le_sq_div_two ht, pow_nonneg ht 4],
    by linarith [cos_le_taylor4 ht]⟩

lemma abs_su2Sinc_sub_quad_le {t : ℝ} (ht : 0 ≤ t) :
    |su2Sinc t - (1 - t ^ 2 / 6)| ≤ t ^ 4 / 120 := by
  by_cases h0 : t = 0
  · subst h0; simp
  · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    simp only [su2Sinc, h0, ↓reduceIte]
    rw [abs_le]
    constructor
    · have h := sin_ge_sub_cube_div_six ht
      have hdiv := div_le_div_of_nonneg_right h hpos.le
      have heq : (t - t ^ 3 / 6) / t = 1 - t ^ 2 / 6 := by field_simp
      linarith [pow_nonneg ht 4]
    · have h := sin_le_taylor5 ht
      have hdiv := div_le_div_of_nonneg_right h hpos.le
      have heq : (t - t ^ 3 / 6 + t ^ 5 / 120) / t = 1 - t ^ 2 / 6 + t ^ 4 / 120 := by field_simp
      linarith

lemma abs_cos_mul_sinc_sub_one_le {θ φ : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) :
    |Real.cos φ * su2Sinc θ - 1| ≤ φ ^ 2 / 2 + θ ^ 2 / 6 := by
  have heq : Real.cos φ * su2Sinc θ - 1 = (Real.cos φ - 1) * su2Sinc θ + (su2Sinc θ - 1) := by
    ring
  rw [heq]
  calc |(Real.cos φ - 1) * su2Sinc θ + (su2Sinc θ - 1)|
      ≤ |(Real.cos φ - 1) * su2Sinc θ| + |su2Sinc θ - 1| := abs_add_le _ _
    _ = |Real.cos φ - 1| * |su2Sinc θ| + |su2Sinc θ - 1| := by rw [abs_mul]
    _ ≤ (φ ^ 2 / 2) * 1 + θ ^ 2 / 6 := by
        gcongr
        · exact abs_cos_sub_one_le hφ
        · exact abs_su2Sinc_le_one hθ
        · exact abs_su2Sinc_sub_one_le hθ
    _ = φ ^ 2 / 2 + θ ^ 2 / 6 := by ring

lemma abs_sinc_mul_sinc_sub_one_le {θ φ : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) :
    |su2Sinc θ * su2Sinc φ - 1| ≤ θ ^ 2 / 6 + φ ^ 2 / 6 := by
  have heq : su2Sinc θ * su2Sinc φ - 1 = (su2Sinc θ - 1) * su2Sinc φ + (su2Sinc φ - 1) := by
    ring
  rw [heq]
  calc |(su2Sinc θ - 1) * su2Sinc φ + (su2Sinc φ - 1)|
      ≤ |(su2Sinc θ - 1) * su2Sinc φ| + |su2Sinc φ - 1| := abs_add_le _ _
    _ = |su2Sinc θ - 1| * |su2Sinc φ| + |su2Sinc φ - 1| := by rw [abs_mul]
    _ ≤ (θ ^ 2 / 6) * 1 + φ ^ 2 / 6 := by
        gcongr
        · exact abs_su2Sinc_sub_one_le hθ
        · exact abs_su2Sinc_le_one hφ
        · exact abs_su2Sinc_sub_one_le hφ
    _ = θ ^ 2 / 6 + φ ^ 2 / 6 := by ring

lemma abs_cos_mul_cos_sub_one_le {θ φ : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) :
    |Real.cos θ * Real.cos φ - 1| ≤ θ ^ 2 / 2 + φ ^ 2 / 2 := by
  have heq : Real.cos θ * Real.cos φ - 1 = (Real.cos θ - 1) * Real.cos φ + (Real.cos φ - 1) := by
    ring
  rw [heq]
  calc |(Real.cos θ - 1) * Real.cos φ + (Real.cos φ - 1)|
      ≤ |(Real.cos θ - 1) * Real.cos φ| + |Real.cos φ - 1| := abs_add_le _ _
    _ = |Real.cos θ - 1| * |Real.cos φ| + |Real.cos φ - 1| := by rw [abs_mul]
    _ ≤ (θ ^ 2 / 2) * 1 + φ ^ 2 / 2 := by
        gcongr
        · exact abs_cos_sub_one_le hθ
        · exact Real.abs_cos_le_one φ
        · exact abs_cos_sub_one_le hφ
    _ = θ ^ 2 / 2 + φ ^ 2 / 2 := by ring

lemma abs_cos_mul_sinc_sub_quad_le {θ φ T : ℝ}
    (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (hθT : θ ≤ T) (hφT : φ ≤ T) :
    |Real.cos φ * su2Sinc θ - (1 - φ ^ 2 / 2 - θ ^ 2 / 6)| ≤
      (2 / 15 + T ^ 2 / 240) * T ^ 4 := by
  have hT : 0 ≤ T := hθ.trans hθT
  have heq : Real.cos φ * su2Sinc θ - (1 - φ ^ 2 / 2 - θ ^ 2 / 6) =
      (Real.cos φ - (1 - φ ^ 2 / 2)) * su2Sinc θ +
      (1 - φ ^ 2 / 2) * (su2Sinc θ - (1 - θ ^ 2 / 6)) +
      φ ^ 2 * θ ^ 2 / 12 := by ring
  rw [heq]
  have h1 : |(Real.cos φ - (1 - φ ^ 2 / 2)) * su2Sinc θ| ≤ φ ^ 4 / 24 := by
    rw [abs_mul]
    calc |Real.cos φ - (1 - φ ^ 2 / 2)| * |su2Sinc θ|
        ≤ (φ ^ 4 / 24) * 1 := by
          gcongr
          · exact abs_cos_sub_quad_le hφ
          · exact abs_su2Sinc_le_one hθ
      _ = φ ^ 4 / 24 := by ring
  have h1p : |1 - φ ^ 2 / 2| ≤ 1 + φ ^ 2 / 2 := by
    have h := abs_sub (1 : ℝ) (φ ^ 2 / 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ φ ^ 2 / 2)] at h
    exact h
  have h2 : |(1 - φ ^ 2 / 2) * (su2Sinc θ - (1 - θ ^ 2 / 6))| ≤
      (1 + φ ^ 2 / 2) * (θ ^ 4 / 120) := by
    rw [abs_mul]
    exact mul_le_mul h1p (abs_su2Sinc_sub_quad_le hθ) (abs_nonneg _) (by positivity)
  have h3 : |φ ^ 2 * θ ^ 2 / 12| = φ ^ 2 * θ ^ 2 / 12 := abs_of_nonneg (by positivity)
  have hpθ : θ ^ 2 ≤ T ^ 2 := by nlinarith
  have hpφ : φ ^ 2 ≤ T ^ 2 := by nlinarith
  have hpθ4 : θ ^ 4 ≤ T ^ 4 := by nlinarith
  have hpφ4 : φ ^ 4 ≤ T ^ 4 := by nlinarith
  calc |(Real.cos φ - (1 - φ ^ 2 / 2)) * su2Sinc θ +
        (1 - φ ^ 2 / 2) * (su2Sinc θ - (1 - θ ^ 2 / 6)) +
        φ ^ 2 * θ ^ 2 / 12|
      ≤ |(Real.cos φ - (1 - φ ^ 2 / 2)) * su2Sinc θ| +
        |(1 - φ ^ 2 / 2) * (su2Sinc θ - (1 - θ ^ 2 / 6))| +
        |φ ^ 2 * θ ^ 2 / 12| := by
          linarith [abs_add_le ((Real.cos φ - (1 - φ ^ 2 / 2)) * su2Sinc θ +
            (1 - φ ^ 2 / 2) * (su2Sinc θ - (1 - θ ^ 2 / 6))) (φ ^ 2 * θ ^ 2 / 12),
            abs_add_le ((Real.cos φ - (1 - φ ^ 2 / 2)) * su2Sinc θ)
              ((1 - φ ^ 2 / 2) * (su2Sinc θ - (1 - θ ^ 2 / 6)))]
    _ ≤ φ ^ 4 / 24 + (1 + φ ^ 2 / 2) * (θ ^ 4 / 120) + φ ^ 2 * θ ^ 2 / 12 := by linarith
    _ ≤ T ^ 4 / 24 + (1 + T ^ 2 / 2) * (T ^ 4 / 120) + T ^ 2 * T ^ 2 / 12 := by
        nlinarith [sq_nonneg T, pow_nonneg hT 4]
    _ = (2 / 15 + T ^ 2 / 240) * T ^ 4 := by ring

/-! ## Section 3: Exact `SU(2)` Exponential, Plaquette Product & Commutator Identity -/

/-- Exact Lie exponential `exp : su(2) → SU(2)` realized on unit quaternions `SU2Quat`. -/
noncomputable def expSU2 (a : Fin 3 → ℝ) : SU2Quat :=
  ⟨⟨Real.cos (su2Norm a),
    su2Sinc (su2Norm a) * a 0,
    su2Sinc (su2Norm a) * a 1,
    su2Sinc (su2Norm a) * a 2⟩, by
    rw [mem_su2Quat_iff_normSq, Quaternion.normSq_def']
    have hsum : (su2Sinc (su2Norm a) * a 0) ^ 2 + (su2Sinc (su2Norm a) * a 1) ^ 2 +
        (su2Sinc (su2Norm a) * a 2) ^ 2 = Real.sin (su2Norm a) ^ 2 := by
      calc (su2Sinc (su2Norm a) * a 0) ^ 2 + (su2Sinc (su2Norm a) * a 1) ^ 2 +
            (su2Sinc (su2Norm a) * a 2) ^ 2
          = su2Sinc (su2Norm a) ^ 2 * su2NormSq a := by simp only [su2NormSq]; ring
        _ = su2Sinc (su2Norm a) ^ 2 * su2Norm a ^ 2 := by rw [su2Norm_sq]
        _ = (su2Sinc (su2Norm a) * su2Norm a) ^ 2 := by ring
        _ = Real.sin (su2Norm a) ^ 2 := by rw [su2Sinc_mul_self]
    have hcs := Real.cos_sq_add_sin_sq (su2Norm a)
    linarith⟩

@[simp] lemma expSU2_re (a : Fin 3 → ℝ) : (expSU2 a).1.re = Real.cos (su2Norm a) := rfl

lemma expSU2_imVec (a : Fin 3 → ℝ) : quatImVec (expSU2 a).1 = su2Sinc (su2Norm a) • a := by
  funext i; fin_cases i <;> rfl

@[simp] lemma expSU2_zero : expSU2 0 = 1 := by
  apply Subtype.ext; ext <;> simp [expSU2]

lemma expSU2_neg (a : Fin 3 → ℝ) : expSU2 (-a) = (expSU2 a)⁻¹ := by
  apply Subtype.ext
  ext <;> simp [expSU2, su2Norm_neg]

/-- Exact real part of the product of two `SU(2)` exponentials. -/
lemma expSU2_mul_re (a b : Fin 3 → ℝ) :
    (expSU2 a * expSU2 b).1.re =
      Real.cos (su2Norm a) * Real.cos (su2Norm b) -
        su2Sinc (su2Norm a) * su2Sinc (su2Norm b) * su2Dot a b := by
  simp only [su2Quat_mul_val, Quaternion.re_mul, expSU2, su2Dot]
  ring

/-- Exact imaginary vector part of the product of two `SU(2)` exponentials,
displaying the exact `su(2)` cross-product commutator `su2Cross a b`. -/
lemma expSU2_mul_imVec (a b : Fin 3 → ℝ) :
    quatImVec (expSU2 a * expSU2 b).1 =
      (Real.cos (su2Norm b) * su2Sinc (su2Norm a)) • a +
      (Real.cos (su2Norm a) * su2Sinc (su2Norm b)) • b +
      (su2Sinc (su2Norm a) * su2Sinc (su2Norm b)) • su2Cross a b := by
  funext i
  fin_cases i <;>
    simp [quatImVec, su2Quat_mul_val, expSU2, su2Cross] <;> ring

/-- Exact imaginary part of the Lie group commutator `expSU2 a * expSU2 b - expSU2 b * expSU2 a`. -/
lemma expSU2_comm_imVec (a b : Fin 3 → ℝ) :
    quatImVec ((expSU2 a * expSU2 b).1 - (expSU2 b * expSU2 a).1) =
      (2 * su2Sinc (su2Norm a) * su2Sinc (su2Norm b)) • su2Cross a b := by
  funext i
  fin_cases i <;>
    simp [quatImVec, su2Quat_mul_val, expSU2, su2Cross] <;> ring

/-- Exact Hilbert–Schmidt distance identity on `SU2Quat`:
`1 - (p * q⁻¹).re = (1 / 2) * ‖p - q‖²`. -/
lemma one_sub_mul_inv_re_eq_half_diff_sq (p q : SU2Quat) :
    1 - (p * q⁻¹).1.re =
      (1 / 2) * ((p.1.re - q.1.re) ^ 2 + su2NormSq (quatImVec p.1 - quatImVec q.1)) := by
  have hp : p.1.re ^ 2 + p.1.imI ^ 2 + p.1.imJ ^ 2 + p.1.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def']; exact su2Quat_normSq_eq_one p
  have hq : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def']; exact su2Quat_normSq_eq_one q
  simp only [su2Quat_mul_val, su2Quat_inv_val, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    su2NormSq, quatImVec, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linarith

/-- Symmetric 2-link factorization of the 4-link plaquette holonomy. -/
lemma plaq_factor (U₁ U₂ U₃ U₄ : SU2Quat) :
    U₁ * U₂ * U₃⁻¹ * U₄⁻¹ = (U₁ * U₂) * (U₄ * U₃)⁻¹ := by
  group

/-- Scalar difference `(U₁ U₂).re - (U₄ U₃).re`. -/
noncomputable def plaqScalarDiff (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) : ℝ :=
  (expSU2 a₁ * expSU2 a₂).1.re - (expSU2 a₄ * expSU2 a₃).1.re

/-- Vector difference `Im(U₁ U₂) - Im(U₄ U₃)`. -/
noncomputable def plaqVecDiff (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  quatImVec (expSU2 a₁ * expSU2 a₂).1 - quatImVec (expSU2 a₄ * expSU2 a₃).1

/-- Exact closed-form expression for `plaqScalarDiff`. -/
lemma plaqScalarDiff_exact (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) :
    plaqScalarDiff a₁ a₂ a₃ a₄ =
      (Real.cos (su2Norm a₁) * Real.cos (su2Norm a₂) -
        Real.cos (su2Norm a₃) * Real.cos (su2Norm a₄)) -
      (su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) * su2Dot a₁ a₂ -
        su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) * su2Dot a₃ a₄) := by
  simp only [plaqScalarDiff, expSU2_mul_re, su2Dot_comm a₄ a₃]
  ring

/-- Exact closed-form expression for `plaqVecDiff`, displaying the exact non-Abelian
cross-product sum `su2Cross a₁ a₂ + su2Cross a₃ a₄`. -/
lemma plaqVecDiff_exact (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) :
    plaqVecDiff a₁ a₂ a₃ a₄ =
      (Real.cos (su2Norm a₂) * su2Sinc (su2Norm a₁)) • a₁ +
      (Real.cos (su2Norm a₁) * su2Sinc (su2Norm a₂)) • a₂ -
      (Real.cos (su2Norm a₄) * su2Sinc (su2Norm a₃)) • a₃ -
      (Real.cos (su2Norm a₃) * su2Sinc (su2Norm a₄)) • a₄ +
      (su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂)) • su2Cross a₁ a₂ +
      (su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄)) • su2Cross a₃ a₄ := by
  simp only [plaqVecDiff, expSU2_mul_imVec, su2Cross_antisymm a₃ a₄]
  funext i; fin_cases i <;> simp <;> ring

/-- Exact imaginary vector part of `P * Q⁻¹` for any two unit quaternions. -/
lemma quatImVec_mul_inv (P Q : SU2Quat) :
    quatImVec (P * Q⁻¹).1 =
      Q.1.re • quatImVec P.1 - P.1.re • quatImVec Q.1 -
        su2Cross (quatImVec P.1) (quatImVec Q.1) := by
  funext i
  fin_cases i <;>
    simp [quatImVec, su2Quat_mul_val, su2Quat_inv_val, su2Cross] <;> ring

/-- Exact imaginary vector part of the full 4-link plaquette holonomy
`U₁ * U₂ * U₃⁻¹ * U₄⁻¹` in terms of `P = U₁ * U₂` and `Q = U₄ * U₃`. -/
lemma plaq_imVec_exact (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) :
    let P := expSU2 a₁ * expSU2 a₂
    let Q := expSU2 a₄ * expSU2 a₃
    quatImVec (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1 =
      Q.1.re • quatImVec P.1 - P.1.re • quatImVec Q.1 -
        su2Cross (quatImVec P.1) (quatImVec Q.1) := by
  intro P Q
  rw [plaq_factor]
  exact quatImVec_mul_inv P Q

/-- Exact factorization of the single-plaquette Wilson action term `1 - Re(U₁ U₂ U₃⁻¹ U₄⁻¹)`. -/
theorem one_sub_plaq_re_exact_split (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) :
    1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re =
      (1 / 2) * (plaqScalarDiff a₁ a₂ a₃ a₄ ^ 2 + su2NormSq (plaqVecDiff a₁ a₂ a₃ a₄)) := by
  rw [plaq_factor, one_sub_mul_inv_re_eq_half_diff_sq]
  rfl

/-- Direct bridge to `ClayMillenniumTarget.plaqHolonomy` and `faithfulSU2Realization.plaqTrace`. -/
theorem plaqHolonomy_su2_exp_eq (L : ℕ) (U : Config4D L SU2Quat) (p : Plaq4D L)
    (a₁ a₂ a₃ a₄ : Fin 3 → ℝ)
    (h₁ : U (p.1, p.2.1.1) = expSU2 a₁)
    (h₂ : U (shiftSite L p.1 p.2.1.1, p.2.1.2) = expSU2 a₂)
    (h₃ : U (shiftSite L p.1 p.2.1.2, p.2.1.1) = expSU2 a₃)
    (h₄ : U (p.1, p.2.1.2) = expSU2 a₄) :
    1 - faithfulSU2Realization.plaqTrace (plaqHolonomy L U p) =
      1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re := by
  simp only [faithfulSU2Realization, plaqHolonomy, h₁, h₂, h₃, h₄]
  rfl

/-- **Theorem 1 (Exact All-Orders Pure-Commutator Identity):**
For all `a₁, a₂ : Fin 3 → ℝ`,
`1 - Re(expSU2 a₁ * expSU2 a₂ * (expSU2 a₁)⁻¹ * (expSU2 a₂)⁻¹) = 2 * sinc(‖a₁‖)² * sinc(‖a₂‖)² * ‖a₁ × a₂‖²`. -/
theorem expSU2_pure_commutator_one_sub_re (a₁ a₂ : Fin 3 → ℝ) :
    1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₁)⁻¹ * (expSU2 a₂)⁻¹).1.re =
      2 * su2Sinc (su2Norm a₁) ^ 2 * su2Sinc (su2Norm a₂) ^ 2 *
        su2NormSq (su2Cross a₁ a₂) := by
  rw [one_sub_plaq_re_exact_split]
  have hs : plaqScalarDiff a₁ a₂ a₁ a₂ = 0 := by
    rw [plaqScalarDiff_exact]; ring
  have hv : plaqVecDiff a₁ a₂ a₁ a₂ =
      (2 * su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂)) • su2Cross a₁ a₂ := by
    rw [plaqVecDiff_exact]
    funext i; fin_cases i <;> simp <;> ring
  rw [hs, hv, su2NormSq_smul]
  ring

/-- Direct `plaqHolonomy` form of the exact pure-commutator identity. -/
theorem plaqHolonomy_pure_commutator_one_sub_re (L : ℕ) (U : Config4D L SU2Quat) (p : Plaq4D L)
    (a₁ a₂ : Fin 3 → ℝ)
    (h₁ : U (p.1, p.2.1.1) = expSU2 a₁)
    (h₂ : U (shiftSite L p.1 p.2.1.1, p.2.1.2) = expSU2 a₂)
    (h₃ : U (shiftSite L p.1 p.2.1.2, p.2.1.1) = expSU2 a₁)
    (h₄ : U (p.1, p.2.1.2) = expSU2 a₂) :
    1 - faithfulSU2Realization.plaqTrace (plaqHolonomy L U p) =
      2 * su2Sinc (su2Norm a₁) ^ 2 * su2Sinc (su2Norm a₂) ^ 2 *
        su2NormSq (su2Cross a₁ a₂) := by
  rw [plaqHolonomy_su2_exp_eq L U p a₁ a₂ a₁ a₂ h₁ h₂ h₃ h₄]
  exact expSU2_pure_commutator_one_sub_re a₁ a₂

/-! ## Section 4: Explicit Non-Abelian Plaquette BCH Remainder Bounds -/

/-- Exact `O(r²)` bound on the scalar difference `plaqScalarDiff`. -/
lemma abs_plaqScalarDiff_le {a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {r : ℝ}
    (hr : 0 ≤ r)
    (h₁ : su2Norm a₁ ≤ r) (h₂ : su2Norm a₂ ≤ r)
    (h₃ : su2Norm a₃ ≤ r) (h₄ : su2Norm a₄ ≤ r) :
    |plaqScalarDiff a₁ a₂ a₃ a₄| ≤ 4 * r ^ 2 := by
  rw [plaqScalarDiff_exact]
  have hcos : |Real.cos (su2Norm a₁) * Real.cos (su2Norm a₂) -
      Real.cos (su2Norm a₃) * Real.cos (su2Norm a₄)| ≤ 2 * r ^ 2 := by
    have heq : Real.cos (su2Norm a₁) * Real.cos (su2Norm a₂) -
        Real.cos (su2Norm a₃) * Real.cos (su2Norm a₄) =
        (Real.cos (su2Norm a₁) * Real.cos (su2Norm a₂) - 1) -
        (Real.cos (su2Norm a₃) * Real.cos (su2Norm a₄) - 1) := by ring
    rw [heq]
    have h12 := abs_cos_mul_cos_sub_one_le (su2Norm_nonneg a₁) (su2Norm_nonneg a₂)
    have h34 := abs_cos_mul_cos_sub_one_le (su2Norm_nonneg a₃) (su2Norm_nonneg a₄)
    have htr := abs_sub (Real.cos (su2Norm a₁) * Real.cos (su2Norm a₂) - 1)
      (Real.cos (su2Norm a₃) * Real.cos (su2Norm a₄) - 1)
    nlinarith [su2Norm_nonneg a₁, su2Norm_nonneg a₂, su2Norm_nonneg a₃, su2Norm_nonneg a₄]
  have hdot : ∀ (u v : Fin 3 → ℝ), su2Norm u ≤ r → su2Norm v ≤ r →
      |su2Sinc (su2Norm u) * su2Sinc (su2Norm v) * su2Dot u v| ≤ r ^ 2 := by
    intro u v hu hv
    rw [abs_mul, abs_mul]
    calc |su2Sinc (su2Norm u)| * |su2Sinc (su2Norm v)| * |su2Dot u v|
        ≤ 1 * 1 * (su2Norm u * su2Norm v) := by
          gcongr
          · exact abs_su2Sinc_le_one (su2Norm_nonneg u)
          · exact abs_su2Sinc_le_one (su2Norm_nonneg v)
          · exact abs_su2Dot_le u v
      _ ≤ r * r := by
          rw [one_mul, one_mul]
          exact mul_le_mul hu hv (su2Norm_nonneg v) hr
      _ = r ^ 2 := by ring
  linarith [abs_sub (Real.cos (su2Norm a₁) * Real.cos (su2Norm a₂) -
      Real.cos (su2Norm a₃) * Real.cos (su2Norm a₄))
      (su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) * su2Dot a₁ a₂ -
        su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) * su2Dot a₃ a₄),
    abs_sub (su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) * su2Dot a₁ a₂)
      (su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) * su2Dot a₃ a₄),
    hdot a₁ a₂ h₁ h₂, hdot a₃ a₄ h₃ h₄]

/-- Sharp difference-sensitive bound on `plaqScalarDiff`:
when `su2Norm a_i ≤ r` and `su2Norm (a₁ - a₃), su2Norm (a₂ - a₄) ≤ d`,
`|plaqScalarDiff| ≤ 4 * r * d + (2 / 3) * r ^ 4`.
In particular, when `r = O(a)` and `d = O(a²)`, `|plaqScalarDiff| = O(a³)` so `plaqScalarDiff² = O(a⁶)`! -/
lemma abs_plaqScalarDiff_diff_le {a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {r d : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (h₁ : su2Norm a₁ ≤ r) (h₂ : su2Norm a₂ ≤ r)
    (h₃ : su2Norm a₃ ≤ r) (h₄ : su2Norm a₄ ≤ r)
    (hd₁₃ : su2Norm (a₁ - a₃) ≤ d) (hd₂₄ : su2Norm (a₂ - a₄) ≤ d) :
    |plaqScalarDiff a₁ a₂ a₃ a₄| ≤ 4 * r * d + (2 / 3) * r ^ 4 := by
  rw [plaqScalarDiff_exact]
  have hcos_pair : ∀ (u v : Fin 3 → ℝ), su2Norm u ≤ r → su2Norm v ≤ r →
      su2Norm (u - v) ≤ d → |Real.cos (su2Norm u) - Real.cos (su2Norm v)| ≤ r * d := by
    intro u v hu hv hduv
    have h1 := abs_cos_sub_cos_le (su2Norm_nonneg u) (su2Norm_nonneg v)
    have h2 := (abs_su2Norm_sub_le u v).trans hduv
    calc |Real.cos (su2Norm u) - Real.cos (su2Norm v)|
        ≤ (1 / 2) * (su2Norm u + su2Norm v) * |su2Norm u - su2Norm v| := h1
      _ ≤ (1 / 2) * (2 * r) * d := by
          exact mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
      _ = r * d := by ring
  have hcos : |Real.cos (su2Norm a₁) * Real.cos (su2Norm a₂) -
      Real.cos (su2Norm a₃) * Real.cos (su2Norm a₄)| ≤ 2 * r * d := by
    have heq : Real.cos (su2Norm a₁) * Real.cos (su2Norm a₂) -
        Real.cos (su2Norm a₃) * Real.cos (su2Norm a₄) =
        (Real.cos (su2Norm a₁) - Real.cos (su2Norm a₃)) * Real.cos (su2Norm a₂) +
        Real.cos (su2Norm a₃) * (Real.cos (su2Norm a₂) - Real.cos (su2Norm a₄)) := by ring
    rw [heq]
    have ht1 : |(Real.cos (su2Norm a₁) - Real.cos (su2Norm a₃)) * Real.cos (su2Norm a₂)| ≤ r * d := by
      rw [abs_mul]
      calc |Real.cos (su2Norm a₁) - Real.cos (su2Norm a₃)| * |Real.cos (su2Norm a₂)|
          ≤ (r * d) * 1 := by gcongr; exact hcos_pair a₁ a₃ h₁ h₃ hd₁₃; exact Real.abs_cos_le_one _
        _ = r * d := by ring
    have ht2 : |Real.cos (su2Norm a₃) * (Real.cos (su2Norm a₂) - Real.cos (su2Norm a₄))| ≤ r * d := by
      rw [abs_mul]
      calc |Real.cos (su2Norm a₃)| * |Real.cos (su2Norm a₂) - Real.cos (su2Norm a₄)|
          ≤ 1 * (r * d) := by gcongr; exact Real.abs_cos_le_one _; exact hcos_pair a₂ a₄ h₂ h₄ hd₂₄
        _ = r * d := by ring
    linarith [abs_add_le ((Real.cos (su2Norm a₁) - Real.cos (su2Norm a₃)) * Real.cos (su2Norm a₂))
      (Real.cos (su2Norm a₃) * (Real.cos (su2Norm a₂) - Real.cos (su2Norm a₄)))]
  have hdot_err : ∀ (u v : Fin 3 → ℝ), su2Norm u ≤ r → su2Norm v ≤ r →
      |(su2Sinc (su2Norm u) * su2Sinc (su2Norm v) - 1) * su2Dot u v| ≤ (1 / 3) * r ^ 4 := by
    intro u v hu hv
    rw [abs_mul]
    have hs := abs_sinc_mul_sinc_sub_one_le (su2Norm_nonneg u) (su2Norm_nonneg v)
    have hcoeff : |su2Sinc (su2Norm u) * su2Sinc (su2Norm v) - 1| ≤ (1 / 3) * r ^ 2 := by
      nlinarith [su2Norm_nonneg u, su2Norm_nonneg v]
    have hduv : |su2Dot u v| ≤ r ^ 2 := by
      calc |su2Dot u v| ≤ su2Norm u * su2Norm v := abs_su2Dot_le u v
        _ ≤ r * r := mul_le_mul hu hv (su2Norm_nonneg v) hr
        _ = r ^ 2 := by ring
    calc |su2Sinc (su2Norm u) * su2Sinc (su2Norm v) - 1| * |su2Dot u v|
        ≤ ((1 / 3) * r ^ 2) * r ^ 2 := mul_le_mul hcoeff hduv (abs_nonneg _) (by positivity)
      _ = (1 / 3) * r ^ 4 := by ring
  have hdot_diff : |su2Dot a₁ a₂ - su2Dot a₃ a₄| ≤ 2 * r * d := by
    have heq : su2Dot a₁ a₂ - su2Dot a₃ a₄ =
        su2Dot (a₁ - a₃) a₂ + su2Dot a₃ (a₂ - a₄) := by
      rw [su2Dot_sub_left, su2Dot_sub_right]; ring
    rw [heq]
    have t1 : |su2Dot (a₁ - a₃) a₂| ≤ r * d := by
      calc |su2Dot (a₁ - a₃) a₂| ≤ su2Norm (a₁ - a₃) * su2Norm a₂ := abs_su2Dot_le _ _
        _ ≤ d * r := mul_le_mul hd₁₃ h₂ (su2Norm_nonneg a₂) hd
        _ = r * d := by ring
    have t2 : |su2Dot a₃ (a₂ - a₄)| ≤ r * d := by
      calc |su2Dot a₃ (a₂ - a₄)| ≤ su2Norm a₃ * su2Norm (a₂ - a₄) := abs_su2Dot_le _ _
        _ ≤ r * d := mul_le_mul h₃ hd₂₄ (su2Norm_nonneg _) hr
    linarith [abs_add_le (su2Dot (a₁ - a₃) a₂) (su2Dot a₃ (a₂ - a₄))]
  have hs_split : su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) * su2Dot a₁ a₂ -
      su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) * su2Dot a₃ a₄ =
      (su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) - 1) * su2Dot a₁ a₂ -
      (su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) - 1) * su2Dot a₃ a₄ +
      (su2Dot a₁ a₂ - su2Dot a₃ a₄) := by ring
  rw [hs_split]
  have hs_bd : |(su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) - 1) * su2Dot a₁ a₂ -
      (su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) - 1) * su2Dot a₃ a₄ +
      (su2Dot a₁ a₂ - su2Dot a₃ a₄)| ≤ (2 / 3) * r ^ 4 + 2 * r * d := by
    have a1 := abs_add_le ((su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) - 1) * su2Dot a₁ a₂ -
      (su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) - 1) * su2Dot a₃ a₄) (su2Dot a₁ a₂ - su2Dot a₃ a₄)
    have a2 := abs_sub ((su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) - 1) * su2Dot a₁ a₂)
      ((su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) - 1) * su2Dot a₃ a₄)
    linarith [hdot_err a₁ a₂ h₁ h₂, hdot_err a₃ a₄ h₃ h₄]
  linarith [abs_sub (Real.cos (su2Norm a₁) * Real.cos (su2Norm a₂) -
      Real.cos (su2Norm a₃) * Real.cos (su2Norm a₄))
      ((su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) - 1) * su2Dot a₁ a₂ -
        (su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) - 1) * su2Dot a₃ a₄ +
        (su2Dot a₁ a₂ - su2Dot a₃ a₄))]

/-- Exact bound on `su2Norm (plaqVecDiff - plaqLinCurv)` valid for all `r ≥ 0`. -/
lemma su2Norm_plaqVecDiff_sub_lin_le_all {a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {r : ℝ}
    (hr : 0 ≤ r)
    (h₁ : su2Norm a₁ ≤ r) (h₂ : su2Norm a₂ ≤ r)
    (h₃ : su2Norm a₃ ≤ r) (h₄ : su2Norm a₄ ≤ r) :
    su2Norm (plaqVecDiff a₁ a₂ a₃ a₄ - plaqLinCurv a₁ a₂ a₃ a₄) ≤
      (8 / 3) * r ^ 3 + 2 * r ^ 2 := by
  set d₁ := (Real.cos (su2Norm a₂) * su2Sinc (su2Norm a₁) - 1) • a₁
  set d₂ := (Real.cos (su2Norm a₁) * su2Sinc (su2Norm a₂) - 1) • a₂
  set d₃ := (Real.cos (su2Norm a₄) * su2Sinc (su2Norm a₃) - 1) • a₃
  set d₄ := (Real.cos (su2Norm a₃) * su2Sinc (su2Norm a₄) - 1) • a₄
  set c₁₂ := (su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂)) • su2Cross a₁ a₂
  set c₃₄ := (su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄)) • su2Cross a₃ a₄
  have hsplit : plaqVecDiff a₁ a₂ a₃ a₄ - plaqLinCurv a₁ a₂ a₃ a₄ =
      ((d₁ + d₂) - (d₃ + d₄)) + (c₁₂ + c₃₄) := by
    rw [plaqVecDiff_exact, plaqLinCurv]
    funext i; fin_cases i <;> simp [d₁, d₂, d₃, d₄, c₁₂, c₃₄] <;> ring
  rw [hsplit]
  have hd_bound : ∀ (u v : Fin 3 → ℝ), su2Norm u ≤ r → su2Norm v ≤ r →
      su2Norm ((Real.cos (su2Norm v) * su2Sinc (su2Norm u) - 1) • u) ≤ (2 / 3) * r ^ 3 := by
    intro u v hu hv
    rw [su2Norm_smul]
    have hc := abs_cos_mul_sinc_sub_one_le (su2Norm_nonneg u) (su2Norm_nonneg v)
    have hcoeff : |Real.cos (su2Norm v) * su2Sinc (su2Norm u) - 1| ≤ (2 / 3) * r ^ 2 := by
      nlinarith [su2Norm_nonneg u, su2Norm_nonneg v]
    calc |Real.cos (su2Norm v) * su2Sinc (su2Norm u) - 1| * su2Norm u
        ≤ ((2 / 3) * r ^ 2) * r := mul_le_mul hcoeff hu (su2Norm_nonneg u) (by positivity)
      _ = (2 / 3) * r ^ 3 := by ring
  have hc_bound : ∀ (u v : Fin 3 → ℝ), su2Norm u ≤ r → su2Norm v ≤ r →
      su2Norm ((su2Sinc (su2Norm u) * su2Sinc (su2Norm v)) • su2Cross u v) ≤ r ^ 2 := by
    intro u v hu hv
    rw [su2Norm_smul, abs_mul]
    have hs : |su2Sinc (su2Norm u)| * |su2Sinc (su2Norm v)| ≤ 1 := by
      nlinarith [abs_su2Sinc_le_one (su2Norm_nonneg u), abs_su2Sinc_le_one (su2Norm_nonneg v),
        abs_nonneg (su2Sinc (su2Norm u)), abs_nonneg (su2Sinc (su2Norm v))]
    have hc : su2Norm (su2Cross u v) ≤ r ^ 2 := by
      calc su2Norm (su2Cross u v) ≤ su2Norm u * su2Norm v := su2Norm_cross_le u v
        _ ≤ r * r := mul_le_mul hu hv (su2Norm_nonneg v) hr
        _ = r ^ 2 := by ring
    calc |su2Sinc (su2Norm u)| * |su2Sinc (su2Norm v)| * su2Norm (su2Cross u v)
        ≤ 1 * r ^ 2 := mul_le_mul hs hc (su2Norm_nonneg _) (by norm_num)
      _ = r ^ 2 := one_mul _
  have ht1 := su2Norm_add_le ((d₁ + d₂) - (d₃ + d₄)) (c₁₂ + c₃₄)
  have ht2 := su2Norm_sub_le (d₁ + d₂) (d₃ + d₄)
  have ht3 := su2Norm_add_le d₁ d₂
  have ht4 := su2Norm_add_le d₃ d₄
  have ht5 := su2Norm_add_le c₁₂ c₃₄
  linarith [hd_bound a₁ a₂ h₁ h₂, hd_bound a₂ a₁ h₂ h₁,
    hd_bound a₃ a₄ h₃ h₄, hd_bound a₄ a₃ h₄ h₃,
    hc_bound a₁ a₂ h₁ h₂, hc_bound a₃ a₄ h₃ h₄]

/-- **Theorem 2A (Explicit Non-Abelian Plaquette BCH Remainder Bound):**
For all `a₁, a₂, a₃, a₄ : Fin 3 → ℝ` and `0 ≤ r ≤ 1 / 4` with `su2Norm a_i ≤ r`,
`|1 - Re(U₁ U₂ U₃⁻¹ U₄⁻¹) - (1 / 2) * su2NormSq (plaqLinCurv a₁ a₂ a₃ a₄)| ≤ 16 * r ^ 3`. -/
theorem plaqHolonomy_bch_remainder_bound (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4)
    (h₁ : su2Norm a₁ ≤ r) (h₂ : su2Norm a₂ ≤ r)
    (h₃ : su2Norm a₃ ≤ r) (h₄ : su2Norm a₄ ≤ r) :
    |1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re -
      (1 / 2) * su2NormSq (plaqLinCurv a₁ a₂ a₃ a₄)| ≤ 16 * r ^ 3 := by
  rw [one_sub_plaq_re_exact_split]
  set S := plaqScalarDiff a₁ a₂ a₃ a₄
  set L := plaqLinCurv a₁ a₂ a₃ a₄
  set E := plaqVecDiff a₁ a₂ a₃ a₄ - L
  have hV : plaqVecDiff a₁ a₂ a₃ a₄ = L + E := by simp [E]
  rw [hV]
  have hrewrite : (1 / 2) * (S ^ 2 + su2NormSq (L + E)) - (1 / 2) * su2NormSq L =
      (1 / 2) * (S ^ 2 + (su2NormSq (L + E) - su2NormSq L)) := by ring
  rw [hrewrite, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hS : S ^ 2 ≤ 16 * r ^ 4 := by
    have h := abs_plaqScalarDiff_le hr0 h₁ h₂ h₃ h₄
    nlinarith [sq_abs S, abs_nonneg S]
  have hL : su2Norm L ≤ 4 * r := by
    have t1 := su2Norm_sub_le (a₁ + a₂ - a₃) a₄
    have t2 := su2Norm_sub_le (a₁ + a₂) a₃
    have t3 := su2Norm_add_le a₁ a₂
    change su2Norm (a₁ + a₂ - a₃ - a₄) ≤ 4 * r
    linarith
  have hE : su2Norm E ≤ 3 * r ^ 2 := by
    have h := su2Norm_plaqVecDiff_sub_lin_le_all hr0 h₁ h₂ h₃ h₄
    nlinarith [sq_nonneg r]
  have hdiff := abs_su2NormSq_add_sub_le L E
  have htri : |S ^ 2 + (su2NormSq (L + E) - su2NormSq L)| ≤
      S ^ 2 + |su2NormSq (L + E) - su2NormSq L| := by
    have := abs_add_le (S ^ 2) (su2NormSq (L + E) - su2NormSq L)
    rwa [abs_of_nonneg (sq_nonneg S)] at this
  have hbound : S ^ 2 + |su2NormSq (L + E) - su2NormSq L| ≤ 16 * r ^ 4 + 24 * r ^ 3 + 9 * r ^ 4 := by
    nlinarith [su2Norm_nonneg L, su2Norm_nonneg E, sq_nonneg r]
  have hfinal : (1 / 2) * (16 * r ^ 4 + 24 * r ^ 3 + 9 * r ^ 4) ≤ 16 * r ^ 3 := by
    nlinarith [pow_nonneg hr0 3]
  linarith

/-- Version of `plaqHolonomy_bch_remainder_bound` valid for `0 ≤ r ≤ 1 / 2`. -/
theorem plaqHolonomy_bch_remainder_bound_half (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    (h₁ : su2Norm a₁ ≤ r) (h₂ : su2Norm a₂ ≤ r)
    (h₃ : su2Norm a₃ ≤ r) (h₄ : su2Norm a₄ ≤ r) :
    |1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re -
      (1 / 2) * su2NormSq (plaqLinCurv a₁ a₂ a₃ a₄)| ≤ 24 * r ^ 3 := by
  rw [one_sub_plaq_re_exact_split]
  set S := plaqScalarDiff a₁ a₂ a₃ a₄
  set L := plaqLinCurv a₁ a₂ a₃ a₄
  set E := plaqVecDiff a₁ a₂ a₃ a₄ - L
  have hV : plaqVecDiff a₁ a₂ a₃ a₄ = L + E := by simp [E]
  rw [hV]
  have hrewrite : (1 / 2) * (S ^ 2 + su2NormSq (L + E)) - (1 / 2) * su2NormSq L =
      (1 / 2) * (S ^ 2 + (su2NormSq (L + E) - su2NormSq L)) := by ring
  rw [hrewrite, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hS : S ^ 2 ≤ 16 * r ^ 4 := by
    have h := abs_plaqScalarDiff_le hr0 h₁ h₂ h₃ h₄
    nlinarith [sq_abs S, abs_nonneg S]
  have hL : su2Norm L ≤ 4 * r := by
    have t1 := su2Norm_sub_le (a₁ + a₂ - a₃) a₄
    have t2 := su2Norm_sub_le (a₁ + a₂) a₃
    have t3 := su2Norm_add_le a₁ a₂
    change su2Norm (a₁ + a₂ - a₃ - a₄) ≤ 4 * r
    linarith
  have hE : su2Norm E ≤ (10 / 3) * r ^ 2 := by
    have h := su2Norm_plaqVecDiff_sub_lin_le_all hr0 h₁ h₂ h₃ h₄
    nlinarith [sq_nonneg r]
  have hdiff := abs_su2NormSq_add_sub_le L E
  have htri : |S ^ 2 + (su2NormSq (L + E) - su2NormSq L)| ≤
      S ^ 2 + |su2NormSq (L + E) - su2NormSq L| := by
    have := abs_add_le (S ^ 2) (su2NormSq (L + E) - su2NormSq L)
    rwa [abs_of_nonneg (sq_nonneg S)] at this
  have hbound : S ^ 2 + |su2NormSq (L + E) - su2NormSq L| ≤
      16 * r ^ 4 + (80 / 3) * r ^ 3 + (100 / 9) * r ^ 4 := by
    nlinarith [su2Norm_nonneg L, su2Norm_nonneg E, sq_nonneg r]
  have hfinal : (1 / 2) * (16 * r ^ 4 + (80 / 3) * r ^ 3 + (100 / 9) * r ^ 4) ≤ 24 * r ^ 3 := by
    nlinarith [pow_nonneg hr0 3]
  linarith

/-- Mathlib sup-norm (`‖a_i‖ ≤ r`) corollary of `plaqHolonomy_bch_remainder_bound_half`. -/
theorem plaqHolonomy_bch_remainder_bound_sup (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4)
    (h₁ : ‖a₁‖ ≤ r) (h₂ : ‖a₂‖ ≤ r) (h₃ : ‖a₃‖ ≤ r) (h₄ : ‖a₄‖ ≤ r) :
    |1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re -
      (1 / 2) * su2NormSq (plaqLinCurv a₁ a₂ a₃ a₄)| ≤ 192 * r ^ 3 := by
  have h := plaqHolonomy_bch_remainder_bound_half a₁ a₂ a₃ a₄ (2 * r) (by linarith) (by linarith)
    ((su2Norm_le_two_mul_norm a₁).trans (by linarith))
    ((su2Norm_le_two_mul_norm a₂).trans (by linarith))
    ((su2Norm_le_two_mul_norm a₃).trans (by linarith))
    ((su2Norm_le_two_mul_norm a₄).trans (by linarith))
  linarith

/-- Direct `ClayMillenniumTarget.plaqHolonomy` BCH remainder bound on `faithfulSU2Realization`. -/
theorem literal_plaqHolonomy_bch_remainder_bound (L : ℕ) (U : Config4D L SU2Quat) (p : Plaq4D L)
    (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4)
    (hu₁ : U (p.1, p.2.1.1) = expSU2 a₁)
    (hu₂ : U (shiftSite L p.1 p.2.1.1, p.2.1.2) = expSU2 a₂)
    (hu₃ : U (shiftSite L p.1 p.2.1.2, p.2.1.1) = expSU2 a₃)
    (hu₄ : U (p.1, p.2.1.2) = expSU2 a₄)
    (h₁ : su2Norm a₁ ≤ r) (h₂ : su2Norm a₂ ≤ r)
    (h₃ : su2Norm a₃ ≤ r) (h₄ : su2Norm a₄ ≤ r) :
    |1 - faithfulSU2Realization.plaqTrace (plaqHolonomy L U p) -
      (1 / 2) * su2NormSq (plaqLinCurv a₁ a₂ a₃ a₄)| ≤ 16 * r ^ 3 := by
  rw [plaqHolonomy_su2_exp_eq L U p a₁ a₂ a₃ a₄ hu₁ hu₂ hu₃ hu₄]
  exact plaqHolonomy_bch_remainder_bound a₁ a₂ a₃ a₄ r hr0 hr1 h₁ h₂ h₃ h₄

/-- **Theorem 2B (Sharp `O(r⁶)` Pure-Commutator Bound — Valid for ALL `r ≥ 0`):**
`|1 - Re(U₁ U₂ U₁⁻¹ U₂⁻¹) - 2 * su2NormSq (su2Cross a₁ a₂)| ≤ (4 / 3) * r ^ 6`. -/
theorem expSU2_pure_commutator_bound (a₁ a₂ : Fin 3 → ℝ) (r : ℝ)
    (hr0 : 0 ≤ r) (h₁ : su2Norm a₁ ≤ r) (h₂ : su2Norm a₂ ≤ r) :
    |1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₁)⁻¹ * (expSU2 a₂)⁻¹).1.re -
      2 * su2NormSq (su2Cross a₁ a₂)| ≤ (4 / 3) * r ^ 6 := by
  rw [expSU2_pure_commutator_one_sub_re]
  set s₁ := su2Sinc (su2Norm a₁)
  set s₂ := su2Sinc (su2Norm a₂)
  have heq : 2 * s₁ ^ 2 * s₂ ^ 2 * su2NormSq (su2Cross a₁ a₂) - 2 * su2NormSq (su2Cross a₁ a₂) =
      2 * (s₁ ^ 2 * s₂ ^ 2 - 1) * su2NormSq (su2Cross a₁ a₂) := by ring
  rw [heq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (su2NormSq_nonneg _)]
  have hs_sq_le : ∀ {t : ℝ}, 0 ≤ t → t ≤ r → |su2Sinc t ^ 2 - 1| ≤ r ^ 2 / 3 := by
    intro t ht htr
    have h1 := abs_su2Sinc_sub_one_le ht
    have h2 := abs_su2Sinc_le_one ht
    have h3 : |su2Sinc t + 1| ≤ 2 := by
      linarith [abs_add_le (su2Sinc t) 1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    have hf : su2Sinc t ^ 2 - 1 = (su2Sinc t - 1) * (su2Sinc t + 1) := by ring
    rw [hf, abs_mul]
    calc |su2Sinc t - 1| * |su2Sinc t + 1|
        ≤ (t ^ 2 / 6) * 2 := mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
      _ = t ^ 2 / 3 := by ring
      _ ≤ r ^ 2 / 3 := by nlinarith
  have hs1_sq_one : |s₁ ^ 2| ≤ 1 := by
    rw [abs_pow]
    have h := abs_su2Sinc_le_one (su2Norm_nonneg a₁)
    nlinarith [abs_nonneg s₁]
  have hs_prod : |s₁ ^ 2 * s₂ ^ 2 - 1| ≤ (2 / 3) * r ^ 2 := by
    have hf : s₁ ^ 2 * s₂ ^ 2 - 1 = s₁ ^ 2 * (s₂ ^ 2 - 1) + (s₁ ^ 2 - 1) := by ring
    rw [hf]
    calc |s₁ ^ 2 * (s₂ ^ 2 - 1) + (s₁ ^ 2 - 1)|
        ≤ |s₁ ^ 2| * |s₂ ^ 2 - 1| + |s₁ ^ 2 - 1| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (r ^ 2 / 3) + r ^ 2 / 3 := by
          exact add_le_add
            (mul_le_mul hs1_sq_one (hs_sq_le (su2Norm_nonneg a₂) h₂) (abs_nonneg _) (by norm_num))
            (hs_sq_le (su2Norm_nonneg a₁) h₁)
      _ = (2 / 3) * r ^ 2 := by ring
  have hc : su2NormSq (su2Cross a₁ a₂) ≤ r ^ 4 := by
    calc su2NormSq (su2Cross a₁ a₂)
        ≤ su2NormSq a₁ * su2NormSq a₂ := su2NormSq_cross_le a₁ a₂
      _ = su2Norm a₁ ^ 2 * su2Norm a₂ ^ 2 := by rw [su2Norm_sq, su2Norm_sq]
      _ ≤ r ^ 2 * r ^ 2 :=
          mul_le_mul (by nlinarith [su2Norm_nonneg a₁]) (by nlinarith [su2Norm_nonneg a₂])
            (sq_nonneg _) (sq_nonneg _)
      _ = r ^ 4 := by ring
  calc 2 * |s₁ ^ 2 * s₂ ^ 2 - 1| * su2NormSq (su2Cross a₁ a₂)
      ≤ 2 * ((2 / 3) * r ^ 2) * r ^ 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs_prod (by norm_num)) hc
          (su2NormSq_nonneg _) (by positivity)
    _ = (4 / 3) * r ^ 6 := by ring

/-! ## Section 5: Bare-Plaquette Symanzik Convergence (`O(a)` and Exact `O(a²)`) -/

private lemma inv_pow4_scale {a x y c : ℝ} (ha : 0 < a) (h : |x - a ^ 4 * y| ≤ c) :
    |a⁻¹ ^ 4 * x - y| ≤ a⁻¹ ^ 4 * c := by
  have heq : a⁻¹ ^ 4 * x - y = a⁻¹ ^ 4 * (x - a ^ 4 * y) := by
    field_simp
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Unified Symanzik reduction from scalar bound `|S| ≤ C_S * a ^ 3` and vector error bound
`su2Norm (V - a² • F_cont) ≤ C_E * a ^ (2 + p)` to `|a⁻⁴ (1 - Re(U_p)) - ½ ‖F_cont‖²| ≤ C * a ^ p`. -/
private lemma symanzik_from_split
    {a C_F C_S C_E : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 4)
    (hCF : 0 ≤ C_F) (_hCS : 0 ≤ C_S) (_hCE : 0 ≤ C_E)
    {a₁ a₂ a₃ a₄ F_cont : Fin 3 → ℝ}
    (hF : su2Norm F_cont ≤ C_F)
    (hS : |plaqScalarDiff a₁ a₂ a₃ a₄| ≤ C_S * a ^ 3)
    (hE_1 : su2Norm (plaqVecDiff a₁ a₂ a₃ a₄ - (a ^ 2) • F_cont) ≤ C_E * a ^ 3) :
    |a⁻¹ ^ 4 * (1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re) -
      (1 / 2) * su2NormSq F_cont| ≤
      (1 / 2) * (C_S ^ 2 / 4 + 2 * C_F * C_E + C_E ^ 2 / 4) * a := by
  set S := plaqScalarDiff a₁ a₂ a₃ a₄
  set E := plaqVecDiff a₁ a₂ a₃ a₄ - (a ^ 2) • F_cont
  have hV : plaqVecDiff a₁ a₂ a₃ a₄ = (a ^ 2) • F_cont + E := by simp [E]
  have hmain : |1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re -
      a ^ 4 * ((1 / 2) * su2NormSq F_cont)| ≤
      (1 / 2) * (C_S ^ 2 / 4 + 2 * C_F * C_E + C_E ^ 2 / 4) * a ^ 5 := by
    rw [one_sub_plaq_re_exact_split, hV]
    have ha4F : a ^ 4 * su2NormSq F_cont = su2NormSq ((a ^ 2) • F_cont) := by
      rw [su2NormSq_smul]; ring
    have heq : (1 / 2) * (S ^ 2 + su2NormSq ((a ^ 2) • F_cont + E)) -
        a ^ 4 * ((1 / 2) * su2NormSq F_cont) =
        (1 / 2) * (S ^ 2 + (su2NormSq ((a ^ 2) • F_cont + E) - su2NormSq ((a ^ 2) • F_cont))) := by
      linarith
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hS2 : S ^ 2 ≤ (C_S ^ 2 / 4) * a ^ 5 := by
      have : S ^ 2 ≤ C_S ^ 2 * a ^ 6 := by nlinarith [sq_abs S, abs_nonneg S]
      nlinarith [sq_nonneg C_S, pow_nonneg ha0.le 5]
    have ha2F : su2Norm ((a ^ 2) • F_cont) ≤ C_F * a ^ 2 := by
      rw [su2Norm_smul, abs_of_pos (pow_pos ha0 2)]; nlinarith
    have hdiff := abs_su2NormSq_add_sub_le ((a ^ 2) • F_cont) E
    have htri : |S ^ 2 + (su2NormSq ((a ^ 2) • F_cont + E) - su2NormSq ((a ^ 2) • F_cont))| ≤
        S ^ 2 + |su2NormSq ((a ^ 2) • F_cont + E) - su2NormSq ((a ^ 2) • F_cont)| := by
      have := abs_add_le (S ^ 2) (su2NormSq ((a ^ 2) • F_cont + E) - su2NormSq ((a ^ 2) • F_cont))
      rwa [abs_of_nonneg (sq_nonneg S)] at this
    have hE2 : su2Norm E ^ 2 ≤ (C_E ^ 2 / 4) * a ^ 5 := by
      have : su2Norm E ^ 2 ≤ C_E ^ 2 * a ^ 6 := by nlinarith [su2Norm_nonneg E]
      nlinarith [sq_nonneg C_E, pow_nonneg ha0.le 5]
    have hcross : 2 * su2Norm ((a ^ 2) • F_cont) * su2Norm E ≤ 2 * C_F * C_E * a ^ 5 := by
      have := mul_le_mul ha2F hE_1 (su2Norm_nonneg E) (by positivity)
      linarith
    linarith
  have hsc := inv_pow4_scale ha0 hmain
  have hsimp : a⁻¹ ^ 4 * ((1 / 2) * (C_S ^ 2 / 4 + 2 * C_F * C_E + C_E ^ 2 / 4) * a ^ 5) =
      (1 / 2) * (C_S ^ 2 / 4 + 2 * C_F * C_E + C_E ^ 2 / 4) * a := by
    field_simp
  linarith

private lemma symanzik_from_split_sq
    {a C_F C_S C_E : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 4)
    (hCF : 0 ≤ C_F) (_hCS : 0 ≤ C_S) (_hCE : 0 ≤ C_E)
    {a₁ a₂ a₃ a₄ F_cont : Fin 3 → ℝ}
    (hF : su2Norm F_cont ≤ C_F)
    (hS : |plaqScalarDiff a₁ a₂ a₃ a₄| ≤ C_S * a ^ 3)
    (hE_2 : su2Norm (plaqVecDiff a₁ a₂ a₃ a₄ - (a ^ 2) • F_cont) ≤ C_E * a ^ 4) :
    |a⁻¹ ^ 4 * (1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re) -
      (1 / 2) * su2NormSq F_cont| ≤
      (1 / 2) * (C_S ^ 2 + 2 * C_F * C_E + C_E ^ 2 / 16) * a ^ 2 := by
  set S := plaqScalarDiff a₁ a₂ a₃ a₄
  set E := plaqVecDiff a₁ a₂ a₃ a₄ - (a ^ 2) • F_cont
  have hV : plaqVecDiff a₁ a₂ a₃ a₄ = (a ^ 2) • F_cont + E := by simp [E]
  have hmain : |1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re -
      a ^ 4 * ((1 / 2) * su2NormSq F_cont)| ≤
      (1 / 2) * (C_S ^ 2 + 2 * C_F * C_E + C_E ^ 2 / 16) * a ^ 6 := by
    rw [one_sub_plaq_re_exact_split, hV]
    have ha4F : a ^ 4 * su2NormSq F_cont = su2NormSq ((a ^ 2) • F_cont) := by
      rw [su2NormSq_smul]; ring
    have heq : (1 / 2) * (S ^ 2 + su2NormSq ((a ^ 2) • F_cont + E)) -
        a ^ 4 * ((1 / 2) * su2NormSq F_cont) =
        (1 / 2) * (S ^ 2 + (su2NormSq ((a ^ 2) • F_cont + E) - su2NormSq ((a ^ 2) • F_cont))) := by
      linarith
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hS2 : S ^ 2 ≤ C_S ^ 2 * a ^ 6 := by nlinarith [sq_abs S, abs_nonneg S]
    have ha2F : su2Norm ((a ^ 2) • F_cont) ≤ C_F * a ^ 2 := by
      rw [su2Norm_smul, abs_of_pos (pow_pos ha0 2)]; nlinarith
    have hdiff := abs_su2NormSq_add_sub_le ((a ^ 2) • F_cont) E
    have htri : |S ^ 2 + (su2NormSq ((a ^ 2) • F_cont + E) - su2NormSq ((a ^ 2) • F_cont))| ≤
        S ^ 2 + |su2NormSq ((a ^ 2) • F_cont + E) - su2NormSq ((a ^ 2) • F_cont)| := by
      have := abs_add_le (S ^ 2) (su2NormSq ((a ^ 2) • F_cont + E) - su2NormSq ((a ^ 2) • F_cont))
      rwa [abs_of_nonneg (sq_nonneg S)] at this
    have hE2 : su2Norm E ^ 2 ≤ (C_E ^ 2 / 16) * a ^ 6 := by
      have h8 : su2Norm E ^ 2 ≤ C_E ^ 2 * a ^ 8 := by nlinarith [su2Norm_nonneg E]
      have ha2 : a ^ 2 ≤ 1 / 16 := by nlinarith
      calc su2Norm E ^ 2 ≤ C_E ^ 2 * a ^ 8 := h8
        _ = (C_E ^ 2 * a ^ 6) * a ^ 2 := by ring
        _ ≤ (C_E ^ 2 * a ^ 6) * (1 / 16) := by
            exact mul_le_mul_of_nonneg_left ha2 (by positivity)
        _ = (C_E ^ 2 / 16) * a ^ 6 := by ring
    have hcross : 2 * su2Norm ((a ^ 2) • F_cont) * su2Norm E ≤ 2 * C_F * C_E * a ^ 6 := by
      have := mul_le_mul ha2F hE_2 (su2Norm_nonneg E) (by positivity)
      linarith
    linarith
  have hsc := inv_pow4_scale ha0 hmain
  have hsimp : a⁻¹ ^ 4 * ((1 / 2) * (C_S ^ 2 + 2 * C_F * C_E + C_E ^ 2 / 16) * a ^ 6) =
      (1 / 2) * (C_S ^ 2 + 2 * C_F * C_E + C_E ^ 2 / 16) * a ^ 2 := by
    field_simp
  linarith

/-- Explicit constant for the `O(a)` Symanzik error bound. -/
noncomputable def symanzikGenConst (M K : ℝ) : ℝ :=
  let C_S := 8 * K ^ 2 + (1 / 6) * K ^ 4
  let C_E := K + (8 / 3) * K ^ 3 + 2 * (K ^ 2 + K * M) + (1 / 6) * K ^ 4
  let C_F := M + 2 * M ^ 2
  (1 / 2) * (C_S ^ 2 / 4 + 2 * C_F * C_E + C_E ^ 2 / 4)

/-- Unified `O(a)` Symanzik theorem valid for all `M, K ≥ 0` and `0 < a ≤ 1 / 4`. -/
theorem wilson_symanzik_a_error_gen
    (a M K : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (a₁ a₂ a₃ a₄ A₁ A₂ F_abel R_F : Fin 3 → ℝ)
    (hnorm_a₁ : su2Norm a₁ ≤ K * a) (hnorm_a₂ : su2Norm a₂ ≤ K * a)
    (hnorm_a₃ : su2Norm a₃ ≤ K * a) (hnorm_a₄ : su2Norm a₄ ≤ K * a)
    (hnorm_A₁ : su2Norm A₁ ≤ M) (hnorm_A₂ : su2Norm A₂ ≤ M)
    (hnorm_F : su2Norm F_abel ≤ M) (hnorm_R : su2Norm R_F ≤ K)
    (hdiff₁ : su2Norm (a₁ - a • A₁) ≤ K * a ^ 2)
    (hdiff₂ : su2Norm (a₂ - a • A₂) ≤ K * a ^ 2)
    (hdiff₃ : su2Norm (a₃ - a • A₁) ≤ K * a ^ 2)
    (hdiff₄ : su2Norm (a₄ - a • A₂) ≤ K * a ^ 2)
    (hcurv : plaqLinCurv a₁ a₂ a₃ a₄ = (a ^ 2) • F_abel + (a ^ 3) • R_F) :
    |a⁻¹ ^ 4 * (1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re) -
      (1 / 2) * su2NormSq (F_abel + (2 : ℝ) • su2Cross A₁ A₂)| ≤
      symanzikGenConst M K * a := by
  have hd13 : su2Norm (a₁ - a₃) ≤ 2 * K * a ^ 2 := by
    have : a₁ - a₃ = (a₁ - a • A₁) - (a₃ - a • A₁) := by abel
    rw [this]; linarith [su2Norm_sub_le (a₁ - a • A₁) (a₃ - a • A₁)]
  have hd24 : su2Norm (a₂ - a₄) ≤ 2 * K * a ^ 2 := by
    have : a₂ - a₄ = (a₂ - a • A₂) - (a₄ - a • A₂) := by abel
    rw [this]; linarith [su2Norm_sub_le (a₂ - a • A₂) (a₄ - a • A₂)]
  have hS : |plaqScalarDiff a₁ a₂ a₃ a₄| ≤ (8 * K ^ 2 + (1 / 6) * K ^ 4) * a ^ 3 := by
    have h := abs_plaqScalarDiff_diff_le (r := K * a) (d := 2 * K * a ^ 2)
      (by positivity) (by positivity) hnorm_a₁ hnorm_a₂ hnorm_a₃ hnorm_a₄ hd13 hd24
    have h4 : (2 / 3) * (K * a) ^ 4 ≤ (1 / 6) * K ^ 4 * a ^ 3 := by
      have : (2 / 3) * (K * a) ^ 4 = ((2 / 3) * K ^ 4 * a ^ 3) * a := by ring
      rw [this]
      nlinarith [mul_nonneg (pow_nonneg hK 4) (pow_nonneg ha0.le 3)]
    linarith
  have hcross_err : ∀ (u v : Fin 3 → ℝ),
      su2Norm u ≤ K * a → su2Norm (u - a • A₁) ≤ K * a ^ 2 →
      su2Norm (v - a • A₂) ≤ K * a ^ 2 →
      su2Norm (su2Cross u v - (a ^ 2) • su2Cross A₁ A₂) ≤ (K ^ 2 + K * M) * a ^ 3 := by
    intro u v hu hdu hdv
    have heq : su2Cross u v - (a ^ 2) • su2Cross A₁ A₂ =
        su2Cross u (v - a • A₂) + su2Cross (u - a • A₁) (a • A₂) := by
      rw [su2Cross_sub_right, su2Cross_sub_left, su2Cross_smul_right, su2Cross_smul_left,
        su2Cross_smul_right, smul_smul]
      have : a * a = a ^ 2 := by ring
      rw [this]; abel
    rw [heq]
    have t1 := su2Norm_add_le (su2Cross u (v - a • A₂)) (su2Cross (u - a • A₁) (a • A₂))
    have t2 := (su2Norm_cross_le u (v - a • A₂)).trans
      (mul_le_mul hu hdv (su2Norm_nonneg _) (by positivity))
    have t3 := su2Norm_cross_le (u - a • A₁) (a • A₂)
    rw [su2Norm_smul, abs_of_pos ha0] at t3
    have t3' := t3.trans (mul_le_mul hdu (mul_le_mul_of_nonneg_left hnorm_A₂ ha0.le)
      (mul_nonneg ha0.le (su2Norm_nonneg A₂)) (by positivity))
    linarith
  have hcs_err : ∀ (u v : Fin 3 → ℝ), su2Norm u ≤ K * a → su2Norm v ≤ K * a →
      su2Norm ((Real.cos (su2Norm v) * su2Sinc (su2Norm u) - 1) • u) ≤
        (2 / 3) * K ^ 3 * a ^ 3 := by
    intro u v hu hv
    rw [su2Norm_smul]
    have hc := abs_cos_mul_sinc_sub_one_le (su2Norm_nonneg u) (su2Norm_nonneg v)
    have hcoeff : |Real.cos (su2Norm v) * su2Sinc (su2Norm u) - 1| ≤ (2 / 3) * (K * a) ^ 2 := by
      nlinarith [su2Norm_nonneg u, su2Norm_nonneg v]
    calc |Real.cos (su2Norm v) * su2Sinc (su2Norm u) - 1| * su2Norm u
        ≤ ((2 / 3) * (K * a) ^ 2) * (K * a) :=
          mul_le_mul hcoeff hu (su2Norm_nonneg u) (by positivity)
      _ = (2 / 3) * K ^ 3 * a ^ 3 := by ring
  have hss_err : ∀ (u v : Fin 3 → ℝ), su2Norm u ≤ K * a → su2Norm v ≤ K * a →
      su2Norm ((su2Sinc (su2Norm u) * su2Sinc (su2Norm v) - 1) • su2Cross u v) ≤
        (1 / 12) * K ^ 4 * a ^ 3 := by
    intro u v hu hv
    rw [su2Norm_smul]
    have hc := abs_sinc_mul_sinc_sub_one_le (su2Norm_nonneg u) (su2Norm_nonneg v)
    have hcoeff : |su2Sinc (su2Norm u) * su2Sinc (su2Norm v) - 1| ≤ (1 / 3) * (K * a) ^ 2 := by
      nlinarith [su2Norm_nonneg u, su2Norm_nonneg v]
    have hcr : su2Norm (su2Cross u v) ≤ (K * a) ^ 2 := by
      calc su2Norm (su2Cross u v) ≤ su2Norm u * su2Norm v := su2Norm_cross_le u v
        _ ≤ (K * a) * (K * a) := mul_le_mul hu hv (su2Norm_nonneg v) (by positivity)
        _ = (K * a) ^ 2 := by ring
    calc |su2Sinc (su2Norm u) * su2Sinc (su2Norm v) - 1| * su2Norm (su2Cross u v)
        ≤ ((1 / 3) * (K * a) ^ 2) * (K * a) ^ 2 :=
          mul_le_mul hcoeff hcr (su2Norm_nonneg _) (by positivity)
      _ = (1 / 3) * K ^ 4 * a ^ 4 := by ring
      _ ≤ (1 / 12) * K ^ 4 * a ^ 3 := by
          have : (1 / 3) * K ^ 4 * a ^ 4 = ((1 / 3) * K ^ 4 * a ^ 3) * a := by ring
          rw [this]
          nlinarith [mul_nonneg (pow_nonneg hK 4) (pow_nonneg ha0.le 3)]
  have hE : su2Norm (plaqVecDiff a₁ a₂ a₃ a₄ - (a ^ 2) • (F_abel + (2 : ℝ) • su2Cross A₁ A₂)) ≤
      (K + (8 / 3) * K ^ 3 + 2 * (K ^ 2 + K * M) + (1 / 6) * K ^ 4) * a ^ 3 := by
    set t1 := (Real.cos (su2Norm a₂) * su2Sinc (su2Norm a₁) - 1) • a₁
    set t2 := (Real.cos (su2Norm a₁) * su2Sinc (su2Norm a₂) - 1) • a₂
    set t3 := (Real.cos (su2Norm a₄) * su2Sinc (su2Norm a₃) - 1) • a₃
    set t4 := (Real.cos (su2Norm a₃) * su2Sinc (su2Norm a₄) - 1) • a₄
    set s12 := (su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) - 1) • su2Cross a₁ a₂
    set s34 := (su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) - 1) • su2Cross a₃ a₄
    set x12 := su2Cross a₁ a₂ - (a ^ 2) • su2Cross A₁ A₂
    set x34 := su2Cross a₃ a₄ - (a ^ 2) • su2Cross A₁ A₂
    have hE_eq : plaqVecDiff a₁ a₂ a₃ a₄ - (a ^ 2) • (F_abel + (2 : ℝ) • su2Cross A₁ A₂) =
        ((a ^ 3) • R_F + ((t1 + t2) - (t3 + t4))) + ((s12 + s34) + (x12 + x34)) := by
      rw [plaqVecDiff_exact]
      funext i
      have hci := congrFun hcurv i
      simp only [plaqLinCurv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hci
      simp only [t1, t2, t3, t4, s12, s34, x12, x34, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      linarith
    rw [hE_eq]
    have hRF : su2Norm ((a ^ 3) • R_F) ≤ K * a ^ 3 := by
      rw [su2Norm_smul, abs_of_pos (pow_pos ha0 3)]
      calc a ^ 3 * su2Norm R_F ≤ a ^ 3 * K := mul_le_mul_of_nonneg_left hnorm_R (by positivity)
        _ = K * a ^ 3 := mul_comm _ _
    have tr1 := su2Norm_add_le ((a ^ 3) • R_F + ((t1 + t2) - (t3 + t4))) ((s12 + s34) + (x12 + x34))
    have tr2 := su2Norm_add_le ((a ^ 3) • R_F) ((t1 + t2) - (t3 + t4))
    have tr3 := su2Norm_sub_le (t1 + t2) (t3 + t4)
    have tr4 := su2Norm_add_le t1 t2
    have tr5 := su2Norm_add_le t3 t4
    have tr6 := su2Norm_add_le (s12 + s34) (x12 + x34)
    have tr7 := su2Norm_add_le s12 s34
    have tr8 := su2Norm_add_le x12 x34
    linarith [hcs_err a₁ a₂ hnorm_a₁ hnorm_a₂, hcs_err a₂ a₁ hnorm_a₂ hnorm_a₁,
      hcs_err a₃ a₄ hnorm_a₃ hnorm_a₄, hcs_err a₄ a₃ hnorm_a₄ hnorm_a₃,
      hss_err a₁ a₂ hnorm_a₁ hnorm_a₂, hss_err a₃ a₄ hnorm_a₃ hnorm_a₄,
      hcross_err a₁ a₂ hnorm_a₁ hdiff₁ hdiff₂, hcross_err a₃ a₄ hnorm_a₃ hdiff₃ hdiff₄]
  have hF : su2Norm (F_abel + (2 : ℝ) • su2Cross A₁ A₂) ≤ M + 2 * M ^ 2 := by
    have t1 := su2Norm_add_le F_abel ((2 : ℝ) • su2Cross A₁ A₂)
    rw [su2Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t1
    have t2 := su2Norm_cross_le A₁ A₂
    nlinarith [su2Norm_nonneg A₁, su2Norm_nonneg A₂]
  exact symanzik_from_split ha0 ha1 (by positivity) (by positivity) (by positivity) hF hS hE

/-- **Theorem 3A (Smooth Link Scaling `a_i = a • A_i + a² • B_i` — `O(a)` Symanzik Convergence):**
Matches smooth gauge fields `A_μ(x) + A_ν(x + a e_μ) - A_μ(x + a e_ν) - A_ν(x) = a (∂_μ A_ν - ∂_ν A_μ) + O(a²)`
with `A₃ - A₁ = O(a)`, `A₄ - A₂ = O(a)`, and `B₁ + B₂ - B₃ - B₄ = O(a)`. -/
theorem wilson_symanzik_a_error
    (a M : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (hM : 0 ≤ M)
    (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ F_abel R_F : Fin 3 → ℝ)
    (hA₁ : su2Norm A₁ ≤ M) (hA₂ : su2Norm A₂ ≤ M)
    (hA₃ : su2Norm A₃ ≤ M) (hA₄ : su2Norm A₄ ≤ M)
    (hB₁ : su2Norm B₁ ≤ M) (hB₂ : su2Norm B₂ ≤ M)
    (hB₃ : su2Norm B₃ ≤ M) (hB₄ : su2Norm B₄ ≤ M)
    (hF : su2Norm F_abel ≤ M) (hR : su2Norm R_F ≤ M)
    (hcurv : plaqLinCurv A₁ A₂ A₃ A₄ = a • F_abel + (a ^ 2) • R_F)
    (hA₃₁ : su2Norm (A₃ - A₁) ≤ M * a) (hA₄₂ : su2Norm (A₄ - A₂) ≤ M * a)
    (hB_curv : su2Norm (plaqLinCurv B₁ B₂ B₃ B₄) ≤ M * a) :
    let a₁ := a • A₁ + (a ^ 2) • B₁
    let a₂ := a • A₂ + (a ^ 2) • B₂
    let a₃ := a • A₃ + (a ^ 2) • B₃
    let a₄ := a • A₄ + (a ^ 2) • B₄
    |a⁻¹ ^ 4 * (1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re) -
      (1 / 2) * su2NormSq (F_abel + (2 : ℝ) • su2Cross A₁ A₂)| ≤
      symanzikGenConst M (2 * M) * a := by
  intro a₁ a₂ a₃ a₄
  have hnorm_lin : ∀ (A B : Fin 3 → ℝ), su2Norm A ≤ M → su2Norm B ≤ M →
      su2Norm (a • A + (a ^ 2) • B) ≤ (2 * M) * a := by
    intro A B hA hB
    have t := su2Norm_add_le (a • A) ((a ^ 2) • B)
    rw [su2Norm_smul, su2Norm_smul, abs_of_pos ha0, abs_of_pos (pow_pos ha0 2)] at t
    have ha2 : a ^ 2 ≤ a := by nlinarith
    calc su2Norm (a • A + (a ^ 2) • B)
        ≤ a * M + a ^ 2 * M := by linarith [mul_le_mul_of_nonneg_left hA ha0.le,
          mul_le_mul_of_nonneg_left hB (sq_nonneg a)]
      _ ≤ a * M + a * M := add_le_add_right (mul_le_mul_of_nonneg_right ha2 hM) _
      _ = (2 * M) * a := by ring
  have hd1 : su2Norm (a₁ - a • A₁) ≤ (2 * M) * a ^ 2 := by
    have : a₁ - a • A₁ = (a ^ 2) • B₁ := by simp [a₁]
    rw [this, su2Norm_smul, abs_of_pos (pow_pos ha0 2)]; nlinarith
  have hd2 : su2Norm (a₂ - a • A₂) ≤ (2 * M) * a ^ 2 := by
    have : a₂ - a • A₂ = (a ^ 2) • B₂ := by simp [a₂]
    rw [this, su2Norm_smul, abs_of_pos (pow_pos ha0 2)]; nlinarith
  have hd3 : su2Norm (a₃ - a • A₁) ≤ (2 * M) * a ^ 2 := by
    have : a₃ - a • A₁ = a • (A₃ - A₁) + (a ^ 2) • B₃ := by
      simp only [a₃, smul_sub]; abel
    rw [this]
    have t := su2Norm_add_le (a • (A₃ - A₁)) ((a ^ 2) • B₃)
    rw [su2Norm_smul, su2Norm_smul, abs_of_pos ha0, abs_of_pos (pow_pos ha0 2)] at t
    nlinarith
  have hd4 : su2Norm (a₄ - a • A₂) ≤ (2 * M) * a ^ 2 := by
    have : a₄ - a • A₂ = a • (A₄ - A₂) + (a ^ 2) • B₄ := by
      simp only [a₄, smul_sub]; abel
    rw [this]
    have t := su2Norm_add_le (a • (A₄ - A₂)) ((a ^ 2) • B₄)
    rw [su2Norm_smul, su2Norm_smul, abs_of_pos ha0, abs_of_pos (pow_pos ha0 2)] at t
    nlinarith
  set R_tot := R_F + a⁻¹ • plaqLinCurv B₁ B₂ B₃ B₄
  have hcurv_a : plaqLinCurv a₁ a₂ a₃ a₄ = (a ^ 2) • F_abel + (a ^ 3) • R_tot := by
    have hlin : plaqLinCurv a₁ a₂ a₃ a₄ =
        a • plaqLinCurv A₁ A₂ A₃ A₄ + (a ^ 2) • plaqLinCurv B₁ B₂ B₃ B₄ := by
      funext i
      simp only [a₁, a₂, a₃, a₄, plaqLinCurv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin, hcurv]
    funext i
    simp only [R_tot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hR_tot : su2Norm R_tot ≤ 2 * M := by
    have t := su2Norm_add_le R_F (a⁻¹ • plaqLinCurv B₁ B₂ B₃ B₄)
    rw [su2Norm_smul, abs_of_pos (inv_pos.mpr ha0)] at t
    have hinv : a⁻¹ * su2Norm (plaqLinCurv B₁ B₂ B₃ B₄) ≤ M := by
      calc a⁻¹ * su2Norm (plaqLinCurv B₁ B₂ B₃ B₄)
          ≤ a⁻¹ * (M * a) := mul_le_mul_of_nonneg_left hB_curv (inv_nonneg.mpr ha0.le)
        _ = M := by field_simp
    linarith
  exact wilson_symanzik_a_error_gen a M (2 * M) ha0 ha1 hM (by positivity)
    a₁ a₂ a₃ a₄ A₁ A₂ F_abel R_tot
    (hnorm_lin A₁ B₁ hA₁ hB₁) (hnorm_lin A₂ B₂ hA₂ hB₂)
    (hnorm_lin A₃ B₃ hA₃ hB₃) (hnorm_lin A₄ B₄ hA₄ hB₄)
    hA₁ hA₂ hF hR_tot hd1 hd2 hd3 hd4 hcurv_a

/-- **Theorem 3A' (Taylor-Expanded Corner Link Scaling `O(a)` Symanzik Convergence):**
For `a₁ = a A_μ + a² B₁`, `a₂ = a A_ν + a² B₂`, `a₃ = a A_μ + a² B₃`, `a₄ = a A_ν + a² B₄`
with `F_abel = B₁ + B₂ - B₃ - B₄` (e.g. `B₁ = 0, B₂ = ∂_μ A_ν, B₃ = ∂_ν A_μ, B₄ = 0`). -/
theorem wilson_symanzik_a_error_taylor
    (a M : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (hM : 0 ≤ M)
    (A_μ A_ν B₁ B₂ B₃ B₄ : Fin 3 → ℝ)
    (hAμ : su2Norm A_μ ≤ M) (hAν : su2Norm A_ν ≤ M)
    (hB₁ : su2Norm B₁ ≤ M) (hB₂ : su2Norm B₂ ≤ M)
    (hB₃ : su2Norm B₃ ≤ M) (hB₄ : su2Norm B₄ ≤ M) :
    let a₁ := a • A_μ + (a ^ 2) • B₁
    let a₂ := a • A_ν + (a ^ 2) • B₂
    let a₃ := a • A_μ + (a ^ 2) • B₃
    let a₄ := a • A_ν + (a ^ 2) • B₄
    let F_abel := plaqLinCurv B₁ B₂ B₃ B₄
    |a⁻¹ ^ 4 * (1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re) -
      (1 / 2) * su2NormSq (F_abel + (2 : ℝ) • su2Cross A_μ A_ν)| ≤
      symanzikGenConst (4 * M) (2 * M) * a := by
  intro a₁ a₂ a₃ a₄ F_abel
  have hnorm_lin : ∀ (A B : Fin 3 → ℝ), su2Norm A ≤ M → su2Norm B ≤ M →
      su2Norm (a • A + (a ^ 2) • B) ≤ (2 * M) * a := by
    intro A B hA hB
    have t := su2Norm_add_le (a • A) ((a ^ 2) • B)
    rw [su2Norm_smul, su2Norm_smul, abs_of_pos ha0, abs_of_pos (pow_pos ha0 2)] at t
    have ha2 : a ^ 2 ≤ a := by nlinarith
    calc su2Norm (a • A + (a ^ 2) • B)
        ≤ a * M + a ^ 2 * M := by linarith [mul_le_mul_of_nonneg_left hA ha0.le,
          mul_le_mul_of_nonneg_left hB (sq_nonneg a)]
      _ ≤ a * M + a * M := add_le_add_right (mul_le_mul_of_nonneg_right ha2 hM) _
      _ = (2 * M) * a := by ring
  have hd : ∀ (A B : Fin 3 → ℝ), su2Norm B ≤ M →
      su2Norm ((a • A + (a ^ 2) • B) - a • A) ≤ (2 * M) * a ^ 2 := by
    intro A B hB
    have : (a • A + (a ^ 2) • B) - a • A = (a ^ 2) • B := by abel
    rw [this, su2Norm_smul, abs_of_pos (pow_pos ha0 2)]; nlinarith
  have hF : su2Norm F_abel ≤ 4 * M := by
    change su2Norm (B₁ + B₂ - B₃ - B₄) ≤ 4 * M
    linarith [su2Norm_sub_le (B₁ + B₂ - B₃) B₄, su2Norm_sub_le (B₁ + B₂) B₃, su2Norm_add_le B₁ B₂]
  have hcurv : plaqLinCurv a₁ a₂ a₃ a₄ = (a ^ 2) • F_abel + (a ^ 3) • (0 : Fin 3 → ℝ) := by
    funext i
    simp only [a₁, a₂, a₃, a₄, F_abel, plaqLinCurv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    ring
  exact wilson_symanzik_a_error_gen a (4 * M) (2 * M) ha0 ha1 (by positivity) (by positivity)
    a₁ a₂ a₃ a₄ A_μ A_ν F_abel 0
    (hnorm_lin A_μ B₁ hAμ hB₁) (hnorm_lin A_ν B₂ hAν hB₂)
    (hnorm_lin A_μ B₃ hAμ hB₃) (hnorm_lin A_ν B₄ hAν hB₄)
    (by linarith) (by linarith) hF (by simp; positivity)
    (hd A_μ B₁ hB₁) (hd A_ν B₂ hB₂) (hd A_μ B₃ hB₃) (hd A_ν B₄ hB₄) hcurv

/-- Explicit polynomial constant for the exact `O(a²)` midpoint-sampled Symanzik bound. -/
noncomputable def symanzikConst2 (M : ℝ) : ℝ :=
  let C_S := 24 * M ^ 2 + (8 / 3) * M ^ 4
  let C_F := 4 * M + 2 * M ^ 2
  let C_E := 4 * M + 9 * M ^ 2 + (32 / 3) * M ^ 4 + 2 * ((32 / 15 + M ^ 2 / 60) * M ^ 5 + 40 * M ^ 3)
  (1 / 2) * (C_S ^ 2 + 2 * C_F * C_E + C_E ^ 2 / 16)

/-- Helper lemma: parity cancellation of `(cos(‖v₁‖) sinc(‖w₁‖) - 1) w₁ - (cos(‖v₂‖) sinc(‖w₂‖) - 1) w₂`
to order `O(a⁴)`. -/
private lemma cs_pair_bound {a M : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (hM : 0 ≤ M)
    (w₁ w₂ v₁ v₂ : Fin 3 → ℝ)
    (hw₁ : su2Norm w₁ ≤ 2 * M * a) (hw₂ : su2Norm w₂ ≤ 2 * M * a)
    (hv₁ : su2Norm v₁ ≤ 2 * M * a) (hv₂ : su2Norm v₂ ≤ 2 * M * a)
    (hdw : su2Norm (w₁ - w₂) ≤ 3 * M * a ^ 2) (hdv : su2Norm (v₁ - v₂) ≤ 3 * M * a ^ 2) :
    su2Norm ((Real.cos (su2Norm v₁) * su2Sinc (su2Norm w₁) - 1) • w₁ -
      (Real.cos (su2Norm v₂) * su2Sinc (su2Norm w₂) - 1) • w₂) ≤
      ((32 / 15 + M ^ 2 / 60) * M ^ 5 + 40 * M ^ 3) * a ^ 4 := by
  set T := 2 * M * a
  set f₁ := Real.cos (su2Norm v₁) * su2Sinc (su2Norm w₁) - 1
  set f₂ := Real.cos (su2Norm v₂) * su2Sinc (su2Norm w₂) - 1
  set q₁ := -(su2NormSq v₁ / 2 + su2NormSq w₁ / 6)
  set q₂ := -(su2NormSq v₂ / 2 + su2NormSq w₂ / 6)
  have hT_le : T ≤ M / 2 := by dsimp [T]; nlinarith
  have hT2_le : T ^ 2 ≤ M ^ 2 / 4 := by
    have : T ^ 2 = (4 * M ^ 2) * a ^ 2 := by dsimp [T]; ring
    rw [this]
    have ha2 : a ^ 2 ≤ 1 / 16 := by nlinarith
    calc (4 * M ^ 2) * a ^ 2 ≤ (4 * M ^ 2) * (1 / 16) :=
        mul_le_mul_of_nonneg_left ha2 (by positivity)
      _ = M ^ 2 / 4 := by ring
  have hfq : ∀ (w v : Fin 3 → ℝ), su2Norm w ≤ T → su2Norm v ≤ T →
      |Real.cos (su2Norm v) * su2Sinc (su2Norm w) - 1 -
        (-(su2NormSq v / 2 + su2NormSq w / 6))| ≤
        (2 / 15 + M ^ 2 / 960) * (16 * M ^ 4 * a ^ 4) := by
    intro w v hw hv
    have h := abs_cos_mul_sinc_sub_quad_le (su2Norm_nonneg w) (su2Norm_nonneg v) hw hv
    have heq : Real.cos (su2Norm v) * su2Sinc (su2Norm w) - 1 -
        (-(su2NormSq v / 2 + su2NormSq w / 6)) =
        Real.cos (su2Norm v) * su2Sinc (su2Norm w) -
        (1 - su2Norm v ^ 2 / 2 - su2Norm w ^ 2 / 6) := by
      rw [su2Norm_sq, su2Norm_sq]; ring
    rw [heq]
    have hT4 : T ^ 4 = 16 * M ^ 4 * a ^ 4 := by dsimp [T]; ring
    rw [hT4] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hsplit : f₁ • w₁ - f₂ • w₂ =
      ((f₁ - q₁) • w₁ - (f₂ - q₂) • w₂) + ((q₁ - q₂) • w₁ + q₂ • (w₁ - w₂)) := by
    funext i; simp; ring
  rw [hsplit]
  have hb_fq1 : su2Norm ((f₁ - q₁) • w₁) ≤ ((16 / 15 + M ^ 2 / 120) * M ^ 5) * a ^ 4 := by
    rw [su2Norm_smul]
    have hprod := mul_le_mul (hfq w₁ v₁ hw₁ hv₁) (hw₁.trans hT_le) (su2Norm_nonneg w₁) (by positivity)
    linarith
  have hb_fq2 : su2Norm ((f₂ - q₂) • w₂) ≤ ((16 / 15 + M ^ 2 / 120) * M ^ 5) * a ^ 4 := by
    rw [su2Norm_smul]
    have hprod := mul_le_mul (hfq w₂ v₂ hw₂ hv₂) (hw₂.trans hT_le) (su2Norm_nonneg w₂) (by positivity)
    linarith
  have hq_diff : |q₁ - q₂| ≤ 16 * M ^ 2 * a ^ 3 := by
    have heq : q₁ - q₂ = (su2NormSq v₂ - su2NormSq v₁) / 2 +
        (su2NormSq w₂ - su2NormSq w₁) / 6 := by simp [q₁, q₂]; ring
    rw [heq]
    have hdv' : su2Norm (v₂ - v₁) ≤ 3 * M * a ^ 2 := by
      have : v₂ - v₁ = -(v₁ - v₂) := by abel
      rwa [this, su2Norm_neg]
    have hdw' : su2Norm (w₂ - w₁) ≤ 3 * M * a ^ 2 := by
      have : w₂ - w₁ = -(w₁ - w₂) := by abel
      rwa [this, su2Norm_neg]
    have bv := (abs_su2NormSq_sub_le v₂ v₁).trans
      (mul_le_mul hdv' (by linarith : su2Norm v₂ + su2Norm v₁ ≤ 4 * M * a)
        (add_nonneg (su2Norm_nonneg v₂) (su2Norm_nonneg v₁)) (by positivity))
    have bw := (abs_su2NormSq_sub_le w₂ w₁).trans
      (mul_le_mul hdw' (by linarith : su2Norm w₂ + su2Norm w₁ ≤ 4 * M * a)
        (add_nonneg (su2Norm_nonneg w₂) (su2Norm_nonneg w₁)) (by positivity))
    have tri := abs_add_le ((su2NormSq v₂ - su2NormSq v₁) / 2) ((su2NormSq w₂ - su2NormSq w₁) / 6)
    rw [abs_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at tri
    calc |(su2NormSq v₂ - su2NormSq v₁) / 2 + (su2NormSq w₂ - su2NormSq w₁) / 6|
        ≤ (3 * M * a ^ 2 * (4 * M * a)) / 2 + (3 * M * a ^ 2 * (4 * M * a)) / 6 := by linarith
      _ = 8 * M ^ 2 * a ^ 3 := by ring
      _ ≤ 16 * M ^ 2 * a ^ 3 := by nlinarith [mul_nonneg (sq_nonneg M) (pow_nonneg ha0.le 3)]
  have hb_qd : su2Norm ((q₁ - q₂) • w₁) ≤ 32 * M ^ 3 * a ^ 4 := by
    rw [su2Norm_smul]
    have := mul_le_mul hq_diff hw₁ (su2Norm_nonneg w₁) (by positivity)
    linarith
  have hq2_bd : |q₂| ≤ (8 / 3) * M ^ 2 * a ^ 2 := by
    rw [show q₂ = -(su2NormSq v₂ / 2 + su2NormSq w₂ / 6) from rfl, abs_neg,
      abs_of_nonneg (by positivity [su2NormSq_nonneg v₂, su2NormSq_nonneg w₂])]
    have hv2 : su2NormSq v₂ ≤ T ^ 2 := by
      rw [← su2Norm_sq]; nlinarith [su2Norm_nonneg v₂]
    have hw2 : su2NormSq w₂ ≤ T ^ 2 := by
      rw [← su2Norm_sq]; nlinarith [su2Norm_nonneg w₂]
    have : T ^ 2 = 4 * M ^ 2 * a ^ 2 := by dsimp [T]; ring
    linarith
  have hb_q2 : su2Norm (q₂ • (w₁ - w₂)) ≤ 8 * M ^ 3 * a ^ 4 := by
    rw [su2Norm_smul]
    have := mul_le_mul hq2_bd hdw (su2Norm_nonneg _) (by positivity)
    linarith
  have t1 := su2Norm_add_le ((f₁ - q₁) • w₁ - (f₂ - q₂) • w₂) ((q₁ - q₂) • w₁ + q₂ • (w₁ - w₂))
  have t2 := su2Norm_sub_le ((f₁ - q₁) • w₁) ((f₂ - q₂) • w₂)
  have t3 := su2Norm_add_le ((q₁ - q₂) • w₁) (q₂ • (w₁ - w₂))
  linarith

/-- Helper lemma: parity cancellation of the midpoint cross-product sum
`a₁ × a₂ + a₃ × a₄ - 2 a² (A_μ × A_ν) = O(a⁴)`. -/
private lemma midpoint_cross_pair_bound {a M : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (hM : 0 ≤ M)
    (A_μ A_ν D₁ D₂ C₁ C₂ R₁ R₂ R₃ R₄ : Fin 3 → ℝ)
    (hAμ : su2Norm A_μ ≤ M) (hAν : su2Norm A_ν ≤ M)
    (hD₁ : su2Norm D₁ ≤ M) (hD₂ : su2Norm D₂ ≤ M)
    (hC₁ : su2Norm C₁ ≤ M) (hC₂ : su2Norm C₂ ≤ M)
    (hR₁ : su2Norm R₁ ≤ M) (hR₂ : su2Norm R₂ ≤ M)
    (hR₃ : su2Norm R₃ ≤ M) (hR₄ : su2Norm R₄ ≤ M)
    (hnorm_mid : ∀ (A D C R : Fin 3 → ℝ) (σ : ℝ), |σ| = 1 →
      su2Norm A ≤ M → su2Norm D ≤ M → su2Norm C ≤ M → su2Norm R ≤ M →
      su2Norm (a • A + (σ * a ^ 2) • D + (a ^ 3) • C + (a ^ 4) • R) ≤ 2 * M * a) :
    let a₁ := a • A_μ - (a ^ 2) • D₁ + (a ^ 3) • C₁ + (a ^ 4) • R₁
    let a₂ := a • A_ν + (a ^ 2) • D₂ + (a ^ 3) • C₂ + (a ^ 4) • R₂
    let a₃ := a • A_μ + (a ^ 2) • D₁ + (a ^ 3) • C₁ + (a ^ 4) • R₃
    let a₄ := a • A_ν - (a ^ 2) • D₂ + (a ^ 3) • C₂ + (a ^ 4) • R₄
    su2Norm ((su2Cross a₁ a₂ + su2Cross a₃ a₄) - (2 * a ^ 2) • su2Cross A_μ A_ν) ≤
      9 * M ^ 2 * a ^ 4 := by
  intro a₁ a₂ a₃ a₄
  set u₁ := a • A_μ + (a ^ 3) • C₁
  set u₂ := a • A_ν + (a ^ 3) • C₂
  set p₁ := u₁ - (a ^ 2) • D₁
  set p₂ := u₂ + (a ^ 2) • D₂
  set p₃ := u₁ + (a ^ 2) • D₁
  set p₄ := u₂ - (a ^ 2) • D₂
  have ha1p : a₁ = p₁ + (a ^ 4) • R₁ := by simp [a₁, p₁, u₁]; abel
  have ha2p : a₂ = p₂ + (a ^ 4) • R₂ := by simp [a₂, p₂, u₂]; abel
  have ha3p : a₃ = p₃ + (a ^ 4) • R₃ := by simp [a₃, p₃, u₁]; abel
  have ha4p : a₄ = p₄ + (a ^ 4) • R₄ := by simp [a₄, p₄, u₂]; abel
  have ha₂_bd : su2Norm a₂ ≤ 2 * M * a := by
    have : a₂ = a • A_ν + (1 * a ^ 2) • D₂ + (a ^ 3) • C₂ + (a ^ 4) • R₂ := by
      funext i; simp [a₂]
    rw [this]; exact hnorm_mid A_ν D₂ C₂ R₂ 1 (by norm_num) hAν hD₂ hC₂ hR₂
  have ha₄_bd : su2Norm a₄ ≤ 2 * M * a := by
    have : a₄ = a • A_ν + ((-1) * a ^ 2) • D₂ + (a ^ 3) • C₂ + (a ^ 4) • R₄ := by
      funext i; simp [a₄]; ring
    rw [this]; exact hnorm_mid A_ν D₂ C₂ R₄ (-1) (by norm_num) hAν hD₂ hC₂ hR₄
  have hp1_bd : su2Norm p₁ ≤ 2 * M * a := by
    have : p₁ = a • A_μ + ((-1) * a ^ 2) • D₁ + (a ^ 3) • C₁ + (a ^ 4) • (0 : Fin 3 → ℝ) := by
      funext i; simp [p₁, u₁]; ring
    rw [this]; exact hnorm_mid A_μ D₁ C₁ 0 (-1) (by norm_num) hAμ hD₁ hC₁ (by simp; exact hM)
  have hp3_bd : su2Norm p₃ ≤ 2 * M * a := by
    have : p₃ = a • A_μ + (1 * a ^ 2) • D₁ + (a ^ 3) • C₁ + (a ^ 4) • (0 : Fin 3 → ℝ) := by
      funext i; simp [p₃, u₁]; ring
    rw [this]; exact hnorm_mid A_μ D₁ C₁ 0 1 (by norm_num) hAμ hD₁ hC₁ (by simp; exact hM)
  have hpar : su2Cross p₁ p₂ + su2Cross p₃ p₄ =
      (2 : ℝ) • su2Cross u₁ u₂ - (2 * a ^ 4) • su2Cross D₁ D₂ := by
    funext i; fin_cases i <;> simp [p₁, p₂, p₃, p₄, su2Cross] <;> ring
  have hrem : ∀ (p q R_p R_q : Fin 3 → ℝ),
      su2Norm p ≤ 2 * M * a → su2Norm (q + (a ^ 4) • R_q) ≤ 2 * M * a →
      su2Norm R_p ≤ M → su2Norm R_q ≤ M →
      su2Norm (su2Cross (p + (a ^ 4) • R_p) (q + (a ^ 4) • R_q) - su2Cross p q) ≤
        4 * M ^ 2 * a ^ 5 := by
    intro p q R_p R_q hp hqa hRp hRq
    have hsp : su2Cross (p + (a ^ 4) • R_p) (q + (a ^ 4) • R_q) - su2Cross p q =
        (a ^ 4) • su2Cross R_p (q + (a ^ 4) • R_q) + (a ^ 4) • su2Cross p R_q := by
      rw [su2Cross_add_left, su2Cross_smul_left, su2Cross_add_right, su2Cross_smul_right]; abel
    rw [hsp]
    have t1 := su2Norm_add_le ((a ^ 4) • su2Cross R_p (q + (a ^ 4) • R_q))
      ((a ^ 4) • su2Cross p R_q)
    rw [su2Norm_smul, su2Norm_smul, abs_of_pos (pow_pos ha0 4)] at t1
    have c1 := (su2Norm_cross_le R_p (q + (a ^ 4) • R_q)).trans
      (mul_le_mul hRp hqa (su2Norm_nonneg _) hM)
    have c2 := (su2Norm_cross_le p R_q).trans
      (mul_le_mul hp hRq (su2Norm_nonneg _) (by positivity))
    have hc1' := mul_le_mul_of_nonneg_left c1 (pow_nonneg ha0.le 4)
    have hc2' := mul_le_mul_of_nonneg_left c2 (pow_nonneg ha0.le 4)
    linarith
  have hr12 := hrem p₁ p₂ R₁ R₂ hp1_bd (by rwa [← ha2p]) hR₁ hR₂
  have hr34 := hrem p₃ p₄ R₃ R₄ hp3_bd (by rwa [← ha4p]) hR₃ hR₄
  have huc_bd : su2Norm (su2Cross u₁ u₂ - (a ^ 2) • su2Cross A_μ A_ν) ≤
      (2 * M ^ 2 + M ^ 2 / 16) * a ^ 4 := by
    have hu_cross : su2Cross u₁ u₂ - (a ^ 2) • su2Cross A_μ A_ν =
        (a ^ 4) • (su2Cross A_μ C₂ + su2Cross C₁ A_ν) + (a ^ 6) • su2Cross C₁ C₂ := by
      funext i; fin_cases i <;> simp [u₁, u₂, su2Cross] <;> ring
    rw [hu_cross]
    have t1 := su2Norm_add_le ((a ^ 4) • (su2Cross A_μ C₂ + su2Cross C₁ A_ν))
      ((a ^ 6) • su2Cross C₁ C₂)
    rw [su2Norm_smul, su2Norm_smul, abs_of_pos (pow_pos ha0 4),
      abs_of_pos (pow_pos ha0 6)] at t1
    have t2 := su2Norm_add_le (su2Cross A_μ C₂) (su2Cross C₁ A_ν)
    have c1 := (su2Norm_cross_le A_μ C₂).trans (mul_le_mul hAμ hC₂ (su2Norm_nonneg _) hM)
    have c2 := (su2Norm_cross_le C₁ A_ν).trans (mul_le_mul hC₁ hAν (su2Norm_nonneg _) hM)
    have c3 := (su2Norm_cross_le C₁ C₂).trans (mul_le_mul hC₁ hC₂ (su2Norm_nonneg _) hM)
    have hc12 : a ^ 4 * su2Norm (su2Cross A_μ C₂ + su2Cross C₁ A_ν) ≤ 2 * M ^ 2 * a ^ 4 := by
      have := mul_le_mul_of_nonneg_left (t2.trans (by linarith : _ ≤ 2 * M ^ 2)) (pow_nonneg ha0.le 4)
      linarith
    have ha2 : a ^ 2 ≤ 1 / 16 := by nlinarith
    have hc3' : a ^ 6 * su2Norm (su2Cross C₁ C₂) ≤ (M ^ 2 / 16) * a ^ 4 := by
      calc a ^ 6 * su2Norm (su2Cross C₁ C₂)
          ≤ a ^ 6 * (M * M) := mul_le_mul_of_nonneg_left c3 (by positivity)
        _ = (M ^ 2 * a ^ 4) * a ^ 2 := by ring
        _ ≤ (M ^ 2 * a ^ 4) * (1 / 16) := mul_le_mul_of_nonneg_left ha2 (by positivity)
        _ = (M ^ 2 / 16) * a ^ 4 := by ring
    linarith
  have hsplit : (su2Cross a₁ a₂ + su2Cross a₃ a₄) - (2 * a ^ 2) • su2Cross A_μ A_ν =
      ((su2Cross a₁ a₂ - su2Cross p₁ p₂) + (su2Cross a₃ a₄ - su2Cross p₃ p₄)) +
      ((2 : ℝ) • (su2Cross u₁ u₂ - (a ^ 2) • su2Cross A_μ A_ν) -
        (2 * a ^ 4) • su2Cross D₁ D₂) := by
    have hsub : (su2Cross a₁ a₂ + su2Cross a₃ a₄) - (2 * a ^ 2) • su2Cross A_μ A_ν =
        ((su2Cross a₁ a₂ - su2Cross p₁ p₂) + (su2Cross a₃ a₄ - su2Cross p₃ p₄)) +
        ((su2Cross p₁ p₂ + su2Cross p₃ p₄) - (2 * a ^ 2) • su2Cross A_μ A_ν) := by abel
    rw [hsub, hpar]
    congr 1; funext i; simp; ring
  rw [hsplit, ha1p, ha2p, ha3p, ha4p]
  have ht_main := su2Norm_add_le
    ((su2Cross (p₁ + (a ^ 4) • R₁) (p₂ + (a ^ 4) • R₂) - su2Cross p₁ p₂) +
      (su2Cross (p₃ + (a ^ 4) • R₃) (p₄ + (a ^ 4) • R₄) - su2Cross p₃ p₄))
    ((2 : ℝ) • (su2Cross u₁ u₂ - (a ^ 2) • su2Cross A_μ A_ν) - (2 * a ^ 4) • su2Cross D₁ D₂)
  have ht_rem := su2Norm_add_le
    (su2Cross (p₁ + (a ^ 4) • R₁) (p₂ + (a ^ 4) • R₂) - su2Cross p₁ p₂)
    (su2Cross (p₃ + (a ^ 4) • R₃) (p₄ + (a ^ 4) • R₄) - su2Cross p₃ p₄)
  have ht_par := su2Norm_sub_le
    ((2 : ℝ) • (su2Cross u₁ u₂ - (a ^ 2) • su2Cross A_μ A_ν))
    ((2 * a ^ 4) • su2Cross D₁ D₂)
  rw [su2Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    su2Norm_smul, abs_of_pos (by positivity : 0 < 2 * a ^ 4)] at ht_par
  have hD12 := (su2Norm_cross_le D₁ D₂).trans (mul_le_mul hD₁ hD₂ (su2Norm_nonneg _) hM)
  have hD12' : 2 * a ^ 4 * su2Norm (su2Cross D₁ D₂) ≤ 2 * M ^ 2 * a ^ 4 := by
    have := mul_le_mul_of_nonneg_left hD12 (by positivity : 0 ≤ 2 * a ^ 4)
    linarith
  have hrem_a4 : 8 * M ^ 2 * a ^ 5 ≤ 2 * M ^ 2 * a ^ 4 := by
    have : 8 * M ^ 2 * a ^ 5 = (8 * M ^ 2 * a ^ 4) * a := by ring
    rw [this]; nlinarith [mul_nonneg (sq_nonneg M) (pow_nonneg ha0.le 4)]
  linarith [mul_nonneg (sq_nonneg M) (pow_nonneg ha0.le 4)]

lemma symanzikConst2_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ symanzikConst2 M := by
  unfold symanzikConst2
  positivity

/-- **Theorem 3B (Exact `O(a²)` Midpoint-Sampled Non-Abelian Symanzik Convergence):**
For a parity-symmetric midpoint-sampled plaquette:
- `a₁ = a • A_μ - a² • D₁ + a³ • C₁ + a⁴ • R₁` (`A_μ(x₀ - (a/2) e_ν)`)
- `a₂ = a • A_ν + a² • D₂ + a³ • C₂ + a⁴ • R₂` (`A_ν(x₀ + (a/2) e_μ)`)
- `a₃ = a • A_μ + a² • D₁ + a³ • C₁ + a⁴ • R₃` (`A_μ(x₀ + (a/2) e_ν)`)
- `a₄ = a • A_ν - a² • D₂ + a³ • C₂ + a⁴ • R₄` (`A_ν(x₀ - (a/2) e_μ)`)
every single `O(a³)` curvature, cross-product, and cubic cosine/sinc error cancels identically,
giving the exact **`O(a²)`** continuum convergence rate for the bare Wilson plaquette action:
`|a⁻¹⁴ (1 - Re(U₁ U₂ U₃⁻¹ U₄⁻¹)) - (1 / 2) ‖2 (D₂ - D₁) + 2 (A_μ × A_ν)‖²| ≤ symanzikConst2 M * a²`. -/
theorem wilson_symanzik_a_sq_error
    (a M : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (hM : 0 ≤ M)
    (A_μ A_ν D₁ D₂ C₁ C₂ R₁ R₂ R₃ R₄ : Fin 3 → ℝ)
    (hAμ : su2Norm A_μ ≤ M) (hAν : su2Norm A_ν ≤ M)
    (hD₁ : su2Norm D₁ ≤ M) (hD₂ : su2Norm D₂ ≤ M)
    (hC₁ : su2Norm C₁ ≤ M) (hC₂ : su2Norm C₂ ≤ M)
    (hR₁ : su2Norm R₁ ≤ M) (hR₂ : su2Norm R₂ ≤ M)
    (hR₃ : su2Norm R₃ ≤ M) (hR₄ : su2Norm R₄ ≤ M) :
    let a₁ := a • A_μ - (a ^ 2) • D₁ + (a ^ 3) • C₁ + (a ^ 4) • R₁
    let a₂ := a • A_ν + (a ^ 2) • D₂ + (a ^ 3) • C₂ + (a ^ 4) • R₂
    let a₃ := a • A_μ + (a ^ 2) • D₁ + (a ^ 3) • C₁ + (a ^ 4) • R₃
    let a₄ := a • A_ν - (a ^ 2) • D₂ + (a ^ 3) • C₂ + (a ^ 4) • R₄
    let F_cont := (2 : ℝ) • (D₂ - D₁) + (2 : ℝ) • su2Cross A_μ A_ν
    |a⁻¹ ^ 4 * (1 - (expSU2 a₁ * expSU2 a₂ * (expSU2 a₃)⁻¹ * (expSU2 a₄)⁻¹).1.re) -
      (1 / 2) * su2NormSq F_cont| ≤
      symanzikConst2 M * a ^ 2 := by
  intro a₁ a₂ a₃ a₄ F_cont
  -- 1. Link norm bounds: `su2Norm a_i ≤ 2 * M * a`
  have hnorm_mid : ∀ (A D C R : Fin 3 → ℝ) (σ : ℝ), |σ| = 1 →
      su2Norm A ≤ M → su2Norm D ≤ M → su2Norm C ≤ M → su2Norm R ≤ M →
      su2Norm (a • A + (σ * a ^ 2) • D + (a ^ 3) • C + (a ^ 4) • R) ≤ 2 * M * a := by
    intro A D C R σ hσ hA hD hC hR
    have t1 := su2Norm_add_le (a • A + (σ * a ^ 2) • D + (a ^ 3) • C) ((a ^ 4) • R)
    have t2 := su2Norm_add_le (a • A + (σ * a ^ 2) • D) ((a ^ 3) • C)
    have t3 := su2Norm_add_le (a • A) ((σ * a ^ 2) • D)
    rw [su2Norm_smul, abs_of_pos ha0] at t3
    rw [su2Norm_smul, abs_mul, hσ, one_mul, abs_of_pos (pow_pos ha0 2)] at t3
    rw [su2Norm_smul, abs_of_pos (pow_pos ha0 3)] at t2
    rw [su2Norm_smul, abs_of_pos (pow_pos ha0 4)] at t1
    have hsum : a + a ^ 2 + a ^ 3 + a ^ 4 ≤ 2 * a := by
      have ha2 : a ^ 2 ≤ a / 4 := by nlinarith
      have ha3 : a ^ 3 ≤ a / 16 := by
        calc a ^ 3 = a ^ 2 * a := by ring
          _ ≤ (a / 4) * (1 / 4) := mul_le_mul ha2 ha1 ha0.le (by positivity)
          _ = a / 16 := by ring
      have ha4 : a ^ 4 ≤ a / 64 := by
        calc a ^ 4 = a ^ 3 * a := by ring
          _ ≤ (a / 16) * (1 / 4) := mul_le_mul ha3 ha1 ha0.le (by positivity)
          _ = a / 64 := by ring
      linarith
    have h1 := mul_le_mul_of_nonneg_left hA ha0.le
    have h2 := mul_le_mul_of_nonneg_left hD (sq_nonneg a)
    have h3 := mul_le_mul_of_nonneg_left hC (pow_nonneg ha0.le 3)
    have h4 := mul_le_mul_of_nonneg_left hR (pow_nonneg ha0.le 4)
    have hm := mul_le_mul_of_nonneg_right hsum hM
    linarith
  have ha₁_bd : su2Norm a₁ ≤ 2 * M * a := by
    have : a₁ = a • A_μ + ((-1) * a ^ 2) • D₁ + (a ^ 3) • C₁ + (a ^ 4) • R₁ := by
      funext i; simp [a₁]; ring
    rw [this]; exact hnorm_mid A_μ D₁ C₁ R₁ (-1) (by norm_num) hAμ hD₁ hC₁ hR₁
  have ha₂_bd : su2Norm a₂ ≤ 2 * M * a := by
    have : a₂ = a • A_ν + (1 * a ^ 2) • D₂ + (a ^ 3) • C₂ + (a ^ 4) • R₂ := by
      funext i; simp [a₂]
    rw [this]; exact hnorm_mid A_ν D₂ C₂ R₂ 1 (by norm_num) hAν hD₂ hC₂ hR₂
  have ha₃_bd : su2Norm a₃ ≤ 2 * M * a := by
    have : a₃ = a • A_μ + (1 * a ^ 2) • D₁ + (a ^ 3) • C₁ + (a ^ 4) • R₃ := by
      funext i; simp [a₃]
    rw [this]; exact hnorm_mid A_μ D₁ C₁ R₃ 1 (by norm_num) hAμ hD₁ hC₁ hR₃
  have ha₄_bd : su2Norm a₄ ≤ 2 * M * a := by
    have : a₄ = a • A_ν + ((-1) * a ^ 2) • D₂ + (a ^ 3) • C₂ + (a ^ 4) • R₄ := by
      funext i; simp [a₄]; ring
    rw [this]; exact hnorm_mid A_ν D₂ C₂ R₄ (-1) (by norm_num) hAν hD₂ hC₂ hR₄
  -- 2. Paired differences: `su2Norm (a₁ - a₃), su2Norm (a₂ - a₄) ≤ 3 * M * a ^ 2`
  have hd13 : su2Norm (a₁ - a₃) ≤ 3 * M * a ^ 2 := by
    have heq : a₁ - a₃ = (-2 * a ^ 2) • D₁ + (a ^ 4) • (R₁ - R₃) := by
      funext i; simp [a₁, a₃]; ring
    rw [heq]
    have t1 := su2Norm_add_le ((-2 * a ^ 2) • D₁) ((a ^ 4) • (R₁ - R₃))
    rw [su2Norm_smul, su2Norm_smul, abs_of_neg (by nlinarith : -2 * a ^ 2 < 0),
      abs_of_pos (pow_pos ha0 4)] at t1
    have hR13 : su2Norm (R₁ - R₃) ≤ 2 * M := by linarith [su2Norm_sub_le R₁ R₃]
    have hD1' := mul_le_mul_of_nonneg_left hD₁ (by positivity : 0 ≤ 2 * a ^ 2)
    have hR13' := mul_le_mul_of_nonneg_left hR13 (pow_nonneg ha0.le 4)
    have ha2 : a ^ 2 ≤ 1 / 16 := by nlinarith
    have hfin : 2 * M * a ^ 4 ≤ M * a ^ 2 := by
      calc 2 * M * a ^ 4 = (2 * M * a ^ 2) * a ^ 2 := by ring
        _ ≤ (2 * M * a ^ 2) * (1 / 16) := mul_le_mul_of_nonneg_left ha2 (by positivity)
        _ ≤ M * a ^ 2 := by nlinarith [mul_nonneg hM (sq_nonneg a)]
    linarith
  have hd24 : su2Norm (a₂ - a₄) ≤ 3 * M * a ^ 2 := by
    have heq : a₂ - a₄ = (2 * a ^ 2) • D₂ + (a ^ 4) • (R₂ - R₄) := by
      funext i; simp [a₂, a₄]; ring
    rw [heq]
    have t1 := su2Norm_add_le ((2 * a ^ 2) • D₂) ((a ^ 4) • (R₂ - R₄))
    rw [su2Norm_smul, su2Norm_smul, abs_of_pos (by nlinarith : 0 < 2 * a ^ 2),
      abs_of_pos (pow_pos ha0 4)] at t1
    have hR24 : su2Norm (R₂ - R₄) ≤ 2 * M := by linarith [su2Norm_sub_le R₂ R₄]
    have hD2' := mul_le_mul_of_nonneg_left hD₂ (by positivity : 0 ≤ 2 * a ^ 2)
    have hR24' := mul_le_mul_of_nonneg_left hR24 (pow_nonneg ha0.le 4)
    have ha2 : a ^ 2 ≤ 1 / 16 := by nlinarith
    have hfin : 2 * M * a ^ 4 ≤ M * a ^ 2 := by
      calc 2 * M * a ^ 4 = (2 * M * a ^ 2) * a ^ 2 := by ring
        _ ≤ (2 * M * a ^ 2) * (1 / 16) := mul_le_mul_of_nonneg_left ha2 (by positivity)
        _ ≤ M * a ^ 2 := by nlinarith [mul_nonneg hM (sq_nonneg a)]
    linarith
  -- 3. Scalar difference `|plaqScalarDiff| ≤ C_S * a ^ 3` (so `S² ≤ C_S² * a⁶`!)
  set C_S := 24 * M ^ 2 + (8 / 3) * M ^ 4
  have hS : |plaqScalarDiff a₁ a₂ a₃ a₄| ≤ C_S * a ^ 3 := by
    have h := abs_plaqScalarDiff_diff_le (r := 2 * M * a) (d := 3 * M * a ^ 2)
      (by positivity) (by positivity) ha₁_bd ha₂_bd ha₃_bd ha₄_bd hd13 hd24
    have h4 : (2 / 3) * (2 * M * a) ^ 4 ≤ (8 / 3) * M ^ 4 * a ^ 3 := by
      have : (2 / 3) * (2 * M * a) ^ 4 = ((32 / 3) * M ^ 4 * a ^ 3) * a := by ring
      rw [this]
      nlinarith [mul_nonneg (pow_nonneg hM 4) (pow_nonneg ha0.le 3)]
    have hCS_eq : 4 * (2 * M * a) * (3 * M * a ^ 2) + (8 / 3) * M ^ 4 * a ^ 3 = C_S * a ^ 3 := by
      dsimp [C_S]; ring
    linarith
  -- 4. Parity cancellation in the cross-product sum `a₁ × a₂ + a₃ × a₄ - 2 a² (A_μ × A_ν)`
  have hcross_pair := midpoint_cross_pair_bound ha0 ha1 hM A_μ A_ν D₁ D₂ C₁ C₂ R₁ R₂ R₃ R₄
    hAμ hAν hD₁ hD₂ hC₁ hC₂ hR₁ hR₂ hR₃ hR₄ hnorm_mid
  -- 5. Parity cancellation of the cubic trig terms `(c_j s_i - 1) a_i - (c_l s_k - 1) a_k = O(a⁴)`
  have hp13_bd := cs_pair_bound ha0 ha1 hM a₁ a₃ a₂ a₄ ha₁_bd ha₃_bd ha₂_bd ha₄_bd hd13 hd24
  have hp24_bd := cs_pair_bound ha0 ha1 hM a₂ a₄ a₁ a₃ ha₂_bd ha₄_bd ha₁_bd ha₃_bd hd24 hd13
  -- 6. Sinc-product cross-term remainder `(s_i s_j - 1) (a_i × a_j) = O(a⁴)`
  have hss_bd : ∀ (u v : Fin 3 → ℝ), su2Norm u ≤ 2 * M * a → su2Norm v ≤ 2 * M * a →
      su2Norm ((su2Sinc (su2Norm u) * su2Sinc (su2Norm v) - 1) • su2Cross u v) ≤
        (16 / 3) * M ^ 4 * a ^ 4 := by
    intro u v hu hv
    rw [su2Norm_smul]
    have hs := abs_sinc_mul_sinc_sub_one_le (su2Norm_nonneg u) (su2Norm_nonneg v)
    have hcoeff : |su2Sinc (su2Norm u) * su2Sinc (su2Norm v) - 1| ≤ (1 / 3) * (2 * M * a) ^ 2 := by
      nlinarith [su2Norm_nonneg u, su2Norm_nonneg v]
    have hcr : su2Norm (su2Cross u v) ≤ (2 * M * a) ^ 2 := by
      calc su2Norm (su2Cross u v) ≤ su2Norm u * su2Norm v := su2Norm_cross_le u v
        _ ≤ (2 * M * a) * (2 * M * a) := mul_le_mul hu hv (su2Norm_nonneg v) (by positivity)
        _ = (2 * M * a) ^ 2 := by ring
    calc |su2Sinc (su2Norm u) * su2Sinc (su2Norm v) - 1| * su2Norm (su2Cross u v)
        ≤ ((1 / 3) * (2 * M * a) ^ 2) * (2 * M * a) ^ 2 :=
          mul_le_mul hcoeff hcr (su2Norm_nonneg _) (by positivity)
      _ = (16 / 3) * M ^ 4 * a ^ 4 := by ring
  -- 7. Assemble `su2Norm (plaqVecDiff - a² • F_cont) ≤ C_E * a⁴`
  set C_E := 4 * M + 9 * M ^ 2 + (32 / 3) * M ^ 4 + 2 * ((32 / 15 + M ^ 2 / 60) * M ^ 5 + 40 * M ^ 3)
  have hE : su2Norm (plaqVecDiff a₁ a₂ a₃ a₄ - (a ^ 2) • F_cont) ≤ C_E * a ^ 4 := by
    set R_sum := (a ^ 4) • (R₁ + R₂ - R₃ - R₄)
    set p13 := (Real.cos (su2Norm a₂) * su2Sinc (su2Norm a₁) - 1) • a₁ -
      (Real.cos (su2Norm a₄) * su2Sinc (su2Norm a₃) - 1) • a₃
    set p24 := (Real.cos (su2Norm a₁) * su2Sinc (su2Norm a₂) - 1) • a₂ -
      (Real.cos (su2Norm a₃) * su2Sinc (su2Norm a₄) - 1) • a₄
    set s12 := (su2Sinc (su2Norm a₁) * su2Sinc (su2Norm a₂) - 1) • su2Cross a₁ a₂
    set s34 := (su2Sinc (su2Norm a₃) * su2Sinc (su2Norm a₄) - 1) • su2Cross a₃ a₄
    set x_sum := (su2Cross a₁ a₂ + su2Cross a₃ a₄) - (2 * a ^ 2) • su2Cross A_μ A_ν
    have hE_eq : plaqVecDiff a₁ a₂ a₃ a₄ - (a ^ 2) • F_cont =
        (R_sum + (p13 + p24)) + ((s12 + s34) + x_sum) := by
      rw [plaqVecDiff_exact]
      funext i
      simp only [a₁, a₂, a₃, a₄, F_cont, R_sum, p13, p24, s12, s34, x_sum,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hE_eq]
    have hR_bd : su2Norm R_sum ≤ 4 * M * a ^ 4 := by
      rw [show R_sum = (a ^ 4) • (R₁ + R₂ - R₃ - R₄) from rfl,
        su2Norm_smul, abs_of_pos (pow_pos ha0 4)]
      have hRn : su2Norm (R₁ + R₂ - R₃ - R₄) ≤ 4 * M := by
        linarith [su2Norm_sub_le (R₁ + R₂ - R₃) R₄, su2Norm_sub_le (R₁ + R₂) R₃,
          su2Norm_add_le R₁ R₂]
      calc a ^ 4 * su2Norm (R₁ + R₂ - R₃ - R₄)
          ≤ a ^ 4 * (4 * M) := mul_le_mul_of_nonneg_left hRn (pow_nonneg ha0.le 4)
        _ = 4 * M * a ^ 4 := by ring
    have hs12_bd := hss_bd a₁ a₂ ha₁_bd ha₂_bd
    have hs34_bd := hss_bd a₃ a₄ ha₃_bd ha₄_bd
    have t1 := su2Norm_add_le (R_sum + (p13 + p24)) ((s12 + s34) + x_sum)
    have t2 := su2Norm_add_le R_sum (p13 + p24)
    have t3 := su2Norm_add_le p13 p24
    have t4 := su2Norm_add_le (s12 + s34) x_sum
    have t5 := su2Norm_add_le s12 s34
    have hcross' : su2Norm x_sum ≤ 9 * M ^ 2 * a ^ 4 := hcross_pair
    have hCE_eq : 4 * M * a ^ 4 + 2 * (((32 / 15 + M ^ 2 / 60) * M ^ 5 + 40 * M ^ 3) * a ^ 4) +
        2 * ((16 / 3) * M ^ 4 * a ^ 4) + 9 * M ^ 2 * a ^ 4 = C_E * a ^ 4 := by
      dsimp [C_E]; ring
    linarith
  have hF : su2Norm F_cont ≤ 4 * M + 2 * M ^ 2 := by
    have t1 := su2Norm_add_le ((2 : ℝ) • (D₂ - D₁)) ((2 : ℝ) • su2Cross A_μ A_ν)
    rw [su2Norm_smul, su2Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t1
    have hD := su2Norm_sub_le D₂ D₁
    have hC := (su2Norm_cross_le A_μ A_ν).trans (mul_le_mul hAμ hAν (su2Norm_nonneg _) hM)
    nlinarith
  exact symanzik_from_split_sq ha0 ha1 (by positivity) (by positivity) (by positivity) hF hS hE

/-- Direct `ClayMillenniumTarget.plaqHolonomy` form of the exact **`O(a²)`** Symanzik
convergence theorem on `faithfulSU2Realization`. -/
theorem plaqHolonomy_symanzik_a_sq_error (L : ℕ) (U : Config4D L SU2Quat) (p : Plaq4D L)
    (a M : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (hM : 0 ≤ M)
    (A_μ A_ν D₁ D₂ C₁ C₂ R₁ R₂ R₃ R₄ : Fin 3 → ℝ)
    (hAμ : su2Norm A_μ ≤ M) (hAν : su2Norm A_ν ≤ M)
    (hD₁ : su2Norm D₁ ≤ M) (hD₂ : su2Norm D₂ ≤ M)
    (hC₁ : su2Norm C₁ ≤ M) (hC₂ : su2Norm C₂ ≤ M)
    (hR₁ : su2Norm R₁ ≤ M) (hR₂ : su2Norm R₂ ≤ M)
    (hR₃ : su2Norm R₃ ≤ M) (hR₄ : su2Norm R₄ ≤ M)
    (hu₁ : U (p.1, p.2.1.1) = expSU2 (a • A_μ - (a ^ 2) • D₁ + (a ^ 3) • C₁ + (a ^ 4) • R₁))
    (hu₂ : U (shiftSite L p.1 p.2.1.1, p.2.1.2) =
      expSU2 (a • A_ν + (a ^ 2) • D₂ + (a ^ 3) • C₂ + (a ^ 4) • R₂))
    (hu₃ : U (shiftSite L p.1 p.2.1.2, p.2.1.1) =
      expSU2 (a • A_μ + (a ^ 2) • D₁ + (a ^ 3) • C₁ + (a ^ 4) • R₃))
    (hu₄ : U (p.1, p.2.1.2) = expSU2 (a • A_ν - (a ^ 2) • D₂ + (a ^ 3) • C₂ + (a ^ 4) • R₄)) :
    |a⁻¹ ^ 4 * (1 - faithfulSU2Realization.plaqTrace (plaqHolonomy L U p)) -
      (1 / 2) * su2NormSq ((2 : ℝ) • (D₂ - D₁) + (2 : ℝ) • su2Cross A_μ A_ν)| ≤
      symanzikConst2 M * a ^ 2 := by
  rw [plaqHolonomy_su2_exp_eq L U p _ _ _ _ hu₁ hu₂ hu₃ hu₄]
  exact wilson_symanzik_a_sq_error a M ha0 ha1 hM A_μ A_ν D₁ D₂ C₁ C₂ R₁ R₂ R₃ R₄
    hAμ hAν hD₁ hD₂ hC₁ hC₂ hR₁ hR₂ hR₃ hR₄

end SubGoal2LiteralBCHAndSymanzik
