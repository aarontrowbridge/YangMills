import ClayMillenniumTargetHardened
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sub-Goal 2: Literal 4D Hypercube `Q₄` Block-Landau Faddeev–Popov Operator

This standalone Lean 4 file (`0` `sorry`, `0` warnings under `-DwarningAsError=true`,
strictly `[propext, Classical.choice, Quot.sound]`) establishes three concrete spectral
theorems for the 4D hypercube `Q₄` Block-Landau Faddeev–Popov operator:

1. **Exact `Q₄` Hypercube Graph Laplacian Spectral Bracket `[2, 8]`
   (`q4_faddeev_popov_exact_spectral_bracket`):**
   - `Q4 := Fin 4 → Bool` (`16` vertices), `flipCoord x μ := Function.update x μ !(x μ)`,
   - Dirichlet edge energy `hypercubeDirichlet d φ := (1 / 2) * ∑ x, ∑ μ, (φ x - φ (flipCoord x μ)) ^ 2`,
   - Graph Laplacian `hypercubeLap d φ x := ∑ μ, (φ x - φ (flipCoord x μ))`,
   - General-`d` integration by parts `hypercube_ibp`, exact Poincaré spectral gap
     `hypercube_poincare` (constant `2` for every `d : ℕ` via 1D splitting induction),
     and exact upper bound `hypercube_upper_bound` (constant `2 * d`),
   - Exact `Q₄` sharpness witnesses achieving `= 2` (`fun x => if x 0 then 1 else -1`)
     and `= 8` (`fun x => ∏ μ : Fin 4, if x μ then -1 else 1`).

2. **Curved-Background Gribov-Free Coercivity & Determinant Positivity
   (`q4_curved_fp_gribov_free_coercivity_and_det_pos`):**
   - For any real symmetric `n × n` matrix `M` with `lam_0 * ∑ i, (v i)² ≤ ⟨v, M v⟩`
     (`lam_0 > 0`) and any real symmetric perturbation `δM` with `|⟨v, δM v⟩| ≤ c * ∑ i, (v i)²`
     (`0 ≤ c < lam_0`):
     - strict coercivity `(lam_0 - c) * ∑ i, (v i)² ≤ ⟨v, (M + δM) v⟩`,
     - zero Gribov copies `(M + δM).mulVec v = 0 → v = 0`,
     - exact determinant lower bound `(lam_0 - c) ^ n ≤ det (M + δM)` and `0 < det (M + δM)`
       via Mathlib's `Matrix.IsHermitian.det_eq_prod_eigenvalues`.
   - Specialization to `n = 15`, `lam_0 = 2` (`q4_curved_fp15_gribov_free_coercivity_and_det_pos`),
     plus an explicit Galerkin construction `q4FPMatrix15` of `hypercubeLap 4` restricted to the
     15-dimensional mean-zero subspace of `Q₄` via the orthonormal Walsh–Hadamard basis
     (`q4_fp15_curved_gribov_free_and_det_pos`, `q4FPMatrix15_det_exact`).

3. **Exact `log det` 1-Loop Perturbation Envelope (`fp_log_det_two_sided_envelope`):**
   - For any real symmetric `n × n` matrix `A` with
     `lam_min * ∑ i, (v i)² ≤ ⟨v, A v⟩ ≤ lam_max * ∑ i, (v i)²` (`0 < lam_min`) and symmetric `E`
     with `|⟨v, E v⟩| ≤ c * ∑ i, (v i)²` (`0 ≤ c < lam_min`):
     `n * Real.log (1 - c / lam_min) ≤ Real.log (det (A + E) / det A) ≤ n * Real.log (1 + c / lam_min)`,
     proved cleanly via `A^{-1/2} E A^{-1/2}` using `Matrix.IsHermitian.spectral_theorem`
     and `Matrix.IsHermitian.det_eq_prod_eigenvalues` (no Weyl sorting required).
   - Specialization to `q4FPMatrix15` (`q4_fp15_log_det_envelope`).
-/

open scoped BigOperators Matrix

namespace SubGoal2LiteralBlockLandauAndFaddeevPopov

/-! ## Section 1: Exact `Q₄` Hypercube Graph Laplacian Spectral Bracket `[2, 8]` -/

/-- The 4-dimensional hypercube vertex set `Q₄ = {false, true}⁴` (`16` vertices). -/
abbrev Q4 := Fin 4 → Bool

/-- Flip coordinate `μ` of a hypercube vertex `x : Fin d → Bool`. -/
def flipCoord {d : ℕ} (x : Fin d → Bool) (μ : Fin d) : Fin d → Bool :=
  Function.update x μ !(x μ)

/-- Dirichlet edge energy of a real scalar field `φ` on the `d`-dimensional hypercube `Q_d`. -/
noncomputable def hypercubeDirichlet (d : ℕ) (φ : (Fin d → Bool) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Fin d → Bool, ∑ μ : Fin d, (φ x - φ (flipCoord x μ)) ^ 2

/-- Unnormalized graph Laplacian `(-Δ φ)(x) = ∑_μ (φ(x) - φ(flipCoord x μ))` on `Q_d`. -/
def hypercubeLap (d : ℕ) (φ : (Fin d → Bool) → ℝ) (x : Fin d → Bool) : ℝ :=
  ∑ μ : Fin d, (φ x - φ (flipCoord x μ))

/-- `flipCoord · μ` is an involution on `Fin d → Bool`. -/
lemma flipCoord_involutive {d : ℕ} (μ : Fin d) :
    Function.Involutive (fun x : Fin d → Bool => flipCoord x μ) := by
  intro x
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [flipCoord]
  · simp [flipCoord, h]

/-- `flipCoord · μ` is a bijection (equivalence) on `Fin d → Bool`. -/
def flipCoordEquiv {d : ℕ} (μ : Fin d) : (Fin d → Bool) ≃ (Fin d → Bool) :=
  (flipCoord_involutive μ).toPerm

@[simp]
lemma flipCoordEquiv_apply {d : ℕ} (μ : Fin d) (x : Fin d → Bool) :
    flipCoordEquiv μ x = flipCoord x μ := rfl

lemma flipCoord_cons_zero {d : ℕ} (b : Bool) (y : Fin d → Bool) :
    flipCoord (Fin.cons b y) 0 = Fin.cons (!b) y := by
  funext ν
  refine Fin.cases ?_ ?_ ν
  · simp [flipCoord]
  · intro i
    simp [flipCoord, Fin.succ_ne_zero]

lemma flipCoord_cons_succ {d : ℕ} (b : Bool) (y : Fin d → Bool) (μ : Fin d) :
    flipCoord (Fin.cons b y) μ.succ = Fin.cons b (flipCoord y μ) := by
  funext ν
  refine Fin.cases ?_ ?_ ν
  · simp [flipCoord, (Fin.succ_ne_zero μ).symm]
  · intro i
    by_cases h : i = μ
    · subst h
      simp [flipCoord]
    · have hne : i.succ ≠ μ.succ := fun heq => h (Fin.succ_injective _ heq)
      simp [flipCoord, h, hne]

/-- Reindex a sum over `Fin (d + 1) → Bool` by splitting off coordinate `0`. -/
private lemma sum_hypercube_succ {d : ℕ} (f : (Fin (d + 1) → Bool) → ℝ) :
    ∑ x : Fin (d + 1) → Bool, f x =
      ∑ y : Fin d → Bool, (f (Fin.cons false y) + f (Fin.cons true y)) := by
  let e : (Bool × (Fin d → Bool)) ≃ (Fin (d + 1) → Bool) :=
    Fin.consEquiv (fun _ : Fin (d + 1) => Bool)
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl ?_
  intro y _
  simp [e]
  ring

/-- Integration by parts on `Q_d`: `∑ x, φ x * (L φ)(x) = hypercubeDirichlet d φ`. -/
theorem hypercube_ibp (d : ℕ) (φ : (Fin d → Bool) → ℝ) :
    ∑ x : Fin d → Bool, φ x * hypercubeLap d φ x = hypercubeDirichlet d φ := by
  unfold hypercubeLap hypercubeDirichlet
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrhs :
      ∑ x : Fin d → Bool, ∑ μ : Fin d, (1 / 2 : ℝ) * (φ x - φ (flipCoord x μ)) ^ 2 =
      ∑ μ : Fin d, (1 / 2 : ℝ) * ∑ x : Fin d → Bool, (φ x - φ (flipCoord x μ)) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm
  rw [hrhs]
  refine Finset.sum_congr rfl ?_
  intro μ _
  have hreindex :
      ∑ x : Fin d → Bool, φ (flipCoord x μ) * (φ (flipCoord x μ) - φ x) =
      ∑ x : Fin d → Bool, φ x * (φ x - φ (flipCoord x μ)) := by
    have := Fintype.sum_equiv (flipCoordEquiv μ)
      (fun x => φ (flipCoord x μ) * (φ (flipCoord x μ) - φ x))
      (fun y => φ y * (φ y - φ (flipCoord y μ)))
      (fun x => by simp [flipCoordEquiv_apply, flipCoord_involutive μ x])
    exact this
  have hsq :
      ∑ x : Fin d → Bool, (φ x - φ (flipCoord x μ)) ^ 2 =
      ∑ x : Fin d → Bool, φ x * (φ x - φ (flipCoord x μ)) +
      ∑ x : Fin d → Bool, φ (flipCoord x μ) * (φ (flipCoord x μ) - φ x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    ring
  linarith

/-- One-step 1D splitting identity for the Dirichlet energy on `Q_{d+1}`. -/
private lemma hypercubeDirichlet_succ {d : ℕ} (φ : (Fin (d + 1) → Bool) → ℝ) :
    let f₀ : (Fin d → Bool) → ℝ := fun y => φ (Fin.cons false y)
    let f₁ : (Fin d → Bool) → ℝ := fun y => φ (Fin.cons true y)
    let s : (Fin d → Bool) → ℝ := fun y => (f₀ y + f₁ y) / 2
    let a : (Fin d → Bool) → ℝ := fun y => (f₀ y - f₁ y) / 2
    hypercubeDirichlet (d + 1) φ =
      4 * ∑ y : Fin d → Bool, (a y) ^ 2 +
      2 * hypercubeDirichlet d s +
      2 * hypercubeDirichlet d a := by
  intro f₀ f₁ s a
  unfold hypercubeDirichlet
  rw [sum_hypercube_succ]
  have hsplit :
      ∀ y : Fin d → Bool,
        (∑ μ : Fin (d + 1), (φ (Fin.cons false y) - φ (flipCoord (Fin.cons false y) μ)) ^ 2 +
         ∑ μ : Fin (d + 1), (φ (Fin.cons true y) - φ (flipCoord (Fin.cons true y) μ)) ^ 2) =
        8 * (a y) ^ 2 +
        2 * ∑ μ : Fin d, (s y - s (flipCoord y μ)) ^ 2 +
        2 * ∑ μ : Fin d, (a y - a (flipCoord y μ)) ^ 2 := by
    intro y
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp_rw [flipCoord_cons_zero, flipCoord_cons_succ]
    have h0 :
        (φ (Fin.cons false y) - φ (Fin.cons true y)) ^ 2 +
        (φ (Fin.cons true y) - φ (Fin.cons false y)) ^ 2 = 8 * (a y) ^ 2 := by
      dsimp [a, f₀, f₁]
      ring
    have hrest :
        ∑ μ : Fin d, (f₀ y - f₀ (flipCoord y μ)) ^ 2 +
        ∑ μ : Fin d, (f₁ y - f₁ (flipCoord y μ)) ^ 2 =
        2 * ∑ μ : Fin d, (s y - s (flipCoord y μ)) ^ 2 +
        2 * ∑ μ : Fin d, (a y - a (flipCoord y μ)) ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro μ _
      dsimp [s, a]
      ring
    change ((f₀ y - f₁ y) ^ 2 + ∑ μ : Fin d, (f₀ y - f₀ (flipCoord y μ)) ^ 2) +
           ((f₁ y - f₀ y) ^ 2 + ∑ μ : Fin d, (f₁ y - f₁ (flipCoord y μ)) ^ 2) = _
    linarith
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Non-negativity of the Dirichlet energy on `Q_d`. -/
lemma hypercubeDirichlet_nonneg (d : ℕ) (φ : (Fin d → Bool) → ℝ) :
    0 ≤ hypercubeDirichlet d φ := by
  unfold hypercubeDirichlet
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => sq_nonneg _

/-- Exact Poincaré spectral gap on `Q_d` for every `d : ℕ`:
for any mean-zero `φ : (Fin d → Bool) → ℝ`, `2 * ∑ x, (φ x)² ≤ hypercubeDirichlet d φ`. -/
theorem hypercube_poincare : ∀ (d : ℕ) (φ : (Fin d → Bool) → ℝ),
    (∑ x : Fin d → Bool, φ x = 0) →
    2 * ∑ x : Fin d → Bool, (φ x) ^ 2 ≤ hypercubeDirichlet d φ
  | 0, φ, hmean => by
    have hzero : φ Fin.elim0 = 0 := by
      have : ∑ x : Fin 0 → Bool, φ x = φ Fin.elim0 := by
        rw [Fintype.sum_unique]
        exact congrArg φ (Subsingleton.elim _ _)
      linarith
    have hsq : ∑ x : Fin 0 → Bool, (φ x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [Subsingleton.elim x Fin.elim0, hzero]
        norm_num
    rw [hsq]
    simp [hypercubeDirichlet]
  | d + 1, φ, hmean => by
    let f₀ : (Fin d → Bool) → ℝ := fun y => φ (Fin.cons false y)
    let f₁ : (Fin d → Bool) → ℝ := fun y => φ (Fin.cons true y)
    let s : (Fin d → Bool) → ℝ := fun y => (f₀ y + f₁ y) / 2
    let a : (Fin d → Bool) → ℝ := fun y => (f₀ y - f₁ y) / 2
    have hs_mean : ∑ y : Fin d → Bool, s y = 0 := by
      have hm := hmean
      rw [sum_hypercube_succ] at hm
      have : ∑ y : Fin d → Bool, (f₀ y + f₁ y) = 2 * ∑ y : Fin d → Bool, s y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by dsimp [s]; ring
      linarith
    have hnorm : ∑ x : Fin (d + 1) → Bool, (φ x) ^ 2 =
        2 * ∑ y : Fin d → Bool, (s y) ^ 2 + 2 * ∑ y : Fin d → Bool, (a y) ^ 2 := by
      rw [sum_hypercube_succ]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by
        dsimp [s, a, f₀, f₁]
        ring
    have hdir := hypercubeDirichlet_succ φ
    have hih := hypercube_poincare d s hs_mean
    have ha_nn := hypercubeDirichlet_nonneg d a
    linarith

/-- Exact upper bound on `Q_d` for every `d : ℕ`:
`hypercubeDirichlet d φ ≤ 2 * d * ∑ x, (φ x)²`. -/
theorem hypercube_upper_bound (d : ℕ) (φ : (Fin d → Bool) → ℝ) :
    hypercubeDirichlet d φ ≤ (2 * d : ℝ) * ∑ x : Fin d → Bool, (φ x) ^ 2 := by
  unfold hypercubeDirichlet
  rw [Finset.sum_comm]
  have hμ : ∀ μ : Fin d,
      ∑ x : Fin d → Bool, (φ x - φ (flipCoord x μ)) ^ 2 ≤
      4 * ∑ x : Fin d → Bool, (φ x) ^ 2 := by
    intro μ
    have hpt : ∀ x : Fin d → Bool,
        (φ x - φ (flipCoord x μ)) ^ 2 ≤ 2 * (φ x) ^ 2 + 2 * (φ (flipCoord x μ)) ^ 2 := by
      intro x
      nlinarith [sq_nonneg (φ x + φ (flipCoord x μ))]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hreindex :
        ∑ x : Fin d → Bool, (φ (flipCoord x μ)) ^ 2 =
        ∑ x : Fin d → Bool, (φ x) ^ 2 :=
      Fintype.sum_equiv (flipCoordEquiv μ)
        (fun x => (φ (flipCoord x μ)) ^ 2)
        (fun y => (φ y) ^ 2)
        (fun _ => rfl)
    linarith
  have htot := Finset.sum_le_sum (s := Finset.univ) fun μ _ => hμ μ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  linarith

/-- Sharpness witness achieving eigenvalue `2` on `Q₄`. -/
def q4Witness2 (x : Q4) : ℝ := if x 0 then 1 else -1

/-- Sharpness witness achieving eigenvalue `8` on `Q₄`. -/
def q4Witness8 (x : Q4) : ℝ := ∏ μ : Fin 4, if x μ then (-1 : ℝ) else 1

/-- Explicit Walsh–Hadamard character `χ_S(x) = ∏_μ (-1)^{S_μ ∧ x_μ}` on `Q₄`. -/
def walshChar4 (S : Fin 4 → Bool) (x : Q4) : ℝ :=
  ∏ μ : Fin 4, if S μ && x μ then (-1 : ℝ) else 1

/-- Hamming weight `|{μ : Fin 4 | S μ = true}|` of a mode index `S : Fin 4 → Bool`. -/
def hammingWeight4 (S : Fin 4 → Bool) : ℕ :=
  (Finset.univ.filter (fun μ : Fin 4 => S μ = true)).card

/-- Exact eigenvalue equation of `hypercubeLap 4` on every Walsh–Hadamard character `χ_S`. -/
lemma hypercubeLap_walshChar4 (S : Fin 4 → Bool) (x : Q4) :
    hypercubeLap 4 (walshChar4 S) x = (2 * (hammingWeight4 S : ℝ)) * walshChar4 S x := by
  unfold hypercubeLap
  have hflip : ∀ μ : Fin 4,
      walshChar4 S (flipCoord x μ) =
      (if S μ then (-1 : ℝ) else 1) * walshChar4 S x := by
    intro μ
    unfold walshChar4
    have hsplit1 := (Finset.mul_prod_erase Finset.univ
      (fun ν : Fin 4 => if S ν && flipCoord x μ ν then (-1 : ℝ) else 1) (Finset.mem_univ μ)).symm
    have hsplit2 := (Finset.mul_prod_erase Finset.univ
      (fun ν : Fin 4 => if S ν && x ν then (-1 : ℝ) else 1) (Finset.mem_univ μ)).symm
    rw [hsplit1, hsplit2]
    have hrest :
        ∏ ν ∈ Finset.univ.erase μ, (if S ν && flipCoord x μ ν then (-1 : ℝ) else 1) =
        ∏ ν ∈ Finset.univ.erase μ, (if S ν && x ν then (-1 : ℝ) else 1) := by
      refine Finset.prod_congr rfl fun ν hν => ?_
      have hne : ν ≠ μ := Finset.ne_of_mem_erase hν
      simp [flipCoord, hne]
    rw [hrest, ← mul_assoc]
    congr 1
    simp only [flipCoord, Function.update_self]
    cases S μ <;> cases x μ <;> norm_num
  have hterm : ∀ μ : Fin 4,
      walshChar4 S x - walshChar4 S (flipCoord x μ) =
      (if S μ then (2 : ℝ) else 0) * walshChar4 S x := by
    intro μ
    rw [hflip μ]
    cases S μ
    · simp
    · simp; ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  unfold hammingWeight4
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Orthogonality of Walsh–Hadamard characters on `Q₄`. -/
lemma sum_walshChar4_mul (S T : Fin 4 → Bool) :
    ∑ x : Q4, walshChar4 S x * walshChar4 T x = if S = T then 16 else 0 := by
  have hprod : ∀ x : Q4, walshChar4 S x * walshChar4 T x = walshChar4 (fun μ => xor (S μ) (T μ)) x := by
    intro x
    unfold walshChar4
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    cases hS : S μ <;> cases hT : T μ <;> cases x μ <;> simp [hS, hT]
  simp_rw [hprod]
  have hsum : ∀ R : Fin 4 → Bool,
      ∑ x : Q4, walshChar4 R x = ∏ μ : Fin 4, (if R μ then (0 : ℝ) else 2) := by
    intro R
    unfold walshChar4
    have hps := Fintype.prod_sum (fun (μ : Fin 4) (b : Bool) => if R μ && b then (-1 : ℝ) else 1)
    rw [← hps]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [Fintype.sum_bool]
    cases R μ <;> norm_num
  rw [hsum]
  by_cases hST : S = T
  · subst hST
    simp
    norm_num
  · simp [hST]
    have hex : ∃ μ : Fin 4, S μ ≠ T μ := by
      by_contra h
      push Not at h
      exact hST (funext h)
    rcases hex with ⟨μ, hμ⟩
    refine Finset.prod_eq_zero (Finset.mem_univ μ) ?_
    cases hS : S μ <;> cases hT : T μ <;> simp_all

lemma q4Witness2_eq_neg_walsh : q4Witness2 = fun x => -walshChar4 (fun μ => decide (μ = 0)) x := by
  funext x
  unfold q4Witness2 walshChar4
  have h := Finset.mul_prod_erase Finset.univ
    (fun μ : Fin 4 => if decide (μ = 0) && x μ then (-1 : ℝ) else 1) (Finset.mem_univ (0 : Fin 4))
  rw [← h]
  have hrest :
      ∏ μ ∈ Finset.univ.erase (0 : Fin 4),
        (if decide (μ = 0) && x μ then (-1 : ℝ) else 1) = 1 :=
    Finset.prod_eq_one fun μ hμ => by simp [Finset.ne_of_mem_erase hμ]
  rw [hrest, mul_one]
  cases x 0 <;> norm_num

lemma q4Witness8_eq_walsh : q4Witness8 = walshChar4 (fun _ => true) := by
  funext x
  unfold q4Witness8 walshChar4
  simp

lemma q4Witness2_props :
    (∑ x : Q4, q4Witness2 x = 0) ∧
    (∑ x : Q4, (q4Witness2 x) ^ 2 = 16) ∧
    hypercubeDirichlet 4 q4Witness2 = 2 * ∑ x : Q4, (q4Witness2 x) ^ 2 := by
  have hmean : ∑ x : Q4, q4Witness2 x = 0 := by
    rw [q4Witness2_eq_neg_walsh, Finset.sum_neg_distrib]
    have h0 := sum_walshChar4_mul (fun _ => false) (fun μ => decide (μ = 0))
    have hne : (fun _ : Fin 4 => false) ≠ (fun μ : Fin 4 => decide (μ = 0)) := by
      intro heq
      have := congr_fun heq 0
      simp at this
    simp [hne] at h0
    have h1 : ∀ x : Q4, walshChar4 (fun _ => false) x = 1 := fun x => by simp [walshChar4]
    simp_rw [h1, one_mul] at h0
    linarith
  have hnorm : ∑ x : Q4, (q4Witness2 x) ^ 2 = 16 := by
    have hsq : ∀ x : Q4, (q4Witness2 x) ^ 2 = 1 := fun x => by
      unfold q4Witness2; cases x 0 <;> norm_num
    simp_rw [hsq]
    norm_num
  have hdir : hypercubeDirichlet 4 q4Witness2 = 2 * ∑ x : Q4, (q4Witness2 x) ^ 2 := by
    rw [← hypercube_ibp, q4Witness2_eq_neg_walsh]
    have hlap : ∀ x : Q4,
        hypercubeLap 4 (fun y => -walshChar4 (fun μ => decide (μ = 0)) y) x =
        -hypercubeLap 4 (walshChar4 (fun μ => decide (μ = 0))) x := by
      intro x
      unfold hypercubeLap
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => by ring
    simp_rw [hlap, hypercubeLap_walshChar4]
    have hw : hammingWeight4 (fun μ : Fin 4 => decide (μ = 0)) = 1 := by decide
    rw [hw]
    simp_rw [neg_mul_neg]
    push_cast
    have : ∑ x : Q4, walshChar4 (fun μ => decide (μ = 0)) x *
        ((2 * (1 : ℝ)) * walshChar4 (fun μ => decide (μ = 0)) x) =
        2 * ∑ x : Q4, (-walshChar4 (fun μ => decide (μ = 0)) x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    exact this
  exact ⟨hmean, hnorm, hdir⟩

lemma q4Witness8_props :
    (∑ x : Q4, q4Witness8 x = 0) ∧
    (∑ x : Q4, (q4Witness8 x) ^ 2 = 16) ∧
    hypercubeDirichlet 4 q4Witness8 = 8 * ∑ x : Q4, (q4Witness8 x) ^ 2 := by
  have hmean : ∑ x : Q4, q4Witness8 x = 0 := by
    rw [q4Witness8_eq_walsh]
    have h0 := sum_walshChar4_mul (fun _ => false) (fun _ => true)
    have hne : (fun _ : Fin 4 => false) ≠ (fun _ : Fin 4 => true) := by
      intro heq
      have := congr_fun heq 0
      simp at this
    simp [hne] at h0
    have h1 : ∀ x : Q4, walshChar4 (fun _ => false) x = 1 := fun x => by simp [walshChar4]
    simp_rw [h1, one_mul] at h0
    exact h0
  have hnorm : ∑ x : Q4, (q4Witness8 x) ^ 2 = 16 := by
    rw [q4Witness8_eq_walsh]
    have h0 := sum_walshChar4_mul (fun _ => true) (fun _ => true)
    simp only [↓reduceIte] at h0
    simpa [pow_two] using h0
  have hdir : hypercubeDirichlet 4 q4Witness8 = 8 * ∑ x : Q4, (q4Witness8 x) ^ 2 := by
    rw [← hypercube_ibp, q4Witness8_eq_walsh]
    simp_rw [hypercubeLap_walshChar4]
    have hw : hammingWeight4 (fun _ : Fin 4 => true) = 4 := by decide
    rw [hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  exact ⟨hmean, hnorm, hdir⟩

/-- **Theorem 1 (`q4_faddeev_popov_exact_spectral_bracket`):**
Exact `Q₄` hypercube graph Laplacian spectral bracket `[2, 8]` on mean-zero gauge modes:
integration by parts, mean-zero lower bound `2`, universal upper bound `8`, and explicit
sharpness witnesses achieving both endpoints exactly. -/
theorem q4_faddeev_popov_exact_spectral_bracket :
    (∀ φ : Q4 → ℝ, ∑ x : Q4, φ x * hypercubeLap 4 φ x = hypercubeDirichlet 4 φ) ∧
    (∀ φ : Q4 → ℝ, (∑ x : Q4, φ x = 0) →
      2 * ∑ x : Q4, (φ x) ^ 2 ≤ hypercubeDirichlet 4 φ) ∧
    (∀ φ : Q4 → ℝ,
      hypercubeDirichlet 4 φ ≤ 8 * ∑ x : Q4, (φ x) ^ 2) ∧
    ((∑ x : Q4, q4Witness2 x = 0) ∧
      (∑ x : Q4, (q4Witness2 x) ^ 2 = 16) ∧
      hypercubeDirichlet 4 q4Witness2 = 2 * ∑ x : Q4, (q4Witness2 x) ^ 2) ∧
    ((∑ x : Q4, q4Witness8 x = 0) ∧
      (∑ x : Q4, (q4Witness8 x) ^ 2 = 16) ∧
      hypercubeDirichlet 4 q4Witness8 = 8 * ∑ x : Q4, (q4Witness8 x) ^ 2) :=
  ⟨hypercube_ibp 4,
   hypercube_poincare 4,
   fun φ => by
     have h := hypercube_upper_bound 4 φ
     norm_num at h
     exact h,
   q4Witness2_props,
   q4Witness8_props⟩

/-! ## Section 2: Curved-Background Gribov-Free Coercivity & Determinant Positivity -/

/-- Every eigenvector in `hS.eigenvectorBasis` has unit Euclidean squared norm `∑ j, (v j)² = 1`. -/
private lemma eigenvectorBasis_sum_sq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (i : Fin n) :
    ∑ j : Fin n, ((hS.eigenvectorBasis i).ofLp j) ^ 2 = 1 := by
  have hnorm : ‖hS.eigenvectorBasis i‖ = 1 := hS.eigenvectorBasis.orthonormal.1 i
  have hsq : ‖hS.eigenvectorBasis i‖ ^ 2 = ∑ j : Fin n, ((hS.eigenvectorBasis i).ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, one_pow] at hsq
  exact hsq.symm

/-- Every eigenvalue of a real symmetric matrix equals the Rayleigh quotient at its unit
eigenvector. -/
private lemma eigenvalue_eq_quad {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (i : Fin n) :
    hS.eigenvalues i =
      dotProduct (hS.eigenvectorBasis i).ofLp (S.mulVec (hS.eigenvectorBasis i).ofLp) := by
  simpa using hS.eigenvalues_eq i

/-- **Theorem 2 (`q4_curved_fp_gribov_free_coercivity_and_det_pos`):**
For any real symmetric `n × n` matrix `M` with coercivity `lam_0 * ∑ i, (v i)² ≤ ⟨v, M v⟩`
(`lam_0 > 0`) and any real symmetric perturbation `δM` with `|⟨v, δM v⟩| ≤ c * ∑ i, (v i)²`
(`0 ≤ c < lam_0`):
1. `M + δM` is strictly coercive with constant `lam_0 - c`,
2. `ker(M + δM) = {0}` (zero Gribov copies),
3. `(lam_0 - c) ^ n ≤ det (M + δM)`,
4. `0 < det (M + δM)`. -/
theorem q4_curved_fp_gribov_free_coercivity_and_det_pos
    {n : ℕ} (M δM : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) (hδM : δM.IsHermitian)
    (lam_0 c : ℝ) (hlam : 0 < lam_0) (hc0 : 0 ≤ c) (hclt : c < lam_0)
    (hM_lb : ∀ v : Fin n → ℝ, lam_0 * (∑ i, (v i) ^ 2) ≤ dotProduct v (M.mulVec v))
    (hδM_bd : ∀ v : Fin n → ℝ, |dotProduct v (δM.mulVec v)| ≤ c * (∑ i, (v i) ^ 2)) :
    (∀ v : Fin n → ℝ, (lam_0 - c) * (∑ i, (v i) ^ 2) ≤ dotProduct v ((M + δM).mulVec v)) ∧
    (∀ v : Fin n → ℝ, (M + δM).mulVec v = 0 → v = 0) ∧
    (lam_0 - c) ^ n ≤ Matrix.det (M + δM) ∧
    0 < Matrix.det (M + δM) := by
  have _ := hlam
  have _ := hc0
  have hgap : 0 < lam_0 - c := sub_pos.mpr hclt
  have hcoerc : ∀ v : Fin n → ℝ,
      (lam_0 - c) * (∑ i, (v i) ^ 2) ≤ dotProduct v ((M + δM).mulVec v) := by
    intro v
    have hadd : dotProduct v ((M + δM).mulVec v) =
        dotProduct v (M.mulVec v) + dotProduct v (δM.mulVec v) := by
      rw [Matrix.add_mulVec, dotProduct_add]
    have hpert : -(c * (∑ i, (v i) ^ 2)) ≤ dotProduct v (δM.mulVec v) :=
      (abs_le.mp (hδM_bd v)).1
    linarith [hM_lb v]
  have hker : ∀ v : Fin n → ℝ, (M + δM).mulVec v = 0 → v = 0 := by
    intro v hv
    have hc := hcoerc v
    rw [hv, dotProduct_zero] at hc
    have hsum_le : ∑ i : Fin n, (v i) ^ 2 ≤ 0 := by
      nlinarith
    have hsum_eq : ∑ i : Fin n, (v i) ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp hsum_eq
    funext i
    have hi : (v i) ^ 2 = 0 := hall i (Finset.mem_univ i)
    exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hi
  have hS : (M + δM).IsHermitian := hM.add hδM
  have heig_lb : ∀ i : Fin n, lam_0 - c ≤ hS.eigenvalues i := by
    intro i
    have hq := hcoerc (hS.eigenvectorBasis i).ofLp
    rw [eigenvectorBasis_sum_sq hS i, mul_one, ← eigenvalue_eq_quad hS i] at hq
    exact hq
  have hdet_lb : (lam_0 - c) ^ n ≤ Matrix.det (M + δM) := by
    rw [hS.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hprod : ∏ _i : Fin n, (lam_0 - c) ≤ ∏ i : Fin n, hS.eigenvalues i := by
      gcongr with i _
      exact heig_lb i
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
  have hdet_pos : 0 < Matrix.det (M + δM) :=
    lt_of_lt_of_le (pow_pos hgap n) hdet_lb
  exact ⟨hcoerc, hker, hdet_lb, hdet_pos⟩

/-- Specialization of Theorem 2 to the 15-dimensional mean-zero gauge subspace of `Q₄`
(`n = 15`, `lam_0 = 2`). -/
theorem q4_curved_fp15_gribov_free_coercivity_and_det_pos
    (M_FP_15 δM_15 : Matrix (Fin 15) (Fin 15) ℝ)
    (hM : M_FP_15.IsHermitian) (hδM : δM_15.IsHermitian)
    (c : ℝ) (hc0 : 0 ≤ c) (hclt : c < 2)
    (hM_lb : ∀ v : Fin 15 → ℝ, 2 * (∑ i, (v i) ^ 2) ≤ dotProduct v (M_FP_15.mulVec v))
    (hδM_bd : ∀ v : Fin 15 → ℝ, |dotProduct v (δM_15.mulVec v)| ≤ c * (∑ i, (v i) ^ 2)) :
    (∀ v : Fin 15 → ℝ, (2 - c) * (∑ i, (v i) ^ 2) ≤ dotProduct v ((M_FP_15 + δM_15).mulVec v)) ∧
    (∀ v : Fin 15 → ℝ, (M_FP_15 + δM_15).mulVec v = 0 → v = 0) ∧
    (2 - c) ^ 15 ≤ Matrix.det (M_FP_15 + δM_15) ∧
    0 < Matrix.det (M_FP_15 + δM_15) :=
  q4_curved_fp_gribov_free_coercivity_and_det_pos
    M_FP_15 δM_15 hM hδM 2 c (by norm_num) hc0 hclt hM_lb hδM_bd

/-- Explicit bijection between `Fin 15` and the 15 non-constant Walsh–Hadamard mode indices
`{ S : Fin 4 → Bool | S ≠ fun _ => false }`, ordered by `1..15` in binary. -/
def nonZeroMode (i : Fin 15) : Fin 4 → Bool :=
  fun μ => ((i.val + 1) / (2 ^ μ.val)) % 2 == 1

lemma nonZeroMode_ne_zero (i : Fin 15) : nonZeroMode i ≠ fun _ => false := by
  revert i
  decide

lemma nonZeroMode_injective : Function.Injective nonZeroMode := by
  decide

/-- Normalized orthonormal Walsh–Hadamard basis mode on `Q₄`. -/
noncomputable def walshBasis4 (i : Fin 15) (x : Q4) : ℝ :=
  (1 / 4 : ℝ) * walshChar4 (nonZeroMode i) x

lemma walshBasis4_mean_zero (i : Fin 15) : ∑ x : Q4, walshBasis4 i x = 0 := by
  unfold walshBasis4
  rw [← Finset.mul_sum]
  have h0 := sum_walshChar4_mul (fun _ => false) (nonZeroMode i)
  have hne : (fun _ : Fin 4 => false) ≠ nonZeroMode i := (nonZeroMode_ne_zero i).symm
  simp [hne] at h0
  have h1 : ∀ x : Q4, walshChar4 (fun _ => false) x = 1 := fun x => by simp [walshChar4]
  simp_rw [h1, one_mul] at h0
  rw [h0, mul_zero]

lemma walshBasis4_orthonormal (i j : Fin 15) :
    ∑ x : Q4, walshBasis4 i x * walshBasis4 j x = if i = j then 1 else 0 := by
  unfold walshBasis4
  have hfact :
      ∑ x : Q4, (1 / 4 : ℝ) * walshChar4 (nonZeroMode i) x *
        ((1 / 4 : ℝ) * walshChar4 (nonZeroMode j) x) =
      (1 / 16 : ℝ) * ∑ x : Q4, walshChar4 (nonZeroMode i) x * walshChar4 (nonZeroMode j) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hfact, sum_walshChar4_mul]
  by_cases h : i = j
  · subst h; norm_num
  · have hne : nonZeroMode i ≠ nonZeroMode j := fun heq => h (nonZeroMode_injective heq)
    simp [h, hne]

/-- The literal `15 × 15` Galerkin matrix of `hypercubeLap 4` restricted to the 15-dimensional
mean-zero gauge subspace of `Q₄` in the orthonormal Walsh–Hadamard basis. -/
noncomputable def q4FPMatrix15 : Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j => ∑ x : Q4, walshBasis4 i x * hypercubeLap 4 (walshBasis4 j) x

lemma q4FPMatrix15_eq_diagonal :
    q4FPMatrix15 = Matrix.diagonal (fun i : Fin 15 => 2 * (hammingWeight4 (nonZeroMode i) : ℝ)) := by
  ext i j
  unfold q4FPMatrix15 walshBasis4
  have hlap : ∀ x : Q4,
      hypercubeLap 4 (fun y => (1 / 4 : ℝ) * walshChar4 (nonZeroMode j) y) x =
      (2 * (hammingWeight4 (nonZeroMode j) : ℝ)) * ((1 / 4 : ℝ) * walshChar4 (nonZeroMode j) x) := by
    intro x
    have hlin : hypercubeLap 4 (fun y => (1 / 4 : ℝ) * walshChar4 (nonZeroMode j) y) x =
        (1 / 4 : ℝ) * hypercubeLap 4 (walshChar4 (nonZeroMode j)) x := by
      unfold hypercubeLap
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hlin, hypercubeLap_walshChar4]
    ring
  simp_rw [hlap]
  have hfactor :
      ∑ x : Q4, (1 / 4 : ℝ) * walshChar4 (nonZeroMode i) x *
        ((2 * (hammingWeight4 (nonZeroMode j) : ℝ)) *
          ((1 / 4 : ℝ) * walshChar4 (nonZeroMode j) x)) =
      (2 * (hammingWeight4 (nonZeroMode j) : ℝ)) *
        ∑ x : Q4, walshBasis4 i x * walshBasis4 j x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by unfold walshBasis4; ring
  rw [hfactor, walshBasis4_orthonormal]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.diagonal_apply_ne]

lemma q4FPMatrix15_isHermitian : q4FPMatrix15.IsHermitian := by
  rw [q4FPMatrix15_eq_diagonal]
  exact Matrix.isHermitian_diagonal _

lemma hammingWeight4_nonZeroMode_bounds (i : Fin 15) :
    1 ≤ hammingWeight4 (nonZeroMode i) ∧ hammingWeight4 (nonZeroMode i) ≤ 4 := by
  revert i
  decide

lemma q4FPMatrix15_spectral_bracket (v : Fin 15 → ℝ) :
    2 * (∑ i : Fin 15, (v i) ^ 2) ≤ dotProduct v (q4FPMatrix15.mulVec v) ∧
    dotProduct v (q4FPMatrix15.mulVec v) ≤ 8 * (∑ i : Fin 15, (v i) ^ 2) := by
  rw [q4FPMatrix15_eq_diagonal]
  have hquad : dotProduct v
      ((Matrix.diagonal (fun i : Fin 15 => 2 * (hammingWeight4 (nonZeroMode i) : ℝ))).mulVec v) =
      ∑ i : Fin 15, (2 * (hammingWeight4 (nonZeroMode i) : ℝ)) * (v i) ^ 2 := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => by
      simp [Matrix.mulVec_diagonal]
      ring
  rw [hquad]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hlb : (1 : ℝ) ≤ (hammingWeight4 (nonZeroMode i) : ℝ) := by
      exact_mod_cast (hammingWeight4_nonZeroMode_bounds i).1
    nlinarith [sq_nonneg (v i)]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hub : (hammingWeight4 (nonZeroMode i) : ℝ) ≤ 4 := by
      exact_mod_cast (hammingWeight4_nonZeroMode_bounds i).2
    nlinarith [sq_nonneg (v i)]

/-- Exact determinant of the unperturbed 15-mode `Q₄` Faddeev–Popov operator:
`det(M_FP_15) = 2⁴ · 4⁶ · 6⁴ · 8¹ = 679477248`. -/
theorem q4FPMatrix15_det_exact : Matrix.det q4FPMatrix15 = 679477248 := by
  rw [q4FPMatrix15_eq_diagonal, Matrix.det_diagonal]
  have hnat : ∏ i : Fin 15, (2 * hammingWeight4 (nonZeroMode i)) = 679477248 := by
    decide
  have hcast :
      (∏ i : Fin 15, (2 * (hammingWeight4 (nonZeroMode i) : ℝ))) =
      ((∏ i : Fin 15, (2 * hammingWeight4 (nonZeroMode i))) : ℕ) := by
    push_cast
    rfl
  rw [hcast, hnat]
  norm_num

/-- Concrete curved-background Gribov-free coercivity and determinant positivity for the literal
15-mode `Q₄` Faddeev–Popov operator `q4FPMatrix15`. -/
theorem q4_fp15_curved_gribov_free_and_det_pos
    (δM_15 : Matrix (Fin 15) (Fin 15) ℝ) (hδM : δM_15.IsHermitian)
    (c : ℝ) (hc0 : 0 ≤ c) (hclt : c < 2)
    (hδM_bd : ∀ v : Fin 15 → ℝ, |dotProduct v (δM_15.mulVec v)| ≤ c * (∑ i, (v i) ^ 2)) :
    (∀ v : Fin 15 → ℝ, (2 - c) * (∑ i, (v i) ^ 2) ≤ dotProduct v ((q4FPMatrix15 + δM_15).mulVec v)) ∧
    (∀ v : Fin 15 → ℝ, (q4FPMatrix15 + δM_15).mulVec v = 0 → v = 0) ∧
    (2 - c) ^ 15 ≤ Matrix.det (q4FPMatrix15 + δM_15) ∧
    0 < Matrix.det (q4FPMatrix15 + δM_15) :=
  q4_curved_fp15_gribov_free_coercivity_and_det_pos
    q4FPMatrix15 δM_15 q4FPMatrix15_isHermitian hδM c hc0 hclt
    (fun v => (q4FPMatrix15_spectral_bracket v).1) hδM_bd

/-! ## Section 3: Exact `log det` 1-Loop Perturbation Envelope -/

/-- Quadratic-form symmetry helper for real Hermitian matrices:
`⟨w, (T * S * T) w⟩ = ⟨T w, S (T w)⟩` when `T` is real Hermitian (`Tᵀ = T`). -/
private lemma dotProduct_conj_hermitian {n : ℕ} {T S : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsHermitian) (w : Fin n → ℝ) :
    dotProduct w ((T * S * T).mulVec w) = dotProduct (T.mulVec w) (S.mulVec (T.mulVec w)) := by
  have hTt : Tᵀ = T := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.eq
  calc dotProduct w ((T * S * T).mulVec w)
      = dotProduct w (T.mulVec ((S * T).mulVec w)) := by rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = dotProduct (w ᵥ* T) ((S * T).mulVec w) := Matrix.dotProduct_mulVec w T _
    _ = dotProduct (Tᵀ.mulVec w) ((S * T).mulVec w) := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (T.mulVec w) (S.mulVec (T.mulVec w)) := by rw [hTt, Matrix.mulVec_mulVec]

/-- **Theorem 3 (`fp_log_det_two_sided_envelope`):**
Exact two-sided 1-loop `log det` perturbation envelope via the symmetric congruence
`A^{-1/2} (A + E) A^{-1/2} = I + A^{-1/2} E A^{-1/2}` (no Weyl sorting required):
`n * Real.log (1 - c / lam_min) ≤ Real.log (det (A + E) / det A) ≤ n * Real.log (1 + c / lam_min)`. -/
theorem fp_log_det_two_sided_envelope
    {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hE : E.IsHermitian)
    (lam_min lam_max c : ℝ) (hlam : 0 < lam_min) (hc0 : 0 ≤ c) (hclt : c < lam_min)
    (hA_lb : ∀ v : Fin n → ℝ, lam_min * (∑ i, (v i) ^ 2) ≤ dotProduct v (A.mulVec v))
    (hA_ub : ∀ v : Fin n → ℝ, dotProduct v (A.mulVec v) ≤ lam_max * (∑ i, (v i) ^ 2))
    (hE_bd : ∀ v : Fin n → ℝ, |dotProduct v (E.mulVec v)| ≤ c * (∑ i, (v i) ^ 2)) :
    (n : ℝ) * Real.log (1 - c / lam_min) ≤ Real.log (Matrix.det (A + E) / Matrix.det A) ∧
    Real.log (Matrix.det (A + E) / Matrix.det A) ≤ (n : ℝ) * Real.log (1 + c / lam_min) := by
  have _ := hA_ub
  -- Eigenvalues of A are strictly positive: 0 < lam_min ≤ eig i
  have heig_lb : ∀ i : Fin n, lam_min ≤ hA.eigenvalues i := by
    intro i
    have hq := hA_lb (hA.eigenvectorBasis i).ofLp
    rw [eigenvectorBasis_sum_sq hA i, mul_one, ← eigenvalue_eq_quad hA i] at hq
    exact hq
  have heig_pos : ∀ i : Fin n, 0 < hA.eigenvalues i := fun i => lt_of_lt_of_le hlam (heig_lb i)
  have hdetA_pos : 0 < Matrix.det A := by
    rw [hA.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.prod_pos fun i _ => heig_pos i
  -- Build the symmetric positive-definite inverse square root A^{-1/2} = U * D^{-1/2} * Uᵀ
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul_star : U * star U = 1 := hA.eigenvectorUnitary.prop.2
  have hstar_mul_U : star U * U = 1 := hA.eigenvectorUnitary.prop.1
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hA.eigenvalues
  let D_inv_sqrt : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹)
  let A_inv_sqrt : Matrix (Fin n) (Fin n) ℝ := U * D_inv_sqrt * star U
  have hspec : A = U * D * star U := by
    have hs := hA.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hs
  have hD_inv_sqrt_herm : D_inv_sqrt.IsHermitian := Matrix.isHermitian_diagonal _
  have hA_inv_sqrt_herm : A_inv_sqrt.IsHermitian := by
    change star A_inv_sqrt = A_inv_sqrt
    simp only [A_inv_sqrt, star_mul, star_star]
    rw [show star D_inv_sqrt = D_inv_sqrt from hD_inv_sqrt_herm.eq]
    simp [Matrix.mul_assoc]
  -- Core identity: A^{-1/2} * A * A^{-1/2} = 1
  have hconj_A : A_inv_sqrt * A * A_inv_sqrt = 1 := by
    have hD_prod : D_inv_sqrt * D * D_inv_sqrt = 1 := by
      simp only [D_inv_sqrt, D, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have hpos : 0 < hA.eigenvalues i := heig_pos i
        have hs_pos : 0 < Real.sqrt (hA.eigenvalues i) := Real.sqrt_pos.mpr hpos
        field_simp [hs_pos.ne']
        exact (Real.sq_sqrt (le_of_lt hpos)).symm
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    calc A_inv_sqrt * A * A_inv_sqrt
        = (U * D_inv_sqrt * star U) * (U * D * star U) * (U * D_inv_sqrt * star U) := by
          rw [hspec]
      _ = U * D_inv_sqrt * (star U * U) * D * (star U * U) * D_inv_sqrt * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D_inv_sqrt * D * D_inv_sqrt) * star U := by
          rw [hstar_mul_U]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * star U := by
          rw [hD_prod, Matrix.mul_one]
      _ = 1 := hU_mul_star
  -- Perturbed normalized operator S = 1 + B where B = A^{-1/2} * E * A^{-1/2}
  let B : Matrix (Fin n) (Fin n) ℝ := A_inv_sqrt * E * A_inv_sqrt
  let S : Matrix (Fin n) (Fin n) ℝ := 1 + B
  have hB_herm : B.IsHermitian := by
    change star B = B
    simp only [B, star_mul]
    rw [show star A_inv_sqrt = A_inv_sqrt from hA_inv_sqrt_herm.eq,
        show star E = E from hE.eq]
    simp [Matrix.mul_assoc]
  have hS_herm : S.IsHermitian := (Matrix.isHermitian_one).add hB_herm
  have hconj_AE : A_inv_sqrt * (A + E) * A_inv_sqrt = S := by
    simp only [S, B, Matrix.mul_add, Matrix.add_mul, hconj_A]
  -- Determinant ratio identity: det(A + E) / det A = det S
  have hdet_ratio : Matrix.det (A + E) / Matrix.det A = Matrix.det S := by
    have h1 : Matrix.det A_inv_sqrt * Matrix.det A * Matrix.det A_inv_sqrt = 1 := by
      have := congrArg Matrix.det hconj_A
      simpa [Matrix.det_mul, Matrix.det_one] using this
    have h2 : Matrix.det A_inv_sqrt * Matrix.det (A + E) * Matrix.det A_inv_sqrt = Matrix.det S := by
      have := congrArg Matrix.det hconj_AE
      simpa [Matrix.det_mul] using this
    have hsq : Matrix.det A_inv_sqrt ^ 2 = (Matrix.det A)⁻¹ := by
      have hne : Matrix.det A ≠ 0 := hdetA_pos.ne'
      field_simp [hne]
      linarith
    rw [div_eq_mul_inv, ← hsq]
    linarith
  -- Quadratic form bound on B: |⟨w, B w⟩| ≤ (c / lam_min) * ∑ i, (w i)²
  have hB_bd : ∀ w : Fin n → ℝ,
      |dotProduct w (B.mulVec w)| ≤ (c / lam_min) * (∑ i : Fin n, (w i) ^ 2) := by
    intro w
    let v : Fin n → ℝ := A_inv_sqrt.mulVec w
    have hqB : dotProduct w (B.mulVec w) = dotProduct v (E.mulVec v) :=
      dotProduct_conj_hermitian hA_inv_sqrt_herm w
    have hqA : dotProduct v (A.mulVec v) = ∑ i : Fin n, (w i) ^ 2 := by
      rw [← dotProduct_conj_hermitian hA_inv_sqrt_herm w, hconj_A, Matrix.one_mulVec]
      unfold dotProduct
      exact Finset.sum_congr rfl fun i _ => (sq (w i)).symm
    have hnorm_v : ∑ i : Fin n, (v i) ^ 2 ≤ (∑ i : Fin n, (w i) ^ 2) / lam_min := by
      rw [le_div_iff₀ hlam]
      have hlb := hA_lb v
      linarith
    rw [hqB]
    calc |dotProduct v (E.mulVec v)|
        ≤ c * (∑ i : Fin n, (v i) ^ 2) := hE_bd v
      _ ≤ c * ((∑ i : Fin n, (w i) ^ 2) / lam_min) := mul_le_mul_of_nonneg_left hnorm_v hc0
      _ = (c / lam_min) * (∑ i : Fin n, (w i) ^ 2) := by ring
  -- Eigenvalue sandwich for S = 1 + B: 1 - c / lam_min ≤ μ i ≤ 1 + c / lam_min
  have hlo_pos : 0 < 1 - c / lam_min := by
    have : c / lam_min < 1 := (div_lt_one hlam).mpr hclt
    linarith
  have hhi_pos : 0 < 1 + c / lam_min := by
    have : 0 ≤ c / lam_min := div_nonneg hc0 (le_of_lt hlam)
    linarith
  have hμ_bounds : ∀ i : Fin n,
      1 - c / lam_min ≤ hS_herm.eigenvalues i ∧
      hS_herm.eigenvalues i ≤ 1 + c / lam_min := by
    intro i
    let w := (hS_herm.eigenvectorBasis i).ofLp
    have hnorm_w : ∑ j : Fin n, (w j) ^ 2 = 1 := eigenvectorBasis_sum_sq hS_herm i
    have hμ_eq : hS_herm.eigenvalues i = 1 + dotProduct w (B.mulVec w) := by
      rw [eigenvalue_eq_quad hS_herm i]
      show dotProduct w ((1 + B).mulVec w) = 1 + dotProduct w (B.mulVec w)
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
      have hdot : dotProduct w w = 1 := by
        simpa [dotProduct, pow_two] using hnorm_w
      rw [hdot]
    have hb := hB_bd w
    rw [hnorm_w, mul_one] at hb
    rw [hμ_eq]
    constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]
  have hμ_pos : ∀ i : Fin n, 0 < hS_herm.eigenvalues i :=
    fun i => lt_of_lt_of_le hlo_pos (hμ_bounds i).1
  -- Take log of det S = ∏ i, μ i
  rw [hdet_ratio, hS_herm.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hμ_pos i).ne')]
  constructor
  · have hsum := Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin n => Real.log (1 - c / lam_min))
      (g := fun i : Fin n => Real.log (hS_herm.eigenvalues i))
      (fun i _ => Real.log_le_log hlo_pos (hμ_bounds i).1)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  · have hsum := Finset.sum_le_sum (s := Finset.univ)
      (f := fun i : Fin n => Real.log (hS_herm.eigenvalues i))
      (g := fun _ : Fin n => Real.log (1 + c / lam_min))
      (fun i _ => Real.log_le_log (hμ_pos i) (hμ_bounds i).2)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

/-- Concrete 1-loop `log det` perturbation envelope for the literal 15-mode `Q₄`
Faddeev–Popov operator `q4FPMatrix15` (`lam_min = 2`, `lam_max = 8`, `n = 15`). -/
theorem q4_fp15_log_det_envelope
    (E : Matrix (Fin 15) (Fin 15) ℝ) (hE : E.IsHermitian)
    (c : ℝ) (hc0 : 0 ≤ c) (hclt : c < 2)
    (hE_bd : ∀ v : Fin 15 → ℝ, |dotProduct v (E.mulVec v)| ≤ c * (∑ i, (v i) ^ 2)) :
    15 * Real.log (1 - c / 2) ≤
      Real.log (Matrix.det (q4FPMatrix15 + E) / Matrix.det q4FPMatrix15) ∧
    Real.log (Matrix.det (q4FPMatrix15 + E) / Matrix.det q4FPMatrix15) ≤
      15 * Real.log (1 + c / 2) := by
  simpa using fp_log_det_two_sided_envelope q4FPMatrix15 E q4FPMatrix15_isHermitian hE
    2 8 c (by norm_num) hc0 hclt
    (fun v => (q4FPMatrix15_spectral_bracket v).1)
    (fun v => (q4FPMatrix15_spectral_bracket v).2)
    hE_bd

/-! ## Section 4: Axiom Audit -/

#print axioms q4_faddeev_popov_exact_spectral_bracket
#print axioms q4_curved_fp_gribov_free_coercivity_and_det_pos
#print axioms q4_curved_fp15_gribov_free_coercivity_and_det_pos
#print axioms q4_fp15_curved_gribov_free_and_det_pos
#print axioms q4FPMatrix15_det_exact
#print axioms fp_log_det_two_sided_envelope
#print axioms q4_fp15_log_det_envelope

end SubGoal2LiteralBlockLandauAndFaddeevPopov
