import ClayMillenniumTargetHardened
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sub-Goal 2: Literal Finite-Volume Polymer Cluster-Expansion Theorems

This standalone Lean 4 file proves three zero-`sorry`, zero-warning (`-DwarningAsError=true`)
finite-volume polymer cluster-expansion theorems strictly using axioms
`[propext, Classical.choice, Quot.sound]`:

For any finite polymer type `P` (`[Fintype P] [DecidableEq P]`), symmetric reflexive
incompatibility relation `incompat : P → P → Prop` (`[DecidableRel incompat]`), real polymer
activities `z : P → ℝ`, and nonnegative weight function `a : P → ℝ` (`∀ X, 0 ≤ a X`), we define:
- `isCompatible incompat Γ := ∀ X ∈ Γ, ∀ Y ∈ Γ, X ≠ Y → ¬ incompat X Y`,
- `closedNbhd incompat X := Finset.univ.filter (incompat X)`,
- `polymerZ incompat z Λ := ∑ Γ ∈ Λ.powerset.filter (isCompatible incompat), ∏ X ∈ Γ, z X`.

We formalize both:
- the sharp **Fernández–Procacci / Dobrushin** condition
  `SatisfiesDobrushinFP incompat z a`:
  `(∀ X, 0 ≤ a X) ∧ ∀ X, |z X| * Real.exp (∑ Y ∈ (closedNbhd incompat X).erase X, a Y) ≤ 1 - Real.exp (-a X)`,
- the classic **Kotecký–Preiss (1986)** condition
  `SatisfiesKoteckyPreiss incompat z a`:
  `∀ X, ∑ Y ∈ closedNbhd incompat X, |z Y| * Real.exp (a Y) ≤ a X`,
together with the elementary implication `kotecky_preiss_implies_dobrushin_fp` showing that
`SatisfiesKoteckyPreiss incompat z a` implies `SatisfiesDobrushinFP incompat z (kpWeight z a)`
where `kpWeight z a X := |z X| * Real.exp (a X) ≤ a X`.

### Main Theorems
1. **`kotecky_preiss_inductive_pinning`** (and classic KP corollary
   `kotecky_preiss_classic_inductive_pinning`):
   By strong induction on `Λ.card`, for every `Λ : Finset P`:
   - `0 < polymerZ incompat z Λ` (strict positivity, including `Λ = ∅` where `Z(∅) = 1`),
   - for all `X ∈ Λ`, `Real.exp (-a X) ≤ polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X)`
     and `polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ ≤ Real.exp (a X)`,
   - exact two-sided upper ratio bound:
     `polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X) ≤ 2 - Real.exp (-a X) ≤ Real.exp (a X)`,
   - exact pinned polymer density bounds:
     `|z X * polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z Λ| ≤ Real.exp (a X) - 1`
     and `≤ |z X| * Real.exp (∑ Y ∈ closedNbhd incompat X, a Y)`.
2. **`polymer_logZ_extensive_bound`** (and uniform corollary `polymer_logZ_uniform_bound`,
   plus classic KP corollaries):
   By telescoping `Real.log (polymerZ incompat z Λ)` along `Λ`:
   - `|Real.log (polymerZ incompat z Λ)| ≤ ∑ X ∈ Λ, a X`,
   - if `∀ X ∈ Λ, a X ≤ a_max`, then `|Real.log (polymerZ incompat z Λ)| ≤ (Λ.card : ℝ) * a_max`.
3. **`polymer_subset_ratio_and_decoupling`** (and classic KP corollary
   `polymer_subset_ratio_and_decoupling_kp`):
   - For any `B ⊆ Λ`:
     `Real.exp (-(∑ X ∈ B, a X)) ≤ polymerZ incompat z (Λ \ B) / polymerZ incompat z Λ`
     and `polymerZ incompat z (Λ \ B) / polymerZ incompat z Λ ≤ Real.exp (∑ X ∈ B, a X)`.
   - For any compatible cluster `Γ ⊆ Λ`:
     `|∏ X ∈ Γ, z X| * polymerZ incompat z (Λ \ Γ.biUnion (closedNbhd incompat)) / polymerZ incompat z Λ`
     is bounded above by `∏ X ∈ Γ, (Real.exp (a X) - 1)`, `Real.exp (∑ X ∈ Γ, a X)`, and
     `∏ X ∈ Γ, (|z X| * Real.exp (∑ Y ∈ closedNbhd incompat X, a Y))`.
-/

open scoped BigOperators

namespace SubGoal2LiteralPolymerClusterExpansion

/-! ## Section 1: Core Polymer Model Definitions & Fundamental Recursion -/

section CoreDefinitions

variable {P : Type*} [Fintype P] [DecidableEq P]
variable (incompat : P → P → Prop) [DecidableRel incompat]

/-- A finite collection `Γ` of polymers is compatible if any two distinct polymers in `Γ`
are not incompatible. -/
def isCompatible (Γ : Finset P) : Prop :=
  ∀ X ∈ Γ, ∀ Y ∈ Γ, X ≠ Y → ¬ incompat X Y

instance instDecidableIsCompatible (Γ : Finset P) : Decidable (isCompatible incompat Γ) := by
  unfold isCompatible
  infer_instance

/-- The closed incompatibility neighborhood `N[X] = {Y : P | incompat X Y}`. -/
def closedNbhd (X : P) : Finset P :=
  Finset.univ.filter (incompat X)

/-- The literal finite-volume polymer partition function
`Z(Λ) = ∑_{Γ ⊆ Λ, compatible} ∏_{X ∈ Γ} z(X)`. -/
def polymerZ (z : P → ℝ) (Λ : Finset P) : ℝ :=
  ∑ Γ ∈ Λ.powerset.filter (isCompatible incompat), ∏ X ∈ Γ, z X

omit [DecidableEq P] in
@[simp]
lemma mem_closedNbhd_iff (X Y : P) : Y ∈ closedNbhd incompat X ↔ incompat X Y := by
  simp [closedNbhd]

omit [DecidableEq P] in
lemma mem_closedNbhd_self (hrefl : ∀ X : P, incompat X X) (X : P) :
    X ∈ closedNbhd incompat X := by
  simp [closedNbhd, hrefl X]

omit [DecidableEq P] in
lemma mem_closedNbhd_comm (hsymm : ∀ X Y : P, incompat X Y → incompat Y X) {X Y : P} :
    Y ∈ closedNbhd incompat X ↔ X ∈ closedNbhd incompat Y := by
  simp only [mem_closedNbhd_iff]
  exact ⟨hsymm X Y, hsymm Y X⟩

omit [Fintype P] [DecidableEq P] [DecidableRel incompat] in
lemma isCompatible_empty : isCompatible incompat (∅ : Finset P) := by
  intro X hX
  exact absurd hX (Finset.notMem_empty X)

omit [Fintype P] [DecidableEq P] [DecidableRel incompat] in
lemma isCompatible_subset {Γ₁ Γ₂ : Finset P} (hsub : Γ₁ ⊆ Γ₂)
    (hcomp : isCompatible incompat Γ₂) : isCompatible incompat Γ₁ := by
  intro X hX Y hY hne
  exact hcomp X (hsub hX) Y (hsub hY) hne

omit [Fintype P] [DecidableRel incompat] in
lemma isCompatible_insert_iff (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {X : P} {Γ : Finset P} :
    isCompatible incompat (insert X Γ) ↔
      isCompatible incompat Γ ∧ ∀ Y ∈ Γ, Y ≠ X → ¬ incompat X Y := by
  constructor
  · intro h
    refine ⟨isCompatible_subset incompat (Finset.subset_insert X Γ) h, ?_⟩
    intro Y hY hne
    exact h X (Finset.mem_insert_self X Γ) Y (Finset.mem_insert_of_mem hY) hne.symm
  · rintro ⟨hcomp, hno⟩ A hA B hB hne
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact absurd rfl hne
      · exact hno B hB' hne.symm
    · rcases Finset.mem_insert.mp hB with rfl | hB'
      · intro hinc
        exact hno A hA' hne (hsymm A B hinc)
      · exact hcomp A hA' B hB' hne

@[simp]
lemma polymerZ_empty (z : P → ℝ) : polymerZ incompat z ∅ = 1 := by
  rw [polymerZ, Finset.powerset_empty, Finset.filter_singleton]
  simp [isCompatible_empty incompat]

lemma polymerZ_singleton (z : P → ℝ) (X : P) : polymerZ incompat z {X} = 1 + z X := by
  unfold polymerZ
  have hpow : ({X} : Finset P).powerset = {∅, {X}} := by
    ext Γ
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
      Finset.subset_singleton_iff]
  have hcomp_sing : isCompatible incompat ({X} : Finset P) := by
    intro A hA B hB hne
    rw [Finset.mem_singleton] at hA hB
    exact absurd (hA.trans hB.symm) hne
  rw [hpow, Finset.filter_insert, Finset.filter_singleton]
  simp [isCompatible_empty incompat, hcomp_sing]

/-- Fundamental polymer recursion: for symmetric reflexive incompatibility and any `X ∈ Λ`,
`Z(Λ) = Z(Λ \ {X}) + z(X) * Z(Λ \ N[X])`. -/
theorem polymerZ_split (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    (z : P → ℝ) {Λ : Finset P} {X : P} (hX : X ∈ Λ) :
    polymerZ incompat z Λ =
      polymerZ incompat z (Λ.erase X) + z X * polymerZ incompat z (Λ \ closedNbhd incompat X) := by
  unfold polymerZ
  rw [← Finset.sum_filter_add_sum_filter_not (Λ.powerset.filter (isCompatible incompat))
    (fun Γ => X ∈ Γ)]
  rw [add_comm]
  congr 1
  · congr 1
    ext Γ
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
    tauto
  · rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun Γ' _ => insert X Γ') ?_ ?_ ?_ ?_).symm
    · intro Γ' hΓ'
      simp only [Finset.mem_filter, Finset.mem_powerset] at hΓ' ⊢
      obtain ⟨hsub, hcomp⟩ := hΓ'
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self X Γ'⟩
      · intro Y hY
        rcases Finset.mem_insert.mp hY with rfl | hY'
        · exact hX
        · exact (Finset.mem_sdiff.mp (hsub hY')).1
      · rw [isCompatible_insert_iff incompat hsymm]
        refine ⟨hcomp, ?_⟩
        intro Y hY _ hinc
        exact (Finset.mem_sdiff.mp (hsub hY)).2 ((mem_closedNbhd_iff incompat X Y).mpr hinc)
    · intro Γ₁ hΓ₁ Γ₂ hΓ₂ heq
      simp only [Finset.mem_filter, Finset.mem_powerset] at hΓ₁ hΓ₂
      have hX₁ : X ∉ Γ₁ := fun h =>
        (Finset.mem_sdiff.mp (hΓ₁.1 h)).2 (mem_closedNbhd_self incompat hrefl X)
      have hX₂ : X ∉ Γ₂ := fun h =>
        (Finset.mem_sdiff.mp (hΓ₂.1 h)).2 (mem_closedNbhd_self incompat hrefl X)
      have := congrArg (fun s : Finset P => s.erase X) heq
      simpa [Finset.erase_insert hX₁, Finset.erase_insert hX₂] using this
    · intro Γ hΓ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hΓ
      obtain ⟨⟨hsub, hcomp⟩, hXΓ⟩ := hΓ
      refine ⟨Γ.erase X, ?_, Finset.insert_erase hXΓ⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, isCompatible_subset incompat (Finset.erase_subset X Γ) hcomp⟩
      intro Y hY
      rw [Finset.mem_sdiff, mem_closedNbhd_iff]
      have ⟨hne, hYΓ⟩ := Finset.mem_erase.mp hY
      exact ⟨hsub hYΓ, hcomp X hXΓ Y hYΓ hne.symm⟩
    · intro Γ' hΓ'
      simp only [Finset.mem_filter, Finset.mem_powerset] at hΓ'
      have hX' : X ∉ Γ' := fun h =>
        (Finset.mem_sdiff.mp (hΓ'.1 h)).2 (mem_closedNbhd_self incompat hrefl X)
      rw [Finset.prod_insert hX']

end CoreDefinitions

/-! ## Section 2: Exact Dobrushin / Fernández–Procacci & Kotecký–Preiss Criteria -/

section Criteria

variable {P : Type*} [Fintype P] [DecidableEq P]
variable (incompat : P → P → Prop) [DecidableRel incompat]

/-- The exact Dobrushin / Fernández–Procacci convergence criterion for real activities `z`
and nonnegative polymer weights `a`:
`∀ X, |z X| * exp(∑_{Y ∈ N[X] \ {X}} a Y) ≤ 1 - exp(-a X)`. -/
def SatisfiesDobrushinFP (z a : P → ℝ) : Prop :=
  (∀ X : P, 0 ≤ a X) ∧
  ∀ X : P, |z X| * Real.exp (∑ Y ∈ (closedNbhd incompat X).erase X, a Y) ≤ 1 - Real.exp (-a X)

/-- The exact classic Kotecký–Preiss (1986) convergence criterion:
`∀ X, ∑_{Y ∈ N[X]} |z Y| * exp(a Y) ≤ a X`. -/
def SatisfiesKoteckyPreiss (z a : P → ℝ) : Prop :=
  ∀ X : P, ∑ Y ∈ closedNbhd incompat X, |z Y| * Real.exp (a Y) ≤ a X

/-- The sharp effective weight `b(X) = |z X| * exp(a X)` induced by a classic Kotecký–Preiss
weight function `a`. -/
noncomputable def kpWeight (z a : P → ℝ) (X : P) : ℝ :=
  |z X| * Real.exp (a X)

omit [Fintype P] [DecidableEq P] in
lemma kpWeight_nonneg (z a : P → ℝ) (X : P) : 0 ≤ kpWeight z a X :=
  mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

omit [DecidableEq P] in
lemma kpWeight_le_of_kp (hrefl : ∀ X : P, incompat X X) {z a : P → ℝ}
    (hKP : SatisfiesKoteckyPreiss incompat z a) (X : P) :
    kpWeight z a X ≤ a X := by
  have hmem := mem_closedNbhd_self incompat hrefl X
  have hterm : |z X| * Real.exp (a X) ≤
      ∑ Y ∈ closedNbhd incompat X, |z Y| * Real.exp (a Y) :=
    Finset.single_le_sum (fun Y _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hmem
  exact hterm.trans (hKP X)

/-- **Exact bridge:** the classic Kotecký–Preiss condition implies the exact
Dobrushin / Fernández–Procacci condition with the strictly sharper weight
`kpWeight z a X = |z X| * Real.exp (a X) ≤ a X`. -/
theorem kotecky_preiss_implies_dobrushin_fp (hrefl : ∀ X : P, incompat X X)
    {z a : P → ℝ} (hKP : SatisfiesKoteckyPreiss incompat z a) :
    SatisfiesDobrushinFP incompat z (kpWeight z a) := by
  refine ⟨kpWeight_nonneg z a, fun X => ?_⟩
  have hmem := mem_closedNbhd_self incompat hrefl X
  have hsplit : kpWeight z a X + ∑ Y ∈ (closedNbhd incompat X).erase X, kpWeight z a Y =
      ∑ Y ∈ closedNbhd incompat X, kpWeight z a Y :=
    Finset.add_sum_erase (closedNbhd incompat X) (kpWeight z a) hmem
  have hsum_le : ∑ Y ∈ closedNbhd incompat X, kpWeight z a Y ≤ a X := hKP X
  have herase_le : ∑ Y ∈ (closedNbhd incompat X).erase X, kpWeight z a Y ≤
      a X - kpWeight z a X := by linarith
  have h1 : |z X| * Real.exp (∑ Y ∈ (closedNbhd incompat X).erase X, kpWeight z a Y) ≤
      |z X| * Real.exp (a X - kpWeight z a X) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr herase_le) (abs_nonneg _)
  have h2 : |z X| * Real.exp (a X - kpWeight z a X) =
      kpWeight z a X * Real.exp (-kpWeight z a X) := by
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, kpWeight]
  have h3 : kpWeight z a X ≤ Real.exp (kpWeight z a X) - 1 := by
    linarith [Real.add_one_le_exp (kpWeight z a X)]
  have h4 : kpWeight z a X * Real.exp (-kpWeight z a X) ≤
      (Real.exp (kpWeight z a X) - 1) * Real.exp (-kpWeight z a X) :=
    mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have h5 : (Real.exp (kpWeight z a X) - 1) * Real.exp (-kpWeight z a X) =
      1 - Real.exp (-kpWeight z a X) := by
    rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

/-- Elementary AM–GM inequality `2 - e^{-t} ≤ e^t` for all `t : ℝ`. -/
lemma two_sub_exp_neg_le_exp (t : ℝ) : 2 - Real.exp (-t) ≤ Real.exp t := by
  have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
  have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

end Criteria

/-! ## Section 3: Theorem 1 — Exact Kotecký–Preiss / Fernández–Procacci Inductive Pinning -/

section InductivePinning

variable {P : Type*} [Fintype P] [DecidableEq P]
variable (incompat : P → P → Prop) [DecidableRel incompat]

/-- Local subset-ratio telescoping lemma: given positivity and two-sided single-removal ratio
bounds on all subsets of `Λ`, deduce two-sided exponential ratio bounds for removing any
subset `B ⊆ Λ`. -/
private lemma subset_ratio_bounds_of_local {z a : P → ℝ} {Λ B : Finset P} (hB : B ⊆ Λ)
    (hpos : ∀ Λ' : Finset P, Λ' ⊆ Λ → 0 < polymerZ incompat z Λ')
    (hlow : ∀ Λ' : Finset P, Λ' ⊆ Λ → ∀ X ∈ Λ',
      Real.exp (-a X) ≤ polymerZ incompat z Λ' / polymerZ incompat z (Λ'.erase X))
    (hhigh : ∀ Λ' : Finset P, Λ' ⊆ Λ → ∀ X ∈ Λ',
      polymerZ incompat z Λ' / polymerZ incompat z (Λ'.erase X) ≤ Real.exp (a X)) :
    Real.exp (-(∑ X ∈ B, a X)) ≤ polymerZ incompat z (Λ \ B) / polymerZ incompat z Λ ∧
    polymerZ incompat z (Λ \ B) / polymerZ incompat z Λ ≤ Real.exp (∑ X ∈ B, a X) := by
  induction B using Finset.induction_on generalizing Λ with
  | empty =>
    have hZ : polymerZ incompat z Λ ≠ 0 := (hpos Λ Finset.Subset.rfl).ne'
    simp [div_self hZ]
  | @insert X B' hXB' ih =>
    have hXΛ : X ∈ Λ := hB (Finset.mem_insert_self X B')
    have hB'Λ : B' ⊆ Λ.erase X := by
      intro Y hY
      rw [Finset.mem_erase]
      refine ⟨fun heq => hXB' (heq ▸ hY), hB (Finset.mem_insert_of_mem hY)⟩
    have hsub_erase : Λ.erase X ⊆ Λ := Finset.erase_subset X Λ
    obtain ⟨ih_low, ih_high⟩ := ih hB'Λ
      (fun Λ' h => hpos Λ' (h.trans hsub_erase))
      (fun Λ' h => hlow Λ' (h.trans hsub_erase))
      (fun Λ' h => hhigh Λ' (h.trans hsub_erase))
    have hsdiff : Λ \ insert X B' = Λ.erase X \ B' := by
      ext Y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hZΛ_pos : 0 < polymerZ incompat z Λ := hpos Λ Finset.Subset.rfl
    have hZE_pos : 0 < polymerZ incompat z (Λ.erase X) := hpos (Λ.erase X) hsub_erase
    have hfact : polymerZ incompat z (Λ \ insert X B') / polymerZ incompat z Λ =
        (polymerZ incompat z (Λ.erase X \ B') / polymerZ incompat z (Λ.erase X)) *
        (polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ) := by
      rw [hsdiff]
      field_simp [hZΛ_pos.ne', hZE_pos.ne']
    have hstep_low : Real.exp (-a X) ≤ polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ := by
      have hhi := hhigh Λ Finset.Subset.rfl X hXΛ
      rw [le_div_iff₀ hZΛ_pos]
      have h1 : polymerZ incompat z Λ ≤ Real.exp (a X) * polymerZ incompat z (Λ.erase X) :=
        (div_le_iff₀ hZE_pos).mp hhi
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a X)).le
      have h3 : Real.exp (-a X) * (Real.exp (a X) * polymerZ incompat z (Λ.erase X)) =
          polymerZ incompat z (Λ.erase X) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
    have hstep_high : polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ ≤ Real.exp (a X) := by
      have hlo := hlow Λ Finset.Subset.rfl X hXΛ
      rw [div_le_iff₀ hZΛ_pos]
      have h1 : Real.exp (-a X) * polymerZ incompat z (Λ.erase X) ≤ polymerZ incompat z Λ :=
        (le_div_iff₀ hZE_pos).mp hlo
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a X)).le
      have h3 : Real.exp (a X) * (Real.exp (-a X) * polymerZ incompat z (Λ.erase X)) =
          polymerZ incompat z (Λ.erase X) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    rw [hfact, Finset.sum_insert hXB']
    constructor
    · rw [neg_add, Real.exp_add, mul_comm (Real.exp (-a X))]
      exact mul_le_mul ih_low hstep_low (Real.exp_pos _).le (by
        exact (Real.exp_pos _).le.trans ih_low)
    · rw [Real.exp_add, mul_comm (Real.exp (a X))]
      exact mul_le_mul ih_high hstep_high (div_pos hZE_pos hZΛ_pos).le (Real.exp_pos _).le

/-- Strong-induction core under the exact Dobrushin / Fernández–Procacci condition. -/
private lemma kp_core_induction (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) :
    ∀ Λ : Finset P,
      0 < polymerZ incompat z Λ ∧
      (∀ X ∈ Λ, Real.exp (-a X) ≤ polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X)) ∧
      (∀ X ∈ Λ, polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X) ≤
        2 - Real.exp (-a X)) := by
  intro Λ
  suffices h : ∀ n : ℕ, ∀ Γ : Finset P, Γ.card = n →
      0 < polymerZ incompat z Γ ∧
      (∀ X ∈ Γ, Real.exp (-a X) ≤ polymerZ incompat z Γ / polymerZ incompat z (Γ.erase X)) ∧
      (∀ X ∈ Γ, polymerZ incompat z Γ / polymerZ incompat z (Γ.erase X) ≤
        2 - Real.exp (-a X)) from h Λ.card Λ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Γ hcard
    by_cases hne : Γ.Nonempty
    · obtain ⟨X₀, hX₀⟩ := hne
      have hcard_lt : ∀ Λ' : Finset P, Λ' ⊆ Γ.erase X₀ → Λ'.card < n := fun Λ' hsub => by
        rw [← hcard]
        exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hX₀)
      -- First prove the ratio bounds for every `X ∈ Γ` (using IH on `Γ.erase X`).
      have hratio : ∀ X ∈ Γ,
          Real.exp (-a X) ≤ polymerZ incompat z Γ / polymerZ incompat z (Γ.erase X) ∧
          polymerZ incompat z Γ / polymerZ incompat z (Γ.erase X) ≤ 2 - Real.exp (-a X) := by
        intro X hX
        have hlt_erase : ∀ Λ' : Finset P, Λ' ⊆ Γ.erase X → Λ'.card < n := fun Λ' hsub => by
          rw [← hcard]
          exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hX)
        have hpos_sub : ∀ Λ' : Finset P, Λ' ⊆ Γ.erase X → 0 < polymerZ incompat z Λ' :=
          fun Λ' hsub => (ih Λ'.card (hlt_erase Λ' hsub) Λ' rfl).1
        have hlow_sub : ∀ Λ' : Finset P, Λ' ⊆ Γ.erase X → ∀ Y ∈ Λ',
            Real.exp (-a Y) ≤ polymerZ incompat z Λ' / polymerZ incompat z (Λ'.erase Y) :=
          fun Λ' hsub => (ih Λ'.card (hlt_erase Λ' hsub) Λ' rfl).2.1
        have hhigh_sub : ∀ Λ' : Finset P, Λ' ⊆ Γ.erase X → ∀ Y ∈ Λ',
            polymerZ incompat z Λ' / polymerZ incompat z (Λ'.erase Y) ≤ Real.exp (a Y) :=
          fun Λ' hsub Y hY =>
            ((ih Λ'.card (hlt_erase Λ' hsub) Λ' rfl).2.2 Y hY).trans
              (two_sub_exp_neg_le_exp (a Y))
        let B : Finset P := (Γ.erase X) ∩ closedNbhd incompat X
        have hB_sub_erase : B ⊆ Γ.erase X := Finset.inter_subset_left
        have hB_sub_nbhd : B ⊆ (closedNbhd incompat X).erase X := by
          intro Y hY
          simp only [B, Finset.mem_inter, Finset.mem_erase] at hY ⊢
          exact ⟨hY.1.1, hY.2⟩
        have hsdiff_eq : Γ.erase X \ B = Γ \ closedNbhd incompat X := by
          ext Y
          simp only [B, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter]
          constructor
          · rintro ⟨⟨hneYX, hYΓ⟩, hnot⟩
            exact ⟨hYΓ, fun hN => hnot ⟨⟨hneYX, hYΓ⟩, hN⟩⟩
          · rintro ⟨hYΓ, hnotN⟩
            have hneYX : Y ≠ X := fun heq => hnotN (heq ▸ mem_closedNbhd_self incompat hrefl X)
            exact ⟨⟨hneYX, hYΓ⟩, fun ⟨_, hN⟩ => hnotN hN⟩
        have hZE_pos : 0 < polymerZ incompat z (Γ.erase X) :=
          hpos_sub (Γ.erase X) Finset.Subset.rfl
        have hZN_pos : 0 < polymerZ incompat z (Γ \ closedNbhd incompat X) := by
          rw [← hsdiff_eq]
          exact hpos_sub (Γ.erase X \ B) Finset.sdiff_subset
        have hsub_ratio := (subset_ratio_bounds_of_local incompat hB_sub_erase
          hpos_sub hlow_sub hhigh_sub).2
        rw [hsdiff_eq] at hsub_ratio
        have hsum_mono : ∑ Y ∈ B, a Y ≤ ∑ Y ∈ (closedNbhd incompat X).erase X, a Y :=
          Finset.sum_le_sum_of_subset_of_nonneg hB_sub_nbhd (fun Y _ _ => hDF.1 Y)
        have hratio_nbhd :
            polymerZ incompat z (Γ \ closedNbhd incompat X) / polymerZ incompat z (Γ.erase X) ≤
              Real.exp (∑ Y ∈ (closedNbhd incompat X).erase X, a Y) :=
          hsub_ratio.trans (Real.exp_le_exp.mpr hsum_mono)
        have hsplit := polymerZ_split incompat hrefl hsymm z hX
        have hdiv : polymerZ incompat z Γ / polymerZ incompat z (Γ.erase X) =
            1 + z X * (polymerZ incompat z (Γ \ closedNbhd incompat X) /
              polymerZ incompat z (Γ.erase X)) := by
          rw [hsplit]
          field_simp [hZE_pos.ne']
        have hdelta_abs :
            |z X * (polymerZ incompat z (Γ \ closedNbhd incompat X) /
              polymerZ incompat z (Γ.erase X))| ≤ 1 - Real.exp (-a X) := by
          rw [abs_mul, abs_of_pos (div_pos hZN_pos hZE_pos)]
          exact (mul_le_mul_of_nonneg_left hratio_nbhd (abs_nonneg _)).trans (hDF.2 X)
        have hbounds := abs_le.mp hdelta_abs
        rw [hdiv]
        constructor <;> linarith
      have hZE0_pos : 0 < polymerZ incompat z (Γ.erase X₀) :=
        (ih (Γ.erase X₀).card (hcard_lt (Γ.erase X₀) Finset.Subset.rfl) (Γ.erase X₀) rfl).1
      have hZ_pos : 0 < polymerZ incompat z Γ := by
        have hlo := (hratio X₀ hX₀).1
        have hmul := (le_div_iff₀ hZE0_pos).mp hlo
        exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZE0_pos) hmul
      exact ⟨hZ_pos, fun X hX => (hratio X hX).1, fun X hX => (hratio X hX).2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨by simp, fun X hX => absurd hX (Finset.notMem_empty X),
        fun X hX => absurd hX (Finset.notMem_empty X)⟩

/-- Strict positivity of `polymerZ` for all finite volumes `Λ` under `SatisfiesDobrushinFP`. -/
theorem polymerZ_pos (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) (Λ : Finset P) :
    0 < polymerZ incompat z Λ :=
  (kp_core_induction incompat hrefl hsymm hDF Λ).1

/-- Lower single-removal ratio bound `exp(-a X) ≤ Z(Λ) / Z(Λ \ {X})`. -/
theorem polymerZ_ratio_lower (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) {Λ : Finset P} {X : P} (hX : X ∈ Λ) :
    Real.exp (-a X) ≤ polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X) :=
  (kp_core_induction incompat hrefl hsymm hDF Λ).2.1 X hX

/-- Sharp upper single-removal ratio bound `Z(Λ) / Z(Λ \ {X}) ≤ 2 - exp(-a X)`. -/
theorem polymerZ_ratio_upper (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) {Λ : Finset P} {X : P} (hX : X ∈ Λ) :
    polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X) ≤ 2 - Real.exp (-a X) :=
  (kp_core_induction incompat hrefl hsymm hDF Λ).2.2 X hX

/-- Upper single-removal ratio bound `Z(Λ) / Z(Λ \ {X}) ≤ exp(a X)`. -/
theorem polymerZ_ratio_le_exp (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) {Λ : Finset P} {X : P} (hX : X ∈ Λ) :
    polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X) ≤ Real.exp (a X) :=
  (polymerZ_ratio_upper incompat hrefl hsymm hDF hX).trans (two_sub_exp_neg_le_exp (a X))

/-- Reciprocal single-removal ratio bound `Z(Λ \ {X}) / Z(Λ) ≤ exp(a X)`. -/
theorem polymerZ_erase_ratio_le_exp (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) {Λ : Finset P} {X : P} (hX : X ∈ Λ) :
    polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ ≤ Real.exp (a X) := by
  have hZ_pos := polymerZ_pos incompat hrefl hsymm hDF Λ
  have hZE_pos := polymerZ_pos incompat hrefl hsymm hDF (Λ.erase X)
  have hlo := polymerZ_ratio_lower incompat hrefl hsymm hDF hX
  rw [div_le_iff₀ hZ_pos]
  have h1 := (le_div_iff₀ hZE_pos).mp hlo
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a X)).le
  have h3 : Real.exp (a X) * (Real.exp (-a X) * polymerZ incompat z (Λ.erase X)) =
      polymerZ incompat z (Λ.erase X) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- Helper: exact subset ratio bound `Z(Λ \ B) / Z(Λ) ≤ exp(∑_{X ∈ B} a X)` for any `B ⊆ Λ`. -/
theorem polymer_subset_ratio_upper (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) {Λ B : Finset P} (hB : B ⊆ Λ) :
    polymerZ incompat z (Λ \ B) / polymerZ incompat z Λ ≤ Real.exp (∑ X ∈ B, a X) :=
  (subset_ratio_bounds_of_local incompat hB
    (fun Λ' _ => polymerZ_pos incompat hrefl hsymm hDF Λ')
    (fun _ _ _ hX => polymerZ_ratio_lower incompat hrefl hsymm hDF hX)
    (fun _ _ _ hX => polymerZ_ratio_le_exp incompat hrefl hsymm hDF hX)).2

/-- Helper: exact subset ratio lower bound `exp(-(∑_{X ∈ B} a X)) ≤ Z(Λ \ B) / Z(Λ)`
for any `B ⊆ Λ`. -/
theorem polymer_subset_ratio_lower (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) {Λ B : Finset P} (hB : B ⊆ Λ) :
    Real.exp (-(∑ X ∈ B, a X)) ≤ polymerZ incompat z (Λ \ B) / polymerZ incompat z Λ :=
  (subset_ratio_bounds_of_local incompat hB
    (fun Λ' _ => polymerZ_pos incompat hrefl hsymm hDF Λ')
    (fun _ _ _ hX => polymerZ_ratio_lower incompat hrefl hsymm hDF hX)
    (fun _ _ _ hX => polymerZ_ratio_le_exp incompat hrefl hsymm hDF hX)).1

/-- Helper: neighborhood ratio bound `Z(Λ \ N[X]) / Z(Λ \ {X}) ≤ exp(∑_{Y ∈ N[X] \ {X}} a Y)`. -/
private lemma polymerZ_nbhd_div_erase_le (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) {Λ : Finset P} {X : P} :
    polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z (Λ.erase X) ≤
      Real.exp (∑ Y ∈ (closedNbhd incompat X).erase X, a Y) := by
  let B : Finset P := (Λ.erase X) ∩ closedNbhd incompat X
  have hB_sub_erase : B ⊆ Λ.erase X := Finset.inter_subset_left
  have hB_sub_nbhd : B ⊆ (closedNbhd incompat X).erase X := by
    intro Y hY
    simp only [B, Finset.mem_inter, Finset.mem_erase] at hY ⊢
    exact ⟨hY.1.1, hY.2⟩
  have hsdiff_eq : Λ.erase X \ B = Λ \ closedNbhd incompat X := by
    ext Y
    simp only [B, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hneYX, hYΛ⟩, hnot⟩
      exact ⟨hYΛ, fun hN => hnot ⟨⟨hneYX, hYΛ⟩, hN⟩⟩
    · rintro ⟨hYΛ, hnotN⟩
      have hneYX : Y ≠ X := fun heq => hnotN (heq ▸ mem_closedNbhd_self incompat hrefl X)
      exact ⟨⟨hneYX, hYΛ⟩, fun ⟨_, hN⟩ => hnotN hN⟩
  have h := polymer_subset_ratio_upper incompat hrefl hsymm hDF hB_sub_erase
  rw [hsdiff_eq] at h
  exact h.trans (Real.exp_le_exp.mpr
    (Finset.sum_le_sum_of_subset_of_nonneg hB_sub_nbhd (fun Y _ _ => hDF.1 Y)))

/-- Exact pinned polymer density bound #1:
`|z X * Z(Λ \ N[X]) / Z(Λ)| ≤ exp(a X) - 1`. -/
theorem polymerZ_pinned_le_exp_sub_one (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) {Λ : Finset P} {X : P} (hX : X ∈ Λ) :
    |z X * polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z Λ| ≤
      Real.exp (a X) - 1 := by
  have hZ_pos := polymerZ_pos incompat hrefl hsymm hDF Λ
  have hZE_pos := polymerZ_pos incompat hrefl hsymm hDF (Λ.erase X)
  have hZN_pos := polymerZ_pos incompat hrefl hsymm hDF (Λ \ closedNbhd incompat X)
  have hfact : |z X * polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z Λ| =
      (|z X| * (polymerZ incompat z (Λ \ closedNbhd incompat X) /
        polymerZ incompat z (Λ.erase X))) *
      (polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ) := by
    rw [abs_div, abs_mul, abs_of_pos hZ_pos, abs_of_pos hZN_pos]
    field_simp [hZ_pos.ne', hZE_pos.ne']
  have hnbhd := polymerZ_nbhd_div_erase_le incompat hrefl hsymm hDF (Λ := Λ) (X := X)
  have h1 : |z X| * (polymerZ incompat z (Λ \ closedNbhd incompat X) /
      polymerZ incompat z (Λ.erase X)) ≤ 1 - Real.exp (-a X) :=
    (mul_le_mul_of_nonneg_left hnbhd (abs_nonneg _)).trans (hDF.2 X)
  have h2 : polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ ≤ Real.exp (a X) :=
    polymerZ_erase_ratio_le_exp incompat hrefl hsymm hDF hX
  have h3 : (1 - Real.exp (-a X)) * Real.exp (a X) = Real.exp (a X) - 1 := by
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hfact, ← h3]
  exact mul_le_mul h1 h2 (div_pos hZE_pos hZ_pos).le (by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hDF.1 X))])

/-- Exact pinned polymer density bound #2:
`|z X * Z(Λ \ N[X]) / Z(Λ)| ≤ |z X| * exp(∑_{Y ∈ N[X]} a Y)`. -/
theorem polymerZ_pinned_le_activity_exp_closedNbhd (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) {Λ : Finset P} {X : P} (hX : X ∈ Λ) :
    |z X * polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z Λ| ≤
      |z X| * Real.exp (∑ Y ∈ closedNbhd incompat X, a Y) := by
  have hZ_pos := polymerZ_pos incompat hrefl hsymm hDF Λ
  have hZE_pos := polymerZ_pos incompat hrefl hsymm hDF (Λ.erase X)
  have hZN_pos := polymerZ_pos incompat hrefl hsymm hDF (Λ \ closedNbhd incompat X)
  have hfact : |z X * polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z Λ| =
      |z X| * ((polymerZ incompat z (Λ \ closedNbhd incompat X) /
        polymerZ incompat z (Λ.erase X)) *
      (polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ)) := by
    rw [abs_div, abs_mul, abs_of_pos hZ_pos, abs_of_pos hZN_pos]
    field_simp [hZ_pos.ne', hZE_pos.ne']
  have hnbhd := polymerZ_nbhd_div_erase_le incompat hrefl hsymm hDF (Λ := Λ) (X := X)
  have h2 : polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ ≤ Real.exp (a X) :=
    polymerZ_erase_ratio_le_exp incompat hrefl hsymm hDF hX
  have hmul : (polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z (Λ.erase X)) *
      (polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ) ≤
      Real.exp (∑ Y ∈ (closedNbhd incompat X).erase X, a Y) * Real.exp (a X) :=
    mul_le_mul hnbhd h2 (div_pos hZE_pos hZ_pos).le (Real.exp_pos _).le
  have hexp : Real.exp (∑ Y ∈ (closedNbhd incompat X).erase X, a Y) * Real.exp (a X) =
      Real.exp (∑ Y ∈ closedNbhd incompat X, a Y) := by
    rw [← Real.exp_add, Finset.sum_erase_add _ _ (mem_closedNbhd_self incompat hrefl X)]
  rw [hfact, ← hexp]
  exact mul_le_mul_of_nonneg_left hmul (abs_nonneg _)

/-- **Theorem 1 (`kotecky_preiss_inductive_pinning`):**
Under the exact Dobrushin / Fernández–Procacci condition
`(∀ X, 0 ≤ a X) ∧ ∀ X, |z X| * exp(∑_{Y ∈ N[X] \ {X}} a Y) ≤ 1 - exp(-a X)`,
every finite volume `Λ : Finset P` satisfies:
1. strict positivity `0 < Z(Λ)`,
2. lower ratio bound `exp(-a X) ≤ Z(Λ) / Z(Λ \ {X})`,
3. reciprocal upper ratio bound `Z(Λ \ {X}) / Z(Λ) ≤ exp(a X)`,
4. sharp upper ratio bound `Z(Λ) / Z(Λ \ {X}) ≤ 2 - exp(-a X)` and `≤ exp(a X)`,
5. exact pinned polymer density bounds
   `|z X * Z(Λ \ N[X]) / Z(Λ)| ≤ exp(a X) - 1`
   and `≤ |z X| * exp(∑_{Y ∈ N[X]} a Y)`. -/
theorem kotecky_preiss_inductive_pinning (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) (Λ : Finset P) :
    0 < polymerZ incompat z Λ ∧
    (∀ X ∈ Λ, Real.exp (-a X) ≤ polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X)) ∧
    (∀ X ∈ Λ, polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ ≤ Real.exp (a X)) ∧
    (∀ X ∈ Λ, polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X) ≤ 2 - Real.exp (-a X) ∧
      2 - Real.exp (-a X) ≤ Real.exp (a X)) ∧
    (∀ X ∈ Λ,
      |z X * polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z Λ| ≤
        Real.exp (a X) - 1 ∧
      |z X * polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z Λ| ≤
        |z X| * Real.exp (∑ Y ∈ closedNbhd incompat X, a Y)) := by
  refine ⟨polymerZ_pos incompat hrefl hsymm hDF Λ,
    fun X hX => polymerZ_ratio_lower incompat hrefl hsymm hDF hX,
    fun X hX => polymerZ_erase_ratio_le_exp incompat hrefl hsymm hDF hX,
    fun X hX => ⟨polymerZ_ratio_upper incompat hrefl hsymm hDF hX,
      two_sub_exp_neg_le_exp (a X)⟩,
    fun X hX => ⟨polymerZ_pinned_le_exp_sub_one incompat hrefl hsymm hDF hX,
      polymerZ_pinned_le_activity_exp_closedNbhd incompat hrefl hsymm hDF hX⟩⟩

/-- **Classic Kotecký–Preiss (1986) Corollary:**
Under `∀ X, ∑_{Y ∈ N[X]} |z Y| * exp(a Y) ≤ a X`, all conclusions of
`kotecky_preiss_inductive_pinning` hold with the even sharper weight
`kpWeight z a X = |z X| * exp(a X) ≤ a X`, and in particular hold for `a` itself with the
classic pinned bound `|z X * Z(Λ \ N[X]) / Z(Λ)| ≤ |z X| * exp(a X)`. -/
theorem kotecky_preiss_classic_inductive_pinning (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hKP : SatisfiesKoteckyPreiss incompat z a) (Λ : Finset P) :
    0 < polymerZ incompat z Λ ∧
    (∀ X ∈ Λ, Real.exp (-a X) ≤ polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X)) ∧
    (∀ X ∈ Λ, polymerZ incompat z (Λ.erase X) / polymerZ incompat z Λ ≤ Real.exp (a X)) ∧
    (∀ X ∈ Λ, polymerZ incompat z Λ / polymerZ incompat z (Λ.erase X) ≤ 2 - Real.exp (-a X) ∧
      2 - Real.exp (-a X) ≤ Real.exp (a X)) ∧
    (∀ X ∈ Λ,
      |z X * polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z Λ| ≤
        Real.exp (a X) - 1 ∧
      |z X * polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z Λ| ≤
        |z X| * Real.exp (a X)) := by
  have hDF := kotecky_preiss_implies_dobrushin_fp incompat hrefl hKP
  have h := kotecky_preiss_inductive_pinning incompat hrefl hsymm hDF Λ
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have hle := kpWeight_le_of_kp incompat hrefl hKP X
    exact (Real.exp_le_exp.mpr (neg_le_neg hle)).trans (h.2.1 X hX)
  · intro X hX
    have hle := kpWeight_le_of_kp incompat hrefl hKP X
    exact (h.2.2.1 X hX).trans (Real.exp_le_exp.mpr hle)
  · intro X hX
    have hle := kpWeight_le_of_kp incompat hrefl hKP X
    refine ⟨(h.2.2.2.1 X hX).1.trans ?_, two_sub_exp_neg_le_exp (a X)⟩
    linarith [Real.exp_le_exp.mpr (neg_le_neg hle)]
  · intro X hX
    have hle := kpWeight_le_of_kp incompat hrefl hKP X
    refine ⟨(h.2.2.2.2 X hX).1.trans ?_, (h.2.2.2.2 X hX).2.trans ?_⟩
    · linarith [Real.exp_le_exp.mpr hle]
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hKP X)) (abs_nonneg _)

end InductivePinning

/-! ## Section 4: Theorem 2 — Exact Extensive Free-Energy Bound (Zero `L⁴` Blowup) -/

section ExtensiveFreeEnergy

variable {P : Type*} [Fintype P] [DecidableEq P]
variable (incompat : P → P → Prop) [DecidableRel incompat]

/-- **Theorem 2 (`polymer_logZ_extensive_bound`):**
Under `SatisfiesDobrushinFP`, the finite-volume free energy satisfies the exact extensive bound
`|log Z(Λ)| ≤ ∑_{X ∈ Λ} a X` with zero volume-factor blowup. -/
theorem polymer_logZ_extensive_bound (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) (Λ : Finset P) :
    |Real.log (polymerZ incompat z Λ)| ≤ ∑ X ∈ Λ, a X := by
  induction Λ using Finset.induction_on with
  | empty =>
    simp
  | @insert X Λ' hXΛ' ih =>
    have hXmem : X ∈ insert X Λ' := Finset.mem_insert_self X Λ'
    have herase : (insert X Λ').erase X = Λ' := Finset.erase_insert hXΛ'
    have hZ_pos := polymerZ_pos incompat hrefl hsymm hDF (insert X Λ')
    have hZ'_pos := polymerZ_pos incompat hrefl hsymm hDF Λ'
    have hlo : Real.exp (-a X) ≤ polymerZ incompat z (insert X Λ') / polymerZ incompat z Λ' := by
      simpa [herase] using polymerZ_ratio_lower incompat hrefl hsymm hDF hXmem
    have hhi : polymerZ incompat z (insert X Λ') / polymerZ incompat z Λ' ≤ Real.exp (a X) := by
      simpa [herase] using polymerZ_ratio_le_exp incompat hrefl hsymm hDF hXmem
    have hstep_lo : -a X ≤ Real.log (polymerZ incompat z (insert X Λ')) -
        Real.log (polymerZ incompat z Λ') := by
      rw [← Real.log_div hZ_pos.ne' hZ'_pos.ne']
      calc -a X = Real.log (Real.exp (-a X)) := (Real.log_exp _).symm
        _ ≤ Real.log (polymerZ incompat z (insert X Λ') / polymerZ incompat z Λ') :=
          Real.log_le_log (Real.exp_pos _) hlo
    have hstep_hi : Real.log (polymerZ incompat z (insert X Λ')) -
        Real.log (polymerZ incompat z Λ') ≤ a X := by
      rw [← Real.log_div hZ_pos.ne' hZ'_pos.ne']
      calc Real.log (polymerZ incompat z (insert X Λ') / polymerZ incompat z Λ')
          ≤ Real.log (Real.exp (a X)) := Real.log_le_log (div_pos hZ_pos hZ'_pos) hhi
        _ = a X := Real.log_exp _
    have hstep_abs : |Real.log (polymerZ incompat z (insert X Λ')) -
        Real.log (polymerZ incompat z Λ')| ≤ a X :=
      abs_le.mpr ⟨hstep_lo, hstep_hi⟩
    rw [Finset.sum_insert hXΛ']
    calc |Real.log (polymerZ incompat z (insert X Λ'))|
        = |(Real.log (polymerZ incompat z (insert X Λ')) - Real.log (polymerZ incompat z Λ')) +
            Real.log (polymerZ incompat z Λ')| := by ring_nf
      _ ≤ |Real.log (polymerZ incompat z (insert X Λ')) - Real.log (polymerZ incompat z Λ')| +
            |Real.log (polymerZ incompat z Λ')| := abs_add_le _ _
      _ ≤ a X + ∑ Y ∈ Λ', a Y := add_le_add hstep_abs ih

/-- Uniform extensive free-energy corollary: if `∀ X ∈ Λ, a X ≤ a_max`, then
`|log Z(Λ)| ≤ |Λ| * a_max`. -/
theorem polymer_logZ_uniform_bound (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a)
    {Λ : Finset P} {a_max : ℝ} (hmax : ∀ X ∈ Λ, a X ≤ a_max) :
    |Real.log (polymerZ incompat z Λ)| ≤ (Λ.card : ℝ) * a_max := by
  calc |Real.log (polymerZ incompat z Λ)|
      ≤ ∑ X ∈ Λ, a X := polymer_logZ_extensive_bound incompat hrefl hsymm hDF Λ
    _ ≤ ∑ _X ∈ Λ, a_max := Finset.sum_le_sum hmax
    _ = (Λ.card : ℝ) * a_max := by simp

/-- Classic Kotecký–Preiss extensive free-energy bound:
`|log Z(Λ)| ≤ ∑_{X ∈ Λ} |z X| * exp(a X) ≤ ∑_{X ∈ Λ} a X`. -/
theorem polymer_logZ_extensive_bound_kp (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hKP : SatisfiesKoteckyPreiss incompat z a) (Λ : Finset P) :
    |Real.log (polymerZ incompat z Λ)| ≤ ∑ X ∈ Λ, kpWeight z a X ∧
    ∑ X ∈ Λ, kpWeight z a X ≤ ∑ X ∈ Λ, a X :=
  ⟨polymer_logZ_extensive_bound incompat hrefl hsymm
      (kotecky_preiss_implies_dobrushin_fp incompat hrefl hKP) Λ,
   Finset.sum_le_sum (fun X _ => kpWeight_le_of_kp incompat hrefl hKP X)⟩

/-- Classic Kotecký–Preiss uniform extensive free-energy bound. -/
theorem polymer_logZ_uniform_bound_kp (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hKP : SatisfiesKoteckyPreiss incompat z a)
    {Λ : Finset P} {a_max : ℝ} (hmax : ∀ X ∈ Λ, a X ≤ a_max) :
    |Real.log (polymerZ incompat z Λ)| ≤ (Λ.card : ℝ) * a_max :=
  let h := polymer_logZ_extensive_bound_kp incompat hrefl hsymm hKP Λ
  (h.1.trans h.2).trans (by
    calc ∑ X ∈ Λ, a X ≤ ∑ _X ∈ Λ, a_max := Finset.sum_le_sum hmax
      _ = (Λ.card : ℝ) * a_max := by simp)

end ExtensiveFreeEnergy

/-! ## Section 5: Theorem 3 — Exact Subset Ratio & Polymer Pinning / Decoupling Bounds -/

section SubsetRatioAndDecoupling

variable {P : Type*} [Fintype P] [DecidableEq P]
variable (incompat : P → P → Prop) [DecidableRel incompat]

/-- Exact compatible-cluster pinning bounds (simultaneously proving all three upper bounds
by induction on `Γ`). -/
private lemma polymer_cluster_pinning_aux (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a)
    {Γ : Finset P} (hcomp : isCompatible incompat Γ) :
    ∀ {Λ : Finset P}, Γ ⊆ Λ →
      |∏ X ∈ Γ, z X| * polymerZ incompat z (Λ \ Γ.biUnion (closedNbhd incompat)) /
        polymerZ incompat z Λ ≤ ∏ X ∈ Γ, (Real.exp (a X) - 1) ∧
      |∏ X ∈ Γ, z X| * polymerZ incompat z (Λ \ Γ.biUnion (closedNbhd incompat)) /
        polymerZ incompat z Λ ≤
          ∏ X ∈ Γ, (|z X| * Real.exp (∑ Y ∈ closedNbhd incompat X, a Y)) := by
  induction Γ using Finset.induction_on with
  | empty =>
    intro Λ _
    have hZ : polymerZ incompat z Λ ≠ 0 := (polymerZ_pos incompat hrefl hsymm hDF Λ).ne'
    simp [div_self hZ]
  | @insert X Γ' hXΓ' ih =>
    intro Λ hsub
    have hXΛ : X ∈ Λ := hsub (Finset.mem_insert_self X Γ')
    have hcomp_iff := (isCompatible_insert_iff incompat hsymm).mp hcomp
    have hΓ'_sub : Γ' ⊆ Λ \ closedNbhd incompat X := by
      intro Y hY
      rw [Finset.mem_sdiff, mem_closedNbhd_iff]
      exact ⟨hsub (Finset.mem_insert_of_mem hY),
        hcomp_iff.2 Y hY (fun heq => hXΓ' (heq ▸ hY))⟩
    obtain ⟨ih1, ih2⟩ := ih hcomp_iff.1 hΓ'_sub
    have hsdiff_eq :
        Λ \ (insert X Γ').biUnion (closedNbhd incompat) =
          (Λ \ closedNbhd incompat X) \ Γ'.biUnion (closedNbhd incompat) := by
      ext Y
      simp only [Finset.mem_sdiff, Finset.biUnion_insert, Finset.mem_union]
      tauto
    have hZΛ_pos := polymerZ_pos incompat hrefl hsymm hDF Λ
    have hZN_pos := polymerZ_pos incompat hrefl hsymm hDF (Λ \ closedNbhd incompat X)
    have hZU_pos := polymerZ_pos incompat hrefl hsymm hDF
      ((Λ \ closedNbhd incompat X) \ Γ'.biUnion (closedNbhd incompat))
    have hfact :
        |∏ Y ∈ insert X Γ', z Y| * polymerZ incompat z
          (Λ \ (insert X Γ').biUnion (closedNbhd incompat)) / polymerZ incompat z Λ =
        |z X * polymerZ incompat z (Λ \ closedNbhd incompat X) / polymerZ incompat z Λ| *
        (|∏ Y ∈ Γ', z Y| * polymerZ incompat z
          ((Λ \ closedNbhd incompat X) \ Γ'.biUnion (closedNbhd incompat)) /
          polymerZ incompat z (Λ \ closedNbhd incompat X)) := by
      rw [hsdiff_eq, Finset.prod_insert hXΓ', abs_mul, abs_div, abs_mul,
        abs_of_pos hZN_pos, abs_of_pos hZΛ_pos]
      field_simp [hZN_pos.ne', hZΛ_pos.ne']
    have hnonneg_tail : 0 ≤ |∏ Y ∈ Γ', z Y| * polymerZ incompat z
        ((Λ \ closedNbhd incompat X) \ Γ'.biUnion (closedNbhd incompat)) /
        polymerZ incompat z (Λ \ closedNbhd incompat X) :=
      div_nonneg (mul_nonneg (abs_nonneg _) hZU_pos.le) hZN_pos.le
    rw [hfact, Finset.prod_insert hXΓ', Finset.prod_insert hXΓ']
    constructor
    · exact mul_le_mul (polymerZ_pinned_le_exp_sub_one incompat hrefl hsymm hDF hXΛ) ih1
        hnonneg_tail (by linarith [Real.one_le_exp (hDF.1 X)])
    · exact mul_le_mul (polymerZ_pinned_le_activity_exp_closedNbhd incompat hrefl hsymm hDF hXΛ)
        ih2 hnonneg_tail (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

/-- **Theorem 3 (`polymer_subset_ratio_and_decoupling`):**
Under `SatisfiesDobrushinFP incompat z a`, for every finite volume `Λ : Finset P`:
1. For any subset `B ⊆ Λ`, exact two-sided decoupling ratio bounds:
   `exp(-(∑_{X ∈ B} a X)) ≤ Z(Λ \ B) / Z(Λ) ≤ exp(∑_{X ∈ B} a X)`.
2. For any compatible cluster `Γ ⊆ Λ`, exact pinned cluster probability bounds:
   - `|∏_{X ∈ Γ} z X| * Z(Λ \ ⋃_{X ∈ Γ} N[X]) / Z(Λ) ≤ ∏_{X ∈ Γ} (exp(a X) - 1)`,
   - `|∏_{X ∈ Γ} z X| * Z(Λ \ ⋃_{X ∈ Γ} N[X]) / Z(Λ) ≤ exp(∑_{X ∈ Γ} a X)`,
   - `|∏_{X ∈ Γ} z X| * Z(Λ \ ⋃_{X ∈ Γ} N[X]) / Z(Λ) ≤ ∏_{X ∈ Γ} (|z X| * exp(∑_{Y ∈ N[X]} a Y))`. -/
theorem polymer_subset_ratio_and_decoupling (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hDF : SatisfiesDobrushinFP incompat z a) (Λ : Finset P) :
    (∀ B : Finset P, B ⊆ Λ →
      Real.exp (-(∑ X ∈ B, a X)) ≤ polymerZ incompat z (Λ \ B) / polymerZ incompat z Λ ∧
      polymerZ incompat z (Λ \ B) / polymerZ incompat z Λ ≤ Real.exp (∑ X ∈ B, a X)) ∧
    (∀ Γ : Finset P, Γ ⊆ Λ → isCompatible incompat Γ →
      |∏ X ∈ Γ, z X| * polymerZ incompat z (Λ \ Γ.biUnion (closedNbhd incompat)) /
        polymerZ incompat z Λ ≤ ∏ X ∈ Γ, (Real.exp (a X) - 1) ∧
      |∏ X ∈ Γ, z X| * polymerZ incompat z (Λ \ Γ.biUnion (closedNbhd incompat)) /
        polymerZ incompat z Λ ≤ Real.exp (∑ X ∈ Γ, a X) ∧
      |∏ X ∈ Γ, z X| * polymerZ incompat z (Λ \ Γ.biUnion (closedNbhd incompat)) /
        polymerZ incompat z Λ ≤
          ∏ X ∈ Γ, (|z X| * Real.exp (∑ Y ∈ closedNbhd incompat X, a Y))) := by
  refine ⟨fun B hB =>
    ⟨polymer_subset_ratio_lower incompat hrefl hsymm hDF hB,
     polymer_subset_ratio_upper incompat hrefl hsymm hDF hB⟩, ?_⟩
  intro Γ hsub hcomp
  obtain ⟨h1, h2⟩ := polymer_cluster_pinning_aux incompat hrefl hsymm hDF hcomp hsub
  have hprod_le_exp : ∏ X ∈ Γ, (Real.exp (a X) - 1) ≤ Real.exp (∑ X ∈ Γ, a X) := by
    rw [Real.exp_sum]
    clear h1 h2 hsub hcomp
    induction Γ using Finset.induction_on with
    | empty => simp
    | @insert X Γ' hX ih =>
      rw [Finset.prod_insert hX, Finset.prod_insert hX]
      exact mul_le_mul (by linarith) ih
        (Finset.prod_nonneg fun Y _ => by linarith [Real.one_le_exp (hDF.1 Y)])
        (Real.exp_pos _).le
  exact ⟨h1, h1.trans hprod_le_exp, h2⟩

/-- **Classic Kotecký–Preiss Subset Ratio & Pinned-Cluster Corollary:**
Under `∀ X, ∑_{Y ∈ N[X]} |z Y| * exp(a Y) ≤ a X`, for any `Λ : Finset P`:
1. For any `B ⊆ Λ`:
   `exp(-(∑_{X ∈ B} a X)) ≤ Z(Λ \ B) / Z(Λ) ≤ exp(∑_{X ∈ B} a X)`.
2. For any compatible cluster `Γ ⊆ Λ`:
   `|∏_{X ∈ Γ} z X| * Z(Λ \ ⋃_{X ∈ Γ} N[X]) / Z(Λ) ≤ (∏_{X ∈ Γ} |z X|) * exp(∑_{X ∈ Γ} a X)`
   and `≤ exp(∑_{X ∈ Γ} a X)`. -/
theorem polymer_subset_ratio_and_decoupling_kp (hrefl : ∀ X : P, incompat X X)
    (hsymm : ∀ X Y : P, incompat X Y → incompat Y X)
    {z a : P → ℝ} (hKP : SatisfiesKoteckyPreiss incompat z a) (Λ : Finset P) :
    (∀ B : Finset P, B ⊆ Λ →
      Real.exp (-(∑ X ∈ B, a X)) ≤ polymerZ incompat z (Λ \ B) / polymerZ incompat z Λ ∧
      polymerZ incompat z (Λ \ B) / polymerZ incompat z Λ ≤ Real.exp (∑ X ∈ B, a X)) ∧
    (∀ Γ : Finset P, Γ ⊆ Λ → isCompatible incompat Γ →
      |∏ X ∈ Γ, z X| * polymerZ incompat z (Λ \ Γ.biUnion (closedNbhd incompat)) /
        polymerZ incompat z Λ ≤ (∏ X ∈ Γ, |z X|) * Real.exp (∑ X ∈ Γ, a X) ∧
      |∏ X ∈ Γ, z X| * polymerZ incompat z (Λ \ Γ.biUnion (closedNbhd incompat)) /
        polymerZ incompat z Λ ≤ Real.exp (∑ X ∈ Γ, a X)) := by
  have hDF := kotecky_preiss_implies_dobrushin_fp incompat hrefl hKP
  obtain ⟨hsub_bd, hpin_bd⟩ := polymer_subset_ratio_and_decoupling incompat hrefl hsymm hDF Λ
  refine ⟨fun B hB => ?_, fun Γ hsub hcomp => ?_⟩
  · have hsum_le : ∑ X ∈ B, kpWeight z a X ≤ ∑ X ∈ B, a X :=
      Finset.sum_le_sum (fun X _ => kpWeight_le_of_kp incompat hrefl hKP X)
    exact ⟨(Real.exp_le_exp.mpr (neg_le_neg hsum_le)).trans (hsub_bd B hB).1,
      (hsub_bd B hB).2.trans (Real.exp_le_exp.mpr hsum_le)⟩
  · obtain ⟨_, hexp, hprod⟩ := hpin_bd Γ hsub hcomp
    have hsum_le : ∑ X ∈ Γ, kpWeight z a X ≤ ∑ X ∈ Γ, a X :=
      Finset.sum_le_sum (fun X _ => kpWeight_le_of_kp incompat hrefl hKP X)
    have hact : ∏ X ∈ Γ, (|z X| * Real.exp (∑ Y ∈ closedNbhd incompat X, kpWeight z a Y)) ≤
        (∏ X ∈ Γ, |z X|) * Real.exp (∑ X ∈ Γ, a X) := by
      rw [Real.exp_sum, ← Finset.prod_mul_distrib]
      gcongr with X _
      exact hKP X
    exact ⟨hprod.trans hact, hexp.trans (Real.exp_le_exp.mpr hsum_le)⟩

end SubsetRatioAndDecoupling

end SubGoal2LiteralPolymerClusterExpansion

#print axioms SubGoal2LiteralPolymerClusterExpansion.polymerZ_split
#print axioms SubGoal2LiteralPolymerClusterExpansion.kotecky_preiss_implies_dobrushin_fp
#print axioms SubGoal2LiteralPolymerClusterExpansion.kotecky_preiss_inductive_pinning
#print axioms SubGoal2LiteralPolymerClusterExpansion.kotecky_preiss_classic_inductive_pinning
#print axioms SubGoal2LiteralPolymerClusterExpansion.polymer_logZ_extensive_bound
#print axioms SubGoal2LiteralPolymerClusterExpansion.polymer_logZ_uniform_bound
#print axioms SubGoal2LiteralPolymerClusterExpansion.polymer_logZ_extensive_bound_kp
#print axioms SubGoal2LiteralPolymerClusterExpansion.polymer_logZ_uniform_bound_kp
#print axioms SubGoal2LiteralPolymerClusterExpansion.polymer_subset_ratio_and_decoupling
#print axioms SubGoal2LiteralPolymerClusterExpansion.polymer_subset_ratio_and_decoupling_kp
