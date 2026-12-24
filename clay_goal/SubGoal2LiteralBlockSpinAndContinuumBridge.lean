import ClayMillenniumTarget

/-!
# Sub-Goal 2: Literal `k`-Scale Balaban Gauge-Covariant Factor-2 Block-Spin Tower

This standalone file constructs the **literal factor-2 Balaban axial parallel-transporter
block-spin RG map** directly on `ClayMillenniumTarget.Config4D` with ZERO `sorry` and ZERO
extra axioms:

1. **`coarseBlockSpin2_gauge_covariant`**:
   Defines `doubleSite L : Site4D L → Site4D (2 * L)`, proves the exact shift intertwining
   identity `doubleSite L (shiftSite L y μ) = shiftSite (2 * L) (shiftSite (2 * L) (doubleSite L y) μ) μ`,
   defines `coarseBlockSpin2 R L : Config4D (2 * L) R.Carrier → Config4D L R.Carrier`, and proves
   unconditional gauge covariance under `gaugeTransform`.
2. **`coarseBlockSpin2_plaquette_holonomy_and_trivial_vacuum`**:
   Proves trivial vacuum preservation `coarseBlockSpin2 R L (fun _ => 1) = (fun _ => 1)`, the exact
   8-link `2 × 2` fine Wilson-loop identity `plaqHolonomy L (coarseBlockSpin2 R L U) p =
   fine2x2LoopHolonomy L U p`, and exact gauge invariance of
   `R.plaqTrace (plaqHolonomy L (coarseBlockSpin2 R L U) p)`.
3. **`coarseBlockSpin2_iterated_rg_tower_covariant`**:
   Defines the iterated `k`-scale block-spin map
   `coarseBlockSpinPow R k L : Config4D (2 ^ k * L) R.Carrier → Config4D L R.Carrier`
   by recursion on `k`, defines the explicit `2 ^ k × 2 ^ k` fine Wilson loop
   `finePowLoopHolonomy`, and proves by induction on `k : ℕ`:
   - exact gauge covariance under `y ↦ 2 ^ k * y`,
   - exact trivial vacuum invariance `1 ↦ 1`,
   - exact `2 ^ k × 2 ^ k` fine-loop equality and gauge invariance for every coarse plaquette
     `p : Plaq4D L`,
   - exact continuum-limit lattice spacing scaling `a_k = (2 ^ k : ℝ)⁻¹ * a_0`
     (`0 < a_k`, `a_{k+1} = a_k / 2`, `(2 ^ k * L) * a_k = L * a_0`, and `a_k → 0` as `k → ∞`).
-/

open YMMassGapClosures ClayMillenniumTarget Filter
open scoped Topology

namespace SubGoal2LiteralBlockSpinAndContinuumBridge

/-! ## Section 1: Factor-2 Site Coarsening and Gauge-Covariant Block-Spin Map -/

/-- Literal factor-2 site coarsening embedding `(ℤ / Lℤ)⁴ ↪ (ℤ / (2L)ℤ)⁴`,
sending `y_μ ↦ 2 * (y_μ).val mod (2 * L)`. -/
def doubleSite (L : ℕ) [NeZero L] (y : Site4D L) : Site4D (2 * L) :=
  fun μ => ((2 * (y μ).val : ℕ) : ZMod (2 * L))

lemma zmod_double_add_one (L : ℕ) [NeZero L] (a : ZMod L) :
    ((2 * (a + 1).val : ℕ) : ZMod (2 * L)) =
      ((2 * a.val : ℕ) : ZMod (2 * L)) + 1 + 1 := by
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have ha_lt : a.val < L := ZMod.val_lt a
  have hval : (a + 1).val = (a.val + 1) % L := by
    rw [ZMod.val_add]
    by_cases hL1 : L = 1
    · subst hL1
      rw [Nat.mod_one, Nat.mod_one]
    · have h1 : (1 : ZMod L).val = 1 := by
        rw [ZMod.val_one'' hL1]
      rw [h1]
  rw [hval]
  by_cases hlt : a.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  · have heq : a.val + 1 = L := by omega
    rw [heq, Nat.mod_self, Nat.mul_zero, Nat.cast_zero]
    have hsum : (2 * a.val : ℕ) + 2 = 2 * L := by omega
    have hzero : (((2 * a.val : ℕ) + 2 : ℕ) : ZMod (2 * L)) = 0 := by
      rw [hsum]
      exact ZMod.natCast_self (2 * L)
    rw [← hzero]
    push_cast
    ring

/-- Exact shift intertwining identity:
`doubleSite L (y + e_μ) = doubleSite L y + e_μ + e_μ`. -/
lemma doubleSite_shift (L : ℕ) [NeZero L] (y : Site4D L) (μ : Fin 4) :
    doubleSite L (shiftSite L y μ) =
      shiftSite (2 * L) (shiftSite (2 * L) (doubleSite L y) μ) μ := by
  funext ν
  simp only [doubleSite, shiftSite]
  by_cases h : ν = μ
  · simp only [h, ↓reduceIte]
    exact zmod_double_add_one L (y μ)
  · simp [h]

/-- Literal axial factor-2 Balaban parallel-transporter block-spin map on `Config4D`:
`U'(y, μ) = U(2y, μ) * U(2y + e_μ, μ)`. -/
def coarseBlockSpin2 {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (U : Config4D (2 * L) R.Carrier) : Config4D L R.Carrier :=
  fun e => U (doubleSite L e.1, e.2) * U (shiftSite (2 * L) (doubleSite L e.1) e.2, e.2)

/-- **Theorem 1 (`coarseBlockSpin2_gauge_covariant`):**
The factor-2 axial parallel-transporter block-spin map is unconditionally gauge-covariant:
blocking a fine gauge-transformed field `g · U` equals transforming the blocked field by the
restricted gauge function `y ↦ g (doubleSite L y)`. -/
theorem coarseBlockSpin2_gauge_covariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (g : Site4D (2 * L) → R.Carrier) (U : Config4D (2 * L) R.Carrier) :
    coarseBlockSpin2 R L (gaugeTransform (2 * L) g U) =
      gaugeTransform L (fun y => g (doubleSite L y)) (coarseBlockSpin2 R L U) := by
  funext ⟨y, μ⟩
  simp only [coarseBlockSpin2, gaugeTransform, doubleSite_shift]
  group

/-! ## Section 2: Trivial Vacuum Preservation and Exact `2 × 2` Fine Wilson-Loop Identity -/

/-- Explicit 8-link oriented `2 × 2` fine Wilson loop starting at `doubleSite L p.1`
in the `(μ, ν)` plane of `Config4D (2 * L) Carrier`. -/
def fine2x2LoopHolonomy {Carrier : Type*} [Group Carrier] (L : ℕ) [NeZero L]
    (U : Config4D (2 * L) Carrier) (p : Plaq4D L) : Carrier :=
  let x := doubleSite L p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  let xμ := shiftSite (2 * L) x μ
  let xμ2 := shiftSite (2 * L) xμ μ
  let xν := shiftSite (2 * L) x ν
  let xν2 := shiftSite (2 * L) xν ν
  U (x, μ) * U (xμ, μ) *
    U (xμ2, ν) * U (shiftSite (2 * L) xμ2 ν, ν) *
    (U (shiftSite (2 * L) xν2 μ, μ))⁻¹ * (U (xν2, μ))⁻¹ *
    (U (xν, ν))⁻¹ * (U (x, ν))⁻¹

/-- Trivial vacuum invariance of the single-step factor-2 block-spin map. -/
lemma coarseBlockSpin2_trivial_vacuum {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] :
    coarseBlockSpin2 R L (fun _ => 1) = (fun _ => 1) := by
  funext e
  simp [coarseBlockSpin2]

/-- Exact `2 × 2` fine Wilson-loop equality for every coarse plaquette `p : Plaq4D L`. -/
lemma coarseBlockSpin2_plaqHolonomy_eq_fine2x2 {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (U : Config4D (2 * L) R.Carrier) (p : Plaq4D L) :
    plaqHolonomy L (coarseBlockSpin2 R L U) p = fine2x2LoopHolonomy L U p := by
  rcases p with ⟨y, ⟨⟨μ, ν⟩, hμν⟩⟩
  simp only [plaqHolonomy, coarseBlockSpin2, fine2x2LoopHolonomy, doubleSite_shift, mul_inv_rev]
  group

/-- Exact gauge invariance of the coarse plaquette trace under fine gauge transformations. -/
lemma coarseBlockSpin2_plaqTrace_gauge_invariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (g : Site4D (2 * L) → R.Carrier) (U : Config4D (2 * L) R.Carrier) (p : Plaq4D L) :
    R.plaqTrace (plaqHolonomy L (coarseBlockSpin2 R L (gaugeTransform (2 * L) g U)) p) =
      R.plaqTrace (plaqHolonomy L (coarseBlockSpin2 R L U) p) := by
  rw [coarseBlockSpin2_gauge_covariant, plaqHolonomy_gaugeTransform, R.plaqTrace_conj]

/-- **Theorem 2 (`coarseBlockSpin2_plaquette_holonomy_and_trivial_vacuum`):**
Combines trivial vacuum preservation, the exact 8-link fine `2 × 2` square Wilson-loop identity,
and exact fine gauge invariance of every coarse plaquette trace. -/
theorem coarseBlockSpin2_plaquette_holonomy_and_trivial_vacuum {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] :
    coarseBlockSpin2 R L (fun _ => 1) = (fun _ => 1) ∧
    (∀ (U : Config4D (2 * L) R.Carrier) (p : Plaq4D L),
      plaqHolonomy L (coarseBlockSpin2 R L U) p = fine2x2LoopHolonomy L U p) ∧
    (∀ (g : Site4D (2 * L) → R.Carrier) (U : Config4D (2 * L) R.Carrier) (p : Plaq4D L),
      R.plaqTrace (plaqHolonomy L (coarseBlockSpin2 R L (gaugeTransform (2 * L) g U)) p) =
        R.plaqTrace (plaqHolonomy L (coarseBlockSpin2 R L U) p)) :=
  ⟨coarseBlockSpin2_trivial_vacuum R L,
   coarseBlockSpin2_plaqHolonomy_eq_fine2x2 R L,
   coarseBlockSpin2_plaqTrace_gauge_invariant R L⟩

/-! ## Section 3: Iterated `k`-Scale RG Tower and Continuum Lattice Spacing Scaling -/

/-- Auxiliary `n`-step nearest-neighbor shift `x ↦ x + n · e_μ` on `(ℤ / Mℤ)⁴`. -/
def shiftSiteN (M : ℕ) (x : Site4D M) (μ : Fin 4) (n : ℕ) : Site4D M :=
  fun ν => if ν = μ then x ν + (n : ZMod M) else x ν

lemma shiftSiteN_zero (M : ℕ) (x : Site4D M) (μ : Fin 4) :
    shiftSiteN M x μ 0 = x := by
  funext ν
  simp [shiftSiteN]

lemma shiftSiteN_one (M : ℕ) (x : Site4D M) (μ : Fin 4) :
    shiftSiteN M x μ 1 = shiftSite M x μ := by
  funext ν
  simp [shiftSiteN, shiftSite]

lemma shiftSiteN_add (M : ℕ) (x : Site4D M) (μ : Fin 4) (m n : ℕ) :
    shiftSiteN M (shiftSiteN M x μ m) μ n = shiftSiteN M x μ (m + n) := by
  funext ν
  simp only [shiftSiteN]
  by_cases h : ν = μ
  · simp only [h, ↓reduceIte, Nat.cast_add, add_assoc]
  · simp [h]

lemma shiftSiteN_comm (M : ℕ) (x : Site4D M) (μ ν : Fin 4) (m n : ℕ) :
    shiftSiteN M (shiftSiteN M x μ m) ν n = shiftSiteN M (shiftSiteN M x ν n) μ m := by
  by_cases hμν : μ = ν
  · subst hμν
    rw [shiftSiteN_add, shiftSiteN_add, add_comm]
  · funext ρ
    simp only [shiftSiteN]
    by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν
    · exact absurd (h1.symm.trans h2) hμν
    · simp [h1, hμν]
    · simp [h2, Ne.symm hμν]
    · simp [h1, h2]

/-- Cast-free site transport along an equality of lattice side lengths `M = N`. -/
def castSite {M N : ℕ} (x : Site4D M) : Site4D N :=
  fun μ => ((x μ).val : ZMod N)

lemma castSite_refl {M : ℕ} [NeZero M] (x : Site4D M) : castSite (N := M) x = x := by
  funext μ
  exact ZMod.natCast_zmod_val (x μ)

lemma castSite_trans {M N P : ℕ} [NeZero M] (h1 : M = N) (h2 : N = P) (x : Site4D M) :
    castSite (N := P) (castSite (N := N) x) = castSite (N := P) x := by
  subst h1; subst h2
  simp [castSite_refl]

lemma castSite_shiftSite {M N : ℕ} [NeZero M] (h : M = N) (x : Site4D M) (μ : Fin 4) :
    castSite (N := N) (shiftSite M x μ) = shiftSite N (castSite (N := N) x) μ := by
  subst h
  simp [castSite_refl]

lemma castSite_shiftSiteN {M N : ℕ} [NeZero M] (h : M = N) (x : Site4D M) (μ : Fin 4) (n : ℕ) :
    castSite (N := N) (shiftSiteN M x μ n) = shiftSiteN N (castSite (N := N) x) μ n := by
  subst h
  simp [castSite_refl]

/-- Cast-free transport of gauge configurations along an equality of lattice side lengths. -/
def castConfig {Carrier : Type*} {M N : ℕ} (U : Config4D M Carrier) : Config4D N Carrier :=
  fun e => U (castSite e.1, e.2)

lemma castConfig_refl {Carrier : Type*} {M : ℕ} [NeZero M] (U : Config4D M Carrier) :
    castConfig (N := M) U = U := by
  funext ⟨x, μ⟩
  simp [castConfig, castSite_refl]

lemma castConfig_gaugeTransform {Carrier : Type*} [Group Carrier] {M N : ℕ} [NeZero M] (h : M = N)
    (g : Site4D M → Carrier) (U : Config4D M Carrier) :
    castConfig (N := N) (gaugeTransform M g U) =
      gaugeTransform N (fun x => g (castSite x)) (castConfig (N := N) U) := by
  subst h
  simp [castConfig_refl, castSite_refl]

/-- Exact arithmetic identity `2 * (2 ^ k * L) = 2 ^ (k + 1) * L`. -/
lemma dim_step_eq (k L : ℕ) : 2 * (2 ^ k * L) = 2 ^ (k + 1) * L := by
  rw [pow_succ', mul_assoc]

/-- Literal `2 ^ k`-factor site coarsening embedding `(ℤ / Lℤ)⁴ ↪ (ℤ / (2^k L)ℤ)⁴`,
sending `y_μ ↦ 2^k * (y_μ).val mod (2^k * L)`. -/
def scaleSite (k L : ℕ) [NeZero L] (y : Site4D L) : Site4D (2 ^ k * L) :=
  fun μ => ((2 ^ k * (y μ).val : ℕ) : ZMod (2 ^ k * L))

lemma scaleSite_zero (L : ℕ) [NeZero L] (y : Site4D L) :
    castSite (N := L) (scaleSite 0 L y) = y := by
  funext μ
  have hlt : 2 ^ 0 * (y μ).val < 2 ^ 0 * L := by
    simpa using ZMod.val_lt (y μ)
  have hval : (scaleSite 0 L y μ).val = (y μ).val := by
    dsimp only [scaleSite]
    rw [ZMod.val_natCast_of_lt hlt, pow_zero, one_mul]
  dsimp only [castSite]
  rw [hval, ZMod.natCast_zmod_val]

lemma castSite_doubleSite_scaleSite (k L : ℕ) [NeZero L] (y : Site4D L) :
    castSite (N := 2 ^ (k + 1) * L) (doubleSite (2 ^ k * L) (scaleSite k L y)) =
      scaleSite (k + 1) L y := by
  funext μ
  have hlt1 : 2 ^ k * (y μ).val < 2 ^ k * L :=
    Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (y μ)) (Nat.pow_pos (by norm_num))
  have hval1 : (scaleSite k L y μ).val = 2 ^ k * (y μ).val := by
    dsimp only [scaleSite]
    exact ZMod.val_natCast_of_lt hlt1
  have hlt2 : 2 * (scaleSite k L y μ).val < 2 * (2 ^ k * L) :=
    Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (scaleSite k L y μ)) (by norm_num)
  have hval2 : (doubleSite (2 ^ k * L) (scaleSite k L y) μ).val =
      2 * (scaleSite k L y μ).val := by
    dsimp only [doubleSite]
    exact ZMod.val_natCast_of_lt hlt2
  dsimp only [castSite, scaleSite]
  rw [hval2, hval1, ← mul_assoc, ← pow_succ']

lemma castSite_shiftSite_doubleSite_scaleSite (k L : ℕ) [NeZero L] (y : Site4D L) (μ : Fin 4) :
    castSite (N := 2 ^ (k + 1) * L)
      (shiftSite (2 * (2 ^ k * L)) (doubleSite (2 ^ k * L) (scaleSite k L y)) μ) =
      shiftSite (2 ^ (k + 1) * L) (scaleSite (k + 1) L y) μ := by
  rw [castSite_shiftSite (dim_step_eq k L), castSite_doubleSite_scaleSite]

lemma scaleSite_shift (k L : ℕ) [NeZero L] (y : Site4D L) (μ : Fin 4) :
    scaleSite k L (shiftSite L y μ) = shiftSiteN (2 ^ k * L) (scaleSite k L y) μ (2 ^ k) := by
  induction k with
  | zero =>
      funext ν
      simp only [scaleSite, shiftSite, shiftSiteN, pow_zero, one_mul, Nat.cast_one]
      by_cases h : ν = μ
      · simp only [h, ↓reduceIte]
        have hlt : (y μ).val < L := ZMod.val_lt (y μ)
        have hval : (y μ + 1).val = (y μ).val + 1 ∨ ((y μ + 1).val = 0 ∧ (y μ).val + 1 = L) := by
          rw [ZMod.val_add]
          by_cases hL1 : L = 1
          · subst hL1
            right
            refine ⟨by rw [Nat.mod_one], ?_⟩
            omega
          · rw [ZMod.val_one'' hL1]
            by_cases hlt1 : (y μ).val + 1 < L
            · left; exact Nat.mod_eq_of_lt hlt1
            · right
              have heq : (y μ).val + 1 = L := by omega
              exact ⟨by rw [heq, Nat.mod_self], heq⟩
        rcases hval with hv | ⟨hv, heq⟩
        · rw [hv]; push_cast; rfl
        · rw [hv, Nat.cast_zero]
          have hself : (((y μ).val + 1 : ℕ) : ZMod (2 ^ 0 * L)) = 0 := by
            rw [pow_zero, one_mul, heq]
            exact ZMod.natCast_self L
          have hzero : ((y μ).val : ZMod (2 ^ 0 * L)) + 1 = 0 := by
            simpa [Nat.cast_add, Nat.cast_one] using hself
          exact hzero.symm
      · simp [h]
  | succ k ih =>
      have hdouble := castSite_doubleSite_scaleSite k L (shiftSite L y μ)
      rw [← hdouble, ih]
      have h_inner : ∀ (z : Site4D (2 ^ k * L)),
          doubleSite (2 ^ k * L) (shiftSiteN (2 ^ k * L) z μ (2 ^ k)) =
            shiftSiteN (2 * (2 ^ k * L)) (doubleSite (2 ^ k * L) z) μ (2 * 2 ^ k) := by
        intro z
        have hstep : ∀ n : ℕ,
            doubleSite (2 ^ k * L) (shiftSiteN (2 ^ k * L) z μ n) =
              shiftSiteN (2 * (2 ^ k * L)) (doubleSite (2 ^ k * L) z) μ (2 * n) := by
          intro n
          induction n with
          | zero => simp [shiftSiteN_zero]
          | succ n ihn =>
              have h1 : shiftSiteN (2 ^ k * L) z μ (n + 1) =
                  shiftSite (2 ^ k * L) (shiftSiteN (2 ^ k * L) z μ n) μ := by
                rw [← shiftSiteN_one, shiftSiteN_add]
              rw [h1, doubleSite_shift, ihn, ← shiftSiteN_one, ← shiftSiteN_one,
                shiftSiteN_add, shiftSiteN_add]
              have hmul : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
              rw [hmul]
        exact hstep (2 ^ k)
      rw [h_inner, castSite_shiftSiteN (dim_step_eq k L), castSite_doubleSite_scaleSite, ← pow_succ']

/-- Explicit `2 ^ k`-link axial parallel transporter along direction `μ` starting at `x`. -/
def axialLinePow {Carrier : Type*} [Group Carrier] :
    (k M : ℕ) → Config4D M Carrier → Site4D M → Fin 4 → Carrier
  | 0, _, U, x, μ => U (x, μ)
  | k + 1, M, U, x, μ =>
      axialLinePow k M U x μ * axialLinePow k M U (shiftSiteN M x μ (2 ^ k)) μ

lemma axialLinePow_trivial {Carrier : Type*} [Group Carrier] (k M : ℕ) (x : Site4D M) (μ : Fin 4) :
    axialLinePow k M (fun _ : Link4D M => (1 : Carrier)) x μ = 1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      simp [axialLinePow, ih]

lemma axialLinePow_gaugeTransform {Carrier : Type*} [Group Carrier]
    (k M : ℕ) (g : Site4D M → Carrier) (U : Config4D M Carrier) (x : Site4D M) (μ : Fin 4) :
    axialLinePow k M (gaugeTransform M g U) x μ =
      g x * axialLinePow k M U x μ * (g (shiftSiteN M x μ (2 ^ k)))⁻¹ := by
  induction k generalizing x with
  | zero =>
      simp [axialLinePow, gaugeTransform, shiftSiteN_one]
  | succ k ih =>
      simp only [axialLinePow]
      rw [ih x, ih (shiftSiteN M x μ (2 ^ k)), shiftSiteN_add]
      have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
      rw [hpow]
      group

lemma axialLinePow_block_step {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (k M : ℕ) [NeZero M]
    (U : Config4D (2 * M) R.Carrier) (z : Site4D M) (μ : Fin 4) :
    axialLinePow k M (coarseBlockSpin2 R M U) z μ =
      axialLinePow (k + 1) (2 * M) U (doubleSite M z) μ := by
  induction k generalizing z with
  | zero =>
      simp [axialLinePow, coarseBlockSpin2, shiftSiteN_one]
  | succ k ih =>
      have hstep : ∀ n : ℕ,
          doubleSite M (shiftSiteN M z μ n) =
            shiftSiteN (2 * M) (doubleSite M z) μ (2 * n) := by
        intro n
        induction n with
        | zero => simp [shiftSiteN_zero]
        | succ n ihn =>
            have h1 : shiftSiteN M z μ (n + 1) = shiftSite M (shiftSiteN M z μ n) μ := by
              rw [← shiftSiteN_one, shiftSiteN_add]
            rw [h1, doubleSite_shift, ihn, ← shiftSiteN_one, ← shiftSiteN_one,
              shiftSiteN_add, shiftSiteN_add]
            have hmul : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
            rw [hmul]
      change axialLinePow k M (coarseBlockSpin2 R M U) z μ *
          axialLinePow k M (coarseBlockSpin2 R M U) (shiftSiteN M z μ (2 ^ k)) μ =
        axialLinePow (k + 1) (2 * M) U (doubleSite M z) μ *
          axialLinePow (k + 1) (2 * M) U (shiftSiteN (2 * M) (doubleSite M z) μ (2 ^ (k + 1))) μ
      rw [ih z, ih (shiftSiteN M z μ (2 ^ k)), hstep (2 ^ k), ← pow_succ']

lemma axialLinePow_castConfig {Carrier : Type*} [Group Carrier] {k M N : ℕ} [NeZero M] (h : M = N)
    (U : Config4D M Carrier) (x : Site4D N) (μ : Fin 4) :
    axialLinePow k N (castConfig U) x μ = axialLinePow k M U (castSite x) μ := by
  subst h
  simp [castConfig_refl, castSite_refl]

/-- Explicit `2 ^ k × 2 ^ k` fine Wilson loop (product of `4 * 2 ^ k` fine links) starting at
`x : Site4D M` in the oriented plane `d : PlaqDir`. -/
def finePowLoopHolonomy {Carrier : Type*} [Group Carrier]
    (k M : ℕ) (U : Config4D M Carrier) (x : Site4D M) (d : PlaqDir) : Carrier :=
  let μ := d.1.1
  let ν := d.1.2
  let s := 2 ^ k
  axialLinePow k M U x μ *
    axialLinePow k M U (shiftSiteN M x μ s) ν *
    (axialLinePow k M U (shiftSiteN M x ν s) μ)⁻¹ *
    (axialLinePow k M U x ν)⁻¹

lemma finePowLoopHolonomy_gaugeTransform {Carrier : Type*} [Group Carrier]
    (k M : ℕ) (g : Site4D M → Carrier) (U : Config4D M Carrier)
    (x : Site4D M) (d : PlaqDir) :
    finePowLoopHolonomy k M (gaugeTransform M g U) x d =
      g x * finePowLoopHolonomy k M U x d * (g x)⁻¹ := by
  rcases d with ⟨⟨μ, ν⟩, hμν⟩
  simp only [finePowLoopHolonomy]
  rw [axialLinePow_gaugeTransform, axialLinePow_gaugeTransform,
      axialLinePow_gaugeTransform, axialLinePow_gaugeTransform,
      shiftSiteN_comm M x ν μ (2 ^ k) (2 ^ k)]
  group

/-- The iterated `k`-scale Balaban factor-2 RG block-spin map
`Config4D (2 ^ k * L) R.Carrier → Config4D L R.Carrier`. -/
def coarseBlockSpinPow {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) :
    (k L : ℕ) → [NeZero L] → Config4D (2 ^ k * L) R.Carrier → Config4D L R.Carrier
  | 0, _, _, U => castConfig U
  | k + 1, L, _, U =>
      coarseBlockSpinPow R k L (coarseBlockSpin2 R (2 ^ k * L) (castConfig U))

lemma coarseBlockSpinPow_eq_axialLinePow {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (k L : ℕ) [NeZero L]
    (U : Config4D (2 ^ k * L) R.Carrier) (e : Link4D L) :
    coarseBlockSpinPow R k L U e =
      axialLinePow k (2 ^ k * L) U (scaleSite k L e.1) e.2 := by
  induction k with
  | zero =>
      rcases e with ⟨y, μ⟩
      simp only [coarseBlockSpinPow, axialLinePow, castConfig]
      congr 1
      have h1 : castSite (N := 2 ^ 0 * L) y = scaleSite 0 L y := by
        funext ν
        simp [castSite, scaleSite]
      exact congrArg (fun z => (z, μ)) h1
  | succ k ih =>
      simp only [coarseBlockSpinPow]
      rw [ih (coarseBlockSpin2 R (2 ^ k * L) (castConfig U))]
      rw [axialLinePow_block_step R k (2 ^ k * L) (castConfig U) (scaleSite k L e.1) e.2]
      rw [axialLinePow_castConfig (dim_step_eq k L).symm U
            (doubleSite (2 ^ k * L) (scaleSite k L e.1)) e.2]
      rw [castSite_doubleSite_scaleSite]

lemma coarseBlockSpinPow_plaqHolonomy_eq_finePowLoop {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (k L : ℕ) [NeZero L]
    (U : Config4D (2 ^ k * L) R.Carrier) (p : Plaq4D L) :
    plaqHolonomy L (coarseBlockSpinPow R k L U) p =
      finePowLoopHolonomy k (2 ^ k * L) U (scaleSite k L p.1) p.2 := by
  rcases p with ⟨y, d⟩
  rcases d with ⟨⟨μ, ν⟩, hμν⟩
  simp only [plaqHolonomy, finePowLoopHolonomy, coarseBlockSpinPow_eq_axialLinePow, scaleSite_shift]

lemma coarseBlockSpinPow_gauge_covariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (k L : ℕ) [NeZero L]
    (g : Site4D (2 ^ k * L) → R.Carrier) (U : Config4D (2 ^ k * L) R.Carrier) :
    coarseBlockSpinPow R k L (gaugeTransform (2 ^ k * L) g U) =
      gaugeTransform L (fun y => g (scaleSite k L y)) (coarseBlockSpinPow R k L U) := by
  induction k with
  | zero =>
      have h0 : 2 ^ 0 * L = L := by simp
      simp only [coarseBlockSpinPow]
      rw [castConfig_gaugeTransform h0]
      congr 1
      funext y
      congr 1
      funext ν
      simp [castSite, scaleSite]
  | succ k ih =>
      simp only [coarseBlockSpinPow]
      rw [castConfig_gaugeTransform (dim_step_eq k L).symm]
      rw [coarseBlockSpin2_gauge_covariant]
      rw [ih (fun z => g (castSite (doubleSite (2 ^ k * L) z)))
             (coarseBlockSpin2 R (2 ^ k * L) (castConfig U))]
      congr 1
      funext y
      rw [castSite_doubleSite_scaleSite]

lemma coarseBlockSpinPow_trivial_vacuum {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (k L : ℕ) [NeZero L] :
    coarseBlockSpinPow R k L (fun _ => 1) = (fun _ => 1) := by
  induction k with
  | zero =>
      funext e
      simp [coarseBlockSpinPow, castConfig]
  | succ k ih =>
      simp only [coarseBlockSpinPow]
      have hcast : castConfig (N := 2 * (2 ^ k * L)) (fun _ : Link4D (2 ^ (k + 1) * L) => (1 : R.Carrier)) =
          (fun _ => 1) := rfl
      rw [hcast, coarseBlockSpin2_trivial_vacuum, ih]

/-- Continuum-limit lattice spacing at RG scale `k`: `a_k = (2 ^ k : ℝ)⁻¹ * a_0`. -/
noncomputable def blockSpacing (a₀ : ℝ) (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * a₀

lemma blockSpacing_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (k : ℕ) :
    0 < blockSpacing a₀ k := by
  unfold blockSpacing
  positivity

lemma blockSpacing_succ (a₀ : ℝ) (k : ℕ) :
    blockSpacing a₀ (k + 1) = (1 / 2 : ℝ) * blockSpacing a₀ k := by
  unfold blockSpacing
  rw [pow_succ']
  ring

lemma blockSpacing_physical_box (a₀ : ℝ) (k L : ℕ) :
    ((2 ^ k * L : ℕ) : ℝ) * blockSpacing a₀ k = (L : ℝ) * a₀ := by
  unfold blockSpacing
  push_cast
  have hne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [hne]

lemma blockSpacing_tendsto_zero (a₀ : ℝ) :
    Tendsto (blockSpacing a₀) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heq : blockSpacing a₀ = fun k : ℕ => ((1 / 2 : ℝ) ^ k) * a₀ := by
    funext k
    simp [blockSpacing, one_div]
  rw [heq]
  simpa using hpow.mul_const a₀

/-- **Theorem 3 (`coarseBlockSpin2_iterated_rg_tower_covariant`):**
For every compact simple Lie realization `R`, every scale `k : ℕ`, every coarse lattice size
`L ≥ 1`, and every bare UV lattice spacing `a₀ > 0`, the iterated `k`-scale Balaban factor-2
block-spin tower `coarseBlockSpinPow R k L` satisfies:
1. Exact gauge covariance under the coarsened gauge map `y ↦ g (scaleSite k L y)` (`y ↦ 2^k y`),
2. Exact trivial vacuum preservation `1 ↦ 1`,
3. Exact `2^k × 2^k` fine Wilson-loop holonomy representation and gauge invariance for every
   coarse plaquette `p : Plaq4D L`,
4. Exact continuum-limit lattice spacing scaling `a_k = (2^k)⁻¹ * a₀`:
   positivity `0 < a_k`, physical box invariance `(2^k * L) * a_k = L * a₀`, and `a_k → 0`
   as `k → ∞`. -/
theorem coarseBlockSpin2_iterated_rg_tower_covariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (k L : ℕ) [NeZero L]
    (a₀ : ℝ) (ha₀ : 0 < a₀) :
    (∀ (g : Site4D (2 ^ k * L) → R.Carrier) (U : Config4D (2 ^ k * L) R.Carrier),
      coarseBlockSpinPow R k L (gaugeTransform (2 ^ k * L) g U) =
        gaugeTransform L (fun y => g (scaleSite k L y)) (coarseBlockSpinPow R k L U)) ∧
    coarseBlockSpinPow R k L (fun _ => 1) = (fun _ => 1) ∧
    (∀ (U : Config4D (2 ^ k * L) R.Carrier) (p : Plaq4D L),
      plaqHolonomy L (coarseBlockSpinPow R k L U) p =
        finePowLoopHolonomy k (2 ^ k * L) U (scaleSite k L p.1) p.2) ∧
    (∀ (g : Site4D (2 ^ k * L) → R.Carrier) (U : Config4D (2 ^ k * L) R.Carrier) (p : Plaq4D L),
      R.plaqTrace (plaqHolonomy L (coarseBlockSpinPow R k L (gaugeTransform (2 ^ k * L) g U)) p) =
        R.plaqTrace (plaqHolonomy L (coarseBlockSpinPow R k L U) p)) ∧
    0 < blockSpacing a₀ k ∧
    ((2 ^ k * L : ℕ) : ℝ) * blockSpacing a₀ k = (L : ℝ) * a₀ ∧
    Tendsto (blockSpacing a₀) atTop (𝓝 0) :=
  ⟨coarseBlockSpinPow_gauge_covariant R k L,
   coarseBlockSpinPow_trivial_vacuum R k L,
   coarseBlockSpinPow_plaqHolonomy_eq_finePowLoop R k L,
   fun g U p => by
     rw [coarseBlockSpinPow_plaqHolonomy_eq_finePowLoop,
         coarseBlockSpinPow_plaqHolonomy_eq_finePowLoop,
         finePowLoopHolonomy_gaugeTransform, R.plaqTrace_conj],
   blockSpacing_pos ha₀ k,
   blockSpacing_physical_box a₀ k L,
   blockSpacing_tendsto_zero a₀⟩

end SubGoal2LiteralBlockSpinAndContinuumBridge
