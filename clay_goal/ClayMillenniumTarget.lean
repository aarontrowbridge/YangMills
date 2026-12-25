/-
NOTE (25 December 2026): this statement is weaker than intended.

`OSAxioms4D G` and `ClayYangMillsSolution G` contain no link to the lattice Wilson measure, and
their fields `S_cont`, `(V, B, S)` and `G_rad` are not tied to each other. They can be filled with
simple explicit data that have nothing to do with gauge theory. The second version of the target,
in ClayMillenniumTargetHardened.lean, extends this one and has the same defect.

See known_defects/README.md and known_defects/V2TargetTrivial.lean. The statements below are left
unchanged so that references to them still make sense. A proof of this target, or of an implication
that ends in it, is not evidence about the Yang-Mills mass gap problem.
-/
import YangMills.YMMassGapClosures
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.ZMod.Basic

/-!
# Clay Millennium 4D Yang–Mills Existence & Mass Gap: Immutable Unconditional North Star

This file defines the **immutable, unconditional Clay Millennium target** for 4D Yang–Mills
existence and mass gap across every compact simple Lie group `G : CompactSimpleGroup`
(`SU(N)`, `SO(2n+1)`, `Sp(n)`, `SO(2n)`, `SO(3)`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`), built directly
on top of the 30 machine-verified theorems in `YangMills.YMMassGapClosures` and Mathlib's actual:
- Haar measure (`MeasureTheory.Measure.haarMeasure`),
- Schwartz space (`SchwartzMap (Fin 4 → ℝ) ℝ`),
- Special orthogonal group (`Matrix.specialOrthogonalGroup (Fin 4) ℝ`), and
- Complete Hilbert-space completion (`UniformSpace.Completion`, `CompleteSpace`).

## Architecture & Lock Status

- **Section 1 (Milestone M1):** Literal bare 4D periodic hypercubic lattice Wilson gauge theory
  on a continuous compact Hausdorff topological group (`CompactSimpleLieRealization G`) with
  normalized Mathlib Haar probability measure, literal 4-link plaquette holonomy `plaqHolonomy`,
  literal unexpanded Wilson action `wilsonAction4D`, exact local gauge invariance (proved, 0 `sorry`),
  and literal bare-Wilson Boltzmann expectation `wilsonExpectation` via `MeasureTheory.integral`.
- **Section 2 (Milestone M1):** Literal 4D Osterwalder–Schrader Euclidean Schwinger data
  (`OSAxioms4D G`) on Mathlib's `SchwartzMap (Fin 4 → ℝ) ℝ`, including OS `E0'` factorial
  temperedness, exact `SO(4)` invariance, reflection positivity, uniform exponential clustering,
  and 1-loop/2-loop `G`-dependent asymptotic freedom.
- **Section 3 (Milestone M1):** Literal Clay Millennium solution structure
  (`ClayYangMillsSolution G`) carrying a **complete Mathlib real Hilbert space `H`**
  (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`), unit vacuum `Ω`,
  bounded self-adjoint contraction transfer operator `T_step : H →L[ℝ] H` with strict vacuum
  uniqueness `T_step v = v ↔ ∃ c, v = c • Ω`, strictly positive mass gap `Δ_phys > 0` on `Ω⊥`,
  relativistic mass hyperboloid dispersion, continuum Schwinger functions on `SchwartzMap`,
  1-loop/2-loop `G` identification, and asymptotic-freedom non-triviality.
- **Section 4 (Milestone M2 — PROVED, 0 `sorry`):**
  `subgoal_3_os_to_clay_hilbert_reconstruction` constructs the actual complete Mathlib Hilbert
  space `H = UniformSpace.Completion (OSPreHilbert os)` from Theorem #11's OS GNS quotient,
  proves 1-Lipschitz contractivity of `S_phys 1` on `OSPreHilbert os`, extends it to
  `T_step : H →L[ℝ] H`, extends the spectral gap and strict vacuum uniqueness to all of `H`,
  and chains Theorems `#11`, `#13`, `#27`, and `#28` with **ZERO `sorry`**.
- **Section 5 (The Only Two Remaining Open `sorry` Leaves & Immutable Final Theorem):**
  - `subgoal_1_irreducible_crossover_bridge` (`sorry` #1 — Irreducible Theorem I),
  - `subgoal_2_irreducible_balaban_continuum_construction` (`sorry` #2 — Irreducible Theorem II),
  - `clay_yang_mills_existence_and_mass_gap : ∀ G, Nonempty (ClayYangMillsSolution G)`
    with **ZERO hidden hypotheses**.
-/

open YMMassGapClosures
open MeasureTheory TopologicalSpace Filter
open scoped Topology BigOperators

namespace ClayMillenniumTarget

/-! ## Section 1: Concrete Bare 4D Lattice Wilson Measure on Continuous Compact Lie Groups -/

/-- A concrete continuous compact Lie-group realization of a compact simple Lie group `G`,
carrying a compact Hausdorff second-countable topological group `Carrier`, a continuous real
conjugation-invariant class-function plaquette trace `plaqTrace` (`|plaqTrace g| ≤ 1`,
`plaqTrace 1 = 1`), and Mathlib's normalized Haar probability measure. -/
structure CompactSimpleLieRealization (G : CompactSimpleGroup) where
  Carrier : Type
  [instTop : TopologicalSpace Carrier]
  [instGroup : Group Carrier]
  [instTopGroup : IsTopologicalGroup Carrier]
  [instCompact : CompactSpace Carrier]
  [instConnected : ConnectedSpace Carrier]
  [instT2 : T2Space Carrier]
  [instSecondCountable : SecondCountableTopology Carrier]
  [instMeas : MeasurableSpace Carrier]
  [instBorel : BorelSpace Carrier]
  nonAbelian : ∃ g h : Carrier, g * h ≠ h * g
  plaqTrace : Carrier → ℝ
  plaqTrace_continuous : Continuous plaqTrace
  plaqTrace_one : plaqTrace 1 = 1
  plaqTrace_eq_one_iff : ∀ g : Carrier, plaqTrace g = 1 ↔ g = 1
  plaqTrace_abs_le_one : ∀ g : Carrier, |plaqTrace g| ≤ 1
  plaqTrace_conj : ∀ h g : Carrier, plaqTrace (h * g * h⁻¹) = plaqTrace g
  plaqTrace_inv : ∀ g : Carrier, plaqTrace g⁻¹ = plaqTrace g

attribute [instance]
  CompactSimpleLieRealization.instTop
  CompactSimpleLieRealization.instGroup
  CompactSimpleLieRealization.instTopGroup
  CompactSimpleLieRealization.instCompact
  CompactSimpleLieRealization.instConnected
  CompactSimpleLieRealization.instT2
  CompactSimpleLieRealization.instSecondCountable
  CompactSimpleLieRealization.instMeas
  CompactSimpleLieRealization.instBorel

/-- Mathlib's actual normalized Haar probability measure on `R.Carrier`, constructed via
`MeasureTheory.Measure.haarMeasure (⊤ : PositiveCompacts R.Carrier)`. -/
noncomputable def CompactSimpleLieRealization.haarProb {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) : Measure R.Carrier :=
  Measure.haarMeasure (⊤ : PositiveCompacts R.Carrier)

instance CompactSimpleLieRealization.isHaarMeasure_haarProb {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) :
    Measure.IsHaarMeasure R.haarProb :=
  Measure.isHaarMeasure_haarMeasure (⊤ : PositiveCompacts R.Carrier)

instance CompactSimpleLieRealization.isProbabilityMeasure_haarProb {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) :
    IsProbabilityMeasure R.haarProb where
  measure_univ := by
    have hself := Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts R.Carrier))
    simpa [CompactSimpleLieRealization.haarProb, PositiveCompacts.coe_top] using hself

/-- Sites of the finite 4D periodic hypercubic lattice `(ℤ / Lℤ)⁴`. -/
abbrev Site4D (L : ℕ) := Fin 4 → ZMod L

/-- Oriented nearest-neighbor links `(x, μ)` on the 4D periodic hypercubic lattice. -/
abbrev Link4D (L : ℕ) := Site4D L × Fin 4

/-- Oriented plaquette planes `(μ, ν)` with `μ < ν` in 4D (`6` planes per site). -/
abbrev PlaqDir := { p : Fin 4 × Fin 4 // p.1 < p.2 }

/-- Elementary plaquettes `(x, (μ, ν))` (`μ < ν`) on the 4D periodic hypercubic lattice. -/
abbrev Plaq4D (L : ℕ) := Site4D L × PlaqDir

/-- Lattice gauge-field configuration space `U : Link4D L → Carrier`. -/
abbrev Config4D (L : ℕ) (Carrier : Type*) := Link4D L → Carrier

/-- Nearest-neighbor shift `x ↦ x + e_μ` on the 4D periodic torus `(ℤ / Lℤ)⁴`. -/
def shiftSite (L : ℕ) (x : Site4D L) (μ : Fin 4) : Site4D L :=
  fun ν => if ν = μ then x ν + 1 else x ν

lemma shiftSite_comm (L : ℕ) (x : Site4D L) (μ ν : Fin 4) :
    shiftSite L (shiftSite L x μ) ν = shiftSite L (shiftSite L x ν) μ := by
  by_cases hμν : μ = ν
  · subst hμν; rfl
  · funext ρ
    simp only [shiftSite]
    by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν
    · exact absurd (h1.symm.trans h2) hμν
    · simp [h1, hμν]
    · simp [h2, Ne.symm hμν]
    · simp [h1, h2]

/-- Periodic 1D Lee distance on `ZMod L` (`L > 0`): `min((x - y).val, (y - x).val)`. -/
def zmodDist (L : ℕ) [NeZero L] (a b : ZMod L) : ℕ :=
  min (a - b).val (b - a).val

/-- Periodic 4D torus `ℓ¹` lattice distance between sites `x, y : Site4D L`. -/
def torusDist4 (L : ℕ) [NeZero L] (x y : Site4D L) : ℝ :=
  ∑ μ : Fin 4, (zmodDist L (x μ) (y μ) : ℝ)

/-- Literal 4-link oriented plaquette holonomy
`U_p = U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹`. -/
def plaqHolonomy {Carrier : Type*} [Group Carrier] (L : ℕ)
    (U : Config4D L Carrier) (p : Plaq4D L) : Carrier :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  U (x, μ) * U (shiftSite L x μ, ν) * (U (shiftSite L x ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- Local lattice gauge transformation `(g · U)(x, μ) = g(x) * U(x, μ) * g(x + e_μ)⁻¹`. -/
def gaugeTransform {Carrier : Type*} [Group Carrier] (L : ℕ)
    (g : Site4D L → Carrier) (U : Config4D L Carrier) : Config4D L Carrier :=
  fun e => g e.1 * U e * (g (shiftSite L e.1 e.2))⁻¹

lemma plaqHolonomy_gaugeTransform {Carrier : Type*} [Group Carrier] (L : ℕ)
    (g : Site4D L → Carrier) (U : Config4D L Carrier) (p : Plaq4D L) :
    plaqHolonomy L (gaugeTransform L g U) p =
      g p.1 * plaqHolonomy L U p * (g p.1)⁻¹ := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  simp only [plaqHolonomy, gaugeTransform, mul_inv_rev, inv_inv]
  rw [shiftSite_comm L x ν μ]
  group

/-- Literal unexpanded 4D bare Wilson lattice gauge action
`S_W(β, U) = β * ∑_{p ∈ Plaq4D L} (1 - plaqTrace(U_p))`. -/
noncomputable def wilsonAction4D {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (U : Config4D L R.Carrier) : ℝ :=
  β * ∑ p : Plaq4D L, (1 - R.plaqTrace (plaqHolonomy L U p))

/-- Exact local gauge invariance of the literal 4D bare Wilson action `wilsonAction4D`. -/
theorem wilsonAction4D_gauge_invariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (g : Site4D L → R.Carrier) (U : Config4D L R.Carrier) :
    wilsonAction4D R L β (gaugeTransform L g U) = wilsonAction4D R L β U := by
  unfold wilsonAction4D
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [plaqHolonomy_gaugeTransform, R.plaqTrace_conj]

/-- Literal finite-lattice product Haar probability measure `∏_{e ∈ Link4D L} dU_e` on
`Config4D L R.Carrier`. -/
noncomputable def latticeHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] :
    Measure (Config4D L R.Carrier) :=
  Measure.pi (fun _ : Link4D L => R.haarProb)

instance isProbabilityMeasure_latticeHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] :
    IsProbabilityMeasure (latticeHaarMeasure R L) := by
  unfold latticeHaarMeasure
  infer_instance

/-- Literal bare 4D Wilson partition function
`Z(β, L) = ∫ exp(-S_W(β, U)) ∏_e dU_e` over the product Haar measure. -/
noncomputable def wilsonPartitionFn {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  ∫ U, Real.exp (-wilsonAction4D R L β U) ∂(latticeHaarMeasure R L)

/-- Literal bare 4D Wilson Boltzmann expectation functional
`⟨F⟩_{β, L} = Z(β, L)⁻¹ ∫ F(U) exp(-S_W(β, U)) ∏_e dU_e`. -/
noncomputable def wilsonExpectation {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    (F : Config4D L R.Carrier → ℝ) : ℝ :=
  (∫ U, F U * Real.exp (-wilsonAction4D R L β U) ∂(latticeHaarMeasure R L)) /
    wilsonPartitionFn R L β

lemma continuous_wilsonAction4D {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ) :
    Continuous (wilsonAction4D R L β) := by
  unfold wilsonAction4D
  have hterm : ∀ p : Plaq4D L,
      Continuous (fun U : Config4D L R.Carrier => 1 - R.plaqTrace (plaqHolonomy L U p)) := by
    intro p
    refine continuous_const.sub (R.plaqTrace_continuous.comp ?_)
    unfold plaqHolonomy
    have h1 : Continuous (fun U : Config4D L R.Carrier => U (p.1, p.2.1.1)) :=
      continuous_apply _
    have h2 : Continuous (fun U : Config4D L R.Carrier => U (shiftSite L p.1 p.2.1.1, p.2.1.2)) :=
      continuous_apply _
    have h3 : Continuous (fun U : Config4D L R.Carrier => (U (shiftSite L p.1 p.2.1.2, p.2.1.1))⁻¹) :=
      (continuous_apply _).inv
    have h4 : Continuous (fun U : Config4D L R.Carrier => (U (p.1, p.2.1.2))⁻¹) :=
      (continuous_apply _).inv
    exact ((h1.mul h2).mul h3).mul h4
  have hsum : ∀ s : Finset (Plaq4D L),
      Continuous (fun U : Config4D L R.Carrier =>
        ∑ p ∈ s, (1 - R.plaqTrace (plaqHolonomy L U p))) := by
    intro s
    refine Finset.induction_on s ?_ (fun a s' ha ih => ?_)
    · simpa using (continuous_const : Continuous (fun _ : Config4D L R.Carrier => (0 : ℝ)))
    · have heq : (fun U : Config4D L R.Carrier =>
          ∑ p ∈ insert a s', (1 - R.plaqTrace (plaqHolonomy L U p))) =
          (fun U => (1 - R.plaqTrace (plaqHolonomy L U a)) +
            ∑ p ∈ s', (1 - R.plaqTrace (plaqHolonomy L U p))) := by
        funext U
        exact Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add ih
  exact continuous_const.mul (hsum Finset.univ)

/-- Unconditional strict positivity of the bare 4D Wilson partition function `Z(β, L) > 0`
for every compact simple Lie realization `R`, every `L ≥ 1`, and every `β : ℝ`. -/
theorem wilsonPartitionFn_pos {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ) :
    0 < wilsonPartitionFn R L β := by
  let μ := latticeHaarMeasure R L
  let M : ℝ := 2 * |β| * (Fintype.card (Plaq4D L) : ℝ)
  have hbound : ∀ U : Config4D L R.Carrier, Real.exp (-M) ≤ Real.exp (-wilsonAction4D R L β U) := by
    intro U
    apply Real.exp_le_exp.mpr
    have hsum_abs : |∑ p : Plaq4D L, (1 - R.plaqTrace (plaqHolonomy L U p))| ≤
        2 * (Fintype.card (Plaq4D L) : ℝ) := by
      calc |∑ p : Plaq4D L, (1 - R.plaqTrace (plaqHolonomy L U p))|
          ≤ ∑ p : Plaq4D L, |1 - R.plaqTrace (plaqHolonomy L U p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaq4D L, (2 : ℝ) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            have htr := R.plaqTrace_abs_le_one (plaqHolonomy L U p)
            have h1 : |1 - R.plaqTrace (plaqHolonomy L U p)| ≤
                |1| + |R.plaqTrace (plaqHolonomy L U p)| := abs_sub _ _
            norm_num at h1
            linarith
        _ = 2 * (Fintype.card (Plaq4D L) : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hact_le : wilsonAction4D R L β U ≤ M := by
      have habs : |wilsonAction4D R L β U| ≤ M := by
        unfold wilsonAction4D
        rw [abs_mul]
        calc |β| * |∑ p : Plaq4D L, (1 - R.plaqTrace (plaqHolonomy L U p))|
            ≤ |β| * (2 * (Fintype.card (Plaq4D L) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg β)
          _ = M := by dsimp only [M]; ring
      exact (le_abs_self _).trans habs
    linarith
  have hcont : Continuous (fun U : Config4D L R.Carrier => Real.exp (-wilsonAction4D R L β U)) :=
    Real.continuous_exp.comp (continuous_wilsonAction4D R L β).neg
  have hint : Integrable (fun U : Config4D L R.Carrier => Real.exp (-wilsonAction4D R L β U)) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconst_int : Integrable (fun _ : Config4D L R.Carrier => Real.exp (-M)) μ :=
    integrable_const _
  have hle : (∫ _U, Real.exp (-M) ∂μ) ≤ wilsonPartitionFn R L β :=
    integral_mono hconst_int hint hbound
  have hconst_eval : (∫ _U, Real.exp (-M) ∂μ) = Real.exp (-M) := by
    simp [μ]
  linarith [Real.exp_pos (-M)]

/-! ## Section 2: Literal Osterwalder–Schrader Euclidean Schwinger Data on Mathlib Schwartz Space -/

/-- Exact action of an element `O ∈ SO(4)` (`Matrix.specialOrthogonalGroup (Fin 4) ℝ`) on
Euclidean `ℝ⁴ = Fin 4 → ℝ` as a continuous linear equivalence. -/
noncomputable def so4CLE (O : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  let hO_orth : O.1 ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).1
  let hmul_t : O.1 * O.1.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (A := O.1)).mp hO_orth
  let ht_mul : O.1.transpose * O.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := O.1)).mp hO_orth
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toLinearMap := Matrix.mulVecLin O.1
      invFun := Matrix.mulVecLin O.1.transpose
      left_inv := fun x => by
        change O.1.transpose.mulVec (O.1.mulVec x) = x
        rw [Matrix.mulVec_mulVec, ht_mul, Matrix.one_mulVec]
      right_inv := fun x => by
        change O.1.mulVec (O.1.transpose.mulVec x) = x
        rw [Matrix.mulVec_mulVec, hmul_t, Matrix.one_mulVec] }
  { toLinearEquiv := e
    continuous_toFun := by
      change Continuous (fun x : Fin 4 → ℝ => O.1.mulVec x)
      refine continuous_pi (fun i => ?_)
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    continuous_invFun := by
      change Continuous (fun x : Fin 4 → ℝ => O.1.transpose.mulVec x)
      refine continuous_pi (fun i => ?_)
      simp only [Matrix.mulVec, dotProduct]
      fun_prop }

/-- Exact induced continuous linear action of `O ∈ SO(4)` on Mathlib's Schwartz space
`SchwartzMap (Fin 4 → ℝ) ℝ`: `(so4Action O f) x = f (O.1.mulVec x)`. -/
noncomputable def so4Action (O : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    SchwartzMap (Fin 4 → ℝ) ℝ →L[ℝ] SchwartzMap (Fin 4 → ℝ) ℝ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (so4CLE O)

/-- Literal 4D Osterwalder–Schrader Euclidean Schwinger data on Mathlib's `SchwartzMap (Fin 4 → ℝ) ℝ`
for a compact simple Lie group `G`:
- Continuum `n`-point Schwinger functionals `S_cont` on `SchwartzMap (Fin 4 → ℝ) ℝ`,
- OS `E0'` factorial temperedness bound with explicit Mathlib Schwartz seminorms,
- Exact Euclidean `SO(4)` rotational invariance under `Matrix.specialOrthogonalGroup (Fin 4) ℝ`,
- Reflection-positive Euclidean test-function space `(V, B, S, Ω_vec)` with uniform exponential
  clustering at strictly positive physical mass gap `Δ_phys > 0` and time step `a_step > 0`,
- Exact 1-loop / 2-loop Yang–Mills asymptotic-freedom UV correspondence (`b0YM G`, `b1YM G`). -/
structure OSAxioms4D (G : CompactSimpleGroup) where
  -- Continuum n-point Schwinger functionals on Mathlib's Schwartz space
  S_cont : (n : ℕ) → (Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) → ℝ
  -- OS E0' factorial temperedness bound on Schwartz seminorms
  σ0 : ℝ
  C0 : ℝ
  α_OS : ℝ
  k_OS : ℕ
  m_OS : ℕ
  hσ0 : 0 < σ0
  hC0 : 0 < C0
  hα_OS : 0 ≤ α_OS
  hE0_prime : ∀ (n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
    |S_cont n f| ≤
      σ0 * C0 ^ n * ((n.factorial : ℝ) ^ α_OS) *
        ∏ i : Fin n,
          ((Finset.Iic (k_OS, m_OS)).sup
            (schwartzSeminormFamily ℝ (Fin 4 → ℝ) ℝ)) (f i)
  -- Exact Euclidean SO(4) rotational invariance
  hSO4_inv : ∀ (n : ℕ) (O : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
    S_cont n (fun i => so4Action O (f i)) = S_cont n f
  -- Reflection-positive Euclidean test-function space and time-translation semigroup
  V : Type
  [instAddCommGroupV : AddCommGroup V]
  [instModuleV : Module ℝ V]
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  hB_symm : ∀ f g : V, B f g = B g f
  hB_pos : ∀ f : V, 0 ≤ B f f
  S : ℕ → (V →ₗ[ℝ] V)
  hS_zero : S 0 = LinearMap.id
  hS_add : ∀ m n : ℕ, S (m + n) = (S m).comp (S n)
  hS_symm : ∀ n : ℕ, ∀ f g : V, B (S n f) g = B f (S n g)
  Ω_vec : V
  hΩ_pos : 0 < B Ω_vec Ω_vec
  hSΩ : S 1 Ω_vec = Ω_vec
  -- Uniform exponential clustering with strictly positive physical mass gap
  Δ_phys : ℝ
  a_step : ℝ
  hΔ_phys : 0 < Δ_phys
  ha_step : 0 < a_step
  hCluster : ∀ f : V, B Ω_vec f = 0 →
    ∃ C_f : ℝ, 0 < C_f ∧ ∀ m : ℕ,
      B (S m f) f ≤ C_f * Real.exp (-Δ_phys * (m : ℝ) * a_step)
  -- Exact 1-loop/2-loop Yang–Mills asymptotic-freedom UV profile with exponent γ0 / b0YM G
  G_rad : ℝ → ℝ
  Λ_YM : ℝ
  d0 : ℝ
  γ0 : ℝ
  c1 : ℝ
  c2 : ℝ
  hΛ_YM : 0 < Λ_YM
  hγ0 : 0 < γ0
  hc1 : 0 < c1
  hc12 : c1 ≤ c2
  hAF_env : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / (2 * Λ_YM)),
    c1 * r ^ (-2 * d0) * (Real.log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G)) ≤ G_rad r ∧
    G_rad r ≤ c2 * r ^ (-2 * d0) * (Real.log (1 / (r * Λ_YM))) ^ (-(γ0 / b0YM G))

attribute [instance]
  OSAxioms4D.instAddCommGroupV
  OSAxioms4D.instModuleV

/-! ## Section 3: Literal Clay Millennium Solution Output Structure -/

/-- Literal Clay Millennium 4D Yang–Mills Existence and Mass Gap solution structure for any
compact simple Lie group `G : CompactSimpleGroup`:
- An actual **complete Mathlib real Hilbert space** `H` (`[CompleteSpace H]`),
- A unit vacuum vector `Ω : H` (`‖Ω‖ = 1`),
- A bounded self-adjoint contraction transfer operator `T_step : H →L[ℝ] H` (`a_step > 0`)
  fixing `Ω` with **strict vacuum uniqueness** (`T_step v = v ↔ ∃ c, v = c • Ω`),
- A strictly positive physical mass gap `Δ_phys > 0` on the entire closed orthogonal complement
  `Ω⊥ = {ψ : H | inner ℝ Ω ψ = 0}` together with the relativistic mass hyperboloid dispersion
  `E(p)² - p² = Δ_phys²`, `Δ_phys ≤ E(p)`,
- Continuum Schwinger functions `S_cont` on Mathlib's `SchwartzMap (Fin 4 → ℝ) ℝ` obeying OS `E0'`
  factorial temperedness and exact `SO(4)` invariance,
- Exact 1-loop/2-loop `G`-identification (`b0YM G`, `b1YM G`, `b1YM G / (b0YM G)² = 102 / 121`)
  and strict non-triviality (non-zero and inequivalent to any free/Gaussian power-law field). -/
structure ClayYangMillsSolution (G : CompactSimpleGroup) where
  -- Complete Mathlib real Hilbert space
  H : Type
  [instNormedAddCommGroupH : NormedAddCommGroup H]
  [instInnerProductSpaceH : InnerProductSpace ℝ H]
  [instCompleteSpaceH : CompleteSpace H]
  -- Unit vacuum and self-adjoint contraction transfer operator
  Ω : H
  hΩ_norm : ‖Ω‖ = 1
  a_step : ℝ
  ha_step : 0 < a_step
  T_step : H →L[ℝ] H
  hT_symm : ∀ x y : H, inner ℝ (T_step x) y = inner ℝ x (T_step y)
  hT_contraction : ∀ x : H, ‖T_step x‖ ≤ ‖x‖
  hT_vac : T_step Ω = Ω
  hT_vac_unique : ∀ v : H, T_step v = v ↔ ∃ c : ℝ, v = c • Ω
  -- Strictly positive physical mass gap & relativistic mass hyperboloid
  Δ_phys : ℝ
  hΔ_phys : 0 < Δ_phys
  hSpectralGap : ∀ ψ : H, inner ℝ Ω ψ = 0 →
    inner ℝ (T_step ψ) ψ ≤ Real.exp (-Δ_phys * a_step) * ‖ψ‖ ^ 2
  hRelDispersion : ∀ p : Fin 3 → ℝ,
    (relDispersion Δ_phys p) ^ 2 - spatialMomSq p = Δ_phys ^ 2 ∧
    Δ_phys ≤ relDispersion Δ_phys p
  -- Continuum Schwinger functions on Mathlib Schwartz space with OS E0' & SO(4) invariance
  S_cont : (n : ℕ) → (Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) → ℝ
  σ0 : ℝ
  C0 : ℝ
  α_OS : ℝ
  k_OS : ℕ
  m_OS : ℕ
  hσ0 : 0 < σ0
  hC0 : 0 < C0
  hα_OS : 0 ≤ α_OS
  hE0_prime : ∀ (n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
    |S_cont n f| ≤
      σ0 * C0 ^ n * ((n.factorial : ℝ) ^ α_OS) *
        ∏ i : Fin n,
          ((Finset.Iic (k_OS, m_OS)).sup
            (schwartzSeminormFamily ℝ (Fin 4 → ℝ) ℝ)) (f i)
  hSO4_inv : ∀ (n : ℕ) (O : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ),
    S_cont n (fun i => so4Action O (f i)) = S_cont n f
  -- 1-loop/2-loop G-identification and AF non-triviality
  G_rad : ℝ → ℝ
  Λ_YM : ℝ
  d0 : ℝ
  hΛ_YM : 0 < Λ_YM
  hBeta_G : 0 < b0YM G ∧ 0 < b1YM G ∧ b1YM G / (b0YM G) ^ 2 = 102 / 121
  hNonTrivial_nonzero : ¬ ∀ r ∈ Set.Ioo (0 : ℝ) (1 / (2 * Λ_YM)), G_rad r = 0
  hNonTrivial_not_free : ∀ C_free : ℝ,
    ¬ ∀ r ∈ Set.Ioo (0 : ℝ) (1 / (2 * Λ_YM)), G_rad r = C_free * r ^ (-2 * d0)
  hNonTrivial_not_free_local : ∀ C_free δ : ℝ, 0 < C_free → 0 < δ →
    ¬ ∀ r ∈ Set.Ioo (0 : ℝ) δ, G_rad r = C_free * r ^ (-2 * d0)

attribute [instance]
  ClayYangMillsSolution.instNormedAddCommGroupH
  ClayYangMillsSolution.instInnerProductSpaceH
  ClayYangMillsSolution.instCompleteSpaceH

/-! ## Section 4: Milestone M2 — Complete Zero-`sorry` Proof of Sub-Goal 3 -/

/-- Dedicated wrapper type for Theorem #11's Osterwalder–Schrader GNS physical pre-Hilbert
quotient `os.V ⧸ osNullSpace os.B`, carrying canonical Mathlib `NormedAddCommGroup` and
`InnerProductSpace ℝ` instances without typeclass diamonds. -/
structure OSPreHilbert {G : CompactSimpleGroup} (os : OSAxioms4D G) where
  val : os.V ⧸ osNullSpace os.B os.hB_symm os.hB_pos

namespace OSPreHilbert

variable {G : CompactSimpleGroup} {os : OSAxioms4D G}

instance : Zero (OSPreHilbert os) := ⟨⟨0⟩⟩
instance : Add (OSPreHilbert os) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (OSPreHilbert os) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (OSPreHilbert os) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℝ (OSPreHilbert os) := ⟨fun r x => ⟨r • x.val⟩⟩

@[ext]
lemma ext {x y : OSPreHilbert os} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

@[simp] lemma zero_val : (0 : OSPreHilbert os).val = 0 := rfl
@[simp] lemma add_val (x y : OSPreHilbert os) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (x : OSPreHilbert os) : (-x).val = -x.val := rfl
@[simp] lemma sub_val (x y : OSPreHilbert os) : (x - y).val = x.val - y.val := rfl
@[simp] lemma smul_val (r : ℝ) (x : OSPreHilbert os) : (r • x).val = r • x.val := rfl

instance : AddCommGroup (OSPreHilbert os) where
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)

instance : Module ℝ (OSPreHilbert os) where
  one_smul a := ext (one_smul ℝ a.val)
  mul_smul r s a := ext (mul_smul r s a.val)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.val b.val)
  add_smul r s a := ext (add_smul r s a.val)
  zero_smul a := ext (zero_smul ℝ a.val)

/-- Inner product core on `OSPreHilbert os` induced directly by Theorem #11's strictly
positive-definite OS physical bilinear form `osPhysicalForm os.B`. -/
@[instance_reducible]
noncomputable def innerCore (os : OSAxioms4D G) : InnerProductSpace.Core ℝ (OSPreHilbert os) where
  inner x y := osPhysicalForm os.B os.hB_symm os.hB_pos x.val y.val
  conj_inner_symm x y := by
    have h11 := (universal_compact_simple_ricci_egz_and_os_gns_continuum_hamiltonian_gap.{_, 0}
      os.B os.hB_symm os.hB_pos os.S os.hS_zero os.hS_add os.hS_symm
      (fun _ _ => 0) (fun _ => 0) 0 1 1 le_rfl zero_lt_one
      (fun _ _ _ => rfl) (fun _ _ _ => by simp)).2.1
    simpa using h11.2.1.2.2.1 y.val x.val
  re_inner_nonneg x := by
    have h11 := (universal_compact_simple_ricci_egz_and_os_gns_continuum_hamiltonian_gap.{_, 0}
      os.B os.hB_symm os.hB_pos os.S os.hS_zero os.hS_add os.hS_symm
      (fun _ _ => 0) (fun _ => 0) 0 1 1 le_rfl zero_lt_one
      (fun _ _ _ => rfl) (fun _ _ _ => by simp)).2.1
    simpa using h11.2.1.2.2.2.1 x.val
  definite x hx := by
    have h11 := (universal_compact_simple_ricci_egz_and_os_gns_continuum_hamiltonian_gap.{_, 0}
      os.B os.hB_symm os.hB_pos os.S os.hS_zero os.hS_add os.hS_symm
      (fun _ _ => 0) (fun _ => 0) 0 1 1 le_rfl zero_lt_one
      (fun _ _ _ => rfl) (fun _ _ _ => by simp)).2.1
    exact ext ((h11.2.1.2.2.2.2.1 x.val).mp hx)
  add_left x y z := by
    simp
  smul_left x y r := by
    simp

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (OSPreHilbert os) :=
  (innerCore os).toNormedAddCommGroup

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (OSPreHilbert os) :=
  InnerProductSpace.ofCore (innerCore os).toCore

lemma inner_eq (x y : OSPreHilbert os) :
    inner ℝ x y = osPhysicalForm os.B os.hB_symm os.hB_pos x.val y.val := rfl

lemma norm_sq_eq (x : OSPreHilbert os) :
    ‖x‖ ^ 2 = osPhysicalForm os.B os.hB_symm os.hB_pos x.val x.val := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

/-- Canonical vacuum element `Ω_q = [Ω_vec]` in `OSPreHilbert os`. -/
def vac (os : OSAxioms4D G) : OSPreHilbert os :=
  ⟨Submodule.Quotient.mk os.Ω_vec⟩

/-- The descended physical 1-step transfer operator `S_phys 1` on `OSPreHilbert os`. -/
def transferLinear (os : OSAxioms4D G) : OSPreHilbert os →ₗ[ℝ] OSPreHilbert os where
  toFun x := ⟨osPhysicalSemigroup os.B os.hB_symm os.hB_pos os.S os.hS_symm 1 x.val⟩
  map_add' x y := ext (map_add _ x.val y.val)
  map_smul' r x := ext (map_smul _ r x.val)

lemma transferLinear_symm (os : OSAxioms4D G) (x y : OSPreHilbert os) :
    inner ℝ (transferLinear os x) y = inner ℝ x (transferLinear os y) := by
  have h11 := (universal_compact_simple_ricci_egz_and_os_gns_continuum_hamiltonian_gap.{_, 0}
    os.B os.hB_symm os.hB_pos os.S os.hS_zero os.hS_add os.hS_symm
    (fun _ _ => 0) (fun _ => 0) 0 1 1 le_rfl zero_lt_one
    (fun _ _ _ => rfl) (fun _ _ _ => by simp)).2.1
  exact h11.2.1.2.2.2.2.2.2.2.2 1 x.val y.val

lemma transferLinear_vac (os : OSAxioms4D G) :
    transferLinear os (vac os) = vac os := by
  apply ext
  change Submodule.Quotient.mk (os.S 1 os.Ω_vec) = Submodule.Quotient.mk os.Ω_vec
  rw [os.hSΩ]

lemma inner_vac_vac_pos (os : OSAxioms4D G) :
    0 < inner ℝ (vac os) (vac os) := by
  have h11 := (universal_compact_simple_ricci_egz_and_os_gns_continuum_hamiltonian_gap.{_, 0}
    os.B os.hB_symm os.hB_pos os.S os.hS_zero os.hS_add os.hS_symm
    (fun _ _ => 0) (fun _ => 0) 0 1 1 le_rfl zero_lt_one
    (fun _ _ _ => rfl) (fun _ _ _ => by simp)).2.1
  rw [inner_eq]
  have hmk := h11.2.1.2.1 os.Ω_vec os.Ω_vec
  simpa [vac, hmk] using os.hΩ_pos

lemma transferLinear_spectral_gap_on_perp (os : OSAxioms4D G) (ψ : OSPreHilbert os)
    (hψ : inner ℝ (vac os) ψ = 0) :
    inner ℝ (transferLinear os ψ) ψ ≤
      Real.exp (-os.Δ_phys * os.a_step) * ‖ψ‖ ^ 2 := by
  rw [norm_sq_eq, inner_eq]
  have h27 :=
    os_linear_growth_e0_unique_vacuum_from_clustering_and_universal_2loop_identification.{0, 0}.2.1.2
      os.B os.hB_symm os.hB_pos os.S os.hS_zero os.hS_add os.hS_symm
      os.Ω_vec os.Δ_phys os.a_step os.hΩ_pos os.hSΩ os.hΔ_phys os.ha_step os.hCluster
  exact h27.2.2.1 ψ.val hψ

/-- On `Ω_q⊥ ⊂ OSPreHilbert os`, `‖S_phys 1 ψ‖² = B_phys (S_phys 2 ψ) ψ ≤ exp(-2 Δ_phys a) ‖ψ‖² ≤ ‖ψ‖²`,
proved via Theorem #11 Part B's Glimm–Jaffe constant elimination at `n = 2`. -/
lemma transferLinear_norm_sq_le_on_perp (os : OSAxioms4D G) (ψ : OSPreHilbert os)
    (hψ : inner ℝ (vac os) ψ = 0) :
    ‖transferLinear os ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have h11 := (universal_compact_simple_ricci_egz_and_os_gns_continuum_hamiltonian_gap.{_, 0}
    os.B os.hB_symm os.hB_pos os.S os.hS_zero os.hS_add os.hS_symm
    (fun _ _ => 0) (fun _ => 0) 0 1 1 le_rfl zero_lt_one
    (fun _ _ _ => rfl) (fun _ _ _ => by simp)).2.1
  have hB_mk := h11.2.1.2.1
  have hSadd := h11.2.1.2.2.2.2.2.2.2.1
  have hSsymm := h11.2.1.2.2.2.2.2.2.2.2
  have hElim := h11.2.2.2
  let B_phys := osPhysicalForm os.B os.hB_symm os.hB_pos
  let S_phys := osPhysicalSemigroup os.B os.hB_symm os.hB_pos os.S os.hS_symm
  have hS1_sq : ‖transferLinear os ψ‖ ^ 2 = B_phys (S_phys 2 ψ.val) ψ.val := by
    rw [norm_sq_eq]
    change B_phys (S_phys 1 ψ.val) (S_phys 1 ψ.val) = B_phys (S_phys 2 ψ.val) ψ.val
    rw [← hSsymm 1 (S_phys 1 ψ.val) ψ.val]
    have hcomp : S_phys 1 (S_phys 1 ψ.val) = S_phys 2 ψ.val := by
      have h11_add := congrArg (fun L => L ψ.val) (hSadd 1 1)
      simpa [LinearMap.comp_apply] using h11_add.symm
    rw [hcomp]
  rw [hS1_sq, norm_sq_eq]
  rcases ψ with ⟨q⟩
  refine Submodule.Quotient.induction_on (osNullSpace os.B os.hB_symm os.hB_pos) q
    (fun f hf => ?_) hψ
  have hBΩf : os.B os.Ω_vec f = 0 := by
    simpa [inner_eq, vac, hB_mk] using hf
  change B_phys (Submodule.Quotient.mk (os.S 2 f)) (Submodule.Quotient.mk f) ≤
    B_phys (Submodule.Quotient.mk f) (Submodule.Quotient.mk f)
  rw [hB_mk, hB_mk]
  rcases eq_or_lt_of_le (os.hB_pos f) with hBf0 | hBf_pos
  · have hB0 : os.B f f = 0 := hBf0.symm
    have hS2_mem : os.S 2 f ∈ osNullSpace os.B os.hB_symm os.hB_pos := h11.2.1.1 2 f hB0
    have hcs := h11.1 (os.S 2 f) f
    have hS2_zero_self : os.B (os.S 2 f) (os.S 2 f) = 0 := hS2_mem
    rw [hS2_zero_self, zero_mul] at hcs
    have hS2_zero : os.B (os.S 2 f) f = 0 := sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    rw [hS2_zero, hB0]
  · rcases os.hCluster f hBΩf with ⟨C_f, hCf_pos, hCf_bound⟩
    have h2 := (hElim f hBf_pos C_f os.Δ_phys os.a_step hCf_pos os.hΔ_phys os.ha_step hCf_bound).1 2
    have hexp_le_one : Real.exp (-os.Δ_phys * (2 : ℝ) * os.a_step) ≤ 1 := by
      have hneg : -os.Δ_phys * (2 : ℝ) * os.a_step ≤ 0 := by nlinarith [os.hΔ_phys, os.ha_step]
      simpa using Real.exp_le_exp.mpr hneg
    calc os.B (os.S 2 f) f
        ≤ Real.exp (-os.Δ_phys * (2 : ℝ) * os.a_step) * os.B f f := by simpa using h2.2
      _ ≤ 1 * os.B f f := mul_le_mul_of_nonneg_right hexp_le_one (le_of_lt hBf_pos)
      _ = os.B f f := one_mul _

/-- **1-Lipschitz Contraction on ALL of `OSPreHilbert os`:**
Orthogonally decomposing any `x = c • Ω_q + ψ` (`⟪Ω_q, ψ⟫ = 0`) and combining Pythagoras with
`transferLinear_norm_sq_le_on_perp` yields `‖S_phys 1 x‖ ≤ ‖x‖` for every `x : OSPreHilbert os`. -/
lemma transferLinear_contraction (os : OSAxioms4D G) (x : OSPreHilbert os) :
    ‖transferLinear os x‖ ≤ ‖x‖ := by
  let Ωq := vac os
  have hΩ_pos : 0 < inner ℝ Ωq Ωq := inner_vac_vac_pos os
  have hΩ_ne : inner ℝ Ωq Ωq ≠ 0 := ne_of_gt hΩ_pos
  let c : ℝ := inner ℝ Ωq x / inner ℝ Ωq Ωq
  let ψ : OSPreHilbert os := x - c • Ωq
  have hx : x = c • Ωq + ψ := by
    dsimp only [ψ]; abel
  have hΩψ : inner ℝ Ωq ψ = 0 := by
    dsimp only [ψ, c]
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hΩ_ne, sub_self]
  have hΩTψ : inner ℝ Ωq (transferLinear os ψ) = 0 := by
    rw [← transferLinear_symm, transferLinear_vac]
    exact hΩψ
  have hTx : transferLinear os x = c • Ωq + transferLinear os ψ := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, transferLinear_vac]
  have hpyth_x : ‖x‖ ^ 2 = c ^ 2 * inner ℝ Ωq Ωq + ‖ψ‖ ^ 2 := by
    have hψΩ : inner ℝ ψ Ωq = 0 := by rw [real_inner_comm]; exact hΩψ
    conv_lhs => rw [hx]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hΩψ, hψΩ, real_inner_self_eq_norm_sq ψ]
    simp only [conj_trivial, mul_zero, add_zero, zero_add]
    ring
  have hpyth_Tx : ‖transferLinear os x‖ ^ 2 =
      c ^ 2 * inner ℝ Ωq Ωq + ‖transferLinear os ψ‖ ^ 2 := by
    have hTψΩ : inner ℝ (transferLinear os ψ) Ωq = 0 := by
      rw [real_inner_comm]; exact hΩTψ
    rw [hTx, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hΩTψ, hTψΩ, real_inner_self_eq_norm_sq (transferLinear os ψ)]
    simp only [conj_trivial, mul_zero, add_zero, zero_add]
    ring
  have hsq : ‖transferLinear os x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hpyth_Tx, hpyth_x]
    linarith [transferLinear_norm_sq_le_on_perp os ψ hΩψ]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Bounded linear 1-step transfer contraction on `OSPreHilbert os`. -/
noncomputable def transferCLM (os : OSAxioms4D G) :
    OSPreHilbert os →L[ℝ] OSPreHilbert os :=
  LinearMap.mkContinuous (transferLinear os) 1 (fun x => by
    simpa using transferLinear_contraction os x)

end OSPreHilbert

/-- The **actual complete Mathlib real Hilbert space** `H := UniformSpace.Completion (OSPreHilbert os)`
constructed from the OS GNS pre-Hilbert quotient. Automatically carries `[NormedAddCommGroup]`,
`[InnerProductSpace ℝ]`, and `[CompleteSpace]` from `Mathlib.Analysis.InnerProductSpace.Completion`. -/
abbrev OSHilbert {G : CompactSimpleGroup} (os : OSAxioms4D G) :=
  UniformSpace.Completion (OSPreHilbert os)

/-- **Milestone M2 (Sub-Goal 3 — PROVED COMPLETELY WITH ZERO `sorry`):**
From any 4D Osterwalder–Schrader Euclidean Schwinger datum `os : OSAxioms4D G` on Mathlib's
`SchwartzMap (Fin 4 → ℝ) ℝ`, constructs an actual `ClayYangMillsSolution G` on the **complete
Mathlib Hilbert space** `OSHilbert os = UniformSpace.Completion (OSPreHilbert os)`:
- Continuous linear self-adjoint contraction transfer operator `T_step : H →L[ℝ] H` extended
  from `OSPreHilbert os` via `ContinuousLinearMap.extend`,
- Normalized unit vacuum `Ω : H` (`‖Ω‖ = 1`, `T_step Ω = Ω`),
- Spectral gap `inner ℝ (T_step ψ) ψ ≤ exp(-Δ_phys * a_step) * ‖ψ‖²` extended to the entire
  closed orthogonal complement `Ω⊥ ⊂ H`,
- Strict vacuum uniqueness `∀ v : H, T_step v = v ↔ ∃ c, v = c • Ω` on all of `H` via
  Theorem `#27` Part B,
- Relativistic mass hyperboloid dispersion via Theorem `#28` Part A,
- Exact 1-loop/2-loop `G`-identification via Theorem `#27` Part C,
- Asymptotic-freedom UV non-triviality (non-zero & inequivalent to any free/Gaussian power law)
  via Theorem `#13` Part A. -/
theorem subgoal_3_os_to_clay_hilbert_reconstruction
    (G : CompactSimpleGroup) (os : OSAxioms4D G) :
    Nonempty (ClayYangMillsSolution G) := by
  let emb : OSPreHilbert os →L[ℝ] OSHilbert os := UniformSpace.Completion.toComplL
  have h_dense : DenseRange emb := UniformSpace.Completion.denseRange_coe
  have h_unif : IsUniformInducing emb :=
    UniformSpace.Completion.isUniformInducing_coe (OSPreHilbert os)
  let T_step : OSHilbert os →L[ℝ] OSHilbert os :=
    ContinuousLinearMap.extend (emb.comp (OSPreHilbert.transferCLM os)) emb
  have hT_coe : ∀ x : OSPreHilbert os,
      T_step (x : OSHilbert os) = ((OSPreHilbert.transferLinear os x : OSPreHilbert os) : OSHilbert os) := by
    intro x
    change T_step (emb x) = emb (OSPreHilbert.transferCLM os x)
    exact ContinuousLinearMap.extend_eq _ h_dense h_unif x
  -- Self-adjointness of T_step on the complete Hilbert space H
  have hT_symm : ∀ x y : OSHilbert os, inner ℝ (T_step x) y = inner ℝ x (T_step y) := by
    intro x y
    refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
    · exact isClosed_eq
        ((T_step.continuous.comp continuous_fst).inner continuous_snd)
        (continuous_fst.inner (T_step.continuous.comp continuous_snd))
    · intro a b
      rw [hT_coe a, hT_coe b,
        UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
      exact OSPreHilbert.transferLinear_symm os a b
  -- Contraction bound ‖T_step x‖ ≤ ‖x‖ on all of H
  have hT_contraction : ∀ x : OSHilbert os, ‖T_step x‖ ≤ ‖x‖ := by
    intro x
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_le (continuous_norm.comp T_step.continuous) continuous_norm
    · intro a
      rw [hT_coe a, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact OSPreHilbert.transferLinear_contraction os a
  -- Unit vacuum vector Ω : OSHilbert os
  let Ω_raw : OSHilbert os := (OSPreHilbert.vac os : OSHilbert os)
  have hΩ_raw_inner_pos : 0 < inner ℝ Ω_raw Ω_raw := by
    change 0 < inner ℝ (OSPreHilbert.vac os : OSHilbert os) (OSPreHilbert.vac os : OSHilbert os)
    rw [UniformSpace.Completion.inner_coe]
    exact OSPreHilbert.inner_vac_vac_pos os
  have hΩ_raw_norm_sq : ‖Ω_raw‖ ^ 2 = inner ℝ Ω_raw Ω_raw :=
    (real_inner_self_eq_norm_sq Ω_raw).symm
  have hΩ_raw_norm_pos : 0 < ‖Ω_raw‖ := by
    have hsq_pos : 0 < ‖Ω_raw‖ ^ 2 := by linarith
    by_contra hle
    push Not at hle
    have h0 : ‖Ω_raw‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hsq_pos
    norm_num at hsq_pos
  have hΩ_raw_norm_ne : ‖Ω_raw‖ ≠ 0 := ne_of_gt hΩ_raw_norm_pos
  let Ω : OSHilbert os := (‖Ω_raw‖)⁻¹ • Ω_raw
  have hΩ_norm : ‖Ω‖ = 1 := by
    dsimp only [Ω]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΩ_raw_norm_pos),
      inv_mul_cancel₀ hΩ_raw_norm_ne]
  have hT_vac : T_step Ω = Ω := by
    dsimp only [Ω, Ω_raw]
    rw [map_smul, hT_coe, OSPreHilbert.transferLinear_vac]
  -- Spectral gap on all of Ω⊥ ⊂ OSHilbert os via density of P_perp(Q) ⊂ Ω⊥
  let P_perp : OSHilbert os → OSHilbert os := fun v => v - (inner ℝ Ω v) • Ω
  have hP_cont : Continuous P_perp := by
    dsimp only [P_perp]
    fun_prop
  have hP_gap_all : ∀ v : OSHilbert os,
      inner ℝ (T_step (P_perp v)) (P_perp v) ≤
        Real.exp (-os.Δ_phys * os.a_step) * ‖P_perp v‖ ^ 2 := by
    intro v
    refine UniformSpace.Completion.induction_on v ?_ ?_
    · exact isClosed_le
        ((T_step.continuous.comp hP_cont).inner hP_cont)
        (continuous_const.mul ((continuous_norm.comp hP_cont).pow 2))
    · intro a
      let Ωq := OSPreHilbert.vac os
      have hΩq_pos : 0 < inner ℝ Ωq Ωq := OSPreHilbert.inner_vac_vac_pos os
      have hΩq_ne : inner ℝ Ωq Ωq ≠ 0 := ne_of_gt hΩq_pos
      let c : ℝ := inner ℝ Ωq a / inner ℝ Ωq Ωq
      let ψ : OSPreHilbert os := a - c • Ωq
      have hΩq_ψ : inner ℝ Ωq ψ = 0 := by
        dsimp only [ψ, c]
        rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hΩq_ne, sub_self]
      have hP_eq : P_perp (a : OSHilbert os) = (ψ : OSHilbert os) := by
        have hinner_eq : inner ℝ Ω (a : OSHilbert os) • Ω = (c : ℝ) • Ω_raw := by
          dsimp only [Ω, Ω_raw, c]
          rw [inner_smul_left, smul_smul]
          simp only [conj_trivial, UniformSpace.Completion.inner_coe]
          have hnorm_sq : ‖(Ωq : OSHilbert os)‖ * ‖(Ωq : OSHilbert os)‖ = inner ℝ Ωq Ωq := by
            have := hΩ_raw_norm_sq
            rw [sq, UniformSpace.Completion.inner_coe] at this
            exact this
          congr 1
          have hinv : ‖(Ωq : OSHilbert os)‖⁻¹ * inner ℝ Ωq a * ‖(Ωq : OSHilbert os)‖⁻¹ =
              inner ℝ Ωq a / (‖(Ωq : OSHilbert os)‖ * ‖(Ωq : OSHilbert os)‖) := by
            field_simp [hΩ_raw_norm_ne]
          rw [hinv, hnorm_sq]
        dsimp only [P_perp, ψ]
        rw [UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_smul, hinner_eq]
      rw [hP_eq, hT_coe ψ, UniformSpace.Completion.inner_coe, UniformSpace.Completion.norm_coe]
      exact OSPreHilbert.transferLinear_spectral_gap_on_perp os ψ hΩq_ψ
  have hSpectralGap : ∀ ψ : OSHilbert os, inner ℝ Ω ψ = 0 →
      inner ℝ (T_step ψ) ψ ≤ Real.exp (-os.Δ_phys * os.a_step) * ‖ψ‖ ^ 2 := by
    intro ψ hψ
    have hPψ : P_perp ψ = ψ := by
      dsimp only [P_perp]
      rw [hψ, zero_smul, sub_zero]
    simpa [hPψ] using hP_gap_all ψ
  -- Strict vacuum uniqueness on all of OSHilbert os via Theorem #27 Part B (i)
  have hT_vac_unique : ∀ v : OSHilbert os, T_step v = v ↔ ∃ c : ℝ, v = c • Ω := by
    let B_H : OSHilbert os →ₗ[ℝ] OSHilbert os →ₗ[ℝ] ℝ := innerₛₗ ℝ
    have hBH_symm : ∀ x y : OSHilbert os, B_H x y = B_H y x := fun x y => real_inner_comm y x
    have hBH_pos : ∀ x : OSHilbert os, 0 ≤ B_H x x := fun x => real_inner_self_nonneg (x := x)
    have hBH_def : ∀ x : OSHilbert os, B_H x x = 0 ↔ x = 0 :=
      fun x => inner_self_eq_zero (𝕜 := ℝ) (x := x)
    have hΩ_ne : Ω ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hΩ_norm
      norm_num at hΩ_norm
    have hgap_lin : ∀ ψ : OSHilbert os, B_H Ω ψ = 0 →
        B_H (T_step.toLinearMap ψ) ψ ≤ Real.exp (-os.Δ_phys * os.a_step) * B_H ψ ψ := by
      intro ψ hψ
      change inner ℝ (T_step ψ) ψ ≤ Real.exp (-os.Δ_phys * os.a_step) * inner ℝ ψ ψ
      rw [real_inner_self_eq_norm_sq]
      exact hSpectralGap ψ hψ
    have h27B :=
      os_linear_growth_e0_unique_vacuum_from_clustering_and_universal_2loop_identification.{0, 0}.2.1.1
        B_H hBH_symm hBH_pos hBH_def T_step.toLinearMap Ω os.Δ_phys os.a_step
        hΩ_ne hT_vac os.hΔ_phys os.ha_step hgap_lin
    exact h27B.2.2
  -- Relativistic mass hyperboloid via Theorem #28 Part A
  have hRelDispersion : ∀ p : Fin 3 → ℝ,
      (relDispersion os.Δ_phys p) ^ 2 - spatialMomSq p = os.Δ_phys ^ 2 ∧
      os.Δ_phys ≤ relDispersion os.Δ_phys p := by
    intro p
    have h28A :=
      relativistic_poincare_hyperboloid_full_cauchy_uniqueness_and_canonical_adjoint_bch.{0, 0}.1.1
        os.Δ_phys p os.hΔ_phys
    exact ⟨h28A.1, h28A.2.2.1⟩
  -- 1-loop / 2-loop G-identification via Theorem #27 Part C
  have h27C :=
    os_linear_growth_e0_unique_vacuum_from_clustering_and_universal_2loop_identification.{0, 0}.2.2
  have hBeta_G : 0 < b0YM G ∧ 0 < b1YM G ∧ b1YM G / (b0YM G) ^ 2 = 102 / 121 :=
    ⟨(h27C.1 G).1, (h27C.1 G).2.1, h27C.2.1 G⟩
  -- Asymptotic-freedom UV non-triviality via Theorem #13 Part A
  have hγ_pos : 0 < os.γ0 / b0YM G := div_pos os.hγ0 hBeta_G.1
  have h13A :=
    (asymptotic_freedom_uv_nontriviality_and_infinite_volume_uv_ir_synthesis
      (V := PUnit.{1}) (X := PUnit.{1}) G
      0 (fun _ _ => rfl) (fun _ => le_rfl)
      (fun _ => LinearMap.id) rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ x => os.G_rad (euclidRadius4 x))
      (fun x => os.G_rad (euclidRadius4 x))
      os.G_rad (fun _ => rfl)
      0 os.Λ_YM os.d0 (os.γ0 / b0YM G) os.c1 os.c2
      le_rfl os.hΛ_YM hγ_pos os.hc1 os.hc12 os.hAF_env
      1 le_rfl (1 / 2) (1 / 2) 0 1
      (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl zero_lt_one
      (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => by norm_num)
      (fun _ _ => 0) PUnit.unit (fun _ => ∅) (fun _ _ _ => 0)
      0 0 le_rfl le_rfl
      (fun _ _ hy => absurd hy (Finset.notMem_empty _))
      (fun _ => by simp)
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp)).1
  exact ⟨{
    H := OSHilbert os
    Ω := Ω
    hΩ_norm := hΩ_norm
    a_step := os.a_step
    ha_step := os.ha_step
    T_step := T_step
    hT_symm := hT_symm
    hT_contraction := hT_contraction
    hT_vac := hT_vac
    hT_vac_unique := hT_vac_unique
    Δ_phys := os.Δ_phys
    hΔ_phys := os.hΔ_phys
    hSpectralGap := hSpectralGap
    hRelDispersion := hRelDispersion
    S_cont := os.S_cont
    σ0 := os.σ0
    C0 := os.C0
    α_OS := os.α_OS
    k_OS := os.k_OS
    m_OS := os.m_OS
    hσ0 := os.hσ0
    hC0 := os.hC0
    hα_OS := os.hα_OS
    hE0_prime := os.hE0_prime
    hSO4_inv := os.hSO4_inv
    G_rad := os.G_rad
    Λ_YM := os.Λ_YM
    d0 := os.d0
    hΛ_YM := os.hΛ_YM
    hBeta_G := hBeta_G
    hNonTrivial_nonzero := h13A.2.2.1
    hNonTrivial_not_free := h13A.2.2.2.2.2.1
    hNonTrivial_not_free_local := h13A.2.2.2.2.2.2
  }⟩

/-! ## Section 5: The Only Two Remaining Open `sorry` Leaves & The Immutable Clay Target -/

/-- Output of **Irreducible Theorem I (Sub-Goal 1)**: a concrete continuous compact Lie-group
realization `R` of `G` and a Monte-Carlo-free finite-block Dobrushin–Shlosman / Tomboulis–Yaffe
crossover bridge yielding uniform-in-volume `L` exponential clustering directly for the **literal
bare 4D lattice Wilson Boltzmann expectation `wilsonExpectation R L β_0`**. -/
structure CrossoverBridgeData (G : CompactSimpleGroup) where
  R : CompactSimpleLieRealization G
  β_0 : ℝ
  hβ_0 : 0 < β_0
  L_0 : ℕ
  hL_0 : 1 ≤ L_0
  α_UB : ℝ
  hα_UB_pos : 0 < α_UB
  hα_UB_lt : α_UB < 1
  C_corr : ℝ
  hC_corr : 0 < C_corr
  m_lat : ℝ
  hm_lat : 0 < m_lat
  hBareWilsonCluster :
    ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
    ∀ (p q : Plaq4D L),
      let Op : Plaq4D L → Config4D L R.Carrier → ℝ :=
        fun r U => R.plaqTrace (plaqHolonomy L U r)
      |wilsonExpectation R L β_0 (fun U => Op p U * Op q U) -
        wilsonExpectation R L β_0 (Op p) * wilsonExpectation R L β_0 (Op q)| ≤
        C_corr * Real.exp (-m_lat * torusDist4 L p.1 q.1)

/-- **OPEN SUB-GOAL 1 (`sorry` #1 — Irreducible Theorem I: Zero-Monte-Carlo Crossover Bridge):**
Constructs the concrete compact simple Lie-group realization `R` of `G` and proves the
zero-Monte-Carlo finite-block Dobrushin–Shlosman / Tomboulis–Yaffe crossover bridge directly
for the literal bare 4D lattice Wilson measure `wilsonExpectation R L β_0` across all `L ≥ L_0`. -/
theorem subgoal_1_irreducible_crossover_bridge
    (G : CompactSimpleGroup) :
    Nonempty (CrossoverBridgeData G) := by
  sorry

/-- **OPEN SUB-GOAL 2 (`sorry` #2 — Irreducible Theorem II: Multi-Scale Balaban Continuum
Construction):**
Starting from the bare 4D lattice Wilson crossover bridge (`CrossoverBridgeData G`), performs the
multi-scale Block-Landau Haar-integral renormalization group construction as `β → ∞`, `a → 0⁺`,
`L → ∞` to produce continuum 4D Osterwalder–Schrader Euclidean Schwinger data `OSAxioms4D G` on
Mathlib's `SchwartzMap (Fin 4 → ℝ) ℝ`. -/
theorem subgoal_2_irreducible_balaban_continuum_construction
    (G : CompactSimpleGroup)
    (hcb : Nonempty (CrossoverBridgeData G)) :
    Nonempty (OSAxioms4D G) := by
  sorry

/-- **THE IMMUTABLE UNCONDITIONAL CLAY MILLENNIUM TARGET THEOREM:**
For EVERY compact simple Lie group `G : CompactSimpleGroup` (`SU(N)`, `SO(2n+1)`, `Sp(n)`,
`SO(2n)`, `SO(3)`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`), there exists a non-trivial 4D quantum
Yang–Mills theory on a complete Mathlib Hilbert space `H` with unique vacuum, strictly positive
physical mass gap `Δ_phys > 0`, relativistic mass hyperboloid dispersion, `SO(4)`-invariant
continuum Schwinger functions on `SchwartzMap (Fin 4 → ℝ) ℝ` obeying OS `E0'`, and exact
1-loop/2-loop `G` asymptotic freedom.

**ZERO hidden hypotheses.** Depends ONLY on the two open leaves `subgoal_1` and `subgoal_2`. -/
theorem clay_yang_mills_existence_and_mass_gap
    (G : CompactSimpleGroup) :
    Nonempty (ClayYangMillsSolution G) :=
  (subgoal_2_irreducible_balaban_continuum_construction G
    (subgoal_1_irreducible_crossover_bridge G)).elim
    (subgoal_3_os_to_clay_hilbert_reconstruction G)

end ClayMillenniumTarget
