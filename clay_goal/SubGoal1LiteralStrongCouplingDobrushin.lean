import ClayMillenniumTargetHardened
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sub-Goal 1: Literal Single-Link Strong-Coupling Dobrushin Theory on `wilsonExpectation`

This standalone Lean 4 file (`0` `sorry`, `-DwarningAsError=true`, strictly
`[propext, Classical.choice, Quot.sound]`) proves rigorous, completely unconditional
single-link Gibbs disintegration, total-variation sensitivity, oscillation contraction,
heat-bath contraction, and finite-range Neumann exponential decay **directly** on the
literal `MeasureTheory.integral` bare 4D Wilson gauge expectation
`ClayMillenniumTarget.wilsonExpectation R L β`, uniformly for:
- **every** compact simple Lie group `G : YMMassGapClosures.CompactSimpleGroup`,
- **every** continuous compact Lie realization `R : CompactSimpleLieRealization G`,
- **every** periodic hypercubic lattice size `L ≥ 3`, and
- **every** strong coupling `0 ≤ β < (1 / 4) * Real.log (18 / 17)` (including the
  explicit rational witness `β_small := 1 / 80`, where the Dobrushin contraction constant
  satisfies `18 * (1 - exp (-4 * β_small)) ≤ 9 / 10 < 1`).

## Honest Scope Note

This file establishes an unconditional strong-coupling Dobrushin contraction theorem
directly on the literal bare 4D Wilson `MeasureTheory.integral` for
`0 ≤ β < (1 / 4) * Real.log (18 / 17) ≈ 0.01426`. It does **not** close the
intermediate-to-weak-coupling crossover gap between `β < (1 / 4) * Real.log (18 / 17)`
and the UV Balaban handoff scale `3 ≤ β_UV` required by `HardenedCrossoverBridgeData`.

## Main Theorems

1. **Goal 1 — Exact Single-Link Conditional Gibbs Disintegration**
   - `measurePreserving_splitLinkEquiv`: factors `latticeHaarMeasure R L` as
     `R.haarProb.prod (restHaarMeasure R L e)`.
   - `wilsonExpectation_single_link_cond`: exact Fubini tower identity for
     `wilsonExpectation R L β F` in terms of `condGibbsLink R L β e U_rest` and
     `wilsonLinkPartitionFn R L β e U_rest`.
   - `wilsonExpectation_heatBathStep_eq`: single-link heat-bath updates preserve
     `wilsonExpectation R L β`.

2. **Goal 2 — Exact Single-Link Dobrushin Sensitivity Bound**
   - `haar_gibbs_tv_bound`: elementary ratio/TV inequality
     `|E_{H₁}(f) - E_{H₂}(f)| ≤ D_f * (1 - Real.exp (-2 * δ))`.
   - `condGibbsLink_eq_of_disjoint_plaqs`: exact zero influence when no plaquette
     contains both `e` and `e'`.
   - `single_link_dobrushin_tv_bound` and `single_link_dobrushin_tv_bound_osc`:
     exact plaquette-count sensitivity bound `1 - Real.exp (-4 * β * k)` (and
     `1 - Real.exp (-4 * β)` for `L ≥ 3`, `e' ≠ e`).
   - `wilsonDobrushinMatrix_row_sum_le`: uniform row-sum bound
     `∑ e', wilsonDobrushinMatrix R L β e e' ≤ 18 * (1 - Real.exp (-4 * β))` for `L ≥ 3`.
   - `strong_coupling_contraction_sharp` and `strong_coupling_contraction_one_eightieth`.

3. **Goal 3 — Conditional Variance, Oscillation & Heat-Bath Contraction, Neumann Decay**
   - `condVarLink_le_osc_sq_div_four`: exact single-link conditional variance bound.
   - `osc_condGibbsLink_le_dobrushin_sum` & `linkOsc_condGibbsLink_le_dobrushin_alpha`:
     exact single-link oscillation contraction inequalities.
   - `coordOsc_heatBathStep_self`, `coordOsc_heatBathStep_ne`, and
     `tripleNorm_heatBathStep_le`: single-site heat-bath contraction in the Dobrushin
     triple norm.
   - `dobrushin_linfty_contraction`: `ℓ^∞` contraction of the Dobrushin matrix operator.
   - `wilson_strong_coupling_neumann_decay`: finite-range (`r = 2`) Neumann-series
     exponential decay `∑' k, (C^k)_{e₁, e₂} ≤ (1 / (1 - α)) * exp(-(-log α / 2) * d)`.
   - `literal_wilson_single_site_gibbs_contraction`: master bundled theorem.
-/

open YMMassGapClosures ClayMillenniumTarget ClayMillenniumTargetHardened
open MeasureTheory TopologicalSpace Filter
open scoped Topology BigOperators

namespace SubGoal1LiteralStrongCouplingDobrushin

/-! ## Section 1: Single-Link Product Haar Disintegration & Conditional Gibbs Expectation -/

/-- All links on the 4D periodic lattice other than a distinguished link `e`. -/
abbrev RestLinks (L : ℕ) (e : Link4D L) := { e' : Link4D L // e' ≠ e }

/-- Configuration space on all links other than `e`. -/
abbrev RestConfig {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    (L : ℕ) (e : Link4D L) := RestLinks L e → R.Carrier

/-- Product Haar probability measure on all links other than `e`. -/
noncomputable def restHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (e : Link4D L) :
    Measure (RestConfig R L e) :=
  Measure.pi (fun _ : RestLinks L e => R.haarProb)

instance isProbabilityMeasure_restHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (e : Link4D L) :
    IsProbabilityMeasure (restHaarMeasure R L e) := by
  unfold restHaarMeasure
  infer_instance

/-- Insert a group element `g` at link `e` into a rest configuration `U_rest`. -/
def insertLink {G : CompactSimpleGroup} {R : CompactSimpleLieRealization G} {L : ℕ}
    (e : Link4D L) (g : R.Carrier) (U_rest : RestConfig R L e) : Config4D L R.Carrier :=
  fun e' => if h : e' = e then g else U_rest ⟨e', h⟩

/-- Restrict a full lattice gauge configuration `U` to all links other than `e`. -/
def restrictLink {G : CompactSimpleGroup} {R : CompactSimpleLieRealization G} {L : ℕ}
    (e : Link4D L) (U : Config4D L R.Carrier) : RestConfig R L e :=
  fun e' => U e'.1

@[simp]
lemma insertLink_self {G : CompactSimpleGroup} {R : CompactSimpleLieRealization G} {L : ℕ}
    (e : Link4D L) (g : R.Carrier) (U_rest : RestConfig R L e) :
    insertLink e g U_rest e = g := by
  simp [insertLink]

@[simp]
lemma insertLink_ne {G : CompactSimpleGroup} {R : CompactSimpleLieRealization G} {L : ℕ}
    (e : Link4D L) (g : R.Carrier) (U_rest : RestConfig R L e)
    {e' : Link4D L} (h : e' ≠ e) :
    insertLink e g U_rest e' = U_rest ⟨e', h⟩ := by
  simp [insertLink, h]

@[simp]
lemma insertLink_restrictLink {G : CompactSimpleGroup} {R : CompactSimpleLieRealization G} {L : ℕ}
    (e : Link4D L) (U : Config4D L R.Carrier) :
    insertLink e (U e) (restrictLink e U) = U := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [insertLink]
  · simp [insertLink, restrictLink, h]

@[simp]
lemma restrictLink_insertLink {G : CompactSimpleGroup} {R : CompactSimpleLieRealization G} {L : ℕ}
    (e : Link4D L) (g : R.Carrier) (U_rest : RestConfig R L e) :
    restrictLink e (insertLink e g U_rest) = U_rest := by
  funext ⟨e', h⟩
  simp [restrictLink, insertLink, h]

lemma continuous_insertLink {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    (L : ℕ) (e : Link4D L) (U_rest : RestConfig R L e) :
    Continuous (fun g : R.Carrier => insertLink e g U_rest) := by
  refine continuous_pi (fun e' => ?_)
  by_cases h : e' = e
  · subst h
    have : (fun g : R.Carrier => insertLink e' g U_rest e') = id := by funext g; simp [insertLink]
    rw [this]; exact continuous_id
  · simpa [insertLink, h] using continuous_const

lemma continuous_insertLink_uncurry {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    (L : ℕ) (e : Link4D L) :
    Continuous (fun p : R.Carrier × RestConfig R L e => insertLink e p.1 p.2) := by
  refine continuous_pi (fun e' => ?_)
  by_cases h : e' = e
  · subst h
    have : (fun p : R.Carrier × RestConfig R L e' => insertLink e' p.1 p.2 e') = Prod.fst := by
      funext p; simp [insertLink]
    rw [this]; exact continuous_fst
  · have : (fun p : R.Carrier × RestConfig R L e => insertLink e p.1 p.2 e') =
        fun p => p.2 ⟨e', h⟩ := by funext p; simp [insertLink, h]
    rw [this]; exact (continuous_apply (⟨e', h⟩ : RestLinks L e)).comp continuous_snd

lemma continuous_insertLink_rest {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    (L : ℕ) (e : Link4D L) (g : R.Carrier) :
    Continuous (fun U_rest : RestConfig R L e => insertLink e g U_rest) :=
  (continuous_insertLink_uncurry R L e).comp (continuous_const.prodMk continuous_id)

lemma continuous_restrictLink {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    (L : ℕ) (e : Link4D L) :
    Continuous (restrictLink (R := R) (L := L) e) :=
  continuous_pi (fun e' => continuous_apply e'.1)

/-- Singleton subtype `{ e' : Link4D L // e' = e }` for link factorization. -/
abbrev SingLink (L : ℕ) (e : Link4D L) := { e' : Link4D L // e' = e }

instance instUniqueSingLink (L : ℕ) (e : Link4D L) : Unique (SingLink L e) where
  default := ⟨e, rfl⟩
  uniq := fun ⟨_, h⟩ => Subtype.ext h

/-- Measurable equivalence factoring `Config4D L R.Carrier` at link `e` into
`R.Carrier × RestConfig R L e`. -/
def splitLinkEquiv {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    (L : ℕ) (e : Link4D L) :
    Config4D L R.Carrier ≃ᵐ R.Carrier × RestConfig R L e :=
  (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Link4D L => R.Carrier) (fun e' : Link4D L => e' = e)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.funUnique (SingLink L e) R.Carrier)
      (MeasurableEquiv.refl (RestConfig R L e)))

@[simp]
lemma splitLinkEquiv_apply {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    (L : ℕ) (e : Link4D L) (U : Config4D L R.Carrier) :
    splitLinkEquiv R L e U = (U e, restrictLink e U) := rfl

@[simp]
lemma splitLinkEquiv_symm_apply {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    (L : ℕ) (e : Link4D L) (p : R.Carrier × RestConfig R L e) :
    (splitLinkEquiv R L e).symm p = insertLink e p.1 p.2 := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp [splitLinkEquiv, insertLink, MeasurableEquiv.piEquivPiSubtypeProd,
      MeasurableEquiv.funUnique, Equiv.piEquivPiSubtypeProd_symm_apply]
    rfl
  · simp [splitLinkEquiv, insertLink, h, MeasurableEquiv.piEquivPiSubtypeProd,
      MeasurableEquiv.funUnique, Equiv.piEquivPiSubtypeProd_symm_apply]
    rfl

/-- The link-splitting equivalence preserves the normalized product Haar probability measure. -/
theorem measurePreserving_splitLinkEquiv {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (e : Link4D L) :
    MeasurePreserving (splitLinkEquiv R L e)
      (latticeHaarMeasure R L) (R.haarProb.prod (restHaarMeasure R L e)) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Link4D L => R.haarProb) (fun e' : Link4D L => e' = e)
  have h2 := measurePreserving_funUnique R.haarProb (SingLink L e)
  have h3 := h2.prod (MeasurePreserving.id (restHaarMeasure R L e))
  refine ⟨(splitLinkEquiv R L e).measurable, ?_⟩
  unfold splitLinkEquiv latticeHaarMeasure
  unfold restHaarMeasure at h3 ⊢
  have hcoe : ⇑((MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Link4D L => R.Carrier) (fun e' : Link4D L => e' = e)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.funUnique (SingLink L e) R.Carrier)
      (MeasurableEquiv.refl (RestConfig R L e)))) =
    Prod.map (⇑(MeasurableEquiv.funUnique (SingLink L e) R.Carrier)) id ∘
      ⇑(MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Link4D L => R.Carrier) (fun e' : Link4D L => e' = e)) := by
    funext U; rfl
  rw [hcoe, ← Measure.map_map h3.measurable h1.measurable, h1.map_eq]
  have hpi_eq : ∀ {ι : Type} (inst₁ inst₂ : Fintype ι),
      @Measure.pi ι (fun _ => R.Carrier) inst₁ (fun _ => R.instMeas) (fun _ => R.haarProb) =
      @Measure.pi ι (fun _ => R.Carrier) inst₂ (fun _ => R.instMeas) (fun _ => R.haarProb) := by
    intro ι inst₁ inst₂
    cases Subsingleton.elim inst₁ inst₂
    rfl
  refine (congrArg (Measure.map (Prod.map (⇑(MeasurableEquiv.funUnique (SingLink L e) R.Carrier)) id))
    (congrArg₂ Measure.prod (hpi_eq _ _) (hpi_eq _ _))).trans h3.map_eq

/-- Single-link conditional Boltzmann normalization
`Z_link(β, e, U_rest) = ∫ exp(-S_W(β, insertLink e g U_rest)) dU_e`. -/
noncomputable def wilsonLinkPartitionFn {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e) : ℝ :=
  ∫ g, Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)) ∂R.haarProb

/-- Literal single-link conditional Haar Gibbs expectation
`condGibbsLink R L β e U_rest f = (∫ f(g) exp(-S_W(β, insertLink e g U_rest)) dU_e) / Z_link`. -/
noncomputable def condGibbsLink {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e)
    (f : R.Carrier → ℝ) : ℝ :=
  (∫ g, f g * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)) ∂R.haarProb) /
    wilsonLinkPartitionFn R L β e U_rest

/-- Unconditional uniform lower bound on `exp(-wilsonAction4D R L β U)`. -/
lemma exp_neg_wilsonAction4D_ge {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    (U : Config4D L R.Carrier) :
    Real.exp (-(2 * |β| * (Fintype.card (Plaq4D L) : ℝ))) ≤
      Real.exp (-wilsonAction4D R L β U) := by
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
  have habs : |wilsonAction4D R L β U| ≤ 2 * |β| * (Fintype.card (Plaq4D L) : ℝ) := by
    unfold wilsonAction4D
    rw [abs_mul]
    calc |β| * |∑ p : Plaq4D L, (1 - R.plaqTrace (plaqHolonomy L U p))|
        ≤ |β| * (2 * (Fintype.card (Plaq4D L) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg β)
      _ = 2 * |β| * (Fintype.card (Plaq4D L) : ℝ) := by ring
  linarith [(le_abs_self _).trans habs]

/-- Unconditional strict positivity of `wilsonLinkPartitionFn`. -/
theorem wilsonLinkPartitionFn_pos {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e) :
    0 < wilsonLinkPartitionFn R L β e U_rest := by
  let M : ℝ := 2 * |β| * (Fintype.card (Plaq4D L) : ℝ)
  have hcont : Continuous (fun g : R.Carrier =>
      Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) :=
    Real.continuous_exp.comp
      ((continuous_wilsonAction4D R L β).comp (continuous_insertLink R L e U_rest)).neg
  have hint : Integrable (fun g : R.Carrier =>
      Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) R.haarProb :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : (∫ _g : R.Carrier, Real.exp (-M) ∂R.haarProb) ≤
      wilsonLinkPartitionFn R L β e U_rest :=
    integral_mono (integrable_const _) hint
      (fun g => exp_neg_wilsonAction4D_ge R L β (insertLink e g U_rest))
  have hconst : (∫ _g : R.Carrier, Real.exp (-M) ∂R.haarProb) = Real.exp (-M) := by
    simp
  linarith [Real.exp_pos (-M)]

lemma condGibbsLink_const {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e) (c : ℝ) :
    condGibbsLink R L β e U_rest (fun _ => c) = c := by
  unfold condGibbsLink wilsonLinkPartitionFn
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c (wilsonLinkPartitionFn_pos R L β e U_rest).ne'

lemma condGibbsLink_sub {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e)
    {f₁ f₂ : R.Carrier → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    condGibbsLink R L β e U_rest (fun g => f₁ g - f₂ g) =
      condGibbsLink R L β e U_rest f₁ - condGibbsLink R L β e U_rest f₂ := by
  unfold condGibbsLink
  have hw : Continuous (fun g : R.Carrier =>
      Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) :=
    Real.continuous_exp.comp
      ((continuous_wilsonAction4D R L β).comp (continuous_insertLink R L e U_rest)).neg
  have hi₁ : Integrable (fun g => f₁ g * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)))
      R.haarProb := (hf₁.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun g => f₂ g * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)))
      R.haarProb := (hf₂.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrew : (fun g => (f₁ g - f₂ g) * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) =
      (fun g => f₁ g * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)) -
        f₂ g * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) := by
    funext g; ring
  rw [hrew, integral_sub hi₁ hi₂, sub_div]

lemma condGibbsLink_abs_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e)
    {f : R.Carrier → ℝ} (hf : Continuous f) {D : ℝ} (hD : ∀ g, |f g| ≤ D) :
    |condGibbsLink R L β e U_rest f| ≤ D := by
  unfold condGibbsLink
  have hZ : 0 < wilsonLinkPartitionFn R L β e U_rest := wilsonLinkPartitionFn_pos R L β e U_rest
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hw : Continuous (fun g : R.Carrier =>
      Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) :=
    Real.continuous_exp.comp
      ((continuous_wilsonAction4D R L β).comp (continuous_insertLink R L e U_rest)).neg
  have hwi : Integrable (fun g => Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)))
      R.haarProb := hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfi : Integrable (fun g => |f g| * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)))
      R.haarProb := (hf.abs.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc |∫ g, f g * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)) ∂R.haarProb|
      ≤ ∫ g, |f g * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))| ∂R.haarProb :=
        abs_integral_le_integral_abs
    _ = ∫ g, |f g| * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)) ∂R.haarProb := by
        congr 1; funext g
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ ∫ g, D * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)) ∂R.haarProb :=
        integral_mono hfi (hwi.const_mul D)
          (fun g => mul_le_mul_of_nonneg_right (hD g) (Real.exp_pos _).le)
    _ = D * wilsonLinkPartitionFn R L β e U_rest := by
        rw [integral_const_mul]; rfl

/-- **Goal 1 — Exact Single-Link Conditional Gibbs Disintegration (Fubini Tower Property):**
For any continuous observable `F : Config4D L R.Carrier → ℝ`, any link `e : Link4D L`,
and any `β : ℝ`,
`wilsonExpectation R L β F =
  (∫ U_rest, condGibbsLink R L β e U_rest (fun g => F (insertLink e g U_rest)) *
      wilsonLinkPartitionFn R L β e U_rest ∂restHaarMeasure R L e) / wilsonPartitionFn R L β`. -/
theorem wilsonExpectation_single_link_cond {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    wilsonExpectation R L β F =
      (∫ U_rest,
          condGibbsLink R L β e U_rest (fun g => F (insertLink e g U_rest)) *
            wilsonLinkPartitionFn R L β e U_rest
        ∂(restHaarMeasure R L e)) /
        wilsonPartitionFn R L β := by
  unfold wilsonExpectation
  congr 1
  let Φ : R.Carrier × RestConfig R L e → ℝ :=
    fun p => F (insertLink e p.1 p.2) * Real.exp (-wilsonAction4D R L β (insertLink e p.1 p.2))
  have hΦ_cont : Continuous Φ :=
    (hF.comp (continuous_insertLink_uncurry R L e)).mul
      (Real.continuous_exp.comp
        ((continuous_wilsonAction4D R L β).comp (continuous_insertLink_uncurry R L e)).neg)
  have hΦ_int : Integrable Φ (R.haarProb.prod (restHaarMeasure R L e)) :=
    hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmp := measurePreserving_splitLinkEquiv R L e
  have hrew : (∫ U, F U * Real.exp (-wilsonAction4D R L β U) ∂(latticeHaarMeasure R L)) =
      ∫ U, Φ (splitLinkEquiv R L e U) ∂(latticeHaarMeasure R L) :=
    integral_congr_ae (Filter.Eventually.of_forall (fun U => by
      dsimp only [Φ]
      rw [splitLinkEquiv_apply, insertLink_restrictLink]))
  have hchange : (∫ U, Φ (splitLinkEquiv R L e U) ∂(latticeHaarMeasure R L)) =
      ∫ p, Φ p ∂(R.haarProb.prod (restHaarMeasure R L e)) :=
    hmp.integral_comp' Φ
  rw [hrew, hchange, integral_prod_symm Φ hΦ_int]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun U_rest => ?_))
  dsimp only [Φ, condGibbsLink]
  exact (div_mul_cancel₀ _ (wilsonLinkPartitionFn_pos R L β e U_rest).ne').symm

/-- Single-link heat-bath (Gibbs sampler) update operator `P_e`. -/
noncomputable def heatBathStep {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (F : Config4D L R.Carrier → ℝ)
    (U : Config4D L R.Carrier) : ℝ :=
  condGibbsLink R L β e (restrictLink e U) (fun g => F (insertLink e g (restrictLink e U)))

/-- Continuous dependence of a parameter-dependent Haar integral on a compact space. -/
lemma continuous_integral_compact {α β : Type*} [TopologicalSpace α] [CompactSpace α]
    [FirstCountableTopology α] [Nonempty α]
    [TopologicalSpace β] [MeasurableSpace β] [CompactSpace β] [Nonempty β] [BorelSpace β]
    {μ : Measure β} [IsProbabilityMeasure μ]
    {K : α × β → ℝ} (hK : Continuous K) :
    Continuous (fun a : α => ∫ b, K (a, b) ∂μ) := by
  have ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : α × β, |K p| ≤ M := by
    obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hK.abs.continuousOn
    exact ⟨|K p₀|, fun p => hp₀ (Set.mem_univ p)⟩
  refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
  · intro a
    exact (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro a
    exact Filter.Eventually.of_forall (fun b => by simpa [Real.norm_eq_abs] using hM (a, b))
  · exact integrable_const M
  · exact Filter.Eventually.of_forall (fun b => hK.comp (continuous_id.prodMk continuous_const))

lemma continuous_wilsonLinkPartitionFn {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) :
    Continuous (wilsonLinkPartitionFn R L β e) := by
  unfold wilsonLinkPartitionFn
  refine continuous_integral_compact (K := fun p : RestConfig R L e × R.Carrier =>
    Real.exp (-wilsonAction4D R L β (insertLink e p.2 p.1))) ?_
  exact Real.continuous_exp.comp
    ((continuous_wilsonAction4D R L β).comp
      ((continuous_insertLink_uncurry R L e).comp continuous_swap)).neg

lemma continuous_condGibbsLink_param {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) {f : R.Carrier → ℝ} (hf : Continuous f) :
    Continuous (fun U_rest : RestConfig R L e => condGibbsLink R L β e U_rest f) := by
  unfold condGibbsLink
  refine Continuous.div ?_ (continuous_wilsonLinkPartitionFn R L β e)
    (fun U_rest => (wilsonLinkPartitionFn_pos R L β e U_rest).ne')
  refine continuous_integral_compact (K := fun p : RestConfig R L e × R.Carrier =>
    f p.2 * Real.exp (-wilsonAction4D R L β (insertLink e p.2 p.1))) ?_
  exact (hf.comp continuous_snd).mul
    (Real.continuous_exp.comp
      ((continuous_wilsonAction4D R L β).comp
        ((continuous_insertLink_uncurry R L e).comp continuous_swap)).neg)

lemma continuous_heatBathStep {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    Continuous (heatBathStep R L β e F) := by
  have hrest : Continuous (fun U_rest : RestConfig R L e =>
      condGibbsLink R L β e U_rest (fun g => F (insertLink e g U_rest))) := by
    unfold condGibbsLink
    refine Continuous.div ?_ (continuous_wilsonLinkPartitionFn R L β e)
      (fun U_rest => (wilsonLinkPartitionFn_pos R L β e U_rest).ne')
    refine continuous_integral_compact (K := fun p : RestConfig R L e × R.Carrier =>
      F (insertLink e p.2 p.1) * Real.exp (-wilsonAction4D R L β (insertLink e p.2 p.1))) ?_
    have hcomp : Continuous (fun p : RestConfig R L e × R.Carrier => insertLink e p.2 p.1) :=
      (continuous_insertLink_uncurry R L e).comp continuous_swap
    exact (hF.comp hcomp).mul
      (Real.continuous_exp.comp ((continuous_wilsonAction4D R L β).comp hcomp).neg)
  exact hrest.comp (continuous_restrictLink R L e)

/-- Single-link heat-bath updates leave the literal bare Wilson expectation invariant. -/
theorem wilsonExpectation_heatBathStep_eq {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    wilsonExpectation R L β (heatBathStep R L β e F) = wilsonExpectation R L β F := by
  have h1 := wilsonExpectation_single_link_cond R L β e (continuous_heatBathStep R L β e hF)
  have h2 := wilsonExpectation_single_link_cond R L β e hF
  rw [h1, h2]
  refine congrArg (· / wilsonPartitionFn R L β)
    (integral_congr_ae (Filter.Eventually.of_forall (fun U_rest => ?_)))
  have hconst : (fun g => heatBathStep R L β e F (insertLink e g U_rest)) =
      (fun _ => condGibbsLink R L β e U_rest (fun g' => F (insertLink e g' U_rest))) := by
    funext g
    simp [heatBathStep]
  dsimp only
  rw [hconst, condGibbsLink_const]

/-! ## Section 2: 4D Hypercubic Plaquette-Link Incidence & Local Action Reduction -/

/-- The 4 links forming an elementary plaquette `p = (x, (μ, ν))`. -/
def plaqLinks (L : ℕ) (p : Plaq4D L) : Finset (Link4D L) :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  {(x, μ), (shiftSite L x μ, ν), (shiftSite L x ν, μ), (x, ν)}

/-- Backward shift `x ↦ x - e_μ` on the 4D periodic torus `(ℤ / Lℤ)⁴`. -/
def unShiftSite (L : ℕ) (x : Site4D L) (μ : Fin 4) : Site4D L :=
  fun ν => if ν = μ then x ν - 1 else x ν

@[simp]
lemma shiftSite_unShiftSite (L : ℕ) (x : Site4D L) (μ : Fin 4) :
    shiftSite L (unShiftSite L x μ) μ = x := by
  funext ν
  simp only [shiftSite, unShiftSite]
  split_ifs <;> ring

@[simp]
lemma unShiftSite_shiftSite (L : ℕ) (x : Site4D L) (μ : Fin 4) :
    unShiftSite L (shiftSite L x μ) μ = x := by
  funext ν
  simp only [shiftSite, unShiftSite]
  split_ifs <;> ring

/-- Unordered plaquette plane spanned by two distinct directions `μ ≠ ν`. -/
def plaqDirOf (μ ν : Fin 4) (h : ν ≠ μ) : PlaqDir :=
  if hlt : μ < ν then ⟨(μ, ν), hlt⟩
  else ⟨(ν, μ), lt_of_le_of_ne (le_of_not_gt hlt) h⟩

/-- The `+\nu` plaquette adjacent to link `e = (x, μ)`. -/
def plaqPlus {L : ℕ} (e : Link4D L) (ν : Fin 4) (h : ν ≠ e.2) : Plaq4D L :=
  (e.1, plaqDirOf e.2 ν h)

/-- The `-\nu` plaquette adjacent to link `e = (x, μ)`. -/
def plaqMinus {L : ℕ} (e : Link4D L) (ν : Fin 4) (h : ν ≠ e.2) : Plaq4D L :=
  (unShiftSite L e.1 ν, plaqDirOf e.2 ν h)

lemma plaqLinks_plaqPlus (L : ℕ) (e : Link4D L) (ν : Fin 4) (h : ν ≠ e.2) :
    plaqLinks L (plaqPlus e ν h) =
      {(e.1, e.2), (shiftSite L e.1 e.2, ν), (shiftSite L e.1 ν, e.2), (e.1, ν)} := by
  unfold plaqLinks plaqPlus plaqDirOf
  split_ifs
  · rfl
  · ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

lemma plaqLinks_plaqMinus (L : ℕ) (e : Link4D L) (ν : Fin 4) (h : ν ≠ e.2) :
    plaqLinks L (plaqMinus e ν h) =
      {(unShiftSite L e.1 ν, e.2), (shiftSite L (unShiftSite L e.1 ν) e.2, ν),
       (e.1, e.2), (unShiftSite L e.1 ν, ν)} := by
  unfold plaqLinks plaqMinus plaqDirOf
  split_ifs
  · ext q
    simp only [Finset.mem_insert, Finset.mem_singleton, shiftSite_unShiftSite]
  · ext q
    simp only [Finset.mem_insert, Finset.mem_singleton, shiftSite_unShiftSite]
    tauto

lemma mem_plaqLinks_iff {L : ℕ} (e : Link4D L) (p : Plaq4D L) :
    e ∈ plaqLinks L p ↔
      ∃ (ν : Fin 4) (h : ν ≠ e.2), p = plaqPlus e ν h ∨ p = plaqMinus e ν h := by
  rcases e with ⟨x, μ⟩
  rcases p with ⟨y, ⟨⟨α, β⟩, hαβ⟩⟩
  have hne : α ≠ β := ne_of_lt hαβ
  constructor
  · intro he
    simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    rcases he with ⟨hxy, hμα⟩ | ⟨hxy, hμβ⟩ | ⟨hxy, hμα⟩ | ⟨hxy, hμβ⟩
    · subst hxy hμα
      refine ⟨β, hne.symm, Or.inl ?_⟩
      simp [plaqPlus, plaqDirOf, hαβ]
    · subst hμβ
      have hy : y = unShiftSite L x α := by rw [hxy, unShiftSite_shiftSite]
      subst hy
      refine ⟨α, hne, Or.inr ?_⟩
      simp [plaqMinus, plaqDirOf, not_lt.mpr (le_of_lt hαβ)]
    · subst hμα
      have hy : y = unShiftSite L x β := by rw [hxy, unShiftSite_shiftSite]
      subst hy
      refine ⟨β, hne.symm, Or.inr ?_⟩
      simp [plaqMinus, plaqDirOf, hαβ]
    · subst hxy hμβ
      refine ⟨α, hne, Or.inl ?_⟩
      simp [plaqPlus, plaqDirOf, not_lt.mpr (le_of_lt hαβ)]
  · rintro ⟨ν, hν, h | h⟩
    · rw [h, plaqLinks_plaqPlus]; simp
    · rw [h, plaqLinks_plaqMinus]; simp

/-- Finite set of all plaquettes containing link `e`. -/
def plaqsContaining (L : ℕ) [NeZero L] (e : Link4D L) : Finset (Plaq4D L) :=
  Finset.univ.filter (fun p => e ∈ plaqLinks L p)

/-- Finite set of all plaquettes containing both links `e` and `e'`. -/
def plaqsContainingBoth (L : ℕ) [NeZero L] (e e' : Link4D L) : Finset (Plaq4D L) :=
  Finset.univ.filter (fun p => e ∈ plaqLinks L p ∧ e' ∈ plaqLinks L p)

/-- Finite set of all neighboring links `e' ≠ e` sharing at least one plaquette with `e`. -/
def dobrushinNeighbors (L : ℕ) [NeZero L] (e : Link4D L) : Finset (Link4D L) :=
  (plaqsContaining L e).biUnion (fun p => (plaqLinks L p).erase e)

lemma mem_dobrushinNeighbors_iff {L : ℕ} [NeZero L] (e e' : Link4D L) :
    e' ∈ dobrushinNeighbors L e ↔ e' ≠ e ∧ (plaqsContainingBoth L e e').Nonempty := by
  simp only [dobrushinNeighbors, Finset.mem_biUnion, plaqsContaining, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_erase, Finset.Nonempty, plaqsContainingBoth]
  constructor
  · rintro ⟨p, hep, hne, he'p⟩
    exact ⟨hne, p, hep, he'p⟩
  · rintro ⟨hne, p, hep, he'p⟩
    exact ⟨p, hep, hne, he'p⟩

lemma card_plaqLinks_le_four (L : ℕ) (p : Plaq4D L) :
    (plaqLinks L p).card ≤ 4 := by
  unfold plaqLinks
  calc ({(p.1, p.2.1.1), (shiftSite L p.1 p.2.1.1, p.2.1.2),
          (shiftSite L p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)} : Finset (Link4D L)).card
      ≤ 1 + ({(shiftSite L p.1 p.2.1.1, p.2.1.2),
          (shiftSite L p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)} : Finset (Link4D L)).card := by
        have := Finset.card_insert_le (p.1, p.2.1.1)
          {(shiftSite L p.1 p.2.1.1, p.2.1.2), (shiftSite L p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)}
        omega
    _ ≤ 1 + (1 + ({(shiftSite L p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)} : Finset (Link4D L)).card) := by
        have := Finset.card_insert_le (shiftSite L p.1 p.2.1.1, p.2.1.2)
          {(shiftSite L p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)}
        omega
    _ ≤ 1 + (1 + (1 + 1)) := by
        have := Finset.card_insert_le (shiftSite L p.1 p.2.1.2, p.2.1.1) {(p.1, p.2.1.2)}
        simp at this
        omega
    _ = 4 := by norm_num

lemma card_plaqLinks_erase_le_three {L : ℕ} {e : Link4D L} {p : Plaq4D L}
    (he : e ∈ plaqLinks L p) :
    ((plaqLinks L p).erase e).card ≤ 3 := by
  have h1 := Finset.card_erase_of_mem he
  have h4 := card_plaqLinks_le_four L p
  omega

/-- Every link in 4D belongs to at most `6` elementary plaquettes. -/
theorem card_plaqsContaining_le_six (L : ℕ) [NeZero L] (e : Link4D L) :
    (plaqsContaining L e).card ≤ 6 := by
  let S : Finset { ν : Fin 4 // ν ≠ e.2 } := Finset.univ
  let f : { ν : Fin 4 // ν ≠ e.2 } × Bool → Plaq4D L :=
    fun ⟨ν, b⟩ => if b then plaqPlus e ν.1 ν.2 else plaqMinus e ν.1 ν.2
  have hsub : plaqsContaining L e ⊆ (S ×ˢ Finset.univ).image f := by
    intro p hp
    simp only [plaqsContaining, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases (mem_plaqLinks_iff e p).mp hp with ⟨ν, hν, rfl | rfl⟩
    · refine Finset.mem_image.mpr ⟨(⟨ν, hν⟩, true), by simp [S], by simp [f]⟩
    · refine Finset.mem_image.mpr ⟨(⟨ν, hν⟩, false), by simp [S], by simp [f]⟩
  calc (plaqsContaining L e).card
      ≤ ((S ×ˢ (Finset.univ : Finset Bool)).image f).card := Finset.card_le_card hsub
    _ ≤ (S ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = Fintype.card { ν : Fin 4 // ν ≠ e.2 } * 2 := by
        simp [S, Finset.card_product]
    _ = 6 := by
        have h3 : Fintype.card { ν : Fin 4 // ν ≠ e.2 } = 3 := by
          rw [Fintype.card_subtype_compl]
          simp
        omega

/-- Every link in 4D has at most `18` neighboring links sharing a plaquette with it. -/
theorem card_dobrushinNeighbors_le_18 (L : ℕ) [NeZero L] (e : Link4D L) :
    (dobrushinNeighbors L e).card ≤ 18 := by
  unfold dobrushinNeighbors
  calc ((plaqsContaining L e).biUnion (fun p => (plaqLinks L p).erase e)).card
      ≤ ∑ p ∈ plaqsContaining L e, ((plaqLinks L p).erase e).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ plaqsContaining L e, 3 :=
        Finset.sum_le_sum (fun p hp =>
          card_plaqLinks_erase_le_three (by
            simp only [plaqsContaining, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact hp))
    _ = (plaqsContaining L e).card * 3 := by simp
    _ ≤ 6 * 3 := Nat.mul_le_mul_right 3 (card_plaqsContaining_le_six L e)
    _ = 18 := by norm_num

lemma zmod_one_ne_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have h1 : (1 : ZMod L) = ((1 : ℕ) : ZMod L) := by simp
  rw [h1, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

lemma zmod_two_ne_zero {L : ℕ} [NeZero L] (hL : 3 ≤ L) : (2 : ZMod L) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have h2 : (2 : ZMod L) = ((2 : ℕ) : ZMod L) := by simp
  rw [h2, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

/-- On any 4D periodic torus with `L ≥ 3`, any two distinct links `e ≠ e'` share
at most `1` elementary plaquette. -/
theorem card_plaqsContainingBoth_le_one {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {e e' : Link4D L} (hne : e' ≠ e) :
    (plaqsContainingBoth L e e').card ≤ 1 := by
  have h1 : (1 : ZMod L) ≠ 0 := zmod_one_ne_zero (by omega)
  have h2 : (2 : ZMod L) ≠ 0 := zmod_two_ne_zero hL
  -- Helper: identify the unique `(ν, b)` when `e' ∈ plaqLinks L (plaqPlus/Minus e ν h)`.
  have hcoord : ∀ (ν : Fin 4) (hν : ν ≠ e.2) (b : Bool),
      e' ∈ plaqLinks L (if b then plaqPlus e ν hν else plaqMinus e ν hν) →
      (e'.2 = e.2 ∧
        ((b = true ∧ e'.1 = shiftSite L e.1 ν) ∨ (b = false ∧ e'.1 = unShiftSite L e.1 ν))) ∨
      (e'.2 = ν ∧
        ((b = true ∧ e'.1 ν = e.1 ν) ∨ (b = false ∧ e'.1 ν = e.1 ν - 1))) := by
    intro ν hν b hb
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, plaqLinks_plaqMinus,
        Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h | h
      · left; exact ⟨by have := congrArg Prod.snd h; simpa using this,
          Or.inr ⟨rfl, by have := congrArg Prod.fst h; simpa using this⟩⟩
      · right
        refine ⟨by have := congrArg Prod.snd h; simpa using this, Or.inr ⟨rfl, ?_⟩⟩
        have hx := congrArg (fun q : Link4D L => q.1 ν) h
        simpa [shiftSite, unShiftSite, hν] using hx
      · exact absurd h hne
      · right
        refine ⟨by have := congrArg Prod.snd h; simpa using this, Or.inr ⟨rfl, ?_⟩⟩
        have hx := congrArg (fun q : Link4D L => q.1 ν) h
        simpa [unShiftSite] using hx
    · simp only [↓reduceIte, plaqLinks_plaqPlus,
        Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h | h
      · exact absurd h hne
      · right
        refine ⟨by have := congrArg Prod.snd h; simpa using this, Or.inl ⟨rfl, ?_⟩⟩
        have hx := congrArg (fun q : Link4D L => q.1 ν) h
        simpa [shiftSite, hν] using hx
      · left; exact ⟨by have := congrArg Prod.snd h; simpa using this,
          Or.inl ⟨rfl, by have := congrArg Prod.fst h; simpa using this⟩⟩
      · right
        refine ⟨by have := congrArg Prod.snd h; simpa using this, Or.inl ⟨rfl, ?_⟩⟩
        have hx := congrArg (fun q : Link4D L => q.1 ν) h
        simpa using hx
  refine Finset.card_le_one.mpr (fun p₁ hp₁ p₂ hp₂ => ?_)
  simp only [plaqsContainingBoth, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
  have hrep : ∀ p : Plaq4D L, e ∈ plaqLinks L p →
      ∃ (ν : Fin 4) (hν : ν ≠ e.2) (b : Bool),
        p = if b then plaqPlus e ν hν else plaqMinus e ν hν := by
    intro p hp
    rcases (mem_plaqLinks_iff e p).mp hp with ⟨ν, hν, rfl | rfl⟩
    · exact ⟨ν, hν, true, rfl⟩
    · exact ⟨ν, hν, false, rfl⟩
  obtain ⟨ν₁, hν₁, b₁, rfl⟩ := hrep p₁ hp₁.1
  obtain ⟨ν₂, hν₂, b₂, rfl⟩ := hrep p₂ hp₂.1
  have hc₁ := hcoord ν₁ hν₁ b₁ hp₁.2
  have hc₂ := hcoord ν₂ hν₂ b₂ hp₂.2
  rcases hc₁ with ⟨hd₁, hx₁⟩ | ⟨hd₁, hx₁⟩ <;> rcases hc₂ with ⟨hd₂, hx₂⟩ | ⟨hd₂, hx₂⟩
  · -- Both have `e'.2 = e.2`.
    have hν_eq : ν₁ = ν₂ := by
      by_contra hν_ne
      rcases hx₁ with ⟨_, he₁⟩ | ⟨_, he₁⟩ <;> rcases hx₂ with ⟨_, he₂⟩ | ⟨_, he₂⟩
      · have hval := congrArg (fun x : Site4D L => x ν₁) (he₁.symm.trans he₂)
        simp [shiftSite, hν_ne] at hval
        exact h1 hval
      · have hval := congrArg (fun x : Site4D L => x ν₁) (he₁.symm.trans he₂)
        simp [shiftSite, unShiftSite, hν_ne] at hval
        exact h1 hval
      · have hval := congrArg (fun x : Site4D L => x ν₁) (he₁.symm.trans he₂)
        simp [shiftSite, unShiftSite, hν_ne] at hval
        exact h1 (by simpa using congrArg Neg.neg hval)
      · have hval := congrArg (fun x : Site4D L => x ν₁) (he₁.symm.trans he₂)
        simp [unShiftSite, hν_ne] at hval
        exact h1 (by simpa using congrArg Neg.neg hval)
    subst hν_eq
    have hb_eq : b₁ = b₂ := by
      rcases hx₁ with ⟨hb₁, he₁⟩ | ⟨hb₁, he₁⟩ <;> rcases hx₂ with ⟨hb₂, he₂⟩ | ⟨hb₂, he₂⟩
      · rw [hb₁, hb₂]
      · have hval := congrArg (fun x : Site4D L => x ν₁) (he₁.symm.trans he₂)
        simp [shiftSite, unShiftSite] at hval
        have htwo : (2 : ZMod L) = 0 := by linear_combination hval
        exact absurd htwo h2
      · have hval := congrArg (fun x : Site4D L => x ν₁) (he₁.symm.trans he₂)
        simp [shiftSite, unShiftSite] at hval
        have htwo : (2 : ZMod L) = 0 := by linear_combination -hval
        exact absurd htwo h2
      · rw [hb₁, hb₂]
    subst hb_eq
    rfl
  · exact absurd (hd₁.symm.trans hd₂) hν₂.symm
  · exact absurd (hd₂.symm.trans hd₁) hν₁.symm
  · -- Both have `e'.2 = ν`.
    have hν_eq : ν₁ = ν₂ := hd₁.symm.trans hd₂
    subst hν_eq
    have hb_eq : b₁ = b₂ := by
      rcases hx₁ with ⟨hb₁, he₁⟩ | ⟨hb₁, he₁⟩ <;> rcases hx₂ with ⟨hb₂, he₂⟩ | ⟨hb₂, he₂⟩
      · rw [hb₁, hb₂]
      · have hval := he₁.symm.trans he₂
        have : (1 : ZMod L) = 0 := by linear_combination hval
        exact absurd this h1
      · have hval := he₁.symm.trans he₂
        have : (1 : ZMod L) = 0 := by linear_combination -hval
        exact absurd this h1
      · rw [hb₁, hb₂]
    subst hb_eq
    rfl

/-- Plaquette holonomy depends only on the 4 links in `plaqLinks L p`. -/
lemma plaqHolonomy_congr {Carrier : Type*} [Group Carrier] {L : ℕ}
    {U V : Config4D L Carrier} {p : Plaq4D L}
    (h : ∀ e ∈ plaqLinks L p, U e = V e) :
    plaqHolonomy L U p = plaqHolonomy L V p := by
  unfold plaqHolonomy
  dsimp only
  have h1 := h (p.1, p.2.1.1) (by simp [plaqLinks])
  have h2 := h (shiftSite L p.1 p.2.1.1, p.2.1.2) (by simp [plaqLinks])
  have h3 := h (shiftSite L p.1 p.2.1.2, p.2.1.1) (by simp [plaqLinks])
  have h4 := h (p.1, p.2.1.2) (by simp [plaqLinks])
  rw [h1, h2, h3, h4]

/-- Local part of the Wilson action involving link `e`. -/
noncomputable def localWilsonAction {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e) (g : R.Carrier) : ℝ :=
  β * ∑ p ∈ plaqsContaining L e, (1 - R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p))

/-- Rest of the Wilson action independent of link `e`. -/
noncomputable def restWilsonAction {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e) : ℝ :=
  β * ∑ p ∈ (plaqsContaining L e)ᶜ,
    (1 - R.plaqTrace (plaqHolonomy L (insertLink e 1 U_rest) p))

lemma wilsonAction4D_split_link {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e) (g : R.Carrier) :
    wilsonAction4D R L β (insertLink e g U_rest) =
      localWilsonAction R L β e U_rest g + restWilsonAction R L β e U_rest := by
  unfold wilsonAction4D localWilsonAction restWilsonAction
  rw [← mul_add]
  congr 1
  have hsplit := (Finset.sum_add_sum_compl (plaqsContaining L e)
    (fun p => 1 - R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p))).symm
  rw [hsplit]
  congr 1
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hnot : e ∉ plaqLinks L p := by
    simpa [plaqsContaining] using hp
  have hhol : plaqHolonomy L (insertLink e g U_rest) p =
      plaqHolonomy L (insertLink e 1 U_rest) p :=
    plaqHolonomy_congr (fun e' he' => by
      have hne : e' ≠ e := fun heq => hnot (heq ▸ he')
      simp [insertLink, hne])
  rw [hhol]

lemma continuous_localWilsonAction {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e) :
    Continuous (localWilsonAction R L β e U_rest) := by
  have heq : localWilsonAction R L β e U_rest =
      fun g => wilsonAction4D R L β (insertLink e g U_rest) - restWilsonAction R L β e U_rest := by
    funext g
    linarith [wilsonAction4D_split_link R L β e U_rest g]
  rw [heq]
  exact ((continuous_wilsonAction4D R L β).comp (continuous_insertLink R L e U_rest)).sub
    continuous_const

/-- Exact cancellation of the rest action in `condGibbsLink`. -/
theorem condGibbsLink_eq_local {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e) (f : R.Carrier → ℝ) :
    condGibbsLink R L β e U_rest f =
      (∫ g, f g * Real.exp (-localWilsonAction R L β e U_rest g) ∂R.haarProb) /
        ∫ g, Real.exp (-localWilsonAction R L β e U_rest g) ∂R.haarProb := by
  unfold condGibbsLink wilsonLinkPartitionFn
  let c : ℝ := Real.exp (-restWilsonAction R L β e U_rest)
  have hc_ne : c ≠ 0 := (Real.exp_pos _).ne'
  have hnum : (∫ g, f g * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)) ∂R.haarProb) =
      c * ∫ g, f g * Real.exp (-localWilsonAction R L β e U_rest g) ∂R.haarProb := by
    have hrew : (fun g => f g * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) =
        (fun g => c * (f g * Real.exp (-localWilsonAction R L β e U_rest g))) := by
      funext g
      rw [wilsonAction4D_split_link, neg_add, Real.exp_add]
      dsimp only [c]; ring
    rw [hrew, integral_const_mul]
  have hden : (∫ g, Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)) ∂R.haarProb) =
      c * ∫ g, Real.exp (-localWilsonAction R L β e U_rest g) ∂R.haarProb := by
    have hrew : (fun g => Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) =
        (fun g => c * Real.exp (-localWilsonAction R L β e U_rest g)) := by
      funext g
      rw [wilsonAction4D_split_link, neg_add, Real.exp_add]
      dsimp only [c]; ring
    rw [hrew, integral_const_mul]
  rw [hnum, hden, mul_div_mul_left _ _ hc_ne]

/-- Exact action difference bound when `U_rest` and `V_rest` agree on all links other than `e'`. -/
lemma abs_localWilsonAction_sub_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) (e e' : Link4D L) (h_ne : e' ≠ e)
    {U_rest V_rest : RestConfig R L e}
    (hagree : ∀ l : RestLinks L e, l.1 ≠ e' → U_rest l = V_rest l)
    (g : R.Carrier) :
    |localWilsonAction R L β e U_rest g - localWilsonAction R L β e V_rest g| ≤
      2 * β * ((plaqsContainingBoth L e e').card : ℝ) := by
  unfold localWilsonAction
  rw [← mul_sub, abs_mul, abs_of_nonneg hβ, ← Finset.sum_sub_distrib]
  have hterm_zero : ∀ p ∈ plaqsContaining L e, p ∉ plaqsContainingBoth L e e' →
      (1 - R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p)) -
        (1 - R.plaqTrace (plaqHolonomy L (insertLink e g V_rest) p)) = 0 := by
    intro p hp hnot
    have he'_not : e' ∉ plaqLinks L p := by
      intro he'p
      apply hnot
      simp only [plaqsContaining, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, he'p⟩
    have hhol : plaqHolonomy L (insertLink e g U_rest) p =
        plaqHolonomy L (insertLink e g V_rest) p :=
      plaqHolonomy_congr (fun l hl => by
        by_cases hle : l = e
        · subst hle; simp [insertLink]
        · have hle' : l ≠ e' := fun heq => he'_not (heq ▸ hl)
          simp [insertLink, hle, hagree ⟨l, hle⟩ hle'])
    rw [hhol, sub_self]
  have hsub_eq :
      ∑ p ∈ plaqsContaining L e,
        ((1 - R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p)) -
          (1 - R.plaqTrace (plaqHolonomy L (insertLink e g V_rest) p))) =
      ∑ p ∈ plaqsContainingBoth L e e',
        ((1 - R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p)) -
          (1 - R.plaqTrace (plaqHolonomy L (insertLink e g V_rest) p))) := by
    refine (Finset.sum_subset ?_ (fun p hp hnot => hterm_zero p hp hnot)).symm
    intro p hp
    simp only [plaqsContainingBoth, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.1⟩
  rw [hsub_eq]
  have hsum_le : |∑ p ∈ plaqsContainingBoth L e e',
        ((1 - R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p)) -
          (1 - R.plaqTrace (plaqHolonomy L (insertLink e g V_rest) p)))| ≤
      2 * ((plaqsContainingBoth L e e').card : ℝ) := by
    calc |∑ p ∈ plaqsContainingBoth L e e',
            ((1 - R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p)) -
              (1 - R.plaqTrace (plaqHolonomy L (insertLink e g V_rest) p)))|
        ≤ ∑ p ∈ plaqsContainingBoth L e e',
            |(1 - R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p)) -
              (1 - R.plaqTrace (plaqHolonomy L (insertLink e g V_rest) p))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ plaqsContainingBoth L e e', (2 : ℝ) := by
          refine Finset.sum_le_sum (fun p _ => ?_)
          have h1 := R.plaqTrace_abs_le_one (plaqHolonomy L (insertLink e g U_rest) p)
          have h2 := R.plaqTrace_abs_le_one (plaqHolonomy L (insertLink e g V_rest) p)
          have hsub : |(1 - R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p)) -
              (1 - R.plaqTrace (plaqHolonomy L (insertLink e g V_rest) p))| =
            |R.plaqTrace (plaqHolonomy L (insertLink e g V_rest) p) -
              R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p)| := by congr 1; ring
          rw [hsub]
          linarith [abs_sub (R.plaqTrace (plaqHolonomy L (insertLink e g V_rest) p))
            (R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p))]
      _ = 2 * ((plaqsContainingBoth L e e').card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc β * |∑ p ∈ plaqsContainingBoth L e e',
          ((1 - R.plaqTrace (plaqHolonomy L (insertLink e g U_rest) p)) -
            (1 - R.plaqTrace (plaqHolonomy L (insertLink e g V_rest) p)))|
      ≤ β * (2 * ((plaqsContainingBoth L e e').card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le hβ
    _ = 2 * β * ((plaqsContainingBoth L e e').card : ℝ) := by ring

/-! ## Section 3: Elementary TV Gibbs Sensitivity Bound & Strong-Coupling Dobrushin Matrix -/

/-- Oscillation `sup f - inf f` of a real-valued function on `R.Carrier`. -/
noncomputable def linkOsc {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    (f : R.Carrier → ℝ) : ℝ :=
  sSup (Set.range f) - sInf (Set.range f)

lemma linkOsc_nonneg {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    {f : R.Carrier → ℝ} (hf : Continuous f) :
    0 ≤ linkOsc R f := by
  have hbdd_u : BddAbove (Set.range f) := (isCompact_range hf).bddAbove
  have hbdd_l : BddBelow (Set.range f) := (isCompact_range hf).bddBelow
  have hle : sInf (Set.range f) ≤ sSup (Set.range f) :=
    (csInf_le hbdd_l ⟨1, rfl⟩).trans (le_csSup hbdd_u ⟨1, rfl⟩)
  unfold linkOsc
  linarith

lemma abs_sub_le_linkOsc {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    {f : R.Carrier → ℝ} (hf : Continuous f) (a b : R.Carrier) :
    |f a - f b| ≤ linkOsc R f := by
  have hbdd_u : BddAbove (Set.range f) := (isCompact_range hf).bddAbove
  have hbdd_l : BddBelow (Set.range f) := (isCompact_range hf).bddBelow
  have ha_u : f a ≤ sSup (Set.range f) := le_csSup hbdd_u ⟨a, rfl⟩
  have hb_u : f b ≤ sSup (Set.range f) := le_csSup hbdd_u ⟨b, rfl⟩
  have ha_l : sInf (Set.range f) ≤ f a := csInf_le hbdd_l ⟨a, rfl⟩
  have hb_l : sInf (Set.range f) ≤ f b := csInf_le hbdd_l ⟨b, rfl⟩
  unfold linkOsc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma linkOsc_le_of_abs_sub_le {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    {f : R.Carrier → ℝ} {D : ℝ} (hD : ∀ a b, |f a - f b| ≤ D) :
    linkOsc R f ≤ D := by
  have hne : (Set.range f).Nonempty := ⟨f 1, 1, rfl⟩
  have hsup : sSup (Set.range f) ≤ sInf (Set.range f) + D :=
    csSup_le hne (by
      rintro _ ⟨a, rfl⟩
      have h' : f a - D ≤ sInf (Set.range f) :=
        le_csInf hne (by rintro _ ⟨b, rfl⟩; linarith [(abs_le.mp (hD a b)).2])
      linarith)
  unfold linkOsc
  linarith

/-- **Elementary Total-Variation Gibbs Sensitivity Bound:**
On any compact nonempty Borel probability space `(α, μ)`, if two continuous potentials
`H₁, H₂ : α → ℝ` satisfy `|H₁ g - H₂ g| ≤ δ` everywhere (`δ ≥ 0`), then their normalized
Boltzmann densities obey `p(g) ≥ exp(-2 * δ) * q(g)` everywhere, hence for any continuous
`f : α → ℝ` with `∀ a b, |f a - f b| ≤ D_f`:
`|E_{H₁}(f) - E_{H₂}(f)| ≤ D_f * (1 - Real.exp (-2 * δ))`. -/
theorem haar_gibbs_tv_bound {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [Nonempty α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {H₁ H₂ f : α → ℝ} (hH₁ : Continuous H₁) (hH₂ : Continuous H₂) (hf : Continuous f)
    {δ D_f : ℝ} (hδ : 0 ≤ δ) (hH : ∀ g, |H₁ g - H₂ g| ≤ δ)
    (hosc : ∀ a b, |f a - f b| ≤ D_f) :
    let Z₁ := ∫ g, Real.exp (-H₁ g) ∂μ
    let Z₂ := ∫ g, Real.exp (-H₂ g) ∂μ
    |(∫ g, f g * Real.exp (-H₁ g) ∂μ) / Z₁ - (∫ g, f g * Real.exp (-H₂ g) ∂μ) / Z₂| ≤
      D_f * (1 - Real.exp (-2 * δ)) := by
  have hD_nn : 0 ≤ D_f := by
    obtain ⟨g⟩ := ‹Nonempty α›
    have := hosc g g; simpa using this
  have honesided : ∀ {A B : α → ℝ}, Continuous A → Continuous B →
      (∀ g, |A g - B g| ≤ δ) →
      (∫ g, f g * Real.exp (-A g) ∂μ) / (∫ g, Real.exp (-A g) ∂μ) -
        (∫ g, f g * Real.exp (-B g) ∂μ) / (∫ g, Real.exp (-B g) ∂μ) ≤
        D_f * (1 - Real.exp (-2 * δ)) := by
    intro A B hA hB hAB
    let ZA := ∫ g, Real.exp (-A g) ∂μ
    let ZB := ∫ g, Real.exp (-B g) ∂μ
    let wA : α → ℝ := fun g => Real.exp (-A g)
    let wB : α → ℝ := fun g => Real.exp (-B g)
    have hwA_c : Continuous wA := Real.continuous_exp.comp hA.neg
    have hwB_c : Continuous wB := Real.continuous_exp.comp hB.neg
    have hwA_i : Integrable wA μ := hwA_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hwB_i : Integrable wB μ := hwB_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hZ_pos : ∀ {H : α → ℝ}, Continuous H → 0 < ∫ g, Real.exp (-H g) ∂μ := by
      intro H hH
      obtain ⟨g₀, _, hg₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hH.continuousOn
      have hle : (∫ _g : α, Real.exp (-H g₀) ∂μ) ≤ ∫ g, Real.exp (-H g) ∂μ :=
        integral_mono (integrable_const _)
          ((Real.continuous_exp.comp hH.neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (fun g => Real.exp_le_exp.mpr (neg_le_neg (hg₀ (Set.mem_univ g))))
      have hc : (∫ _g : α, Real.exp (-H g₀) ∂μ) = Real.exp (-H g₀) := by simp
      linarith [Real.exp_pos (-H g₀)]
    have hZA_pos : 0 < ZA := hZ_pos hA
    have hZB_pos : 0 < ZB := hZ_pos hB
    let p : α → ℝ := fun g => wA g / ZA
    let q : α → ℝ := fun g => wB g / ZB
    have hp_c : Continuous p := hwA_c.div_const ZA
    have hq_c : Continuous q := hwB_c.div_const ZB
    have hp_i : Integrable p μ := hp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hq_i : Integrable q μ := hq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp_int : ∫ g, p g ∂μ = 1 := by
      change (∫ g, wA g / ZA ∂μ) = 1
      rw [integral_div, div_self hZA_pos.ne']
    have hq_int : ∫ g, q g ∂μ = 1 := by
      change (∫ g, wB g / ZB ∂μ) = 1
      rw [integral_div, div_self hZB_pos.ne']
    let c : ℝ := Real.exp (-2 * δ)
    have hp_ge_cq : ∀ g, c * q g ≤ p g := by
      intro g
      have hpt : Real.exp (-δ) * wB g ≤ wA g := by
        dsimp only [wA, wB]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hAB g)).2])
      have hZ_le : ZA ≤ Real.exp δ * ZB := by
        calc ZA = ∫ x, wA x ∂μ := rfl
          _ ≤ ∫ x, Real.exp δ * wB x ∂μ :=
            integral_mono hwA_i (hwB_i.const_mul (Real.exp δ)) (fun x => by
              dsimp only [wA, wB]
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hAB x)).1]))
          _ = Real.exp δ * ZB := integral_const_mul _ _
      have hinv_le : Real.exp (-δ) / ZB ≤ 1 / ZA := by
        rw [div_le_div_iff₀ hZB_pos hZA_pos, one_mul]
        calc Real.exp (-δ) * ZA
            ≤ Real.exp (-δ) * (Real.exp δ * ZB) :=
              mul_le_mul_of_nonneg_left hZ_le (Real.exp_pos _).le
          _ = (Real.exp (-δ) * Real.exp δ) * ZB := by ring
          _ = ZB := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      calc c * q g
          = (Real.exp (-δ) * Real.exp (-δ)) * (wB g / ZB) := by
            dsimp only [c, q]; rw [← Real.exp_add]; congr 2; ring
        _ = (Real.exp (-δ) * wB g) * (Real.exp (-δ) / ZB) := by ring
        _ ≤ wA g * (1 / ZA) :=
            mul_le_mul hpt hinv_le (by positivity) (Real.exp_pos _).le
        _ = p g := by dsimp only [p]; ring
    obtain ⟨g_min, _, hg_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
    let h : α → ℝ := fun g => f g - f g_min
    have hh_c : Continuous h := hf.sub continuous_const
    have hh_nn : ∀ g, 0 ≤ h g := fun g => sub_nonneg.mpr (hg_min (Set.mem_univ g))
    have hh_le : ∀ g, h g ≤ D_f := fun g => by
      have := (abs_le.mp (hosc g g_min)).2; exact this
    have hfp_eq : (∫ g, f g * wA g ∂μ) / ZA = ∫ g, f g * p g ∂μ := by
      rw [← integral_div]; congr 1; funext g; dsimp only [p]; ring
    have hfq_eq : (∫ g, f g * wB g ∂μ) / ZB = ∫ g, f g * q g ∂μ := by
      rw [← integral_div]; congr 1; funext g; dsimp only [q]; ring
    have hfp_i : Integrable (fun g => f g * p g) μ :=
      (hf.mul hp_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfq_i : Integrable (fun g => f g * q g) μ :=
      (hf.mul hq_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hhdiff_i : Integrable (fun g => h g * (p g - c * q g)) μ :=
      (hh_c.mul (hp_c.sub (continuous_const.mul hq_c))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hhq_i : Integrable (fun g => h g * q g) μ :=
      (hh_c.mul hq_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hshift : (∫ g, f g * p g ∂μ) - ∫ g, f g * q g ∂μ =
        (∫ g, h g * (p g - c * q g) ∂μ) - (1 - c) * ∫ g, h g * q g ∂μ := by
      rw [← integral_sub hfp_i hfq_i, ← integral_const_mul, ← integral_sub hhdiff_i (hhq_i.const_mul (1 - c))]
      have hconst_zero : ∫ g, f g_min * (p g - q g) ∂μ = 0 := by
        rw [integral_const_mul, integral_sub hp_i hq_i, hp_int, hq_int, sub_self, mul_zero]
      have hrew : (fun g => f g * p g - f g * q g) =
          (fun g => (h g * (p g - c * q g) - (1 - c) * (h g * q g)) + f g_min * (p g - q g)) := by
        funext g; dsimp only [h]; ring
      have hsplit_int :
          ∫ g, (h g * (p g - c * q g) - (1 - c) * (h g * q g)) + f g_min * (p g - q g) ∂μ =
            (∫ g, h g * (p g - c * q g) - (1 - c) * (h g * q g) ∂μ) +
              ∫ g, f g_min * (p g - q g) ∂μ :=
        integral_add (hhdiff_i.sub (hhq_i.const_mul (1 - c)))
          ((hp_i.sub hq_i).const_mul (f g_min))
      rw [hrew, hsplit_int, hconst_zero, add_zero]
    have hc_le_one : c ≤ 1 := by
      dsimp only [c]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hterm2_nn : 0 ≤ (1 - c) * ∫ g, h g * q g ∂μ :=
      mul_nonneg (sub_nonneg.mpr hc_le_one)
        (integral_nonneg (fun g => mul_nonneg (hh_nn g) (by dsimp only [q]; positivity)))
    have hterm1_le : ∫ g, h g * (p g - c * q g) ∂μ ≤ D_f * (1 - c) := by
      calc ∫ g, h g * (p g - c * q g) ∂μ
          ≤ ∫ g, D_f * (p g - c * q g) ∂μ :=
            integral_mono hhdiff_i ((hp_i.sub (hq_i.const_mul c)).const_mul D_f)
              (fun g => mul_le_mul_of_nonneg_right (hh_le g) (sub_nonneg.mpr (hp_ge_cq g)))
        _ = D_f * ∫ g, (p g - c * q g) ∂μ := integral_const_mul _ _
        _ = D_f * (1 - c) := by
            rw [integral_sub hp_i (hq_i.const_mul c), integral_const_mul, hp_int, hq_int, mul_one]
    change (∫ g, f g * wA g ∂μ) / ZA - (∫ g, f g * wB g ∂μ) / ZB ≤ D_f * (1 - c)
    rw [hfp_eq, hfq_eq, hshift]
    linarith
  refine abs_le.mpr ⟨?_, honesided hH₁ hH₂ hH⟩
  have hswap : ∀ g, |H₂ g - H₁ g| ≤ δ := fun g => by rw [abs_sub_comm]; exact hH g
  linarith [honesided hH₂ hH₁ hswap]

/-- Exact literal single-link Dobrushin interdependence matrix `C_{e, e'}` for the
4D bare Wilson action at coupling `β`. -/
noncomputable def wilsonDobrushinMatrix (L : ℕ) [NeZero L] (β : ℝ) (e e' : Link4D L) : ℝ :=
  if e' = e ∨ (plaqsContainingBoth L e e').card = 0 then 0
  else 1 - Real.exp (-4 * β * ((plaqsContainingBoth L e e').card : ℝ))

lemma wilsonDobrushinMatrix_nonneg (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (e e' : Link4D L) :
    0 ≤ wilsonDobrushinMatrix L β e e' := by
  unfold wilsonDobrushinMatrix
  split_ifs
  · exact le_rfl
  · have hneg : -4 * β * ((plaqsContainingBoth L e e').card : ℝ) ≤ 0 := by
      have : (0 : ℝ) ≤ ((plaqsContainingBoth L e e').card : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith [Real.exp_le_one_iff.mpr hneg]

lemma wilsonDobrushinMatrix_self (L : ℕ) [NeZero L] (β : ℝ) (e : Link4D L) :
    wilsonDobrushinMatrix L β e e = 0 := by
  simp [wilsonDobrushinMatrix]

lemma wilsonDobrushinMatrix_eq_zero_of_not_neighbor (L : ℕ) [NeZero L] (β : ℝ)
    {e e' : Link4D L} (h : e' ∉ dobrushinNeighbors L e) :
    wilsonDobrushinMatrix L β e e' = 0 := by
  rw [mem_dobrushinNeighbors_iff] at h
  unfold wilsonDobrushinMatrix
  by_cases heq : e' = e
  · simp [heq]
  · have hempty : ¬ (plaqsContainingBoth L e e').Nonempty := fun hn => h ⟨heq, hn⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [heq, hempty]

/-- **Goal 2A — Exact Zero Influence:**
If no elementary plaquette contains both `e` and `e'`, and `U_rest, V_rest` agree on all
links other than `e'`, then the conditional Gibbs expectations agree **identically**. -/
theorem condGibbsLink_eq_of_disjoint_plaqs {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e e' : Link4D L) (hdisj : plaqsContainingBoth L e e' = ∅)
    {U_rest V_rest : RestConfig R L e}
    (hagree : ∀ l : RestLinks L e, l.1 ≠ e' → U_rest l = V_rest l)
    (f : R.Carrier → ℝ) :
    condGibbsLink R L β e U_rest f = condGibbsLink R L β e V_rest f := by
  rw [condGibbsLink_eq_local, condGibbsLink_eq_local]
  have hact : ∀ g : R.Carrier,
      localWilsonAction R L β e U_rest g = localWilsonAction R L β e V_rest g := by
    intro g
    unfold localWilsonAction
    congr 1
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have he'_not : e' ∉ plaqLinks L p := by
      intro he'p
      have hmem : p ∈ plaqsContainingBoth L e e' := by
        simp only [plaqsContaining, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, he'p⟩
      rw [hdisj] at hmem
      exact (Finset.notMem_empty p) hmem
    have hhol : plaqHolonomy L (insertLink e g U_rest) p =
        plaqHolonomy L (insertLink e g V_rest) p :=
      plaqHolonomy_congr (fun l hl => by
        by_cases hle : l = e
        · subst hle; simp [insertLink]
        · have hle' : l ≠ e' := fun heq => he'_not (heq ▸ hl)
          simp [insertLink, hle, hagree ⟨l, hle⟩ hle'])
    rw [hhol]
  simp_rw [hact]

/-- **Goal 2B — Exact Single-Link Dobrushin Sensitivity Bound (General `D_f` form):**
For any `β ≥ 0`, any continuous `f : R.Carrier → ℝ` with `∀ a b, |f a - f b| ≤ D_f`,
and any two boundary configurations `U_rest, V_rest` differing only at `e' ≠ e`:
`|condGibbsLink R L β e U_rest f - condGibbsLink R L β e V_rest f| ≤
  D_f * wilsonDobrushinMatrix L β e e'`. -/
theorem single_link_dobrushin_tv_bound {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) (e e' : Link4D L) (h_ne : e' ≠ e)
    {U_rest V_rest : RestConfig R L e}
    (hagree : ∀ l : RestLinks L e, l.1 ≠ e' → U_rest l = V_rest l)
    {f : R.Carrier → ℝ} (hf : Continuous f)
    {D_f : ℝ} (hosc : ∀ a b, |f a - f b| ≤ D_f) :
    |condGibbsLink R L β e U_rest f - condGibbsLink R L β e V_rest f| ≤
      D_f * wilsonDobrushinMatrix L β e e' := by
  by_cases hk : (plaqsContainingBoth L e e').card = 0
  · have hdisj : plaqsContainingBoth L e e' = ∅ := Finset.card_eq_zero.mp hk
    rw [condGibbsLink_eq_of_disjoint_plaqs R L β e e' hdisj hagree f, sub_self, abs_zero]
    unfold wilsonDobrushinMatrix
    simp [hk]
  · rw [condGibbsLink_eq_local, condGibbsLink_eq_local]
    let δ : ℝ := 2 * β * ((plaqsContainingBoth L e e').card : ℝ)
    have hδ_nn : 0 ≤ δ := by
      have : (0 : ℝ) ≤ ((plaqsContainingBoth L e e').card : ℝ) := Nat.cast_nonneg _
      positivity
    have hbound := haar_gibbs_tv_bound R.haarProb
      (continuous_localWilsonAction R L β e U_rest)
      (continuous_localWilsonAction R L β e V_rest)
      hf hδ_nn
      (abs_localWilsonAction_sub_le R L hβ e e' h_ne hagree)
      hosc
    have hmat : wilsonDobrushinMatrix L β e e' = 1 - Real.exp (-2 * δ) := by
      unfold wilsonDobrushinMatrix
      simp only [h_ne, hk, or_self, ↓reduceIte, δ]
      congr 2; ring
    rw [hmat]
    exact hbound

/-- **Goal 2C — Exact Single-Link Dobrushin Sensitivity Bound (`linkOsc` form).** -/
theorem single_link_dobrushin_tv_bound_osc {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) (e e' : Link4D L) (h_ne : e' ≠ e)
    {U_rest V_rest : RestConfig R L e}
    (hagree : ∀ l : RestLinks L e, l.1 ≠ e' → U_rest l = V_rest l)
    {f : R.Carrier → ℝ} (hf : Continuous f) :
    |condGibbsLink R L β e U_rest f - condGibbsLink R L β e V_rest f| ≤
      wilsonDobrushinMatrix L β e e' * linkOsc R f := by
  have h := single_link_dobrushin_tv_bound R L hβ e e' h_ne hagree hf
    (abs_sub_le_linkOsc R hf)
  linarith

/-- For `L ≥ 3` and `β ≥ 0`, every entry of `wilsonDobrushinMatrix L β` is bounded by
`1 - Real.exp (-4 * β)`. -/
lemma wilsonDobrushinMatrix_le_exp {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) (e e' : Link4D L) :
    wilsonDobrushinMatrix L β e e' ≤ 1 - Real.exp (-4 * β) := by
  unfold wilsonDobrushinMatrix
  split_ifs with h
  · linarith [Real.exp_le_one_iff.mpr (by linarith : -4 * β ≤ 0)]
  · push Not at h
    have hcard : (plaqsContainingBoth L e e').card ≤ 1 :=
      card_plaqsContainingBoth_le_one hL h.1
    have hcard_r : ((plaqsContainingBoth L e e').card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hexp : Real.exp (-4 * β) ≤ Real.exp (-4 * β * ((plaqsContainingBoth L e e').card : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith

/-- **Goal 2D — Uniform-in-Volume Row-Sum Bound (`L ≥ 3`, ALL `G`):**
`∑ e', wilsonDobrushinMatrix L β e e' ≤ 18 * (1 - Real.exp (-4 * β))`. -/
theorem wilsonDobrushinMatrix_row_sum_le {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) (e : Link4D L) :
    ∑ e' : Link4D L, wilsonDobrushinMatrix L β e e' ≤ 18 * (1 - Real.exp (-4 * β)) := by
  have hsub : ∑ e' : Link4D L, wilsonDobrushinMatrix L β e e' =
      ∑ e' ∈ dobrushinNeighbors L e, wilsonDobrushinMatrix L β e e' :=
    (Finset.sum_subset (Finset.subset_univ _)
      (fun e' _ hnot => wilsonDobrushinMatrix_eq_zero_of_not_neighbor L β hnot)).symm
  rw [hsub]
  have h1_nn : 0 ≤ 1 - Real.exp (-4 * β) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -4 * β ≤ 0)]
  calc ∑ e' ∈ dobrushinNeighbors L e, wilsonDobrushinMatrix L β e e'
      ≤ ∑ _e' ∈ dobrushinNeighbors L e, (1 - Real.exp (-4 * β)) :=
        Finset.sum_le_sum (fun e' _ => wilsonDobrushinMatrix_le_exp hL hβ e e')
    _ = ((dobrushinNeighbors L e).card : ℝ) * (1 - Real.exp (-4 * β)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 18 * (1 - Real.exp (-4 * β)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_dobrushinNeighbors_le_18 L e) h1_nn

/-- **Sharp Strong-Coupling Contraction Threshold:**
For all `0 ≤ β < (1 / 4) * Real.log (18 / 17)`, `18 * (1 - Real.exp (-4 * β)) < 1`. -/
theorem strong_coupling_contraction_sharp {β : ℝ}
    (hβ_lt : β < (1 / 4) * Real.log (18 / 17)) :
    18 * (1 - Real.exp (-4 * β)) < 1 := by
  have h4 : 4 * β < Real.log (18 / 17) := by linarith
  have hexp : Real.exp (4 * β) < 18 / 17 := by
    calc Real.exp (4 * β)
        < Real.exp (Real.log (18 / 17)) := Real.exp_lt_exp.mpr h4
      _ = 18 / 17 := Real.exp_log (by norm_num)
  have hinv : 17 / 18 < Real.exp (-4 * β) := by
    rw [show -4 * β = -(4 * β) by ring, Real.exp_neg]
    have hpos : 0 < Real.exp (4 * β) := Real.exp_pos _
    rw [lt_inv_comm₀ (by norm_num) hpos]
    simpa using hexp
  linarith

/-- Concrete rational strong-coupling threshold `β_small := 1 / 80`. -/
noncomputable def β_small : ℝ := 1 / 80

theorem strong_coupling_contraction_one_eightieth :
    18 * (1 - Real.exp (-4 * β_small)) ≤ 9 / 10 := by
  have hlin : (-4 * β_small) + 1 ≤ Real.exp (-4 * β_small) := Real.add_one_le_exp _
  unfold β_small at hlin ⊢
  linarith

/-- Finite range `r = 2` of the literal single-link Wilson Dobrushin matrix. -/
lemma torusDist4_le_two_of_mem_dobrushinNeighbors {L : ℕ} [NeZero L]
    {e e' : Link4D L} (h : e' ∈ dobrushinNeighbors L e) :
    torusDist4 L e.1 e'.1 ≤ 2 := by
  rw [mem_dobrushinNeighbors_iff] at h
  rcases h.2 with ⟨p, hp⟩
  simp only [plaqsContainingBoth, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hdist_plaq : ∀ l ∈ plaqLinks L p, torusDist4 L p.1 l.1 ≤ 1 := by
    intro l hl
    simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at hl
    have hshift : ∀ μ : Fin 4, torusDist4 L p.1 (shiftSite L p.1 μ) ≤ 1 := by
      intro μ
      unfold torusDist4
      rw [Finset.sum_eq_single μ]
      · simp only [shiftSite, ↓reduceIte, zmodDist]
        have hle : (p.1 μ - (p.1 μ + 1)).val ⊓ (p.1 μ + 1 - p.1 μ).val ≤ (1 : ZMod L).val := by
          have : p.1 μ + 1 - p.1 μ = 1 := by ring
          rw [this]; exact Nat.min_le_right _ _
        have h1 : (1 : ZMod L).val ≤ 1 := by
          have hcast : (1 : ZMod L) = ((1 : ℕ) : ZMod L) := by simp
          rw [hcast, ZMod.val_natCast]; exact Nat.mod_le 1 L
        exact_mod_cast hle.trans h1
      · intro ν _ hν; simp [shiftSite, hν, zmodDist]
      · intro hm; exact absurd (Finset.mem_univ μ) hm
    rcases hl with rfl | rfl | rfl | rfl
    · simp [torusDist4, zmodDist]
    · exact hshift p.2.1.1
    · exact hshift p.2.1.2
    · simp [torusDist4, zmodDist]
  have htri : ∀ x y z : Site4D L, torusDist4 L x z ≤ torusDist4 L x y + torusDist4 L y z := by
    intro x y z
    unfold torusDist4
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun μ _ => ?_)
    have hzd : ∀ a b c : ZMod L, zmodDist L a c ≤ zmodDist L a b + zmodDist L b c := by
      intro a b c
      unfold zmodDist
      have hval_add : ∀ u v : ZMod L, (u + v).val ≤ u.val + v.val := by
        intro u v; rw [ZMod.val_add]; exact Nat.mod_le _ _
      have h1 : (a - c).val ≤ (a - b).val + (b - c).val := by
        simpa [sub_add_sub_cancel] using hval_add (a - b) (b - c)
      have h2 : (c - a).val ≤ (c - b).val + (b - a).val := by
        simpa [sub_add_sub_cancel] using hval_add (c - b) (b - a)
      have h_sub_bound : ∀ u v : ZMod L, min (u - v).val (v - u).val ≤ u.val + v.val := by
        intro u v
        by_cases hle : v.val ≤ u.val
        · have hcast : ((u.val - v.val : ℕ) : ZMod L) = u - v := by
            rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hlt : u.val - v.val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt u)
          have hval : (u - v).val = u.val - v.val := by
            rw [← hcast, ZMod.val_natCast_of_lt hlt]
          exact (Nat.min_le_left _ _).trans (by omega)
        · have hle' : u.val ≤ v.val := Nat.le_of_not_le hle
          have hcast : ((v.val - u.val : ℕ) : ZMod L) = v - u := by
            rw [Nat.cast_sub hle', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hlt : v.val - u.val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt v)
          have hval : (v - u).val = v.val - u.val := by
            rw [← hcast, ZMod.val_natCast_of_lt hlt]
          exact (Nat.min_le_right _ _).trans (by omega)
      have h3 : min (a - c).val (c - a).val ≤ (a - b).val + (c - b).val := by
        have h := h_sub_bound (a - b) (c - b)
        rwa [show (a - b) - (c - b) = a - c by ring,
             show (c - b) - (a - b) = c - a by ring] at h
      have h4 : min (a - c).val (c - a).val ≤ (b - a).val + (b - c).val := by
        have h := h_sub_bound (b - c) (b - a)
        rw [show (b - c) - (b - a) = a - c by ring,
            show (b - a) - (b - c) = c - a by ring] at h
        omega
      omega
    exact_mod_cast hzd (x μ) (y μ) (z μ)
  have hsymm : torusDist4 L e.1 p.1 = torusDist4 L p.1 e.1 := by
    unfold torusDist4 zmodDist
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [Nat.min_comm]
  linarith [htri e.1 p.1 e'.1, hdist_plaq e hp.1, hdist_plaq e' hp.2]

lemma wilsonDobrushinMatrix_finite_range (L : ℕ) [NeZero L] (β : ℝ)
    (e e' : Link4D L) (hgt : 2 < torusDist4 L e.1 e'.1) :
    wilsonDobrushinMatrix L β e e' = 0 := by
  apply wilsonDobrushinMatrix_eq_zero_of_not_neighbor
  intro hmem
  linarith [torusDist4_le_two_of_mem_dobrushinNeighbors hmem]

/-! ## Section 4: Conditional Variance, Oscillation & Heat-Bath Contraction, Neumann Decay -/

/-- Literal single-link conditional variance under `condGibbsLink`. -/
noncomputable def condVarLink {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e) (f : R.Carrier → ℝ) : ℝ :=
  let m := condGibbsLink R L β e U_rest f
  condGibbsLink R L β e U_rest (fun g => (f g - m) ^ 2)

/-- Exact single-link conditional variance bound: `Var(f) ≤ (linkOsc R f)^2 / 4`. -/
theorem condVarLink_le_osc_sq_div_four {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) (U_rest : RestConfig R L e)
    {f : R.Carrier → ℝ} (hf : Continuous f) :
    condVarLink R L β e U_rest f ≤ (linkOsc R f) ^ 2 / 4 := by
  unfold condVarLink
  let m : ℝ := condGibbsLink R L β e U_rest f
  let a : ℝ := sInf (Set.range f)
  let b : ℝ := sSup (Set.range f)
  let mid : ℝ := (a + b) / 2
  have hbdd_u : BddAbove (Set.range f) := (isCompact_range hf).bddAbove
  have hbdd_l : BddBelow (Set.range f) := (isCompact_range hf).bddBelow
  have hmid_bd : ∀ g : R.Carrier, (f g - mid) ^ 2 ≤ (linkOsc R f) ^ 2 / 4 := by
    intro g
    have hl : a ≤ f g := csInf_le hbdd_l ⟨g, rfl⟩
    have hu : f g ≤ b := le_csSup hbdd_u ⟨g, rfl⟩
    have hosc : linkOsc R f = b - a := rfl
    rw [hosc]
    have h1 : |f g - mid| ≤ (b - a) / 2 := abs_le.mpr ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have h2 : (f g - mid) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
      have hba : 0 ≤ (b - a) / 2 := by linarith
      have := abs_le.mp h1
      nlinarith
    linarith
  have hw : Continuous (fun g : R.Carrier =>
      Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) :=
    Real.continuous_exp.comp
      ((continuous_wilsonAction4D R L β).comp (continuous_insertLink R L e U_rest)).neg
  have hwi : Integrable (fun g => Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)))
      R.haarProb := hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < wilsonLinkPartitionFn R L β e U_rest := wilsonLinkPartitionFn_pos R L β e U_rest
  have hexpand : condGibbsLink R L β e U_rest (fun g => (f g - mid) ^ 2) =
      condGibbsLink R L β e U_rest (fun g => (f g - m) ^ 2) + (m - mid) ^ 2 := by
    have hsub := condGibbsLink_sub R L β e U_rest
      (f₁ := fun g => (f g - mid) ^ 2) (f₂ := fun g => (f g - m) ^ 2)
      ((hf.sub continuous_const).pow 2) ((hf.sub continuous_const).pow 2)
    have hdiff : (fun g => (f g - mid) ^ 2 - (f g - m) ^ 2) =
        (fun g => (2 * (m - mid)) * (f g - m) + (m - mid) ^ 2) := by
      funext g; ring
    have hlin : condGibbsLink R L β e U_rest (fun g => (2 * (m - mid)) * (f g - m) + (m - mid) ^ 2) =
        (m - mid) ^ 2 := by
      unfold condGibbsLink
      have hfm_i : Integrable (fun g => (f g - m) * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)))
          R.haarProb := ((hf.sub continuous_const).mul hw).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hrew : (fun g => ((2 * (m - mid)) * (f g - m) + (m - mid) ^ 2) *
            Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) =
          (fun g => (2 * (m - mid)) * ((f g - m) * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) +
            (m - mid) ^ 2 * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest))) := by
        funext g; ring
      rw [hrew, integral_add (hfm_i.const_mul _) (hwi.const_mul _),
        integral_const_mul, integral_const_mul, add_div]
      have hzero : (∫ g, (f g - m) * Real.exp (-wilsonAction4D R L β (insertLink e g U_rest)) ∂R.haarProb) /
          wilsonLinkPartitionFn R L β e U_rest = 0 := by
        have := condGibbsLink_sub R L β e U_rest (f₁ := f) (f₂ := fun _ => m) hf continuous_const
        rw [condGibbsLink_const] at this
        simpa [condGibbsLink, m] using this
      rw [mul_div_assoc, hzero, mul_zero, zero_add]
      exact mul_div_cancel_right₀ _ hZ.ne'
    rw [hdiff, hlin] at hsub
    linarith
  have hle_mid : condGibbsLink R L β e U_rest (fun g => (f g - mid) ^ 2) ≤ (linkOsc R f) ^ 2 / 4 := by
    have habs := condGibbsLink_abs_le R L β e U_rest
      ((hf.sub continuous_const).pow 2)
      (fun g => by rw [abs_of_nonneg (sq_nonneg _)]; exact hmid_bd g)
    exact (le_abs_self _).trans habs
  linarith [sq_nonneg (m - mid)]

/-- Standard Dobrushin coordinate oscillation `δ_{e'}(F)` of a configuration observable `F`. -/
noncomputable def coordOsc {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) (e' : Link4D L)
    (F : Config4D L R.Carrier → ℝ) : ℝ :=
  sSup { d : ℝ | ∃ U V : Config4D L R.Carrier, (∀ e ≠ e', U e = V e) ∧ d = |F U - F V| }

lemma coordOsc_bddAbove {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) (e' : Link4D L)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    BddAbove { d : ℝ | ∃ U V : Config4D L R.Carrier, (∀ e ≠ e', U e = V e) ∧ d = |F U - F V| } := by
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.abs.continuousOn
  refine ⟨2 * |F U₀|, ?_⟩
  rintro _ ⟨U, V, _, rfl⟩
  have h1 : |F U| ≤ |F U₀| := hU₀ (Set.mem_univ U)
  have h2 : |F V| ≤ |F U₀| := hU₀ (Set.mem_univ V)
  linarith [abs_sub (F U) (F V)]

lemma coordOsc_nonneg {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) (e' : Link4D L)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    0 ≤ coordOsc R L e' F := by
  have hmem : (0 : ℝ) ∈ { d : ℝ | ∃ U V : Config4D L R.Carrier, (∀ e ≠ e', U e = V e) ∧ d = |F U - F V| } :=
    ⟨fun _ => 1, fun _ => 1, fun _ _ => rfl, by simp⟩
  exact le_csSup (coordOsc_bddAbove R L e' hF) hmem

lemma abs_sub_le_coordOsc {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) (e' : Link4D L)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F)
    {U V : Config4D L R.Carrier} (hagree : ∀ e ≠ e', U e = V e) :
    |F U - F V| ≤ coordOsc R L e' F :=
  le_csSup (coordOsc_bddAbove R L e' hF) ⟨U, V, hagree, rfl⟩

lemma coordOsc_le_of_forall {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) (e' : Link4D L)
    {F : Config4D L R.Carrier → ℝ} {D : ℝ} (_hD : 0 ≤ D)
    (hbound : ∀ U V : Config4D L R.Carrier, (∀ e ≠ e', U e = V e) → |F U - F V| ≤ D) :
    coordOsc R L e' F ≤ D := by
  have hne : { d : ℝ | ∃ U V : Config4D L R.Carrier, (∀ e ≠ e', U e = V e) ∧ d = |F U - F V| }.Nonempty :=
    ⟨0, fun _ => 1, fun _ => 1, fun _ _ => rfl, by simp⟩
  exact csSup_le hne (by rintro _ ⟨U, V, hagree, rfl⟩; exact hbound U V hagree)

/-- Telescoping bound: if `U` and `V` agree outside a finite set `S` of links, then
`|F U - F V| ≤ ∑ e' ∈ S, coordOsc R L e' F`. -/
lemma abs_sub_le_sum_coordOsc {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F)
    (S : Finset (Link4D L)) :
    ∀ {U V : Config4D L R.Carrier}, (∀ e ∉ S, U e = V e) →
      |F U - F V| ≤ ∑ e' ∈ S, coordOsc R L e' F := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro U V hagree
    have hUV : U = V := funext (fun e => hagree e (Finset.notMem_empty e))
    rw [hUV]; simp
  | @insert a s ha ih =>
    intro U V hagree
    let W : Config4D L R.Carrier := fun e => if e = a then V e else U e
    have hUW : ∀ e ≠ a, U e = W e := fun e hne => by simp [W, hne]
    have hWV : ∀ e ∉ s, W e = V e := fun e hes => by
      by_cases hea : e = a
      · simp [W, hea]
      · simp [W, hea, hagree e (by simp [hea, hes])]
    have h1 : |F U - F W| ≤ coordOsc R L a F := abs_sub_le_coordOsc R L a hF hUW
    have h2 : |F W - F V| ≤ ∑ e' ∈ s, coordOsc R L e' F := ih hWV
    rw [Finset.sum_insert ha]
    have htri : |F U - F V| ≤ |F U - F W| + |F W - F V| := abs_sub_le _ _ _
    linarith

/-- Coordinate oscillation of `U ↦ condGibbsLink R L β e (restrictLink e U) f` at `e' ≠ e`. -/
theorem coordOsc_condGibbsLink_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) (e e' : Link4D L) (h_ne : e' ≠ e)
    {f : R.Carrier → ℝ} (hf : Continuous f) :
    coordOsc R L e' (fun U => condGibbsLink R L β e (restrictLink e U) f) ≤
      wilsonDobrushinMatrix L β e e' * linkOsc R f := by
  refine coordOsc_le_of_forall R L e'
    (mul_nonneg (wilsonDobrushinMatrix_nonneg L hβ e e') (linkOsc_nonneg R hf)) ?_
  intro U V hagree
  exact single_link_dobrushin_tv_bound_osc R L hβ e e' h_ne
    (fun l hl => hagree l.1 hl) hf

/-- **Goal 3A — Single-Link Oscillation Contraction Inequality:**
For any two boundary configurations `U_rest, V_rest` (differing arbitrarily) and any
continuous `f : R.Carrier → ℝ`,
`|condGibbsLink R L β e U_rest f - condGibbsLink R L β e V_rest f| ≤
  ∑ e' ≠ e, wilsonDobrushinMatrix L β e e' * linkOsc R f`. -/
theorem osc_condGibbsLink_le_dobrushin_sum {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) (e : Link4D L)
    (U_rest V_rest : RestConfig R L e)
    {f : R.Carrier → ℝ} (hf : Continuous f) :
    |condGibbsLink R L β e U_rest f - condGibbsLink R L β e V_rest f| ≤
      ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e,
        wilsonDobrushinMatrix L β e e' * linkOsc R f := by
  let F : Config4D L R.Carrier → ℝ := fun U => condGibbsLink R L β e (restrictLink e U) f
  have hF : Continuous F := (continuous_condGibbsLink_param R L β e hf).comp (continuous_restrictLink R L e)
  have hU : restrictLink e (insertLink e 1 U_rest) = U_rest := restrictLink_insertLink e 1 U_rest
  have hV : restrictLink e (insertLink e 1 V_rest) = V_rest := restrictLink_insertLink e 1 V_rest
  have hagree : ∀ e' ∉ (Finset.univ : Finset (Link4D L)).erase e,
      insertLink e 1 U_rest e' = insertLink e 1 V_rest e' := by
    intro e' hnot
    have heq : e' = e := by
      by_contra hne
      exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e'⟩)
    subst heq; simp [insertLink]
  calc |condGibbsLink R L β e U_rest f - condGibbsLink R L β e V_rest f|
      = |F (insertLink e 1 U_rest) - F (insertLink e 1 V_rest)| := by simp [F, hU, hV]
    _ ≤ ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e, coordOsc R L e' F :=
        abs_sub_le_sum_coordOsc R L hF _ hagree
    _ ≤ ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e,
          wilsonDobrushinMatrix L β e e' * linkOsc R f :=
        Finset.sum_le_sum (fun e' he' =>
          coordOsc_condGibbsLink_le R L hβ e e' (Finset.mem_erase.mp he').1 hf)

/-- Single-link conditional expectation is a strict `ℓ^∞` (oscillation) contraction with
constant `α = 18 * (1 - Real.exp (-4 * β))` for all `L ≥ 3`. -/
theorem linkOsc_condGibbsLink_le_dobrushin_alpha {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) (e : Link4D L)
    {f : R.Carrier → ℝ} (hf : Continuous f) :
    ∀ U_rest V_rest : RestConfig R L e,
      |condGibbsLink R L β e U_rest f - condGibbsLink R L β e V_rest f| ≤
        (18 * (1 - Real.exp (-4 * β))) * linkOsc R f := by
  intro U_rest V_rest
  have h1 := osc_condGibbsLink_le_dobrushin_sum R L hβ e U_rest V_rest hf
  rw [← Finset.sum_mul] at h1
  have hsum_le : ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e,
      wilsonDobrushinMatrix L β e e' ≤ 18 * (1 - Real.exp (-4 * β)) := by
    calc ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e, wilsonDobrushinMatrix L β e e'
        ≤ ∑ e' : Link4D L, wilsonDobrushinMatrix L β e e' :=
          Finset.sum_le_univ_sum_of_nonneg (fun e' => wilsonDobrushinMatrix_nonneg L hβ e e')
      _ ≤ 18 * (1 - Real.exp (-4 * β)) := wilsonDobrushinMatrix_row_sum_le hL hβ e
  exact h1.trans (mul_le_mul_of_nonneg_right hsum_le (linkOsc_nonneg R hf))

/-- **Goal 3B — Heat-Bath Coordinate Oscillation Rules:**
At the updated link `e`, `coordOsc R L e (heatBathStep R L β e F) = 0`. -/
theorem coordOsc_heatBathStep_self {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (e : Link4D L) {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    coordOsc R L e (heatBathStep R L β e F) = 0 := by
  refine le_antisymm ?_ (coordOsc_nonneg R L e (continuous_heatBathStep R L β e hF))
  refine coordOsc_le_of_forall R L e le_rfl (fun U V hagree => ?_)
  have hrest : restrictLink e U = restrictLink e V := funext (fun l => hagree l.1 l.2)
  simp [heatBathStep, hrest]

/-- At any other link `e' ≠ e`,
`coordOsc R L e' (heatBathStep R L β e F) ≤
  coordOsc R L e' F + wilsonDobrushinMatrix L β e e' * coordOsc R L e F`. -/
theorem coordOsc_heatBathStep_ne {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) (e e' : Link4D L) (h_ne : e' ≠ e)
    {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    coordOsc R L e' (heatBathStep R L β e F) ≤
      coordOsc R L e' F + wilsonDobrushinMatrix L β e e' * coordOsc R L e F := by
  have hnn : 0 ≤ coordOsc R L e' F + wilsonDobrushinMatrix L β e e' * coordOsc R L e F :=
    add_nonneg (coordOsc_nonneg R L e' hF)
      (mul_nonneg (wilsonDobrushinMatrix_nonneg L hβ e e') (coordOsc_nonneg R L e hF))
  refine coordOsc_le_of_forall R L e' hnn (fun U V hagree => ?_)
  let U_rest := restrictLink e U
  let V_rest := restrictLink e V
  let fU : R.Carrier → ℝ := fun g => F (insertLink e g U_rest)
  let fV : R.Carrier → ℝ := fun g => F (insertLink e g V_rest)
  have hfU_c : Continuous fU := hF.comp (continuous_insertLink R L e U_rest)
  have hfV_c : Continuous fV := hF.comp (continuous_insertLink R L e V_rest)
  have hterm1 : |condGibbsLink R L β e U_rest fU - condGibbsLink R L β e V_rest fU| ≤
      wilsonDobrushinMatrix L β e e' * coordOsc R L e F := by
    have hosc_fU : ∀ a b : R.Carrier, |fU a - fU b| ≤ coordOsc R L e F :=
      fun a b => abs_sub_le_coordOsc R L e hF (fun l hl => by simp [insertLink, hl])
    have h := single_link_dobrushin_tv_bound R L hβ e e' h_ne
      (U_rest := U_rest) (V_rest := V_rest)
      (fun l hl => hagree l.1 hl) hfU_c hosc_fU
    calc |condGibbsLink R L β e U_rest fU - condGibbsLink R L β e V_rest fU|
        ≤ coordOsc R L e F * wilsonDobrushinMatrix L β e e' := h
      _ = wilsonDobrushinMatrix L β e e' * coordOsc R L e F := mul_comm _ _
  have hterm2 : |condGibbsLink R L β e V_rest fU - condGibbsLink R L β e V_rest fV| ≤
      coordOsc R L e' F := by
    rw [← condGibbsLink_sub R L β e V_rest hfU_c hfV_c]
    exact condGibbsLink_abs_le R L β e V_rest (hfU_c.sub hfV_c) (fun g =>
      abs_sub_le_coordOsc R L e' hF (fun l hl => by
        by_cases hle : l = e
        · subst hle; simp [insertLink]
        · simp [insertLink, hle, U_rest, V_rest, restrictLink, hagree l hl]))
  have htri := abs_sub_le
    (condGibbsLink R L β e U_rest fU)
    (condGibbsLink R L β e V_rest fU)
    (condGibbsLink R L β e V_rest fV)
  change |condGibbsLink R L β e U_rest fU - condGibbsLink R L β e V_rest fV| ≤ _
  linarith

/-- **Goal 3C — Single-Site Heat-Bath Contraction in the Dobrushin Triple Norm:**
`∑ e', δ_{e'}(P_e F) ≤ ∑ e', δ_{e'}(F) - (1 - α) * δ_e(F)`. -/
theorem tripleNorm_heatBathStep_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) (e : Link4D L) {F : Config4D L R.Carrier → ℝ} (hF : Continuous F) :
    ∑ e' : Link4D L, coordOsc R L e' (heatBathStep R L β e F) ≤
      (∑ e' : Link4D L, coordOsc R L e' F) -
        (1 - 18 * (1 - Real.exp (-4 * β))) * coordOsc R L e F := by
  have hsplit : ∑ e' : Link4D L, coordOsc R L e' (heatBathStep R L β e F) =
      ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e,
        coordOsc R L e' (heatBathStep R L β e F) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), coordOsc_heatBathStep_self R L β e hF,
      zero_add]
  have hsplitF : ∑ e' : Link4D L, coordOsc R L e' F =
      coordOsc R L e F + ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e, coordOsc R L e' F :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ e)).symm
  rw [hsplit, hsplitF]
  have hle : ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e,
        coordOsc R L e' (heatBathStep R L β e F) ≤
      (∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e, coordOsc R L e' F) +
        (∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e, wilsonDobrushinMatrix L β e e') *
          coordOsc R L e F := by
    calc ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e,
            coordOsc R L e' (heatBathStep R L β e F)
        ≤ ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e,
            (coordOsc R L e' F + wilsonDobrushinMatrix L β e e' * coordOsc R L e F) :=
          Finset.sum_le_sum (fun e' he' =>
            coordOsc_heatBathStep_ne R L hβ e e' (Finset.mem_erase.mp he').1 hF)
      _ = (∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e, coordOsc R L e' F) +
            ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e,
              wilsonDobrushinMatrix L β e e' * coordOsc R L e F := Finset.sum_add_distrib
      _ = _ := by rw [← Finset.sum_mul]
  have hrow : ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e,
      wilsonDobrushinMatrix L β e e' ≤ 18 * (1 - Real.exp (-4 * β)) := by
    calc ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e, wilsonDobrushinMatrix L β e e'
        ≤ ∑ e' : Link4D L, wilsonDobrushinMatrix L β e e' :=
          Finset.sum_le_univ_sum_of_nonneg (fun e' => wilsonDobrushinMatrix_nonneg L hβ e e')
      _ ≤ 18 * (1 - Real.exp (-4 * β)) := wilsonDobrushinMatrix_row_sum_le hL hβ e
  have hosc_nn := coordOsc_nonneg R L e hF
  nlinarith

/-- **Goal 3D — `ℓ^∞` Contraction of the Literal Wilson Dobrushin Matrix Operator:**
For any `v : Link4D L → ℝ` bounded by `|v e'| ≤ M`,
`|(C v)_e| ≤ (18 * (1 - Real.exp (-4 * β))) * M`. -/
theorem dobrushin_linfty_contraction {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) {v : Link4D L → ℝ} {M : ℝ} (hM : ∀ e', |v e'| ≤ M)
    (e : Link4D L) :
    |∑ e' : Link4D L, wilsonDobrushinMatrix L β e e' * v e'| ≤
      (18 * (1 - Real.exp (-4 * β))) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg (v e)).trans (hM e)
  calc |∑ e' : Link4D L, wilsonDobrushinMatrix L β e e' * v e'|
      ≤ ∑ e' : Link4D L, |wilsonDobrushinMatrix L β e e' * v e'| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ e' : Link4D L, wilsonDobrushinMatrix L β e e' * |v e'| := by
        refine Finset.sum_congr rfl (fun e' _ => ?_)
        rw [abs_mul, abs_of_nonneg (wilsonDobrushinMatrix_nonneg L hβ e e')]
    _ ≤ ∑ e' : Link4D L, wilsonDobrushinMatrix L β e e' * M :=
        Finset.sum_le_sum (fun e' _ =>
          mul_le_mul_of_nonneg_left (hM e') (wilsonDobrushinMatrix_nonneg L hβ e e'))
    _ = (∑ e' : Link4D L, wilsonDobrushinMatrix L β e e') * M := (Finset.sum_mul _ _ _).symm
    _ ≤ (18 * (1 - Real.exp (-4 * β))) * M :=
        mul_le_mul_of_nonneg_right (wilsonDobrushinMatrix_row_sum_le hL hβ e) hM_nn

/-- Recursive matrix power `C^k` of a Dobrushin interdependence matrix on `Link4D L`
(matching `SubGoal1FaithfulSUNAndLiteralDobrushin.dobrushinPow`). -/
noncomputable def dobrushinPow {L : ℕ} [NeZero L] (C : Link4D L → Link4D L → ℝ) :
    ℕ → Link4D L → Link4D L → ℝ
  | 0, e₁, e₂ => if e₁ = e₂ then 1 else 0
  | k + 1, e₁, e₂ => ∑ e : Link4D L, C e₁ e * dobrushinPow C k e e₂

lemma dobrushinPow_nonneg {L : ℕ} [NeZero L] {C : Link4D L → Link4D L → ℝ}
    (hC : ∀ e₁ e₂, 0 ≤ C e₁ e₂) :
    ∀ k e₁ e₂, 0 ≤ dobrushinPow C k e₁ e₂
  | 0, e₁, e₂ => by unfold dobrushinPow; split_ifs <;> norm_num
  | k + 1, e₁, e₂ =>
    Finset.sum_nonneg (fun e _ => mul_nonneg (hC e₁ e) (dobrushinPow_nonneg hC k e e₂))

lemma dobrushinPow_row_sum_le {L : ℕ} [NeZero L] {C : Link4D L → Link4D L → ℝ} {α : ℝ}
    (hC : ∀ e₁ e₂, 0 ≤ C e₁ e₂) (hα : 0 ≤ α)
    (hrow : ∀ e₁, ∑ e₂ : Link4D L, C e₁ e₂ ≤ α) :
    ∀ k e₁, ∑ e₂ : Link4D L, dobrushinPow C k e₁ e₂ ≤ α ^ k
  | 0, e₁ => by simp [dobrushinPow]
  | k + 1, e₁ => by
    unfold dobrushinPow
    rw [Finset.sum_comm]
    calc ∑ e : Link4D L, ∑ e₂ : Link4D L, C e₁ e * dobrushinPow C k e e₂
        = ∑ e : Link4D L, C e₁ e * ∑ e₂ : Link4D L, dobrushinPow C k e e₂ :=
          Finset.sum_congr rfl (fun e _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ e : Link4D L, C e₁ e * α ^ k :=
          Finset.sum_le_sum (fun e _ =>
            mul_le_mul_of_nonneg_left (dobrushinPow_row_sum_le hC hα hrow k e) (hC e₁ e))
      _ = (∑ e : Link4D L, C e₁ e) * α ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ α * α ^ k := mul_le_mul_of_nonneg_right (hrow e₁) (pow_nonneg hα k)
      _ = α ^ (k + 1) := by ring

lemma dobrushinPow_le_pow {L : ℕ} [NeZero L] {C : Link4D L → Link4D L → ℝ} {α : ℝ}
    (hC : ∀ e₁ e₂, 0 ≤ C e₁ e₂) (hα : 0 ≤ α)
    (hrow : ∀ e₁, ∑ e₂ : Link4D L, C e₁ e₂ ≤ α)
    (k : ℕ) (e₁ e₂ : Link4D L) :
    dobrushinPow C k e₁ e₂ ≤ α ^ k :=
  (Finset.single_le_sum (fun e _ => dobrushinPow_nonneg hC k e₁ e) (Finset.mem_univ e₂)).trans
    (dobrushinPow_row_sum_le hC hα hrow k e₁)

/-- Finite-range Neumann-series exponential decay for `wilsonDobrushinMatrix L β` (`r = 2`). -/
theorem wilson_strong_coupling_neumann_decay {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < (1 / 4) * Real.log (18 / 17))
    (e₁ e₂ : Link4D L) :
    let α := 18 * (1 - Real.exp (-4 * β))
    (∑' k : ℕ, dobrushinPow (wilsonDobrushinMatrix L β) k e₁ e₂) ≤
      (1 / (1 - α)) * Real.exp (-(-Real.log α / 2) * torusDist4 L e₁.1 e₂.1) := by
  let α : ℝ := 18 * (1 - Real.exp (-4 * β))
  let C := wilsonDobrushinMatrix L β
  have hα_pos : 0 < α := by
    have : Real.exp (-4 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [α]; linarith
  have hα_lt : α < 1 := strong_coupling_contraction_sharp hβ_lt
  have hC_nn : ∀ a b, 0 ≤ C a b := wilsonDobrushinMatrix_nonneg L hβ_pos.le
  have hC_row : ∀ a, ∑ b : Link4D L, C a b ≤ α := wilsonDobrushinMatrix_row_sum_le hL hβ_pos.le
  have hC_range : ∀ a b, 2 < torusDist4 L a.1 b.1 → C a b = 0 :=
    wilsonDobrushinMatrix_finite_range L β
  have htri : ∀ x y z : Site4D L, torusDist4 L x z ≤ torusDist4 L x y + torusDist4 L y z := by
    intro x y z
    unfold torusDist4
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun μ _ => ?_)
    have hzd : ∀ a b c : ZMod L, zmodDist L a c ≤ zmodDist L a b + zmodDist L b c := by
      intro a b c
      unfold zmodDist
      have hval_add : ∀ u v : ZMod L, (u + v).val ≤ u.val + v.val := by
        intro u v; rw [ZMod.val_add]; exact Nat.mod_le _ _
      have h1 : (a - c).val ≤ (a - b).val + (b - c).val := by
        simpa [sub_add_sub_cancel] using hval_add (a - b) (b - c)
      have h2 : (c - a).val ≤ (c - b).val + (b - a).val := by
        simpa [sub_add_sub_cancel] using hval_add (c - b) (b - a)
      have h_sub_bound : ∀ u v : ZMod L, min (u - v).val (v - u).val ≤ u.val + v.val := by
        intro u v
        by_cases hle : v.val ≤ u.val
        · have hcast : ((u.val - v.val : ℕ) : ZMod L) = u - v := by
            rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hlt : u.val - v.val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt u)
          have hval : (u - v).val = u.val - v.val := by
            rw [← hcast, ZMod.val_natCast_of_lt hlt]
          exact (Nat.min_le_left _ _).trans (by omega)
        · have hle' : u.val ≤ v.val := Nat.le_of_not_le hle
          have hcast : ((v.val - u.val : ℕ) : ZMod L) = v - u := by
            rw [Nat.cast_sub hle', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hlt : v.val - u.val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt v)
          have hval : (v - u).val = v.val - u.val := by
            rw [← hcast, ZMod.val_natCast_of_lt hlt]
          exact (Nat.min_le_right _ _).trans (by omega)
      have h3 : min (a - c).val (c - a).val ≤ (a - b).val + (c - b).val := by
        have h := h_sub_bound (a - b) (c - b)
        rwa [show (a - b) - (c - b) = a - c by ring,
             show (c - b) - (a - b) = c - a by ring] at h
      have h4 : min (a - c).val (c - a).val ≤ (b - a).val + (b - c).val := by
        have h := h_sub_bound (b - c) (b - a)
        rw [show (b - c) - (b - a) = a - c by ring,
            show (b - a) - (b - c) = c - a by ring] at h
        omega
      omega
    exact_mod_cast hzd (x μ) (y μ) (z μ)
  have hvanish : ∀ (k : ℕ) (a b : Link4D L),
      (k : ℝ) * 2 < torusDist4 L a.1 b.1 → dobrushinPow C k a b = 0 := by
    intro k
    induction k with
    | zero =>
      intro a b hgt
      unfold dobrushinPow
      have hne : a ≠ b := by
        intro he; subst he; simp [torusDist4, zmodDist] at hgt
      simp [hne]
    | succ k ih =>
      intro a b hgt
      unfold dobrushinPow
      refine Finset.sum_eq_zero (fun e _ => ?_)
      by_cases h1 : 2 < torusDist4 L a.1 e.1
      · rw [hC_range a e h1, zero_mul]
      · push Not at h1
        have h2 : (k : ℝ) * 2 < torusDist4 L e.1 b.1 := by
          push_cast at hgt; linarith [htri a.1 e.1 b.1]
        rw [ih e b h2, mul_zero]
  let d : ℝ := torusDist4 L e₁.1 e₂.1
  let K : ℕ := Nat.ceil (d / 2)
  have hsumm : Summable (fun k : ℕ => dobrushinPow C k e₁ e₂) :=
    Summable.of_nonneg_of_le
      (fun k => dobrushinPow_nonneg hC_nn k e₁ e₂)
      (fun k => dobrushinPow_le_pow hC_nn hα_pos.le hC_row k e₁ e₂)
      (summable_geometric_of_lt_one hα_pos.le hα_lt)
  have hshift : (∑' k : ℕ, dobrushinPow C k e₁ e₂) =
      ∑' n : ℕ, dobrushinPow C (n + K) e₁ e₂ := by
    have hsum_add := (hsumm.sum_add_tsum_nat_add K).symm
    rw [hsum_add]
    have hfin : ∑ k ∈ Finset.range K, dobrushinPow C k e₁ e₂ = 0 :=
      Finset.sum_eq_zero (fun k hk =>
        hvanish k e₁ e₂ ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp
          (Nat.lt_ceil.mp (Finset.mem_range.mp hk))))
    rw [hfin, zero_add]
  have htail_le : (∑' n : ℕ, dobrushinPow C (n + K) e₁ e₂) ≤ α ^ K * (1 - α)⁻¹ := by
    have hgeom : Summable (fun n : ℕ => α ^ K * α ^ n) :=
      (summable_geometric_of_lt_one hα_pos.le hα_lt).mul_left (α ^ K)
    calc (∑' n : ℕ, dobrushinPow C (n + K) e₁ e₂)
        ≤ ∑' n : ℕ, α ^ K * α ^ n :=
          Summable.tsum_le_tsum
            (fun n => by
              have h := dobrushinPow_le_pow hC_nn hα_pos.le hC_row (n + K) e₁ e₂
              rwa [pow_add, mul_comm] at h)
            (hsumm.comp_injective (add_left_injective K)) hgeom
      _ = α ^ K * ∑' n : ℕ, α ^ n := tsum_mul_left
      _ = α ^ K * (1 - α)⁻¹ := by rw [tsum_geometric_of_lt_one hα_pos.le hα_lt]
  have hpow_exp : α ^ K ≤ Real.exp (-(-Real.log α / 2) * d) := by
    have hK_ge : d / 2 ≤ (K : ℝ) := Nat.le_ceil (d / 2)
    have hlog_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt
    calc α ^ K
        = Real.exp ((K : ℝ) * Real.log α) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hα_pos, mul_comm]
      _ ≤ Real.exp ((d / 2) * Real.log α) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hK_ge hlog_neg.le)
      _ = Real.exp (-(-Real.log α / 2) * d) := by congr 1; ring
  rw [hshift]
  calc (∑' n : ℕ, dobrushinPow C (n + K) e₁ e₂)
      ≤ α ^ K * (1 - α)⁻¹ := htail_le
    _ = (1 / (1 - α)) * α ^ K := by rw [one_div, mul_comm]
    _ ≤ (1 / (1 - α)) * Real.exp (-(-Real.log α / 2) * d) :=
        mul_le_mul_of_nonneg_left hpow_exp (by positivity)

/-- **Master Theorem (Goal 3) — Literal Single-Site Wilson Strong-Coupling Dobrushin Contraction:**
Uniformly for **every** compact simple Lie group `G`, **every** compact Lie realization `R`,
**every** lattice size `L ≥ 3`, and **every** coupling `0 < β < (1 / 4) * Real.log (18 / 17)`:
1. The literal Dobrushin matrix `C := wilsonDobrushinMatrix L β` satisfies `0 ≤ C`,
   `∑ e', C e e' ≤ α < 1` (with `α = 18 * (1 - exp (-4 * β))`), and finite range `r = 2`.
2. For every continuous single-link observable `f : R.Carrier → ℝ`, the literal single-link
   conditional Gibbs expectation obeys the exact oscillation contraction inequality
   `|condGibbsLink R L β e U_rest f - condGibbsLink R L β e V_rest f| ≤
      ∑ e' ≠ e, C e e' * linkOsc R f ≤ α * linkOsc R f`.
3. For every continuous configuration observable `F : Config4D L R.Carrier → ℝ`, the
   single-link heat-bath operator `heatBathStep R L β e` preserves `wilsonExpectation R L β`
   and strictly contracts the Dobrushin triple norm:
   `∑ e', coordOsc e' (heatBathStep e F) ≤ ∑ e', coordOsc e' F - (1 - α) * coordOsc e F`.
4. The Dobrushin matrix operator is a strict `ℓ^∞` contraction with constant `α < 1`.
5. The Dobrushin Neumann series decays exponentially in `torusDist4` with mass gap
   `m_lat = -Real.log α / 2 > 0`. -/
theorem literal_wilson_single_site_gibbs_contraction
    (G : CompactSimpleGroup) (R : CompactSimpleLieRealization G)
    (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < (1 / 4) * Real.log (18 / 17)) :
    let α : ℝ := 18 * (1 - Real.exp (-4 * β))
    let C := wilsonDobrushinMatrix L β
    (0 < α ∧ α < 1) ∧
    (∀ e e', 0 ≤ C e e') ∧
    (∀ e, ∑ e' : Link4D L, C e e' ≤ α) ∧
    (∀ e e', 2 < torusDist4 L e.1 e'.1 → C e e' = 0) ∧
    (∀ (e : Link4D L) (U_rest V_rest : RestConfig R L e)
      {f : R.Carrier → ℝ}, Continuous f →
      |condGibbsLink R L β e U_rest f - condGibbsLink R L β e V_rest f| ≤
        ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e, C e e' * linkOsc R f ∧
      |condGibbsLink R L β e U_rest f - condGibbsLink R L β e V_rest f| ≤
        α * linkOsc R f) ∧
    (∀ (e : Link4D L) {F : Config4D L R.Carrier → ℝ}, Continuous F →
      wilsonExpectation R L β (heatBathStep R L β e F) = wilsonExpectation R L β F ∧
      ∑ e' : Link4D L, coordOsc R L e' (heatBathStep R L β e F) ≤
        (∑ e' : Link4D L, coordOsc R L e' F) - (1 - α) * coordOsc R L e F) ∧
    (∀ (e : Link4D L) {v : Link4D L → ℝ} {M : ℝ}, (∀ e', |v e'| ≤ M) →
      |∑ e' : Link4D L, C e e' * v e'| ≤ α * M) ∧
    (∀ e₁ e₂ : Link4D L,
      (∑' k : ℕ, dobrushinPow C k e₁ e₂) ≤
        (1 / (1 - α)) * Real.exp (-(-Real.log α / 2) * torusDist4 L e₁.1 e₂.1)) := by
  have hα_pos : 0 < 18 * (1 - Real.exp (-4 * β)) := by
    have : Real.exp (-4 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  exact ⟨⟨hα_pos, strong_coupling_contraction_sharp hβ_lt⟩,
    wilsonDobrushinMatrix_nonneg L hβ_pos.le,
    wilsonDobrushinMatrix_row_sum_le hL hβ_pos.le,
    wilsonDobrushinMatrix_finite_range L β,
    fun e U_rest V_rest _ hf =>
      ⟨osc_condGibbsLink_le_dobrushin_sum R L hβ_pos.le e U_rest V_rest hf,
       linkOsc_condGibbsLink_le_dobrushin_alpha R L hL hβ_pos.le e hf U_rest V_rest⟩,
    fun e _ hF =>
      ⟨wilsonExpectation_heatBathStep_eq R L β e hF,
       tripleNorm_heatBathStep_le R L hL hβ_pos.le e hF⟩,
    fun e _ _ hM => dobrushin_linfty_contraction hL hβ_pos.le hM e,
    wilson_strong_coupling_neumann_decay hL hβ_pos hβ_lt⟩

end SubGoal1LiteralStrongCouplingDobrushin
