import ClayMillenniumTarget

/-!
# Sub-Goal 2: Literal Lattice Symmetries, Haar Tree-Link Reduction & Boltzmann Cauchy–Schwarz

This standalone file proves exact Euclidean lattice translation invariance, exact local gauge
invariance, exact single-leaf Haar gauge-fixing reduction (the literal `MeasureTheory.integral`
counterpart of `YMMassGapClosures.#14`), and exact Boltzmann normalization, positivity,
monotonicity, uniform bounds, and Cauchy–Schwarz inequalities **directly on
`ClayMillenniumTarget.wilsonAction4D`, `ClayMillenniumTarget.wilsonPartitionFn`, and
`ClayMillenniumTarget.wilsonExpectation`**.

1. **`wilsonExpectation_lattice_translation_invariant`:**
   For every 4D torus shift `a : Site4D L`, proves exact invariance of `wilsonAction4D` and
   exact invariance of the literal `MeasureTheory.integral` Wilson expectation
   `wilsonExpectation R L β (fun U => F (shiftConfig L a U)) = wilsonExpectation R L β F`
   via `MeasurePreserving.integral_comp'` and `MeasurableEquiv.piCongrLeft`.

2. **`wilsonExpectation_gauge_invariant_and_tree_link_reduction`:**
   Using left- and right-invariance of Mathlib's normalized Haar probability measure `R.haarProb`
   on the finite product space `Config4D L R.Carrier`, proves:
   - exact gauge invariance of `wilsonExpectation R L β` for every gauge transformation
     `g : Site4D L → R.Carrier` and observable `F`,
   - exact single-leaf gauge-fixing invariance (`gaugeTransform L (leafGauge L e₀ U) U e₀ = 1`
     for `1 < L`, preserving `wilsonAction4D` and every gauge-invariant observable `F`), and
   - exact single-leaf Haar integral reduction: both `wilsonPartitionFn R L β` and
     `wilsonExpectation R L β F` equal the integral over the remaining links
     `{e : Link4D L // e ≠ e₀}` with `U e₀` fixed to `1` (exact Haar Jacobian `= 1`).

3. **`wilsonExpectation_boltzmann_bounds_and_cauchy_schwarz`:**
   Proves directly on `wilsonExpectation R L β`: constant normalization, positivity and
   monotonicity, uniform `L^∞` bound, and exact Cauchy–Schwarz inequality (via the quadratic
   discriminant of `t ↦ wilsonExpectation R L β (fun U => (t * F U + G U) ^ 2)`).
-/

open YMMassGapClosures ClayMillenniumTarget
open MeasureTheory TopologicalSpace Filter
open scoped Topology BigOperators

namespace SubGoal2LiteralTreeGaugeAndStrongCoupling

/-! ## Section 1: Exact 4D Torus Lattice Translation Invariance -/

/-- Literal 4D periodic torus site translation `x ↦ x + a` on `(ℤ / Lℤ)⁴`. -/
def shiftSite {L : ℕ} (a x : Site4D L) : Site4D L :=
  fun μ => x μ + a μ

/-- Induced translation on oriented links `(x, μ) ↦ (x + a, μ)`. -/
def shiftLink {L : ℕ} (a : Site4D L) (e : Link4D L) : Link4D L :=
  (shiftSite a e.1, e.2)

/-- Induced translation on oriented plaquettes `(x, (μ, ν)) ↦ (x + a, (μ, ν))`. -/
def shiftPlaq {L : ℕ} (a : Site4D L) (p : Plaq4D L) : Plaq4D L :=
  (shiftSite a p.1, p.2)

/-- Induced translation on gauge-field configurations `(T_a U)(x, μ) = U(x + a, μ)`. -/
def shiftConfig {Carrier : Type*} (L : ℕ) (a : Site4D L)
    (U : Config4D L Carrier) : Config4D L Carrier :=
  fun e => U (shiftLink a e)

lemma shiftSite_add {L : ℕ} (a b x : Site4D L) :
    shiftSite a (shiftSite b x) = shiftSite (a + b) x := by
  funext μ
  simp only [shiftSite, Pi.add_apply]
  abel

lemma shiftSite_neg_cancel {L : ℕ} (a x : Site4D L) :
    shiftSite (-a) (shiftSite a x) = x := by
  funext μ
  simp [shiftSite]

lemma shiftSite_cancel_neg {L : ℕ} (a x : Site4D L) :
    shiftSite a (shiftSite (-a) x) = x := by
  funext μ
  simp [shiftSite]

lemma shiftSite_comm_step {L : ℕ} (a x : Site4D L) (μ : Fin 4) :
    shiftSite a (ClayMillenniumTarget.shiftSite L x μ) =
      ClayMillenniumTarget.shiftSite L (shiftSite a x) μ := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [shiftSite, ClayMillenniumTarget.shiftSite, add_right_comm]
  · simp [shiftSite, ClayMillenniumTarget.shiftSite, h]

/-- Link translation as a bijection `Link4D L ≃ Link4D L`. -/
def shiftLinkEquiv (L : ℕ) (a : Site4D L) : Link4D L ≃ Link4D L where
  toFun := shiftLink a
  invFun := shiftLink (-a)
  left_inv e := by
    rcases e with ⟨x, μ⟩
    simp [shiftLink, shiftSite_neg_cancel]
  right_inv e := by
    rcases e with ⟨x, μ⟩
    simp [shiftLink, shiftSite_cancel_neg]

/-- Plaquette translation as a bijection `Plaq4D L ≃ Plaq4D L`. -/
def shiftPlaqEquiv (L : ℕ) (a : Site4D L) : Plaq4D L ≃ Plaq4D L where
  toFun := shiftPlaq a
  invFun := shiftPlaq (-a)
  left_inv p := by
    rcases p with ⟨x, d⟩
    simp [shiftPlaq, shiftSite_neg_cancel]
  right_inv p := by
    rcases p with ⟨x, d⟩
    simp [shiftPlaq, shiftSite_cancel_neg]

/-- Configuration translation as a measurable equivalence via `MeasurableEquiv.piCongrLeft`. -/
def shiftConfigEquiv (L : ℕ) (a : Site4D L) (Carrier : Type*) [MeasurableSpace Carrier] :
    Config4D L Carrier ≃ᵐ Config4D L Carrier :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => Carrier) (shiftLinkEquiv L (-a))

lemma shiftConfigEquiv_apply {Carrier : Type*} [MeasurableSpace Carrier]
    (L : ℕ) (a : Site4D L) (U : Config4D L Carrier) :
    shiftConfigEquiv L a Carrier U = shiftConfig L a U := by
  funext e
  rcases e with ⟨x, μ⟩
  have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Link4D L => Carrier)
    (e := shiftLinkEquiv L (-a)) (f := U) (a := shiftLink a (x, μ))
  have hlink : shiftLinkEquiv L (-a) (shiftLink a (x, μ)) = (x, μ) := by
    simp [shiftLinkEquiv, shiftLink, shiftSite_neg_cancel]
  rw [hlink] at h
  exact h

/-- Plaquette holonomy is covariant under 4D torus lattice translations. -/
lemma plaqHolonomy_shiftConfig {Carrier : Type*} [Group Carrier]
    (L : ℕ) (a : Site4D L) (U : Config4D L Carrier) (p : Plaq4D L) :
    plaqHolonomy L (shiftConfig L a U) p = plaqHolonomy L U (shiftPlaq a p) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  simp only [plaqHolonomy, shiftConfig, shiftLink, shiftPlaq, shiftSite_comm_step]

/-- Exact 4D torus lattice translation invariance of `wilsonAction4D`. -/
theorem wilsonAction4D_shiftConfig {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (a : Site4D L) (U : Config4D L R.Carrier) :
    wilsonAction4D R L β (shiftConfig L a U) = wilsonAction4D R L β U := by
  unfold wilsonAction4D
  congr 1
  refine Fintype.sum_equiv (shiftPlaqEquiv L a) _ _ (fun p => ?_)
  simp only [shiftPlaqEquiv, Equiv.coe_fn_mk, plaqHolonomy_shiftConfig]

/-- Lattice translation preserves the finite-lattice product Haar probability measure. -/
theorem measurePreserving_shiftConfig {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (a : Site4D L) :
    MeasurePreserving (shiftConfigEquiv L a R.Carrier)
      (latticeHaarMeasure R L) (latticeHaarMeasure R L) :=
  measurePreserving_piCongrLeft
    (fun _ : Link4D L => R.haarProb) (shiftLinkEquiv L (-a))

/-- **Theorem 1 — Exact 4D Torus Lattice Translation Invariance:**
For every compact simple Lie realization `R`, every lattice size `L ≥ 1`, every coupling `β : ℝ`,
every torus shift `a : Site4D L`, and every observable `F : Config4D L R.Carrier → ℝ`,
both `wilsonAction4D` and the literal `MeasureTheory.integral` Wilson expectation
`wilsonExpectation R L β` are strictly invariant under `shiftConfig L a`. -/
theorem wilsonExpectation_lattice_translation_invariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (a : Site4D L) (F : Config4D L R.Carrier → ℝ) :
    wilsonExpectation R L β (fun U => F (shiftConfig L a U)) =
      wilsonExpectation R L β F := by
  unfold wilsonExpectation
  congr 1
  have hmp := measurePreserving_shiftConfig R L a
  have hcomp := hmp.integral_comp'
    (g := fun U => F U * Real.exp (-wilsonAction4D R L β U))
  simpa only [shiftConfigEquiv_apply, wilsonAction4D_shiftConfig] using hcomp

/-! ## Section 2: Exact Local Gauge Invariance & Single-Leaf Haar Reduction -/

/-- Right-invariance of Mathlib's normalized Haar probability measure `R.haarProb` on the
compact Hausdorff topological group `R.Carrier`. -/
lemma isMulRightInvariant_haarProb {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) :
    R.haarProb.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  let ν := Measure.map (· * g) R.haarProb
  have hmeas : Measurable (fun x : R.Carrier => x * g) :=
    (continuous_mul_const g).measurable
  have hleft : ν.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    change Measure.map (h * ·) (Measure.map (· * g) R.haarProb) =
      Measure.map (· * g) R.haarProb
    rw [Measure.map_map (continuous_const_mul h).measurable hmeas]
    have hcomp : ((h * ·) ∘ (· * g)) = ((· * g) ∘ (h * ·)) := by
      funext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_mul h).measurable]
    rw [map_mul_left_eq_self]
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (Measure.map (· * g) R.haarProb) Set.univ < ⊤
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    exact ENNReal.one_lt_top
  have huniq := Measure.haarMeasure_unique ν (⊤ : PositiveCompacts R.Carrier)
  have hval : ν (⊤ : PositiveCompacts R.Carrier) = 1 := by
    change (Measure.map (· * g) R.haarProb) Set.univ = 1
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [hval, one_smul] at huniq
  exact huniq

/-- Two-sided group translation `u ↦ a * u * b` as a measurable equivalence. -/
def mulLeftRightEquiv {Carrier : Type*} [TopologicalSpace Carrier] [Group Carrier]
    [IsTopologicalGroup Carrier] [MeasurableSpace Carrier] [BorelSpace Carrier]
    (a b : Carrier) : Carrier ≃ᵐ Carrier where
  toFun u := a * u * b
  invFun u := a⁻¹ * u * b⁻¹
  left_inv u := by group
  right_inv u := by group
  measurable_toFun := ((continuous_const_mul a).mul continuous_const).measurable
  measurable_invFun := ((continuous_const_mul a⁻¹).mul continuous_const).measurable

/-- Two-sided group translation `u ↦ a * u * b` preserves `R.haarProb`. -/
lemma measurePreserving_mulLeftRight {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (a b : R.Carrier) :
    MeasurePreserving (mulLeftRightEquiv a b) R.haarProb R.haarProb := by
  have : R.haarProb.IsMulRightInvariant := isMulRightInvariant_haarProb R
  refine ⟨(mulLeftRightEquiv a b).measurable, ?_⟩
  change Measure.map (fun u => a * u * b) R.haarProb = R.haarProb
  have hcomp : (fun u : R.Carrier => a * u * b) = (· * b) ∘ (a * ·) := rfl
  rw [hcomp, ← Measure.map_map (continuous_mul_const b).measurable
    (continuous_const_mul a).measurable, map_mul_left_eq_self, map_mul_right_eq_self]

/-- Coordinatewise two-sided multiplication preserves a finite product Haar measure. -/
lemma measurePreserving_piMulLeftRight {ι : Type*} [Fintype ι] {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (a b : ι → R.Carrier) :
    MeasurePreserving (fun U : ι → R.Carrier => fun i => a i * U i * b i)
      (Measure.pi (fun _ : ι => R.haarProb))
      (Measure.pi (fun _ : ι => R.haarProb)) := by
  have hmeas : Measurable (fun U : ι → R.Carrier => fun i => a i * U i * b i) :=
    Measurable.of_eval (fun i =>
      ((continuous_mul_const (b i)).comp (continuous_const_mul (a i))).measurable.comp
        (measurable_pi_apply i))
  refine ⟨hmeas, ?_⟩
  rw [Measure.pi_map_pi (f := fun i u => a i * u * b i) (fun i =>
    ((continuous_mul_const (b i)).comp (continuous_const_mul (a i))).measurable.aemeasurable)]
  congr 1
  funext i
  exact (measurePreserving_mulLeftRight R (a i) (b i)).map_eq

/-- Local lattice gauge transformation as a measurable equivalence on `Config4D L R.Carrier`. -/
def gaugeTransformEquiv {Carrier : Type*} [TopologicalSpace Carrier] [Group Carrier]
    [IsTopologicalGroup Carrier] [MeasurableSpace Carrier] [BorelSpace Carrier]
    (L : ℕ) (g : Site4D L → Carrier) :
    Config4D L Carrier ≃ᵐ Config4D L Carrier where
  toFun := gaugeTransform L g
  invFun := gaugeTransform L (fun x => (g x)⁻¹)
  left_inv U := by
    funext e
    simp only [gaugeTransform, inv_inv]
    group
  right_inv U := by
    funext e
    simp only [gaugeTransform, inv_inv]
    group
  measurable_toFun :=
    Measurable.of_eval (fun e : Link4D L =>
      ((continuous_mul_const (g (ClayMillenniumTarget.shiftSite L e.1 e.2))⁻¹).comp
        (continuous_const_mul (g e.1))).measurable.comp (measurable_pi_apply e))
  measurable_invFun :=
    Measurable.of_eval (fun e : Link4D L =>
      ((continuous_mul_const ((g (ClayMillenniumTarget.shiftSite L e.1 e.2))⁻¹)⁻¹).comp
        (continuous_const_mul (g e.1)⁻¹)).measurable.comp (measurable_pi_apply e))

/-- Local gauge transformations preserve the finite-lattice product Haar probability measure. -/
theorem measurePreserving_gaugeTransform {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (g : Site4D L → R.Carrier) :
    MeasurePreserving (gaugeTransformEquiv L g)
      (latticeHaarMeasure R L) (latticeHaarMeasure R L) :=
  measurePreserving_piMulLeftRight R (fun e : Link4D L => g e.1)
    (fun e : Link4D L => (g (ClayMillenniumTarget.shiftSite L e.1 e.2))⁻¹)

/-- Exact local gauge invariance of the literal `MeasureTheory.integral` Wilson expectation
`wilsonExpectation R L β`. -/
theorem wilsonExpectation_gauge_invariant {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (g : Site4D L → R.Carrier) (F : Config4D L R.Carrier → ℝ) :
    wilsonExpectation R L β (fun U => F (gaugeTransform L g U)) =
      wilsonExpectation R L β F := by
  unfold wilsonExpectation
  congr 1
  have hmp := measurePreserving_gaugeTransform R L g
  have hcomp := hmp.integral_comp'
    (g := fun U => F U * Real.exp (-wilsonAction4D R L β U))
  have hrew : (fun U => F (gaugeTransform L g U) * Real.exp (-wilsonAction4D R L β U)) =
      (fun U => F (gaugeTransformEquiv L g U) *
        Real.exp (-wilsonAction4D R L β (gaugeTransformEquiv L g U))) := by
    funext U
    change F (gaugeTransform L g U) * Real.exp (-wilsonAction4D R L β U) =
      F (gaugeTransform L g U) * Real.exp (-wilsonAction4D R L β (gaugeTransform L g U))
    rw [wilsonAction4D_gauge_invariant]
  rw [hrew, hcomp]

/-- On any periodic torus of linear size `L ≥ 2`, every nearest-neighbor step moves a site to a
distinct site (no self-loop links). -/
lemma shiftSite_ne_self_of_one_lt (L : ℕ) (hL : 1 < L) (x : Site4D L) (μ : Fin 4) :
    ClayMillenniumTarget.shiftSite L x μ ≠ x := by
  intro h
  have hμ := congrFun h μ
  simp only [ClayMillenniumTarget.shiftSite, ite_true] at hμ
  have h1 : (1 : ZMod L) = 0 := by
    have := congrArg (fun z : ZMod L => z - x μ) hμ
    simpa using this
  have : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero h1

/-- Single-vertex gauge-fixing map induced by `(U e₀)⁻¹` on the source vertex `e₀.1` of `e₀`. -/
def leafGauge {Carrier : Type*} [Group Carrier] (L : ℕ) [DecidableEq (Site4D L)]
    (e₀ : Link4D L) (U : Config4D L Carrier) : Site4D L → Carrier :=
  fun x => if x = e₀.1 then (U e₀)⁻¹ else 1

/-- Single-vertex gauge map fixing a chosen element `v : Carrier` at `e₀.1`. -/
def vertexGauge {Carrier : Type*} [Group Carrier] (L : ℕ)
    (e₀ : Link4D L) (v : Carrier) : Site4D L → Carrier :=
  fun x => if x = e₀.1 then v else 1

/-- For `1 < L`, applying `leafGauge L e₀ U` sets the link variable `U e₀` identically to `1`. -/
lemma leafGauge_sets_link_one {Carrier : Type*} [Group Carrier]
    (L : ℕ) (hL : 1 < L) (e₀ : Link4D L) (U : Config4D L Carrier) :
    gaugeTransform L (leafGauge L e₀ U) U e₀ = 1 := by
  have hne : ClayMillenniumTarget.shiftSite L e₀.1 e₀.2 ≠ e₀.1 :=
    shiftSite_ne_self_of_one_lt L hL e₀.1 e₀.2
  simp [gaugeTransform, leafGauge, hne]

/-- The complementary link index type `{e : Link4D L // e ≠ e₀}`. -/
abbrev RestLinks (L : ℕ) (e₀ : Link4D L) := {e : Link4D L // e ≠ e₀}

/-- Product Haar probability measure on the complementary links `RestLinks L e₀`. -/
noncomputable def restHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (e₀ : Link4D L) :
    Measure (RestLinks L e₀ → R.Carrier) :=
  Measure.pi (fun _ : RestLinks L e₀ => R.haarProb)

instance isProbabilityMeasure_restHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (e₀ : Link4D L) :
    IsProbabilityMeasure (restHaarMeasure R L e₀) := by
  unfold restHaarMeasure
  infer_instance

/-- Insert a link value `v` at `e₀` into a configuration `W` on the remaining links. -/
def insertLink {Carrier : Type*} (L : ℕ) (e₀ : Link4D L)
    (v : Carrier) (W : RestLinks L e₀ → Carrier) : Config4D L Carrier :=
  fun e => if h : e = e₀ then v else W ⟨e, h⟩

/-- Gauge-fixed insertion setting the leaf link `e₀` identically to `1`. -/
def insertLinkOne {Carrier : Type*} [One Carrier] (L : ℕ) (e₀ : Link4D L)
    (W : RestLinks L e₀ → Carrier) : Config4D L Carrier :=
  insertLink L e₀ 1 W

/-- Equivalence `Unit ⊕ RestLinks L e₀ ≃ Link4D L` separating out a single link `e₀`. -/
def splitLinkEquiv (L : ℕ) (e₀ : Link4D L) : Unit ⊕ RestLinks L e₀ ≃ Link4D L where
  toFun
    | Sum.inl () => e₀
    | Sum.inr e => e.1
  invFun e := if h : e = e₀ then Sum.inl () else Sum.inr ⟨e, h⟩
  left_inv x := by
    cases x with
    | inl u => cases u; simp
    | inr e => simp [e.2]
  right_inv e := by
    by_cases h : e = e₀
    · simp [h]
    · simp [h]

/-- Measurable equivalence splitting `Config4D L Carrier` into `(U e₀, W)` where `W` ranges over
the remaining links `RestLinks L e₀`. -/
def configSplitEquiv (L : ℕ) (e₀ : Link4D L) (Carrier : Type*) [MeasurableSpace Carrier] :
    (Carrier × (RestLinks L e₀ → Carrier)) ≃ᵐ Config4D L Carrier :=
  ((MeasurableEquiv.piUnique (fun _ : Unit => Carrier)).symm.prodCongr
      (MeasurableEquiv.refl (RestLinks L e₀ → Carrier))).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ RestLinks L e₀ => Carrier)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Link4D L => Carrier) (splitLinkEquiv L e₀)))

lemma configSplitEquiv_apply {Carrier : Type*} [MeasurableSpace Carrier]
    (L : ℕ) (e₀ : Link4D L) (p : Carrier × (RestLinks L e₀ → Carrier)) :
    configSplitEquiv L e₀ Carrier p = insertLink L e₀ p.1 p.2 := by
  funext e
  change Equiv.piCongrLeft (fun _ : Link4D L => Carrier) (splitLinkEquiv L e₀)
    ((Equiv.sumPiEquivProdPi (fun _ : Unit ⊕ RestLinks L e₀ => Carrier)).symm
      (Equiv.piUnique (fun _ : Unit => Carrier) |>.symm p.1, p.2)) e =
    insertLink L e₀ p.1 p.2 e
  have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Link4D L => Carrier)
    (e := splitLinkEquiv L e₀)
    (f := (Equiv.sumPiEquivProdPi (fun _ : Unit ⊕ RestLinks L e₀ => Carrier)).symm
      ((Equiv.piUnique (fun _ : Unit => Carrier)).symm p.1, p.2))
  by_cases he : e = e₀
  · subst he
    have h1 := h (Sum.inl ())
    simp only [insertLink, dite_true]
    rw [show splitLinkEquiv L e (Sum.inl ()) = e from rfl] at h1
    rw [h1]
    rfl
  · have h1 := h (Sum.inr ⟨e, he⟩)
    simp only [insertLink, he, dite_false]
    rw [show splitLinkEquiv L e₀ (Sum.inr ⟨e, he⟩) = e from rfl] at h1
    rw [h1]
    rfl

/-- `configSplitEquiv` preserves product Haar measure. -/
lemma measurePreserving_configSplitEquiv {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (e₀ : Link4D L) :
    MeasurePreserving (configSplitEquiv L e₀ R.Carrier)
      (R.haarProb.prod (restHaarMeasure R L e₀)) (latticeHaarMeasure R L) := by
  unfold restHaarMeasure
  have h1 : MeasurePreserving
      ((MeasurableEquiv.piUnique (fun _ : Unit => R.Carrier)).symm.prodCongr
        (MeasurableEquiv.refl (RestLinks L e₀ → R.Carrier)))
      (R.haarProb.prod (Measure.pi (fun _ : RestLinks L e₀ => R.haarProb)))
      ((Measure.pi (fun _ : Unit => R.haarProb)).prod
        (Measure.pi (fun _ : RestLinks L e₀ => R.haarProb))) :=
    (measurePreserving_piUnique (fun _ : Unit => R.haarProb)).symm.prod
      (MeasurePreserving.id _)
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Unit ⊕ RestLinks L e₀ => R.Carrier)).symm
      ((Measure.pi (fun _ : Unit => R.haarProb)).prod
        (Measure.pi (fun _ : RestLinks L e₀ => R.haarProb)))
      (Measure.pi (fun _ : Unit ⊕ RestLinks L e₀ => R.haarProb)) :=
    (measurePreserving_sumPiEquivProdPi
      (fun _ : Unit ⊕ RestLinks L e₀ => R.haarProb)).symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Link4D L => R.Carrier) (splitLinkEquiv L e₀))
      (Measure.pi (fun _ : Unit ⊕ RestLinks L e₀ => R.haarProb))
      (latticeHaarMeasure R L) :=
    measurePreserving_piCongrLeft
      (fun _ : Link4D L => R.haarProb) (splitLinkEquiv L e₀)
  exact (h3.comp h2).comp h1

/-- Action of `vertexGauge L e₀ v` on the remaining links `RestLinks L e₀`. -/
def restVertexGauge {Carrier : Type*} [Group Carrier] (L : ℕ) (e₀ : Link4D L)
    (v : Carrier) (W : RestLinks L e₀ → Carrier) : RestLinks L e₀ → Carrier :=
  fun e => vertexGauge L e₀ v e.1.1 * W e *
    (vertexGauge L e₀ v (ClayMillenniumTarget.shiftSite L e.1.1 e.1.2))⁻¹

lemma gaugeTransform_vertexGauge_insertLinkOne {Carrier : Type*} [Group Carrier]
    (L : ℕ) (hL : 1 < L) (e₀ : Link4D L) (v : Carrier) (W : RestLinks L e₀ → Carrier) :
    gaugeTransform L (vertexGauge L e₀ v) (insertLinkOne L e₀ W) =
      insertLink L e₀ v (restVertexGauge L e₀ v W) := by
  have hne : ClayMillenniumTarget.shiftSite L e₀.1 e₀.2 ≠ e₀.1 :=
    shiftSite_ne_self_of_one_lt L hL e₀.1 e₀.2
  funext e
  by_cases h : e = e₀
  · subst h
    simp [gaugeTransform, vertexGauge, insertLinkOne, insertLink, hne]
  · simp [gaugeTransform, vertexGauge, insertLinkOne, insertLink, restVertexGauge, h]

/-- `restVertexGauge` as a measurable equivalence on `RestLinks L e₀ → Carrier`. -/
def restVertexGaugeEquiv {Carrier : Type*} [TopologicalSpace Carrier] [Group Carrier]
    [IsTopologicalGroup Carrier] [MeasurableSpace Carrier] [BorelSpace Carrier]
    (L : ℕ) (e₀ : Link4D L) (v : Carrier) :
    (RestLinks L e₀ → Carrier) ≃ᵐ (RestLinks L e₀ → Carrier) where
  toFun := restVertexGauge L e₀ v
  invFun := restVertexGauge L e₀ v⁻¹
  left_inv W := by
    funext e
    simp only [restVertexGauge, vertexGauge]
    split_ifs <;> group
  right_inv W := by
    funext e
    simp only [restVertexGauge, vertexGauge]
    split_ifs <;> group
  measurable_toFun :=
    Measurable.of_eval (fun e : RestLinks L e₀ =>
      ((continuous_mul_const
        (vertexGauge L e₀ v (ClayMillenniumTarget.shiftSite L e.1.1 e.1.2))⁻¹).comp
        (continuous_const_mul (vertexGauge L e₀ v e.1.1))).measurable.comp
        (measurable_pi_apply e))
  measurable_invFun :=
    Measurable.of_eval (fun e : RestLinks L e₀ =>
      ((continuous_mul_const
        (vertexGauge L e₀ v⁻¹ (ClayMillenniumTarget.shiftSite L e.1.1 e.1.2))⁻¹).comp
        (continuous_const_mul (vertexGauge L e₀ v⁻¹ e.1.1))).measurable.comp
        (measurable_pi_apply e))

/-- **Exact Single-Leaf Haar Integral Reduction (Boltzmann numerator):**
For any `L ≥ 2`, any single link `e₀ : Link4D L`, and any gauge-invariant observable `F` whose
Boltzmann-weighted integrand is integrable, integrating out `U e₀` via `vertexGauge` yields
exact Haar Jacobian `= 1`: the integral equals the reduced product Haar integral over
`RestLinks L e₀` with `U e₀` fixed identically to `1`. -/
theorem wilsonBoltzmann_integral_leaf_reduction {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (hL : 1 < L)
    (β : ℝ) (e₀ : Link4D L) (F : Config4D L R.Carrier → ℝ)
    (hF_gauge : ∀ g U, F (gaugeTransform L g U) = F U)
    (hF_int : Integrable
      (fun U => F U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L)) :
    (∫ U, F U * Real.exp (-wilsonAction4D R L β U) ∂(latticeHaarMeasure R L)) =
      ∫ W, F (insertLinkOne L e₀ W) *
        Real.exp (-wilsonAction4D R L β (insertLinkOne L e₀ W)) ∂(restHaarMeasure R L e₀) := by
  let Φ : Config4D L R.Carrier → ℝ :=
    fun U => F U * Real.exp (-wilsonAction4D R L β U)
  have hΦ_gauge : ∀ g U, Φ (gaugeTransform L g U) = Φ U := by
    intro g U
    simp only [Φ, hF_gauge, wilsonAction4D_gauge_invariant]
  have hmp := measurePreserving_configSplitEquiv R L e₀
  have hsplit : (∫ U, Φ U ∂(latticeHaarMeasure R L)) =
      ∫ p, Φ (insertLink L e₀ p.1 p.2) ∂(R.haarProb.prod (restHaarMeasure R L e₀)) := by
    have := hmp.integral_comp' (g := Φ)
    simpa only [configSplitEquiv_apply] using this.symm
  have hint_prod : Integrable (fun p : R.Carrier × (RestLinks L e₀ → R.Carrier) =>
      Φ (insertLink L e₀ p.1 p.2)) (R.haarProb.prod (restHaarMeasure R L e₀)) := by
    have hcomp := (hmp.integrable_comp_emb (configSplitEquiv L e₀ R.Carrier).measurableEmbedding).mpr
      hF_int
    simpa only [Function.comp_def, configSplitEquiv_apply] using hcomp
  rw [hsplit, integral_prod _ hint_prod]
  have hinner : ∀ v : R.Carrier,
      (∫ W, Φ (insertLink L e₀ v W) ∂(restHaarMeasure R L e₀)) =
        ∫ W, Φ (insertLinkOne L e₀ W) ∂(restHaarMeasure R L e₀) := by
    intro v
    have hmp_rest : MeasurePreserving (restVertexGaugeEquiv L e₀ v)
        (restHaarMeasure R L e₀) (restHaarMeasure R L e₀) :=
      measurePreserving_piMulLeftRight R
        (fun e : RestLinks L e₀ => vertexGauge L e₀ v e.1.1)
        (fun e : RestLinks L e₀ =>
          (vertexGauge L e₀ v (ClayMillenniumTarget.shiftSite L e.1.1 e.1.2))⁻¹)
    have hcomp := hmp_rest.integral_comp' (g := fun W => Φ (insertLink L e₀ v W))
    have hrew : (fun W => Φ (insertLink L e₀ v (restVertexGaugeEquiv L e₀ v W))) =
        (fun W => Φ (insertLinkOne L e₀ W)) := by
      funext W
      change Φ (insertLink L e₀ v (restVertexGauge L e₀ v W)) = Φ (insertLinkOne L e₀ W)
      rw [← gaugeTransform_vertexGauge_insertLinkOne L hL e₀ v W, hΦ_gauge]
    rw [← hcomp, hrew]
  simp_rw [hinner]
  simp [Φ]

/-- Exact single-leaf Haar integral reduction for the bare Wilson partition function `Z(β, L)`. -/
theorem wilsonPartitionFn_leaf_reduction {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (hL : 1 < L)
    (β : ℝ) (e₀ : Link4D L) :
    wilsonPartitionFn R L β =
      ∫ W, Real.exp (-wilsonAction4D R L β (insertLinkOne L e₀ W))
        ∂(restHaarMeasure R L e₀) := by
  have hint : Integrable
      (fun U : Config4D L R.Carrier => (1 : ℝ) * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) := by
    have hcont : Continuous
        (fun U : Config4D L R.Carrier => (1 : ℝ) * Real.exp (-wilsonAction4D R L β U)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_wilsonAction4D R L β).neg)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := wilsonBoltzmann_integral_leaf_reduction R L hL β e₀ (fun _ => 1)
    (fun _ _ => rfl) hint
  simpa [wilsonPartitionFn] using h

/-- **Theorem 2 — Exact Local Gauge Invariance & Single-Leaf Haar Tree-Link Reduction:**
Combines:
1. Exact gauge invariance of `wilsonExpectation R L β` for every gauge map `g` and observable `F`;
2. Exact pointwise single-leaf gauge fixing (`gaugeTransform L (leafGauge L e₀ U) U e₀ = 1`
   for `1 < L`), preserving `wilsonAction4D` and every gauge-invariant observable `F`;
3. Exact Haar-integral reduction of both `wilsonPartitionFn R L β` and `wilsonExpectation R L β F`
   to the complementary product Haar measure `restHaarMeasure R L e₀` with `U e₀` fixed to `1`
   (exact Haar Jacobian `≡ 1`). -/
theorem wilsonExpectation_gauge_invariant_and_tree_link_reduction {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (hL : 1 < L)
    (β : ℝ) (e₀ : Link4D L) :
    (∀ (g : Site4D L → R.Carrier) (F : Config4D L R.Carrier → ℝ),
      wilsonExpectation R L β (fun U => F (gaugeTransform L g U)) =
        wilsonExpectation R L β F) ∧
    (∀ (U : Config4D L R.Carrier),
      gaugeTransform L (leafGauge L e₀ U) U e₀ = 1 ∧
      wilsonAction4D R L β (gaugeTransform L (leafGauge L e₀ U) U) =
        wilsonAction4D R L β U) ∧
    (∀ (F : Config4D L R.Carrier → ℝ),
      (∀ g U, F (gaugeTransform L g U) = F U) →
      (∀ U, F (gaugeTransform L (leafGauge L e₀ U) U) = F U) ∧
      (Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U))
          (latticeHaarMeasure R L) →
        wilsonPartitionFn R L β =
          (∫ W, Real.exp (-wilsonAction4D R L β (insertLinkOne L e₀ W))
            ∂(restHaarMeasure R L e₀)) ∧
        wilsonExpectation R L β F =
          (∫ W, F (insertLinkOne L e₀ W) *
              Real.exp (-wilsonAction4D R L β (insertLinkOne L e₀ W))
            ∂(restHaarMeasure R L e₀)) /
          (∫ W, Real.exp (-wilsonAction4D R L β (insertLinkOne L e₀ W))
            ∂(restHaarMeasure R L e₀)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g F
    exact wilsonExpectation_gauge_invariant R L β g F
  · intro U
    exact ⟨leafGauge_sets_link_one L hL e₀ U,
      wilsonAction4D_gauge_invariant R L β (leafGauge L e₀ U) U⟩
  · intro F hF_gauge
    refine ⟨fun U => hF_gauge (leafGauge L e₀ U) U, ?_⟩
    intro hF_int
    have hZ := wilsonPartitionFn_leaf_reduction R L hL β e₀
    have hN := wilsonBoltzmann_integral_leaf_reduction R L hL β e₀ F hF_gauge hF_int
    refine ⟨hZ, ?_⟩
    unfold wilsonExpectation
    rw [hN, hZ]

/-! ## Section 3: Boltzmann Normalization, Positivity, Uniform Bounds & Cauchy–Schwarz -/

/-- Constant normalization: `⟨c⟩_{β, L} = c`. -/
theorem wilsonExpectation_const {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β c : ℝ) :
    wilsonExpectation R L β (fun _ => c) = c := by
  have hZ : wilsonPartitionFn R L β ≠ 0 := ne_of_gt (wilsonPartitionFn_pos R L β)
  unfold wilsonExpectation wilsonPartitionFn
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c hZ

/-- Positivity: if `0 ≤ F U` pointwise, then `0 ≤ ⟨F⟩_{β, L}`. -/
theorem wilsonExpectation_nonneg {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F : Config4D L R.Carrier → ℝ} (hF : ∀ U, 0 ≤ F U) :
    0 ≤ wilsonExpectation R L β F := by
  unfold wilsonExpectation
  refine div_nonneg ?_ (le_of_lt (wilsonPartitionFn_pos R L β))
  exact integral_nonneg (fun U => mul_nonneg (hF U) (le_of_lt (Real.exp_pos _)))

/-- Monotonicity of `wilsonExpectation R L β`. -/
theorem wilsonExpectation_mono {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F G : Config4D L R.Carrier → ℝ}
    (hF_int : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L))
    (hG_int : Integrable (fun U => G U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L))
    (hFG : ∀ U, F U ≤ G U) :
    wilsonExpectation R L β F ≤ wilsonExpectation R L β G := by
  unfold wilsonExpectation
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (wilsonPartitionFn_pos R L β))
  exact integral_mono hF_int hG_int
    (fun U => mul_le_mul_of_nonneg_right (hFG U) (le_of_lt (Real.exp_pos _)))

/-- Linearity: `⟨a * F + b * G⟩_{β, L} = a * ⟨F⟩_{β, L} + b * ⟨G⟩_{β, L}`. -/
lemma wilsonExpectation_linear_comb {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β a b : ℝ)
    {F H : Config4D L R.Carrier → ℝ}
    (hF_int : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L))
    (hH_int : Integrable (fun U => H U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L)) :
    wilsonExpectation R L β (fun U => a * F U + b * H U) =
      a * wilsonExpectation R L β F + b * wilsonExpectation R L β H := by
  unfold wilsonExpectation
  have hfn : (fun U => (a * F U + b * H U) * Real.exp (-wilsonAction4D R L β U)) =
      (fun U => a * (F U * Real.exp (-wilsonAction4D R L β U)) +
        b * (H U * Real.exp (-wilsonAction4D R L β U))) := by
    funext U; ring
  rw [hfn, integral_add (hF_int.const_mul a) (hH_int.const_mul b),
    integral_const_mul, integral_const_mul]
  ring

/-- Uniform bound: if `|F U| ≤ M` everywhere and `F * exp(-S_W)` is integrable, then
`|⟨F⟩_{β, L}| ≤ M`. -/
theorem wilsonExpectation_abs_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β M : ℝ)
    {F : Config4D L R.Carrier → ℝ}
    (hbound : ∀ U, |F U| ≤ M)
    (hF_int : Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L)) :
    |wilsonExpectation R L β F| ≤ M := by
  have hw_int : Integrable
      (fun U : Config4D L R.Carrier => Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L) :=
    (Real.continuous_exp.comp (continuous_wilsonAction4D R L β).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hupper : wilsonExpectation R L β F ≤ M := by
    rw [← wilsonExpectation_const R L β M]
    exact wilsonExpectation_mono R L β hF_int (by simpa using hw_int.const_mul M)
      (fun U => (abs_le.mp (hbound U)).2)
  have hlower : -M ≤ wilsonExpectation R L β F := by
    rw [← wilsonExpectation_const R L β (-M)]
    exact wilsonExpectation_mono R L β (by simpa using hw_int.const_mul (-M)) hF_int
      (fun U => (abs_le.mp (hbound U)).1)
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Exact Cauchy–Schwarz inequality for `wilsonExpectation R L β` via the quadratic discriminant
of `t ↦ ⟨(t * F + H)^2⟩_{β, L} ≥ 0`. -/
theorem wilsonExpectation_cauchy_schwarz {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ)
    {F H : Config4D L R.Carrier → ℝ}
    (hF2_int : Integrable (fun U => F U ^ 2 * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L))
    (hH2_int : Integrable (fun U => H U ^ 2 * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L))
    (hFH_int : Integrable (fun U => F U * H U * Real.exp (-wilsonAction4D R L β U))
      (latticeHaarMeasure R L)) :
    (wilsonExpectation R L β (fun U => F U * H U)) ^ 2 ≤
      wilsonExpectation R L β (fun U => F U ^ 2) *
        wilsonExpectation R L β (fun U => H U ^ 2) := by
  let a := wilsonExpectation R L β (fun U => F U ^ 2)
  let b := wilsonExpectation R L β (fun U => F U * H U)
  let c := wilsonExpectation R L β (fun U => H U ^ 2)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := by
    intro t
    have hnn : 0 ≤ wilsonExpectation R L β (fun U => (t * F U + H U) ^ 2) :=
      wilsonExpectation_nonneg R L β (fun U => sq_nonneg _)
    have hexpand : (fun U => (t * F U + H U) ^ 2) =
        (fun U => 1 * (t ^ 2 * F U ^ 2 + (2 * t) * (F U * H U)) + 1 * H U ^ 2) := by
      funext U; ring
    have hsum_int : Integrable
        (fun U => (t ^ 2 * F U ^ 2 + (2 * t) * (F U * H U)) *
          Real.exp (-wilsonAction4D R L β U))
        (latticeHaarMeasure R L) := by
      have heq : (fun U => (t ^ 2 * F U ^ 2 + (2 * t) * (F U * H U)) *
            Real.exp (-wilsonAction4D R L β U)) =
          (fun U => t ^ 2 * (F U ^ 2 * Real.exp (-wilsonAction4D R L β U)) +
            (2 * t) * (F U * H U * Real.exp (-wilsonAction4D R L β U))) := by
        funext U; ring
      rw [heq]
      exact (hF2_int.const_mul (t ^ 2)).add (hFH_int.const_mul (2 * t))
    rw [hexpand,
      wilsonExpectation_linear_comb R L β 1 1 hsum_int hH2_int,
      wilsonExpectation_linear_comb R L β (t ^ 2) (2 * t) hF2_int hFH_int] at hnn
    dsimp only [a, b, c]
    linarith
  have ha_nonneg : 0 ≤ a := wilsonExpectation_nonneg R L β (fun U => sq_nonneg _)
  have hc_nonneg : 0 ≤ c := wilsonExpectation_nonneg R L β (fun U => sq_nonneg _)
  change b ^ 2 ≤ a * c
  rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hb_ne
      have h := hquad (-(c + 1) / (2 * b))
      rw [← ha0] at h
      have h2b_ne : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb_ne
      have hcalc : 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by
        field_simp [hb_ne]
        ring
      linarith
    rw [hb0, ← ha0]
    norm_num
  · have h := hquad (-b / a)
    have hmul : 0 ≤ a * ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) :=
      mul_nonneg (le_of_lt ha_pos) h
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hcalc : a * ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) = a * c - b ^ 2 := by
      field_simp [ha_ne]
      ring
    linarith

/-- **Theorem 3 — Boltzmann Normalization, Positivity, Monotonicity, Uniform Bounds &
Exact Cauchy–Schwarz on `wilsonExpectation R L β`.** -/
theorem wilsonExpectation_boltzmann_bounds_and_cauchy_schwarz {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L] (β : ℝ) :
    (∀ c : ℝ, wilsonExpectation R L β (fun _ => c) = c) ∧
    (∀ F : Config4D L R.Carrier → ℝ,
      (∀ U, 0 ≤ F U) → 0 ≤ wilsonExpectation R L β F) ∧
    (∀ (F : Config4D L R.Carrier → ℝ) (M : ℝ),
      (∀ U, |F U| ≤ M) →
      Integrable (fun U => F U * Real.exp (-wilsonAction4D R L β U)) (latticeHaarMeasure R L) →
      |wilsonExpectation R L β F| ≤ M) ∧
    (∀ F H : Config4D L R.Carrier → ℝ,
      Integrable (fun U => F U ^ 2 * Real.exp (-wilsonAction4D R L β U))
        (latticeHaarMeasure R L) →
      Integrable (fun U => H U ^ 2 * Real.exp (-wilsonAction4D R L β U))
        (latticeHaarMeasure R L) →
      Integrable (fun U => F U * H U * Real.exp (-wilsonAction4D R L β U))
        (latticeHaarMeasure R L) →
      (wilsonExpectation R L β (fun U => F U * H U)) ^ 2 ≤
        wilsonExpectation R L β (fun U => F U ^ 2) *
          wilsonExpectation R L β (fun U => H U ^ 2)) :=
  ⟨fun c => wilsonExpectation_const R L β c,
   fun _ hF => wilsonExpectation_nonneg R L β hF,
   fun _ M hb hi => wilsonExpectation_abs_le R L β M hb hi,
   fun _ _ hF2 hH2 hFH => wilsonExpectation_cauchy_schwarz R L β hF2 hH2 hFH⟩

end SubGoal2LiteralTreeGaugeAndStrongCoupling
