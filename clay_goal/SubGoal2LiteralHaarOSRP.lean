import ClayMillenniumTarget

/-!
# Sub-Goal 2: Literal Haar-Measure Osterwalder–Seiler Reflection Positivity

This standalone file proves **literal `MeasureTheory.integral` Osterwalder–Seiler reflection
positivity** directly on `ClayMillenniumTarget.wilsonAction4D` and
`ClayMillenniumTarget.wilsonExpectation` over Mathlib's normalized product Haar probability
measure `latticeHaarMeasure R (2 * m)`:

1. **`half_lattice_time_reflection_and_three_way_action_split`:**
   For any `m ≥ 1` (`L = 2 * m`), defines the site-plane-free half-lattice time reflection
   `θSite m x` sending `x 0 ↦ -x 0 - 1` (leaving spatial coordinates `μ ≠ 0` fixed — **zero**
   fixed sites!), its involution `θConfig m` reversing temporal link orientation, and the disjoint
   partition `Plaq4D (2 * m) = posPlaq ⊔ negPlaq ⊔ crossPlaq` with `negPlaq = θPlaq '' posPlaq`.
   Proves unconditionally:
   `wilsonAction4D R (2 * m) β U = S_pos R m β U + S_pos R m β (θConfig m U) + S_cross R m β U`,
   with `S_pos R m β` depending solely on positive-time links.

2. **`literal_wilson_crossing_schur_kernel_os_rp`:**
   For every `m ≥ 1`, every `0 ≤ β`, every `R : CompactSimpleLieRealization G` whose plaquette
   trace satisfies the finite-channel positive-definite factorization `IsPosDefTrace R.plaqTrace`,
   and every bounded measurable positive-time observable `F`, proves directly on the literal
   `MeasureTheory.integral` Wilson measure (via measure-preserving half-lattice/crossing
   factorization, Fubini, Haar bi- and inversion-invariance, double-Haar symmetrization of the
   crossing kernel, finite-rank Schur-product exponential partial sums, and dominated convergence):
   `0 ≤ wilsonExpectation R (2 * m) β (fun U => F (θConfig m U) * F U)`.

3. **`concrete_unitary_matrix_trace_is_pos_def`:**
   Proves unconditionally for every `N : ℕ` that the real part of the fundamental complex matrix
   trace `(Matrix.trace (U * Vᴴ)).re` admits the exact `2 * N²`-channel continuous
   positive-definite factorization (splitting `.re` and `.im` of each entry `U i j`), yielding
   `IsPosDefTrace` corollaries for `Matrix.unitaryGroup (Fin N) ℂ` and its normalized `1 / N`
   trace (bridging directly to `SU(N)` Wilson gauge theory).
-/

open YMMassGapClosures ClayMillenniumTarget
open MeasureTheory TopologicalSpace Filter
open scoped Topology BigOperators Matrix

namespace SubGoal2LiteralHaarOSRP

/-! ## Local Helper Lemmas -/

private lemma continuous_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : α => (0 : ℝ)))
  | @insert a s' ha ih =>
      have heq : (fun x => ∑ i ∈ insert a s', f i x) =
          (fun x => f a x + ∑ i ∈ s', f i x) := by
        funext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integrable_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      have heq : (fun x => ∑ i ∈ insert a s', f i x) =
          (fun x => f a x + ∑ i ∈ s', f i x) := by
        funext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s')
      have h2 : Integrable (fun x => ∑ i ∈ s', f i x) μ :=
        integrable_sum' μ s' (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun x => ∑ i ∈ insert a s', f i x) =
          (fun x => f a x + ∑ i ∈ s', f i x) := by
        funext x; exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha, integral_add h1 h2,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ## Section 1: Half-Lattice Time Reflection & Three-Way Wilson Action Split -/

/-- Site-plane-free half-lattice time reflection on `(ℤ / (2m)ℤ)⁴`:
sends `x 0 ↦ -x 0 - 1` and fixes all spatial coordinates `μ ≠ 0`. -/
def θSite (m : ℕ) (x : Site4D (2 * m)) : Site4D (2 * m) :=
  fun μ => if μ = 0 then -x 0 - 1 else x μ

lemma θSite_zero (m : ℕ) (x : Site4D (2 * m)) :
    θSite m x 0 = -x 0 - 1 := by
  simp [θSite]

lemma θSite_spatial (m : ℕ) (x : Site4D (2 * m)) {μ : Fin 4} (hμ : μ ≠ 0) :
    θSite m x μ = x μ := by
  simp [θSite, hμ]

/-- `θSite m` is an exact involution. -/
lemma θSite_involutive (m : ℕ) (x : Site4D (2 * m)) :
    θSite m (θSite m x) = x := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [θSite, ite_true]
    ring
  · simp [θSite, hμ]

/-- `θSite m` has **zero fixed points** on `Site4D (2 * m)` for every `m ≥ 1`. -/
lemma θSite_no_fixed_points (m : ℕ) [NeZero (2 * m)] (x : Site4D (2 * m)) :
    θSite m x ≠ x := by
  intro h
  have h0 : -x 0 - 1 = x 0 := by
    have := congrFun h 0
    simpa [θSite] using this
  have hzero : (2 : ZMod (2 * m)) * x 0 + 1 = 0 := by
    linear_combination -h0
  have hdvd : 2 ∣ 2 * m := ⟨m, rfl⟩
  let φ : ZMod (2 * m) →+* ZMod 2 := ZMod.castHom hdvd (ZMod 2)
  have hmod2 : φ ((2 : ZMod (2 * m)) * x 0 + 1) = 0 := by
    rw [hzero, map_zero]
  have h2 : (φ 2 : ZMod 2) = 0 := by
    rw [map_ofNat]
    decide
  simp [map_add, map_mul, h2] at hmod2

lemma θSite_val_zero (m : ℕ) [NeZero m] (x : Site4D (2 * m)) :
    (θSite m x 0).val = 2 * m - 1 - (x 0).val := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : (x 0).val < 2 * m := ZMod.val_lt (x 0)
  have hlt : 2 * m - 1 - (x 0).val < 2 * m := by omega
  have hcast : ((2 * m - 1 - (x 0).val : ℕ) : ZMod (2 * m)) = θSite m x 0 := by
    rw [θSite_zero]
    have hsum : (2 * m - 1 - (x 0).val) + (x 0).val + 1 = 2 * m := by omega
    have hcast_sum : ((2 * m - 1 - (x 0).val : ℕ) : ZMod (2 * m)) +
        ((x 0).val : ZMod (2 * m)) + 1 = 0 := by
      rw [show ((2 * m - 1 - (x 0).val : ℕ) : ZMod (2 * m)) +
          ((x 0).val : ZMod (2 * m)) + 1 =
          (((2 * m - 1 - (x 0).val) + (x 0).val + 1 : ℕ) : ZMod (2 * m)) by push_cast; rfl]
      rw [hsum]
      exact ZMod.natCast_self (2 * m)
    rw [ZMod.natCast_zmod_val] at hcast_sum
    linear_combination hcast_sum
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

lemma shiftSite_val_zero_eq (m : ℕ) [NeZero m] (x : Site4D (2 * m)) :
    (shiftSite (2 * m) x 0 0).val = ((x 0).val + 1) % (2 * m) := by
  have h : shiftSite (2 * m) x 0 0 = x 0 + 1 := by simp [shiftSite]
  rw [h, ZMod.val_add, ZMod.val_one'' (by have := Nat.pos_of_ne_zero (NeZero.ne m); omega)]

lemma shiftSite_val_zero_of_lt (m : ℕ) [NeZero m] (x : Site4D (2 * m))
    (hx : (x 0).val < 2 * m - 1) :
    (shiftSite (2 * m) x 0 0).val = (x 0).val + 1 := by
  rw [shiftSite_val_zero_eq]
  exact Nat.mod_eq_of_lt (by omega)

lemma shiftSite_val_zero_of_eq_last (m : ℕ) [NeZero m] (x : Site4D (2 * m))
    (hx : (x 0).val = 2 * m - 1) :
    (shiftSite (2 * m) x 0 0).val = 0 := by
  rw [shiftSite_val_zero_eq, hx]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]

lemma shiftSite_zero_spatial_eq (m : ℕ) (x : Site4D (2 * m)) {μ : Fin 4} (hμ : μ ≠ 0) :
    shiftSite (2 * m) x μ 0 = x 0 := by
  simp [shiftSite, Ne.symm hμ]

lemma θSite_shift_spatial (m : ℕ) (x : Site4D (2 * m)) {μ : Fin 4} (hμ : μ ≠ 0) :
    θSite m (shiftSite (2 * m) x μ) = shiftSite (2 * m) (θSite m x) μ := by
  funext ν
  by_cases hν0 : ν = 0
  · subst hν0
    simp [θSite, shiftSite, Ne.symm hμ]
  · by_cases hνμ : ν = μ
    · subst hνμ; simp [θSite, shiftSite, hμ]
    · simp [θSite, shiftSite, hν0, hνμ]

lemma shiftSite_zero_θSite_shiftSite_zero (m : ℕ) (x : Site4D (2 * m)) :
    shiftSite (2 * m) (θSite m (shiftSite (2 * m) x 0)) 0 = θSite m x := by
  funext ν
  by_cases hν : ν = 0
  · subst hν
    simp only [shiftSite, θSite, ite_true]
    ring
  · simp [shiftSite, θSite, hν]

lemma θSite_shift_zero_shift_zero (m : ℕ) (x : Site4D (2 * m)) :
    θSite m (shiftSite (2 * m) (θSite m (shiftSite (2 * m) x 0)) 0) = x := by
  rw [shiftSite_zero_θSite_shiftSite_zero, θSite_involutive]

lemma θSite_shift_zero_spatial_comm (m : ℕ) (x : Site4D (2 * m)) {ν : Fin 4} (hν : ν ≠ 0) :
    θSite m (shiftSite (2 * m) (shiftSite (2 * m) x ν) 0) =
      shiftSite (2 * m) (θSite m (shiftSite (2 * m) x 0)) ν := by
  rw [shiftSite_comm (2 * m) x ν 0, θSite_shift_spatial m _ hν]

/-- Link reflection `θLink m`:
- spatial link `(x, μ)` (`μ ≠ 0`) maps to `(θSite m x, μ)`;
- temporal link `(x, 0)` maps to `(θSite m (shiftSite (2 * m) x 0), 0)`. -/
def θLink (m : ℕ) (e : Link4D (2 * m)) : Link4D (2 * m) :=
  if e.2 = 0 then (θSite m (shiftSite (2 * m) e.1 0), 0)
  else (θSite m e.1, e.2)

lemma θLink_involutive (m : ℕ) (e : Link4D (2 * m)) :
    θLink m (θLink m e) = e := by
  rcases e with ⟨x, μ⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp only [θLink, ite_true]
    congr 1
    exact θSite_shift_zero_shift_zero m x
  · simp only [θLink, hμ, ite_false]
    congr 1
    exact θSite_involutive m x

/-- Gauge-field configuration reflection `θConfig m` (reversing temporal link orientation). -/
def θConfig (m : ℕ) {Carrier : Type*} [Group Carrier]
    (U : Config4D (2 * m) Carrier) : Config4D (2 * m) Carrier :=
  fun e => if e.2 = 0 then (U (θLink m e))⁻¹ else U (θLink m e)

lemma θConfig_involutive (m : ℕ) {Carrier : Type*} [Group Carrier]
    (U : Config4D (2 * m) Carrier) :
    θConfig m (θConfig m U) = U := by
  funext e
  rcases e with ⟨x, μ⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp only [θConfig, ite_true, θLink, inv_inv]
    congr 2
    exact θSite_shift_zero_shift_zero m x
  · simp only [θConfig, hμ, ite_false, θLink]
    congr 2
    exact θSite_involutive m x

/-- Positive-time links: spatial links with `t < m` and temporal links with `t < m - 1`. -/
def isPosLink (m : ℕ) (e : Link4D (2 * m)) : Prop :=
  if e.2 = 0 then (e.1 0).val < m - 1 else (e.1 0).val < m

/-- Negative-time links: spatial links with `m ≤ t` and temporal links with `m ≤ t < 2m - 1`. -/
def isNegLink (m : ℕ) (e : Link4D (2 * m)) : Prop :=
  if e.2 = 0 then m ≤ (e.1 0).val ∧ (e.1 0).val < 2 * m - 1 else m ≤ (e.1 0).val

/-- Crossing links: temporal links across the two cuts `t = m - 1` and `t = 2m - 1`. -/
def isCrossLink (m : ℕ) (e : Link4D (2 * m)) : Prop :=
  e.2 = 0 ∧ ((e.1 0).val = m - 1 ∨ (e.1 0).val = 2 * m - 1)

instance decidablePred_isPosLink (m : ℕ) : DecidablePred (isPosLink m) := fun e => by
  unfold isPosLink; infer_instance

instance decidablePred_isNegLink (m : ℕ) : DecidablePred (isNegLink m) := fun e => by
  unfold isNegLink; infer_instance

instance decidablePred_isCrossLink (m : ℕ) : DecidablePred (isCrossLink m) := fun e => by
  unfold isCrossLink; infer_instance

lemma isPosLink_disjoint_isNegLink (m : ℕ) (e : Link4D (2 * m)) :
    ¬ (isPosLink m e ∧ isNegLink m e) := by
  unfold isPosLink isNegLink
  split_ifs <;> omega

lemma isPosLink_disjoint_isCrossLink (m : ℕ) (e : Link4D (2 * m)) :
    ¬ (isPosLink m e ∧ isCrossLink m e) := by
  rintro ⟨hp, h0, hval⟩
  simp only [isPosLink, h0, ite_true] at hp
  omega

lemma isNegLink_disjoint_isCrossLink (m : ℕ) (e : Link4D (2 * m)) :
    ¬ (isNegLink m e ∧ isCrossLink m e) := by
  rintro ⟨hn, h0, hval⟩
  simp only [isNegLink, h0, ite_true] at hn
  omega

lemma link_partition (m : ℕ) [NeZero m] (e : Link4D (2 * m)) :
    isPosLink m e ∨ isNegLink m e ∨ isCrossLink m e := by
  have hx : (e.1 0).val < 2 * m := ZMod.val_lt (e.1 0)
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases h0 : e.2 = 0
  · simp only [isPosLink, isNegLink, isCrossLink, h0, ite_true, true_and]
    omega
  · simp only [isPosLink, isNegLink, h0, ite_false]
    omega

lemma isPosLink_θLink_iff (m : ℕ) [NeZero m] (e : Link4D (2 * m)) :
    isPosLink m (θLink m e) ↔ isNegLink m e := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : (e.1 0).val < 2 * m := ZMod.val_lt (e.1 0)
  by_cases h0 : e.2 = 0
  · simp only [isPosLink, isNegLink, θLink, h0, ite_true]
    rw [θSite_val_zero]
    by_cases hlast : (e.1 0).val = 2 * m - 1
    · rw [shiftSite_val_zero_of_eq_last m e.1 hlast]; omega
    · rw [shiftSite_val_zero_of_lt m e.1 (by omega)]; omega
  · simp only [isPosLink, isNegLink, θLink, h0, ite_false]
    rw [θSite_val_zero]; omega

lemma isNegLink_θLink_iff (m : ℕ) [NeZero m] (e : Link4D (2 * m)) :
    isNegLink m (θLink m e) ↔ isPosLink m e := by
  rw [← isPosLink_θLink_iff m (θLink m e), θLink_involutive]

lemma θLink_eq_self_of_isCrossLink (m : ℕ) [NeZero m] (e : Link4D (2 * m))
    (he : isCrossLink m e) :
    θLink m e = e := by
  rcases e with ⟨x, μ⟩
  rcases he with ⟨rfl, hval⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : (x 0).val < 2 * m := ZMod.val_lt (x 0)
  simp only [θLink, ite_true]
  congr 1
  funext ν
  by_cases hν : ν = 0
  · subst hν
    apply ZMod.val_injective
    rw [θSite_val_zero]
    rcases hval with h1 | h2
    · rw [shiftSite_val_zero_of_lt m x (by rw [h1]; omega), h1]; omega
    · rw [shiftSite_val_zero_of_eq_last m x h2, h2]; omega
  · simp [θSite, shiftSite, hν]

/-- Positive-time plaquettes: spatial plaquettes with `t < m` and temporal plaquettes with `t < m - 1`. -/
def isPosPlaq (m : ℕ) (p : Plaq4D (2 * m)) : Prop :=
  if p.2.1.1 = 0 then (p.1 0).val < m - 1 else (p.1 0).val < m

/-- Negative-time plaquettes: spatial plaquettes with `m ≤ t` and temporal plaquettes with `m ≤ t < 2m - 1`. -/
def isNegPlaq (m : ℕ) (p : Plaq4D (2 * m)) : Prop :=
  if p.2.1.1 = 0 then m ≤ (p.1 0).val ∧ (p.1 0).val < 2 * m - 1 else m ≤ (p.1 0).val

/-- Cut-1 crossing plaquettes: temporal plaquettes at `t = m - 1`. -/
def isCut1Plaq (m : ℕ) (p : Plaq4D (2 * m)) : Prop :=
  p.2.1.1 = 0 ∧ (p.1 0).val = m - 1

/-- Cut-2 crossing plaquettes: temporal plaquettes at `t = 2m - 1`. -/
def isCut2Plaq (m : ℕ) (p : Plaq4D (2 * m)) : Prop :=
  p.2.1.1 = 0 ∧ (p.1 0).val = 2 * m - 1

/-- All crossing plaquettes (across both half-lattice cuts). -/
def isCrossPlaq (m : ℕ) (p : Plaq4D (2 * m)) : Prop :=
  isCut1Plaq m p ∨ isCut2Plaq m p

instance decidablePred_isPosPlaq (m : ℕ) : DecidablePred (isPosPlaq m) := fun p => by
  unfold isPosPlaq; infer_instance

instance decidablePred_isNegPlaq (m : ℕ) : DecidablePred (isNegPlaq m) := fun p => by
  unfold isNegPlaq; infer_instance

instance decidablePred_isCut1Plaq (m : ℕ) : DecidablePred (isCut1Plaq m) := fun p => by
  unfold isCut1Plaq; infer_instance

instance decidablePred_isCut2Plaq (m : ℕ) : DecidablePred (isCut2Plaq m) := fun p => by
  unfold isCut2Plaq; infer_instance

instance decidablePred_isCrossPlaq (m : ℕ) : DecidablePred (isCrossPlaq m) := fun p => by
  unfold isCrossPlaq; infer_instance

/-- Plaquette reflection `θPlaq m`. -/
def θPlaq (m : ℕ) (p : Plaq4D (2 * m)) : Plaq4D (2 * m) :=
  if p.2.1.1 = 0 then (θSite m (shiftSite (2 * m) p.1 0), p.2)
  else (θSite m p.1, p.2)

lemma θPlaq_involutive (m : ℕ) (p : Plaq4D (2 * m)) :
    θPlaq m (θPlaq m p) = p := by
  rcases p with ⟨x, d⟩
  by_cases h0 : d.1.1 = 0
  · simp only [θPlaq, h0, ite_true]
    congr 1
    exact θSite_shift_zero_shift_zero m x
  · simp only [θPlaq, h0, ite_false]
    congr 1
    exact θSite_involutive m x

lemma isPosPlaq_θPlaq_iff (m : ℕ) [NeZero m] (p : Plaq4D (2 * m)) :
    isPosPlaq m (θPlaq m p) ↔ isNegPlaq m p := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : (p.1 0).val < 2 * m := ZMod.val_lt (p.1 0)
  by_cases h0 : p.2.1.1 = 0
  · simp only [isPosPlaq, isNegPlaq, θPlaq, h0, ite_true]
    rw [θSite_val_zero]
    by_cases hlast : (p.1 0).val = 2 * m - 1
    · rw [shiftSite_val_zero_of_eq_last m p.1 hlast]; omega
    · rw [shiftSite_val_zero_of_lt m p.1 (by omega)]; omega
  · simp only [isPosPlaq, isNegPlaq, θPlaq, h0, ite_false]
    rw [θSite_val_zero]; omega

lemma isNegPlaq_θPlaq_iff (m : ℕ) [NeZero m] (p : Plaq4D (2 * m)) :
    isNegPlaq m (θPlaq m p) ↔ isPosPlaq m p := by
  rw [← isPosPlaq_θPlaq_iff m (θPlaq m p), θPlaq_involutive]

lemma isPosPlaq_disjoint_isNegPlaq (m : ℕ) (p : Plaq4D (2 * m)) :
    ¬ (isPosPlaq m p ∧ isNegPlaq m p) := by
  unfold isPosPlaq isNegPlaq
  split_ifs <;> omega

lemma isPosPlaq_disjoint_isCrossPlaq (m : ℕ) (p : Plaq4D (2 * m)) :
    ¬ (isPosPlaq m p ∧ isCrossPlaq m p) := by
  rintro ⟨hp, ⟨h0, hval⟩ | ⟨h0, hval⟩⟩ <;>
    (simp only [isPosPlaq, h0, ite_true] at hp; omega)

lemma isNegPlaq_disjoint_isCrossPlaq (m : ℕ) (p : Plaq4D (2 * m)) :
    ¬ (isNegPlaq m p ∧ isCrossPlaq m p) := by
  rintro ⟨hn, ⟨h0, hval⟩ | ⟨h0, hval⟩⟩ <;>
    (simp only [isNegPlaq, h0, ite_true] at hn; omega)

lemma isCut1Plaq_disjoint_isCut2Plaq (m : ℕ) [NeZero m] (p : Plaq4D (2 * m)) :
    ¬ (isCut1Plaq m p ∧ isCut2Plaq m p) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  omega

lemma plaq_partition (m : ℕ) [NeZero m] (p : Plaq4D (2 * m)) :
    isPosPlaq m p ∨ isNegPlaq m p ∨ isCrossPlaq m p := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : (p.1 0).val < 2 * m := ZMod.val_lt (p.1 0)
  by_cases h0 : p.2.1.1 = 0
  · simp only [isPosPlaq, isNegPlaq, isCrossPlaq, isCut1Plaq, isCut2Plaq, h0, ite_true, true_and]
    omega
  · simp only [isPosPlaq, isNegPlaq, h0, ite_false]
    omega

private lemma plaqDir_snd_ne_zero (d : PlaqDir) : d.1.2 ≠ 0 := by
  intro h
  have hlt : d.1.1 < d.1.2 := d.2
  rw [h] at hlt
  exact absurd hlt (Fin.not_lt_zero _)

/-- Reflection invariance of the individual plaquette trace. -/
lemma plaqTrace_plaqHolonomy_θConfig {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ)
    (U : Config4D (2 * m) R.Carrier) (p : Plaq4D (2 * m)) :
    R.plaqTrace (plaqHolonomy (2 * m) (θConfig m U) p) =
      R.plaqTrace (plaqHolonomy (2 * m) U (θPlaq m p)) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hν0 : ν ≠ 0 := plaqDir_snd_ne_zero ⟨(μ, ν), hμν⟩
  by_cases hμ0 : μ = 0
  · subst hμ0
    let y : Site4D (2 * m) := θSite m (shiftSite (2 * m) x 0)
    have hy1 : shiftSite (2 * m) y 0 = θSite m x :=
      shiftSite_zero_θSite_shiftSite_zero m x
    have hy2 : θSite m (shiftSite (2 * m) (shiftSite (2 * m) x ν) 0) =
        shiftSite (2 * m) y ν :=
      θSite_shift_zero_spatial_comm m x hν0
    have hθp : θPlaq m (x, ⟨(0, ν), hμν⟩) = (y, ⟨(0, ν), hμν⟩) := by
      simp [θPlaq, y]
    rw [hθp]
    have hhol : plaqHolonomy (2 * m) (θConfig m U) (x, ⟨(0, ν), hμν⟩) =
        (U (y, 0))⁻¹ * (plaqHolonomy (2 * m) U (y, ⟨(0, ν), hμν⟩))⁻¹ * ((U (y, 0))⁻¹)⁻¹ := by
      simp only [plaqHolonomy, θConfig, θLink, ite_true, hν0, ite_false,
        inv_inv, mul_inv_rev, hy1, hy2, y]
      group
    rw [hhol, R.plaqTrace_conj, R.plaqTrace_inv]
  · have hθp : θPlaq m (x, ⟨(μ, ν), hμν⟩) = (θSite m x, ⟨(μ, ν), hμν⟩) := by
      simp [θPlaq, hμ0]
    rw [hθp]
    congr 1
    simp only [plaqHolonomy, θConfig, θLink, hμ0, hν0, ite_false,
      θSite_shift_spatial m x hμ0, θSite_shift_spatial m x hν0]

/-- Positive-time half-lattice Wilson action `S_pos`. -/
noncomputable def S_pos {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)]
    (β : ℝ) (U : Config4D (2 * m) R.Carrier) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (isPosPlaq m),
    (1 - R.plaqTrace (plaqHolonomy (2 * m) U p))

/-- Crossing Wilson action `S_cross` (temporal plaquettes across both cuts). -/
noncomputable def S_cross {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)]
    (β : ℝ) (U : Config4D (2 * m) R.Carrier) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (isCrossPlaq m),
    (1 - R.plaqTrace (plaqHolonomy (2 * m) U p))

/-- Every plaquette in `posPlaq` depends solely on positive-time links. -/
lemma plaqHolonomy_congr_of_isPosPlaq {Carrier : Type*} [Group Carrier]
    (m : ℕ) [NeZero m] {U V : Config4D (2 * m) Carrier}
    (hUV : ∀ e : Link4D (2 * m), isPosLink m e → U e = V e)
    {p : Plaq4D (2 * m)} (hp : isPosPlaq m p) :
    plaqHolonomy (2 * m) U p = plaqHolonomy (2 * m) V p := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hν0 : ν ≠ 0 := plaqDir_snd_ne_zero ⟨(μ, ν), hμν⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hμ0 : μ = 0
  · subst hμ0
    simp only [isPosPlaq, ite_true] at hp
    have hxlt : (x 0).val < 2 * m - 1 := by omega
    have h1 : isPosLink m (x, 0) := by simp [isPosLink]; exact hp
    have h2 : isPosLink m (shiftSite (2 * m) x 0, ν) := by
      simp only [isPosLink, hν0, ite_false]
      rw [shiftSite_val_zero_of_lt m x hxlt]; omega
    have h3 : isPosLink m (shiftSite (2 * m) x ν, 0) := by
      simp only [isPosLink, ite_true]
      rw [shiftSite_zero_spatial_eq m x hν0]; exact hp
    have h4 : isPosLink m (x, ν) := by
      simp only [isPosLink, hν0, ite_false]; omega
    change U (x, 0) * U (shiftSite (2 * m) x 0, ν) * (U (shiftSite (2 * m) x ν, 0))⁻¹ *
        (U (x, ν))⁻¹ =
      V (x, 0) * V (shiftSite (2 * m) x 0, ν) * (V (shiftSite (2 * m) x ν, 0))⁻¹ *
        (V (x, ν))⁻¹
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
  · simp only [isPosPlaq, hμ0, ite_false] at hp
    have h1 : isPosLink m (x, μ) := by simp [isPosLink, hμ0]; exact hp
    have h2 : isPosLink m (shiftSite (2 * m) x μ, ν) := by
      simp only [isPosLink, hν0, ite_false]
      rw [shiftSite_zero_spatial_eq m x hμ0]; exact hp
    have h3 : isPosLink m (shiftSite (2 * m) x ν, μ) := by
      simp only [isPosLink, hμ0, ite_false]
      rw [shiftSite_zero_spatial_eq m x hν0]; exact hp
    have h4 : isPosLink m (x, ν) := by simp [isPosLink, hν0]; exact hp
    change U (x, μ) * U (shiftSite (2 * m) x μ, ν) * (U (shiftSite (2 * m) x ν, μ))⁻¹ *
        (U (x, ν))⁻¹ =
      V (x, μ) * V (shiftSite (2 * m) x μ, ν) * (V (shiftSite (2 * m) x ν, μ))⁻¹ *
        (V (x, ν))⁻¹
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

/-- **Theorem 1 (Half-Lattice Time Reflection & Unconditional Three-Way Wilson Action Split):**
On every 4D periodic torus of even temporal extent `L = 2 * m` (`m ≥ 1`):
1. `θSite m` is a fixed-point-free involution (`θSite m (θSite m x) = x`, `θSite m x ≠ x`),
2. `θConfig m` is an involution reversing temporal link orientation,
3. `posPlaq`, `negPlaq = θPlaq '' posPlaq`, and `crossPlaq` form a pairwise disjoint partition
   of `Plaq4D (2 * m)`,
4. `wilsonAction4D R (2 * m) β U = S_pos R m β U + S_pos R m β (θConfig m U) + S_cross R m β U`,
5. `S_pos R m β` depends solely on positive-time links. -/
theorem half_lattice_time_reflection_and_three_way_action_split {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero m] [NeZero (2 * m)] (β : ℝ) :
    (∀ x : Site4D (2 * m), θSite m (θSite m x) = x ∧ θSite m x ≠ x) ∧
    (∀ U : Config4D (2 * m) R.Carrier, θConfig m (θConfig m U) = U) ∧
    (∀ p : Plaq4D (2 * m), isPosPlaq m p ∨ isNegPlaq m p ∨ isCrossPlaq m p) ∧
    (Finset.univ.filter (isNegPlaq m) =
      (Finset.univ.filter (isPosPlaq m)).image (θPlaq m)) ∧
    (∀ U : Config4D (2 * m) R.Carrier,
      wilsonAction4D R (2 * m) β U =
        S_pos R m β U + S_pos R m β (θConfig m U) + S_cross R m β U) ∧
    (∀ U V : Config4D (2 * m) R.Carrier,
      (∀ e : Link4D (2 * m), isPosLink m e → U e = V e) →
      S_pos R m β U = S_pos R m β V) := by
  have hneg_eq : Finset.univ.filter (isNegPlaq m) =
      (Finset.univ.filter (isPosPlaq m)).image (θPlaq m) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      exact ⟨θPlaq m p, (isPosPlaq_θPlaq_iff m p).mpr hp, θPlaq_involutive m p⟩
    · rintro ⟨q, hq, rfl⟩
      exact (isNegPlaq_θPlaq_iff m q).mpr hq
  refine ⟨fun x => ⟨θSite_involutive m x, θSite_no_fixed_points m x⟩,
          θConfig_involutive m,
          plaq_partition m,
          hneg_eq, ?_, ?_⟩
  · intro U
    let f : Plaq4D (2 * m) → ℝ := fun p => 1 - R.plaqTrace (plaqHolonomy (2 * m) U p)
    let sPos := Finset.univ.filter (isPosPlaq m)
    let sNeg := Finset.univ.filter (isNegPlaq m)
    let sCross := Finset.univ.filter (isCrossPlaq m)
    have hdisj_pn : Disjoint sPos sNeg :=
      Finset.disjoint_filter.mpr (fun p _ hp hn => isPosPlaq_disjoint_isNegPlaq m p ⟨hp, hn⟩)
    have hdisj_pc : Disjoint sPos sCross :=
      Finset.disjoint_filter.mpr (fun p _ hp hc => isPosPlaq_disjoint_isCrossPlaq m p ⟨hp, hc⟩)
    have hdisj_nc : Disjoint sNeg sCross :=
      Finset.disjoint_filter.mpr (fun p _ hn hc => isNegPlaq_disjoint_isCrossPlaq m p ⟨hn, hc⟩)
    have hunion : (Finset.univ : Finset (Plaq4D (2 * m))) = (sPos ∪ sNeg) ∪ sCross := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        sPos, sNeg, sCross]
      rcases plaq_partition m p with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hneg_sum : ∑ p ∈ sNeg, f p =
        ∑ p ∈ sPos, (1 - R.plaqTrace (plaqHolonomy (2 * m) (θConfig m U) p)) := by
      change ∑ p ∈ Finset.univ.filter (isNegPlaq m), f p = _
      rw [hneg_eq, Finset.sum_image (fun a _ b _ hab => by
        have := congrArg (θPlaq m) hab
        simpa [θPlaq_involutive] using this)]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [f, plaqTrace_plaqHolonomy_θConfig]
    have hsplit : ∑ p : Plaq4D (2 * m), f p =
        (∑ p ∈ sPos, f p) +
        (∑ p ∈ sPos, (1 - R.plaqTrace (plaqHolonomy (2 * m) (θConfig m U) p))) +
        (∑ p ∈ sCross, f p) := by
      have h1 : (∑ p : Plaq4D (2 * m), f p) = ∑ p ∈ (sPos ∪ sNeg) ∪ sCross, f p := by
        rw [← hunion]
      rw [h1, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_pc, hdisj_nc⟩),
        Finset.sum_union hdisj_pn, hneg_sum]
    unfold wilsonAction4D S_pos S_cross
    change β * ∑ p : Plaq4D (2 * m), f p =
      β * ∑ p ∈ sPos, f p +
      β * ∑ p ∈ sPos, (1 - R.plaqTrace (plaqHolonomy (2 * m) (θConfig m U) p)) +
      β * ∑ p ∈ sCross, f p
    rw [hsplit]
    ring
  · intro U V hUV
    unfold S_pos
    congr 1
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' : isPosPlaq m p := (Finset.mem_filter.mp hp).2
    rw [plaqHolonomy_congr_of_isPosPlaq m hUV hp']

/-! ## Section 2: Finite-Rank Positive-Definite Kernels & Haar Invariance Helpers -/

/-- Exact finite-channel continuous positive-definite factorization of a class-function trace. -/
def IsPosDefTrace {G : Type*} [Group G] [TopologicalSpace G] (tr : G → ℝ) : Prop :=
  ∃ (M : ℕ) (φ : Fin M → G → ℝ),
    (∀ r : Fin M, Continuous (φ r)) ∧
    ∀ a b : G, tr (a * b⁻¹) = ∑ r : Fin M, φ r a * φ r b

/-- Continuous finite-rank positive-definite kernel `K(x, y) = ∑ r, φ r x * φ r y`. -/
def IsFinRankPD {α : Type*} [TopologicalSpace α] (K : α → α → ℝ) : Prop :=
  ∃ (M : ℕ) (φ : Fin M → α → ℝ),
    (∀ r : Fin M, Continuous (φ r)) ∧
    ∀ x y : α, K x y = ∑ r : Fin M, φ r x * φ r y

namespace IsFinRankPD

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

lemma const_one : IsFinRankPD (fun _ _ : α => (1 : ℝ)) :=
  ⟨1, fun _ _ => 1, fun _ => continuous_const, fun _ _ => by simp⟩

lemma zero : IsFinRankPD (fun _ _ : α => (0 : ℝ)) :=
  ⟨0, fun r => r.elim0, fun r => r.elim0, fun _ _ => by simp⟩

lemma smul_nonneg {K : α → α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hK : IsFinRankPD K) :
    IsFinRankPD (fun x y => c * K x y) := by
  rcases hK with ⟨M, φ, hcont, hK⟩
  refine ⟨M, fun r x => Real.sqrt c * φ r x,
          fun r => continuous_const.mul (hcont r), fun x y => ?_⟩
  dsimp only
  rw [hK x y, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  calc c * (φ r x * φ r y)
      = (Real.sqrt c * Real.sqrt c) * (φ r x * φ r y) := by rw [hsq]
    _ = (Real.sqrt c * φ r x) * (Real.sqrt c * φ r y) := by ring

lemma add {K₁ K₂ : α → α → ℝ} (h₁ : IsFinRankPD K₁) (h₂ : IsFinRankPD K₂) :
    IsFinRankPD (fun x y => K₁ x y + K₂ x y) := by
  rcases h₁ with ⟨M₁, φ₁, hc₁, h₁⟩
  rcases h₂ with ⟨M₂, φ₂, hc₂, h₂⟩
  let e : Fin M₁ ⊕ Fin M₂ ≃ Fin (M₁ + M₂) := finSumFinEquiv
  let φ : Fin (M₁ + M₂) → α → ℝ := fun r =>
    match e.symm r with
    | Sum.inl i => φ₁ i
    | Sum.inr j => φ₂ j
  refine ⟨M₁ + M₂, φ, ?_, fun x y => ?_⟩
  · intro r
    dsimp only [φ]
    cases e.symm r with
    | inl i => exact hc₁ i
    | inr j => exact hc₂ j
  · dsimp only
    rw [h₁ x y, h₂ x y]
    have hsum : ∑ r : Fin (M₁ + M₂), φ r x * φ r y =
        ∑ s : Fin M₁ ⊕ Fin M₂, φ (e s) x * φ (e s) y :=
      (Equiv.sum_comp e (fun r => φ r x * φ r y)).symm
    rw [hsum, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl (fun i _ => ?_) <;> simp [φ]

/-- Schur (pointwise) product closure of finite-rank positive-definite kernels. -/
lemma mul {K₁ K₂ : α → α → ℝ} (h₁ : IsFinRankPD K₁) (h₂ : IsFinRankPD K₂) :
    IsFinRankPD (fun x y => K₁ x y * K₂ x y) := by
  rcases h₁ with ⟨M₁, φ₁, hc₁, h₁⟩
  rcases h₂ with ⟨M₂, φ₂, hc₂, h₂⟩
  let e : Fin M₁ × Fin M₂ ≃ Fin (M₁ * M₂) := finProdFinEquiv
  let φ : Fin (M₁ * M₂) → α → ℝ := fun r x =>
    φ₁ (e.symm r).1 x * φ₂ (e.symm r).2 x
  refine ⟨M₁ * M₂, φ, fun r => (hc₁ _).mul (hc₂ _), fun x y => ?_⟩
  dsimp only
  rw [h₁ x y, h₂ x y, Finset.sum_mul_sum]
  have hsum : ∑ r : Fin (M₁ * M₂), φ r x * φ r y =
      ∑ p : Fin M₁ × Fin M₂, φ (e p) x * φ (e p) y :=
    (Equiv.sum_comp e (fun r => φ r x * φ r y)).symm
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [φ, Equiv.symm_apply_apply]
  ring

lemma pow {K : α → α → ℝ} (hK : IsFinRankPD K) :
    ∀ n : ℕ, IsFinRankPD (fun x y => (K x y) ^ n)
  | 0 => by simpa using (const_one (α := α))
  | n + 1 => by
      have := (pow hK n).mul hK
      simpa [pow_succ] using this

lemma sum {ι : Type*} (s : Finset ι) {K : ι → α → α → ℝ}
    (hK : ∀ i ∈ s, IsFinRankPD (K i)) :
    IsFinRankPD (fun x y => ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (α := α))
  | @insert a s' ha ih =>
      have h1 := hK a (Finset.mem_insert_self a s')
      have h2 := ih (fun i hi => hK i (Finset.mem_insert_of_mem hi))
      have heq : (fun x y => ∑ i ∈ insert a s', K i x y) =
          (fun x y => K a x y + ∑ i ∈ s', K i x y) := by
        funext x y; exact Finset.sum_insert ha
      rw [heq]
      exact h1.add h2

lemma exp_partial_sum {K : α → α → ℝ} (hK : IsFinRankPD K) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    IsFinRankPD (fun x y => ∑ n ∈ Finset.range N, (β * K x y) ^ n / (n.factorial : ℝ)) := by
  refine sum (Finset.range N) (fun n _ => ?_)
  have hc : 0 ≤ β ^ n / (n.factorial : ℝ) :=
    div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _)
  have h := (hK.pow n).smul_nonneg hc
  have heq : (fun x y => (β ^ n / (n.factorial : ℝ)) * (K x y) ^ n) =
      (fun x y => (β * K x y) ^ n / (n.factorial : ℝ)) := by
    funext x y
    rw [mul_pow]
    ring
  rwa [heq] at h

lemma comp {K : α → α → ℝ} (hK : IsFinRankPD K) {f : β → α} (hf : Continuous f) :
    IsFinRankPD (fun x y => K (f x) (f y)) := by
  rcases hK with ⟨M, φ, hcont, hK⟩
  exact ⟨M, fun r x => φ r (f x), fun r => (hcont r).comp hf, fun x y => hK (f x) (f y)⟩

lemma continuous {K : α → α → ℝ} (hK : IsFinRankPD K) :
    Continuous (fun p : α × α => K p.1 p.2) := by
  rcases hK with ⟨M, φ, hcont, hK⟩
  have heq : (fun p : α × α => K p.1 p.2) =
      (fun p : α × α => ∑ r : Fin M, φ r p.1 * φ r p.2) := by
    funext p; exact hK p.1 p.2
  rw [heq]
  exact continuous_sum' Finset.univ (fun r _ =>
    ((hcont r).comp continuous_fst).mul ((hcont r).comp continuous_snd))

/-- Symmetrized double-Haar averaging preserves continuous finite-rank PD kernels. -/
lemma haar_avg {H : Type*} [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [BorelSpace H] (ν : Measure H) [IsProbabilityMeasure ν]
    [FirstCountableTopology α]
    {act : H → α → α} (hact : Continuous (fun p : H × α => act p.1 p.2))
    {K : α → α → ℝ} [CompactSpace α] (hK : IsFinRankPD K) :
    IsFinRankPD (fun x y => ∫ h, ∫ g, K (act g y) (act h x) ∂ν ∂ν) := by
  rcases hK with ⟨M, φ, hcont, hK⟩
  let Φ : Fin M → α → ℝ := fun r x => ∫ g, φ r (act g x) ∂ν
  have hΦ_cont : ∀ r : Fin M, Continuous (Φ r) := by
    intro r
    have hcomp : Continuous (fun p : α × H => φ r (act p.2 p.1)) :=
      (hcont r).comp (hact.comp (continuous_snd.prodMk continuous_fst))
    obtain ⟨C, hC⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (α × H))).exists_bound_of_continuousOn
        hcomp.continuousOn
    refine MeasureTheory.continuous_of_dominated (bound := fun _ : H => C) ?_ ?_ ?_ ?_
    · intro x
      exact (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro x
      exact Filter.Eventually.of_forall (fun g => hC (x, g) (Set.mem_univ _))
    · exact integrable_const C
    · exact Filter.Eventually.of_forall (fun g =>
        hcomp.comp (continuous_id.prodMk continuous_const))
  refine ⟨M, Φ, hΦ_cont, fun x y => ?_⟩
  have hinner_int : ∀ (r : Fin M) (h : H),
      Integrable (fun g : H => φ r (act g y) * φ r (act h x)) ν := fun r h =>
    (((hcont r).comp (hact.comp (continuous_id.prodMk continuous_const))).mul continuous_const
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinner : ∀ h : H,
      (∫ g, K (act g y) (act h x) ∂ν) = ∑ r : Fin M, Φ r y * φ r (act h x) := by
    intro h
    calc (∫ g, K (act g y) (act h x) ∂ν)
        = ∫ g, ∑ r : Fin M, φ r (act g y) * φ r (act h x) ∂ν := by
            congr 1; funext g; exact hK (act g y) (act h x)
      _ = ∑ r : Fin M, ∫ g, φ r (act g y) * φ r (act h x) ∂ν :=
            integral_sum' ν Finset.univ (fun r _ => hinner_int r h)
      _ = ∑ r : Fin M, Φ r y * φ r (act h x) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            exact integral_mul_const _ _
  have houter_int : ∀ r : Fin M,
      Integrable (fun h : H => Φ r y * φ r (act h x)) ν := fun r =>
    (continuous_const.mul ((hcont r).comp (hact.comp (continuous_id.prodMk continuous_const)))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc (∫ h, ∫ g, K (act g y) (act h x) ∂ν ∂ν)
      = ∫ h, ∑ r : Fin M, Φ r y * φ r (act h x) ∂ν := by
          congr 1; funext h; exact hinner h
    _ = ∑ r : Fin M, ∫ h, Φ r y * φ r (act h x) ∂ν :=
          integral_sum' ν Finset.univ (fun r _ => houter_int r)
    _ = ∑ r : Fin M, Φ r x * Φ r y := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [integral_const_mul]
          ring

/-- Every continuous finite-rank PD kernel defines a nonnegative quadratic form under any
probability measure on a compact space for every bounded measurable test function. -/
lemma integral_nonneg [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {K : α → α → ℝ} (hK : IsFinRankPD K)
    {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    {C : ℝ} (hf_bound : ∀ x : α, |f x| ≤ C) :
    0 ≤ ∫ x, ∫ y, f x * f y * K x y ∂μ ∂μ := by
  rcases hK with ⟨M, φ, hcont, hK⟩
  have hφ_int : ∀ r : Fin M, Integrable (fun x : α => f x * φ r x) μ := by
    intro r
    obtain ⟨B, hB⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set α)).exists_bound_of_continuousOn
        (hcont r).continuousOn
    refine (integrable_const (max C 0 * max B 0)).mono'
      (hf_meas.mul (hcont r).aestronglyMeasurable) (Filter.Eventually.of_forall (fun x => ?_))
    rw [norm_mul, Real.norm_eq_abs]
    have h1 : |f x| ≤ max C 0 := (hf_bound x).trans (le_max_left _ _)
    have h2 : ‖φ r x‖ ≤ max B 0 := (hB x (Set.mem_univ _)).trans (le_max_left _ _)
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
  have hinner : ∀ x : α,
      (∫ y, f x * f y * K x y ∂μ) =
        ∑ r : Fin M, (f x * φ r x) * (∫ y, f y * φ r y ∂μ) := by
    intro x
    calc (∫ y, f x * f y * K x y ∂μ)
        = ∫ y, ∑ r : Fin M, (f x * φ r x) * (f y * φ r y) ∂μ := by
            congr 1; funext y
            rw [hK x y, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => by ring)
      _ = ∑ r : Fin M, ∫ y, (f x * φ r x) * (f y * φ r y) ∂μ :=
            integral_sum' μ Finset.univ (fun r _ => (hφ_int r).const_mul _)
      _ = ∑ r : Fin M, (f x * φ r x) * (∫ y, f y * φ r y ∂μ) := by
            refine Finset.sum_congr rfl (fun r _ => integral_const_mul _ _)
  calc (0 : ℝ)
      ≤ ∑ r : Fin M, (∫ x, f x * φ r x ∂μ) ^ 2 :=
          Finset.sum_nonneg (fun r _ => sq_nonneg _)
    _ = ∑ r : Fin M, (∫ x, f x * φ r x ∂μ) * (∫ y, f y * φ r y ∂μ) := by
          refine Finset.sum_congr rfl (fun r _ => by ring)
    _ = ∑ r : Fin M, ∫ x, (f x * φ r x) * (∫ y, f y * φ r y ∂μ) ∂μ := by
          refine Finset.sum_congr rfl (fun r _ => (integral_mul_const _ _).symm)
    _ = ∫ x, ∑ r : Fin M, (f x * φ r x) * (∫ y, f y * φ r y ∂μ) ∂μ :=
          (integral_sum' μ Finset.univ (fun r _ => (hφ_int r).mul_const _)).symm
    _ = ∫ x, ∫ y, f x * f y * K x y ∂μ ∂μ := by
          congr 1; funext x; exact (hinner x).symm

end IsFinRankPD

/-- Right-invariance of the normalized Haar probability measure on a compact group. -/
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

/-- Inversion-invariance of the normalized Haar probability measure on a compact group. -/
lemma isInvInvariant_haarProb {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) :
    R.haarProb.IsInvInvariant := by
  have : R.haarProb.IsMulRightInvariant := isMulRightInvariant_haarProb R
  refine ⟨?_⟩
  let ν := Measure.map Inv.inv R.haarProb
  have hmeas : Measurable (Inv.inv : R.Carrier → R.Carrier) :=
    continuous_inv.measurable
  have hleft : ν.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    change Measure.map (h * ·) (Measure.map Inv.inv R.haarProb) =
      Measure.map Inv.inv R.haarProb
    rw [Measure.map_map (continuous_const_mul h).measurable hmeas]
    have hcomp : ((h * ·) ∘ Inv.inv) = (Inv.inv ∘ (· * h⁻¹)) := by
      funext x; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map hmeas (continuous_mul_const h⁻¹).measurable]
    rw [map_mul_right_eq_self]
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (Measure.map Inv.inv R.haarProb) Set.univ < ⊤
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    exact ENNReal.one_lt_top
  have huniq := Measure.haarMeasure_unique ν (⊤ : PositiveCompacts R.Carrier)
  have hval : ν (⊤ : PositiveCompacts R.Carrier) = 1 := by
    change (Measure.map Inv.inv R.haarProb) Set.univ = 1
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [hval, one_smul] at huniq
  exact huniq

/-- Left-translation invariance of a finite product Haar measure (as a `MeasurableEquiv`). -/
noncomputable def piMulLeftEquiv {ι : Type*} [Fintype ι] {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (h : ι → R.Carrier) :
    (ι → R.Carrier) ≃ᵐ (ι → R.Carrier) where
  toFun g i := h i * g i
  invFun g i := (h i)⁻¹ * g i
  left_inv g := by funext i; simp
  right_inv g := by funext i; simp
  measurable_toFun := Measurable.of_eval (fun i =>
    (continuous_const_mul (h i)).measurable.comp (measurable_pi_apply i))
  measurable_invFun := Measurable.of_eval (fun i =>
    (continuous_const_mul (h i)⁻¹).measurable.comp (measurable_pi_apply i))

lemma measurePreserving_piMulLeftEquiv {ι : Type*} [Fintype ι] {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (h : ι → R.Carrier) :
    MeasurePreserving (piMulLeftEquiv R h)
      (Measure.pi fun _ : ι => R.haarProb)
      (Measure.pi fun _ : ι => R.haarProb) := by
  refine ⟨(piMulLeftEquiv R h).measurable, ?_⟩
  change Measure.map (fun g i => h i * g i) (Measure.pi fun _ : ι => R.haarProb) = _
  rw [Measure.pi_map_pi (fun i => (continuous_const_mul (h i)).measurable.aemeasurable)]
  congr 1; funext i
  exact map_mul_left_eq_self R.haarProb (h i)

/-- Inversion invariance of a finite product Haar measure (as a `MeasurableEquiv`). -/
noncomputable def piInvEquiv {ι : Type*} [Fintype ι] {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) :
    (ι → R.Carrier) ≃ᵐ (ι → R.Carrier) where
  toFun g i := (g i)⁻¹
  invFun g i := (g i)⁻¹
  left_inv g := by funext i; simp
  right_inv g := by funext i; simp
  measurable_toFun := Measurable.of_eval (fun i =>
    continuous_inv.measurable.comp (measurable_pi_apply i))
  measurable_invFun := Measurable.of_eval (fun i =>
    continuous_inv.measurable.comp (measurable_pi_apply i))

lemma measurePreserving_piInvEquiv {ι : Type*} [Fintype ι] {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) :
    MeasurePreserving (piInvEquiv R (ι := ι))
      (Measure.pi fun _ : ι => R.haarProb)
      (Measure.pi fun _ : ι => R.haarProb) := by
  have : R.haarProb.IsInvInvariant := isInvInvariant_haarProb R
  refine ⟨(piInvEquiv R).measurable, ?_⟩
  change Measure.map (fun g i => (g i)⁻¹) (Measure.pi fun _ : ι => R.haarProb) = _
  rw [Measure.pi_map_pi (fun _ => continuous_inv.measurable.aemeasurable)]
  congr 1; funext i
  exact Measure.map_inv_eq_self R.haarProb

/-! ## Section 3: Spatial Slices, Crossing Kernel & Double-Haar Positive Definiteness -/

/-- 3D spatial sites `(ℤ / (2m)ℤ)³`. -/
abbrev SpSite (m : ℕ) := Fin 3 → ZMod (2 * m)

/-- Spatial directions `μ ∈ {1, 2, 3}`. -/
abbrev SpDir := { μ : Fin 4 // μ ≠ 0 }

/-- 3D spatial links `(s, μ)`. -/
abbrev SpLink (m : ℕ) := SpSite m × SpDir

/-- Embed a 3D spatial site `s` at time slice `t : ZMod (2 * m)` into `Site4D (2 * m)`. -/
def embedSite (m : ℕ) (t : ZMod (2 * m)) (s : SpSite m) : Site4D (2 * m) :=
  Fin.cons t s

/-- Project a 4D site to its 3D spatial coordinates. -/
def projSp (m : ℕ) (x : Site4D (2 * m)) : SpSite m :=
  fun i => x i.succ

/-- Spatial nearest-neighbor shift on `SpSite m`. -/
def shiftSp (m : ℕ) (s : SpSite m) (d : SpDir) : SpSite m :=
  projSp m (shiftSite (2 * m) (embedSite m 0 s) d.1)

lemma embedSite_zero (m : ℕ) (t : ZMod (2 * m)) (s : SpSite m) :
    embedSite m t s 0 = t := rfl

lemma projSp_embedSite (m : ℕ) (t : ZMod (2 * m)) (s : SpSite m) :
    projSp m (embedSite m t s) = s := by
  funext i; rfl

lemma embedSite_projSp (m : ℕ) (x : Site4D (2 * m)) :
    embedSite m (x 0) (projSp m x) = x := by
  funext μ
  refine Fin.cases ?_ ?_ μ
  · rfl
  · intro i; rfl

lemma shiftSite_embedSite_spatial (m : ℕ) (t : ZMod (2 * m)) (s : SpSite m) (d : SpDir) :
    shiftSite (2 * m) (embedSite m t s) d.1 = embedSite m t (shiftSp m s d) := by
  funext μ
  refine Fin.cases ?_ ?_ μ
  · simp [shiftSite, embedSite, Ne.symm d.2]
  · intro i
    simp [shiftSite, shiftSp, projSp, embedSite]

lemma θSite_embedSite (m : ℕ) (t : ZMod (2 * m)) (s : SpSite m) :
    θSite m (embedSite m t s) = embedSite m (-t - 1) s := by
  funext μ
  refine Fin.cases ?_ ?_ μ
  · simp [θSite, embedSite]
  · intro i; simp [θSite, embedSite, Fin.succ_ne_zero]

/-- Spatial gauge action `g · a` on a 3D slice link configuration `a : SpLink m → G`. -/
def sliceGaugeAct (m : ℕ) {Carrier : Type*} [Group Carrier]
    (g : SpSite m → Carrier) (a : SpLink m → Carrier) : SpLink m → Carrier :=
  fun e => g e.1 * a e * (g (shiftSp m e.1 e.2))⁻¹

lemma continuous_sliceGaugeAct (m : ℕ) {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) :
    Continuous (fun p : (SpSite m → R.Carrier) × (SpLink m → R.Carrier) =>
      sliceGaugeAct m p.1 p.2) := by
  refine continuous_pi (fun e => ?_)
  unfold sliceGaugeAct
  exact (((continuous_apply e.1).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul
    (((continuous_apply (shiftSp m e.1 e.2)).comp continuous_fst).inv)

/-- Unaveraged slice Boltzmann kernel `E(x, y) = exp(β * ∑_{e ∈ SpLink m} plaqTrace(x e * (y e)⁻¹))`. -/
noncomputable def sliceExpKernel {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] (β : ℝ)
    (x y : SpLink m → R.Carrier) : ℝ :=
  Real.exp (β * ∑ e : SpLink m, R.plaqTrace (x e * (y e)⁻¹))

/-- Single-cut Haar-averaged crossing kernel `K(a, b)`. -/
noncomputable def cutKernel {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] (β : ℝ)
    (a b : SpLink m → R.Carrier) : ℝ :=
  ∫ g : SpSite m → R.Carrier,
    sliceExpKernel R m β (sliceGaugeAct m g b) a
    ∂(Measure.pi fun _ : SpSite m => R.haarProb)

lemma continuous_sliceExpKernel {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] (β : ℝ) :
    Continuous (fun p : (SpLink m → R.Carrier) × (SpLink m → R.Carrier) =>
      sliceExpKernel R m β p.1 p.2) := by
  unfold sliceExpKernel
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_sum' Finset.univ (fun e _ => ?_)))
  exact R.plaqTrace_continuous.comp
    (((continuous_apply e).comp continuous_fst).mul (((continuous_apply e).comp continuous_snd).inv))

lemma sliceExpKernel_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] {β : ℝ} (hβ : 0 ≤ β)
    (x y : SpLink m → R.Carrier) :
    0 ≤ sliceExpKernel R m β x y ∧
    sliceExpKernel R m β x y ≤ Real.exp (β * (Fintype.card (SpLink m) : ℝ)) := by
  refine ⟨le_of_lt (Real.exp_pos _), Real.exp_le_exp.mpr ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hβ
  calc ∑ e : SpLink m, R.plaqTrace (x e * (y e)⁻¹)
      ≤ ∑ _e : SpLink m, (1 : ℝ) :=
          Finset.sum_le_sum (fun e _ => (le_abs_self _).trans (R.plaqTrace_abs_le_one _))
    _ = (Fintype.card (SpLink m) : ℝ) := by simp

/-- Normalized product Haar probability measure on 3D spatial gauge fields `SpSite m → R.Carrier`. -/
noncomputable def spHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] :
    Measure (SpSite m → R.Carrier) :=
  Measure.pi (fun _ : SpSite m => R.haarProb)

instance isProbabilityMeasure_spHaarMeasure {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] :
    IsProbabilityMeasure (spHaarMeasure R m) := by
  unfold spHaarMeasure; infer_instance

/-- **Double-Haar Symmetry of `cutKernel`:**
`K(a, b) = ∫ h, ∫ g, E(g · b, h · a) dg dh`, making `K` manifestly symmetric and
positive-definite in `(a, b)` for **every** `m ≥ 1` (including `m = 1`, `L = 2`!). -/
lemma cutKernel_eq_double_haar {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] (β : ℝ)
    (a b : SpLink m → R.Carrier) :
    cutKernel R m β a b =
      ∫ h : SpSite m → R.Carrier, ∫ g : SpSite m → R.Carrier,
        sliceExpKernel R m β (sliceGaugeAct m g b) (sliceGaugeAct m h a)
        ∂(Measure.pi fun _ : SpSite m => R.haarProb)
        ∂(Measure.pi fun _ : SpSite m => R.haarProb) := by
  change cutKernel R m β a b =
    ∫ h : SpSite m → R.Carrier, ∫ g : SpSite m → R.Carrier,
      sliceExpKernel R m β (sliceGaugeAct m g b) (sliceGaugeAct m h a)
      ∂(spHaarMeasure R m) ∂(spHaarMeasure R m)
  have hinner : ∀ h : SpSite m → R.Carrier,
      (∫ g : SpSite m → R.Carrier,
        sliceExpKernel R m β (sliceGaugeAct m g b) (sliceGaugeAct m h a) ∂(spHaarMeasure R m)) =
      cutKernel R m β a b := by
    intro h
    have hshift : ∀ g : SpSite m → R.Carrier,
        sliceExpKernel R m β (sliceGaugeAct m g b) (sliceGaugeAct m h a) =
        sliceExpKernel R m β (sliceGaugeAct m (fun s => (h s)⁻¹ * g s) b) a := by
      intro g
      unfold sliceExpKernel
      congr 2
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [sliceGaugeAct]
      have heq : (g e.1 * b e * (g (shiftSp m e.1 e.2))⁻¹) *
            (h e.1 * a e * (h (shiftSp m e.1 e.2))⁻¹)⁻¹ =
          h e.1 * ((h e.1)⁻¹ * g e.1 * b e * ((h (shiftSp m e.1 e.2))⁻¹ * g (shiftSp m e.1 e.2))⁻¹ *
            (a e)⁻¹) * (h e.1)⁻¹ := by group
      rw [heq, R.plaqTrace_conj]
    have hmp := measurePreserving_piMulLeftEquiv R (fun s : SpSite m => (h s)⁻¹)
    calc (∫ g, sliceExpKernel R m β (sliceGaugeAct m g b) (sliceGaugeAct m h a) ∂(spHaarMeasure R m))
        = ∫ g, sliceExpKernel R m β (sliceGaugeAct m (piMulLeftEquiv R (fun s => (h s)⁻¹) g) b) a
            ∂(spHaarMeasure R m) :=
            integral_congr_ae (Filter.Eventually.of_forall hshift)
      _ = ∫ g, sliceExpKernel R m β (sliceGaugeAct m g b) a ∂(spHaarMeasure R m) :=
            hmp.integral_comp' (fun g => sliceExpKernel R m β (sliceGaugeAct m g b) a)
      _ = cutKernel R m β a b := rfl
  have hconst : (∫ _h : SpSite m → R.Carrier, cutKernel R m β a b ∂(spHaarMeasure R m)) =
      cutKernel R m β a b := by
    rw [integral_const]
    have hμ1 : (spHaarMeasure R m).real Set.univ = 1 := by
      change (spHaarMeasure R m Set.univ).toReal = 1
      rw [measure_univ, ENNReal.toReal_one]
    rw [hμ1, one_smul]
  rw [← hconst]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun h => (hinner h).symm))

/-- Partial sum term for the exponential series of the slice trace sum. -/
noncomputable def expPartialTerm {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] (β : ℝ) (N : ℕ)
    (x y : SpLink m → R.Carrier) : ℝ :=
  ∑ n ∈ Finset.range N,
    (β * ∑ e : SpLink m, R.plaqTrace (x e * (y e)⁻¹)) ^ n / (n.factorial : ℝ)

lemma continuous_expPartialTerm {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] (β : ℝ) (N : ℕ) :
    Continuous (fun p : (SpLink m → R.Carrier) × (SpLink m → R.Carrier) =>
      expPartialTerm R m β N p.1 p.2) := by
  unfold expPartialTerm
  refine continuous_sum' (Finset.range N) (fun n _ => ?_)
  refine ((continuous_const.mul (continuous_sum' Finset.univ (fun e _ => ?_))).pow n).div_const _
  exact R.plaqTrace_continuous.comp
    (((continuous_apply e).comp continuous_fst).mul (((continuous_apply e).comp continuous_snd).inv))

lemma abs_expPartialTerm_le {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    (x y : SpLink m → R.Carrier) :
    |expPartialTerm R m β N x y| ≤ Real.exp (β * (Fintype.card (SpLink m) : ℝ)) := by
  let B : ℝ := β * (Fintype.card (SpLink m) : ℝ)
  have hB_nn : 0 ≤ B := mul_nonneg hβ (Nat.cast_nonneg _)
  have hQ_abs : |∑ e : SpLink m, R.plaqTrace (x e * (y e)⁻¹)| ≤
      (Fintype.card (SpLink m) : ℝ) := by
    calc |∑ e : SpLink m, R.plaqTrace (x e * (y e)⁻¹)|
        ≤ ∑ e : SpLink m, |R.plaqTrace (x e * (y e)⁻¹)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : SpLink m, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => R.plaqTrace_abs_le_one _)
      _ = (Fintype.card (SpLink m) : ℝ) := by simp
  have hβQ : |β * ∑ e : SpLink m, R.plaqTrace (x e * (y e)⁻¹)| ≤ B := by
    rw [abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hQ_abs hβ
  unfold expPartialTerm
  calc |∑ n ∈ Finset.range N,
          (β * ∑ e : SpLink m, R.plaqTrace (x e * (y e)⁻¹)) ^ n / (n.factorial : ℝ)|
      ≤ ∑ n ∈ Finset.range N,
          |(β * ∑ e : SpLink m, R.plaqTrace (x e * (y e)⁻¹)) ^ n / (n.factorial : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, B ^ n / (n.factorial : ℝ) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          rw [abs_div, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ (n.factorial : ℝ) from Nat.cast_nonneg _)]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hβQ n)
            (Nat.cast_nonneg _)
    _ ≤ Real.exp B := Real.sum_le_exp_of_nonneg hB_nn N

/-- **Uniform partial-sum approximation of `cutKernel` by continuous finite-rank PD kernels.** -/
noncomputable def cutKernelApprox {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] (β : ℝ) (N : ℕ)
    (a b : SpLink m → R.Carrier) : ℝ :=
  ∫ h : SpSite m → R.Carrier, ∫ g : SpSite m → R.Carrier,
    expPartialTerm R m β N (sliceGaugeAct m g b) (sliceGaugeAct m h a)
    ∂(Measure.pi fun _ : SpSite m => R.haarProb)
    ∂(Measure.pi fun _ : SpSite m => R.haarProb)

lemma cutKernelApprox_isFinRankPD {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] {β : ℝ} (hβ : 0 ≤ β)
    (hpd : IsPosDefTrace R.plaqTrace) (N : ℕ) :
    IsFinRankPD (cutKernelApprox R m β N) := by
  rcases hpd with ⟨M, φ, hφ_cont, hφ_eq⟩
  have hQ_pd : IsFinRankPD (fun x y : SpLink m → R.Carrier =>
      ∑ e : SpLink m, R.plaqTrace (x e * (y e)⁻¹)) := by
    refine IsFinRankPD.sum Finset.univ (fun e _ => ?_)
    have h1 : IsFinRankPD (fun a b : R.Carrier => R.plaqTrace (a * b⁻¹)) :=
      ⟨M, φ, hφ_cont, hφ_eq⟩
    exact h1.comp (continuous_apply e)
  have hSN_pd : IsFinRankPD (expPartialTerm R m β N) := hQ_pd.exp_partial_sum hβ N
  exact hSN_pd.haar_avg (Measure.pi fun _ : SpSite m => R.haarProb) (continuous_sliceGaugeAct m R)

lemma continuous_sliceGaugeAct_comp {α : Type*} [TopologicalSpace α] (m : ℕ)
    {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G)
    {fg : α → SpSite m → R.Carrier} {fa : α → SpLink m → R.Carrier}
    (hg : Continuous fg) (ha : Continuous fa) :
    Continuous (fun x => sliceGaugeAct m (fg x) (fa x)) :=
  continuous_pi (fun e =>
    (((continuous_apply e.1).comp hg).mul ((continuous_apply e).comp ha)).mul
      (((continuous_apply (shiftSp m e.1 e.2)).comp hg).inv))

lemma continuous_sliceExpKernel_comp {α : Type*} [TopologicalSpace α]
    {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] (β : ℝ)
    {fx fy : α → SpLink m → R.Carrier} (hx : Continuous fx) (hy : Continuous fy) :
    Continuous (fun t => sliceExpKernel R m β (fx t) (fy t)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_sum' Finset.univ (fun e _ =>
    R.plaqTrace_continuous.comp
      (((continuous_apply e).comp hx).mul (((continuous_apply e).comp hy).inv)))))

lemma continuous_expPartialTerm_comp {α : Type*} [TopologicalSpace α]
    {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)]
    (β : ℝ) (N : ℕ) {fx fy : α → SpLink m → R.Carrier} (hx : Continuous fx) (hy : Continuous fy) :
    Continuous (fun t => expPartialTerm R m β N (fx t) (fy t)) :=
  continuous_sum' (Finset.range N) (fun n _ =>
    ((continuous_const.mul (continuous_sum' Finset.univ (fun e _ =>
      R.plaqTrace_continuous.comp
        (((continuous_apply e).comp hx).mul (((continuous_apply e).comp hy).inv))))).pow n).div_const _)

lemma cutKernelApprox_bound {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) (a b : SpLink m → R.Carrier) :
    |cutKernelApprox R m β N a b| ≤ Real.exp (β * (Fintype.card (SpLink m) : ℝ)) := by
  let B : ℝ := Real.exp (β * (Fintype.card (SpLink m) : ℝ))
  let S : (SpSite m → R.Carrier) → (SpSite m → R.Carrier) → ℝ := fun h g =>
    expPartialTerm R m β N (sliceGaugeAct m g b) (sliceGaugeAct m h a)
  have hS_cont : ∀ h : SpSite m → R.Carrier, Continuous (fun g => S h g) := fun h =>
    continuous_expPartialTerm_comp R m β N
      (continuous_sliceGaugeAct_comp m R continuous_id continuous_const) continuous_const
  have hS_cont_h : ∀ g : SpSite m → R.Carrier, Continuous (fun h => S h g) := fun g =>
    continuous_expPartialTerm_comp R m β N
      continuous_const (continuous_sliceGaugeAct_comp m R continuous_id continuous_const)
  have hS_bound : ∀ h g, ‖S h g‖ ≤ B := fun h g => by
    rw [Real.norm_eq_abs]; exact abs_expPartialTerm_le R m hβ N _ _
  have hμ1 : (spHaarMeasure R m).real Set.univ = 1 := by
    change (spHaarMeasure R m Set.univ).toReal = 1
    rw [measure_univ, ENNReal.toReal_one]
  have hinner_bound : ∀ h : SpSite m → R.Carrier, ‖∫ g, S h g ∂(spHaarMeasure R m)‖ ≤ B := by
    intro h
    have hint_norm : Integrable (fun g => ‖S h g‖) (spHaarMeasure R m) :=
      (integrable_const B).mono' (hS_cont h).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun g => by rw [Real.norm_eq_abs, abs_norm]; exact hS_bound h g))
    calc ‖∫ g, S h g ∂(spHaarMeasure R m)‖
        ≤ ∫ g, ‖S h g‖ ∂(spHaarMeasure R m) := norm_integral_le_integral_norm _
      _ ≤ ∫ _g : SpSite m → R.Carrier, B ∂(spHaarMeasure R m) :=
            integral_mono hint_norm (integrable_const B) (hS_bound h)
      _ = B := by rw [integral_const, hμ1, one_smul]
  have houter_cont : Continuous (fun h : SpSite m → R.Carrier => ∫ g, S h g ∂(spHaarMeasure R m)) :=
    MeasureTheory.continuous_of_dominated (bound := fun _ => B)
      (fun h => (hS_cont h).aestronglyMeasurable)
      (fun h => Filter.Eventually.of_forall (hS_bound h))
      (integrable_const B)
      (Filter.Eventually.of_forall hS_cont_h)
  have hint_outer_norm : Integrable (fun h => ‖∫ g, S h g ∂(spHaarMeasure R m)‖) (spHaarMeasure R m) :=
    (integrable_const B).mono' houter_cont.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun h => by rw [Real.norm_eq_abs, abs_norm]; exact hinner_bound h))
  rw [← Real.norm_eq_abs]
  change ‖∫ h, ∫ g, S h g ∂(spHaarMeasure R m) ∂(spHaarMeasure R m)‖ ≤ B
  calc ‖∫ h, ∫ g, S h g ∂(spHaarMeasure R m) ∂(spHaarMeasure R m)‖
      ≤ ∫ h, ‖∫ g, S h g ∂(spHaarMeasure R m)‖ ∂(spHaarMeasure R m) := norm_integral_le_integral_norm _
    _ ≤ ∫ _h : SpSite m → R.Carrier, B ∂(spHaarMeasure R m) :=
          integral_mono hint_outer_norm (integrable_const B) hinner_bound
    _ = B := by rw [integral_const, hμ1, one_smul]

lemma tendsto_cutKernelApprox {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero (2 * m)] {β : ℝ} (hβ : 0 ≤ β)
    (a b : SpLink m → R.Carrier) :
    Tendsto (fun N => cutKernelApprox R m β N a b) atTop (nhds (cutKernel R m β a b)) := by
  let B : ℝ := Real.exp (β * (Fintype.card (SpLink m) : ℝ))
  let S : ℕ → (SpSite m → R.Carrier) → (SpSite m → R.Carrier) → ℝ := fun N h g =>
    expPartialTerm R m β N (sliceGaugeAct m g b) (sliceGaugeAct m h a)
  have hS_cont : ∀ N h, Continuous (fun g => S N h g) := fun N h =>
    continuous_expPartialTerm_comp R m β N
      (continuous_sliceGaugeAct_comp m R continuous_id continuous_const) continuous_const
  have hS_cont_h : ∀ N g, Continuous (fun h => S N h g) := fun N g =>
    continuous_expPartialTerm_comp R m β N
      continuous_const (continuous_sliceGaugeAct_comp m R continuous_id continuous_const)
  have hS_bound : ∀ N h g, ‖S N h g‖ ≤ B := fun N h g => by
    rw [Real.norm_eq_abs]; exact abs_expPartialTerm_le R m hβ N _ _
  have hμ1 : (spHaarMeasure R m).real Set.univ = 1 := by
    change (spHaarMeasure R m Set.univ).toReal = 1
    rw [measure_univ, ENNReal.toReal_one]
  have hinner_tendsto : ∀ h : SpSite m → R.Carrier,
      Tendsto (fun N => ∫ g, S N h g ∂(spHaarMeasure R m)) atTop
        (nhds (∫ g, sliceExpKernel R m β (sliceGaugeAct m g b) (sliceGaugeAct m h a)
          ∂(spHaarMeasure R m))) := by
    intro h
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun N => (hS_cont N h).aestronglyMeasurable)
      (integrable_const B)
      (fun N => Filter.Eventually.of_forall (hS_bound N h))
      (Filter.Eventually.of_forall (fun g => ?_))
    unfold S expPartialTerm sliceExpKernel
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp
      (β * ∑ e : SpLink m, R.plaqTrace (sliceGaugeAct m g b e * (sliceGaugeAct m h a e)⁻¹))
      ).tendsto_sum_nat
  rw [cutKernel_eq_double_haar]
  change Tendsto (fun N => ∫ h, ∫ g, S N h g ∂(spHaarMeasure R m) ∂(spHaarMeasure R m)) atTop
    (nhds (∫ h, ∫ g, sliceExpKernel R m β (sliceGaugeAct m g b) (sliceGaugeAct m h a)
      ∂(spHaarMeasure R m) ∂(spHaarMeasure R m)))
  refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_
    (Filter.Eventually.of_forall hinner_tendsto)
  · intro N
    exact (MeasureTheory.continuous_of_dominated (bound := fun _ => B)
      (fun h => (hS_cont N h).aestronglyMeasurable)
      (fun h => Filter.Eventually.of_forall (hS_bound N h))
      (integrable_const B)
      (Filter.Eventually.of_forall (hS_cont_h N))).aestronglyMeasurable
  · intro N
    refine Filter.Eventually.of_forall (fun h => ?_)
    have hint_norm : Integrable (fun g => ‖S N h g‖) (spHaarMeasure R m) :=
      (integrable_const B).mono' (hS_cont N h).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun g => by rw [Real.norm_eq_abs, abs_norm]; exact hS_bound N h g))
    calc ‖∫ g, S N h g ∂(spHaarMeasure R m)‖
        ≤ ∫ g, ‖S N h g‖ ∂(spHaarMeasure R m) := norm_integral_le_integral_norm _
      _ ≤ ∫ _g : SpSite m → R.Carrier, B ∂(spHaarMeasure R m) :=
            integral_mono hint_norm (integrable_const B) (hS_bound N h)
      _ = B := by rw [integral_const, hμ1, one_smul]

/-! ## Section 4: Measure-Preserving Configuration Split & Literal Wilson OS-RP -/

/-- Positive-time link subtype. -/
abbrev PosLink (m : ℕ) := { e : Link4D (2 * m) // isPosLink m e }

/-- Reconstruct a full lattice configuration `U : Config4D (2 * m) Carrier` from
`(u, v, g₁, g₂)` representing `(U|_{PosLink}, (θConfig U)|_{PosLink}, g_cut1, g_cut2)`. -/
def assembleConfig (m : ℕ) [NeZero m] {Carrier : Type*} [Group Carrier]
    (u v : PosLink m → Carrier)
    (g₁ g₂ : SpSite m → Carrier) : Config4D (2 * m) Carrier :=
  fun e =>
    if hp : isPosLink m e then u ⟨e, hp⟩
    else if hn : isNegLink m e then
      let q : PosLink m := ⟨θLink m e, (isPosLink_θLink_iff m e).mpr hn⟩
      if e.2 = 0 then (v q)⁻¹ else v q
    else if (e.1 0).val = m - 1 then g₁ (projSp m e.1)
    else g₂ (projSp m e.1)

lemma assembleConfig_pos (m : ℕ) [NeZero m] {Carrier : Type*} [Group Carrier]
    (u v : PosLink m → Carrier) (g₁ g₂ : SpSite m → Carrier)
    (e : Link4D (2 * m)) (he : isPosLink m e) :
    assembleConfig m u v g₁ g₂ e = u ⟨e, he⟩ := by
  simp [assembleConfig, he]

lemma assembleConfig_neg_spatial (m : ℕ) [NeZero m] {Carrier : Type*} [Group Carrier]
    (u v : PosLink m → Carrier) (g₁ g₂ : SpSite m → Carrier)
    (e : Link4D (2 * m)) (hn : isNegLink m e) (hμ : e.2 ≠ 0) :
    assembleConfig m u v g₁ g₂ e =
      v ⟨θLink m e, (isPosLink_θLink_iff m e).mpr hn⟩ := by
  have hp : ¬ isPosLink m e := fun hp => isPosLink_disjoint_isNegLink m e ⟨hp, hn⟩
  simp [assembleConfig, hp, hn, hμ]

lemma assembleConfig_cut1 (m : ℕ) [NeZero m] {Carrier : Type*} [Group Carrier]
    (u v : PosLink m → Carrier) (g₁ g₂ : SpSite m → Carrier)
    (x : Site4D (2 * m)) (hx : (x 0).val = m - 1) :
    assembleConfig m u v g₁ g₂ (x, 0) = g₁ (projSp m x) := by
  have hc : isCrossLink m (x, 0) := ⟨rfl, Or.inl hx⟩
  have hp : ¬ isPosLink m (x, 0) := fun hp => isPosLink_disjoint_isCrossLink m _ ⟨hp, hc⟩
  have hn : ¬ isNegLink m (x, 0) := fun hn => isNegLink_disjoint_isCrossLink m _ ⟨hn, hc⟩
  simp [assembleConfig, hp, hn, hx]

lemma assembleConfig_cut2 (m : ℕ) [NeZero m] {Carrier : Type*} [Group Carrier]
    (u v : PosLink m → Carrier) (g₁ g₂ : SpSite m → Carrier)
    (x : Site4D (2 * m)) (hx : (x 0).val = 2 * m - 1) :
    assembleConfig m u v g₁ g₂ (x, 0) = g₂ (projSp m x) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hc : isCrossLink m (x, 0) := ⟨rfl, Or.inr hx⟩
  have hp : ¬ isPosLink m (x, 0) := fun hp => isPosLink_disjoint_isCrossLink m _ ⟨hp, hc⟩
  have hn : ¬ isNegLink m (x, 0) := fun hn => isNegLink_disjoint_isCrossLink m _ ⟨hn, hc⟩
  have hne : (x 0).val ≠ m - 1 := by omega
  simp [assembleConfig, hp, hn, hne]

lemma θConfig_assembleConfig_pos (m : ℕ) [NeZero m] {Carrier : Type*} [Group Carrier]
    (u v : PosLink m → Carrier) (g₁ g₂ : SpSite m → Carrier)
    (e : Link4D (2 * m)) (he : isPosLink m e) :
    θConfig m (assembleConfig m u v g₁ g₂) e = v ⟨e, he⟩ := by
  have hn : isNegLink m (θLink m e) := (isNegLink_θLink_iff m e).mpr he
  have hp' : ¬ isPosLink m (θLink m e) := fun h => isPosLink_disjoint_isNegLink m _ ⟨h, hn⟩
  by_cases h0 : e.2 = 0
  · have hθ0 : (θLink m e).2 = 0 := by simp [θLink, h0]
    simp only [θConfig, h0, ite_true, assembleConfig, hp', hn, ↓reduceDIte, hθ0, inv_inv]
    congr 1
    exact Subtype.ext (θLink_involutive m e)
  · have hθ0 : (θLink m e).2 ≠ 0 := by simp [θLink, h0]
    simp only [θConfig, h0, ite_false, assembleConfig, hp', hn, ↓reduceDIte, hθ0]
    congr 1
    exact Subtype.ext (θLink_involutive m e)

/-- The canonical measure-preserving equivalence decomposing `Config4D (2 * m) R.Carrier` into
`(u_pos, v_pos_reflected, (g_cut1, g_cut2))`. -/
def splitToConfigMeasEquiv (m : ℕ) [NeZero m] {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) :
    ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
      ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) ≃ᵐ
    Config4D (2 * m) R.Carrier where
  toFun p := assembleConfig m p.1.1 p.1.2 p.2.1 p.2.2
  invFun U :=
    ((fun e => U e.1, fun e => θConfig m U e.1),
     (fun s => U (embedSite m ((m - 1 : ℕ) : ZMod (2 * m)) s, 0),
      fun s => U (embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) s, 0)))
  left_inv p := by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    rcases p with ⟨⟨u, v⟩, ⟨g₁, g₂⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · funext e; exact assembleConfig_pos m u v g₁ g₂ e.1 e.2
      · funext e; exact θConfig_assembleConfig_pos m u v g₁ g₂ e.1 e.2
    · apply Prod.ext
      · funext s
        dsimp only
        have hv : (embedSite m ((m - 1 : ℕ) : ZMod (2 * m)) s 0).val = m - 1 := by
          simp [embedSite, ZMod.val_natCast_of_lt (show m - 1 < 2 * m by omega)]
        rw [assembleConfig_cut1 m u v g₁ g₂ _ hv, projSp_embedSite]
      · funext s
        dsimp only
        have hv : (embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) s 0).val = 2 * m - 1 := by
          simp [embedSite, ZMod.val_natCast_of_lt (show 2 * m - 1 < 2 * m by omega)]
        rw [assembleConfig_cut2 m u v g₁ g₂ _ hv, projSp_embedSite]
  right_inv U := by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    funext e
    by_cases hp : isPosLink m e
    · simp [assembleConfig, hp]
    · by_cases hn : isNegLink m e
      · simp only [assembleConfig, hp, hn, ↓reduceDIte]
        by_cases h0 : e.2 = 0
        · have hθ0 : (θLink m e).2 = 0 := by simp [θLink, h0]
          simp only [h0, ite_true, θConfig, hθ0, inv_inv, θLink_involutive]
        · have hθ0 : (θLink m e).2 ≠ 0 := by simp [θLink, h0]
          simp only [h0, ite_false, θConfig, hθ0, θLink_involutive]
      · have hc : isCrossLink m e := by
          rcases link_partition m e with h | h | h
          · exact absurd h hp
          · exact absurd h hn
          · exact h
        rcases e with ⟨x, μ⟩
        have hx : (x 0).val < 2 * m := ZMod.val_lt (x 0)
        rcases hc with ⟨rfl, h1 | h2⟩
        · have hemb : embedSite m ((m - 1 : ℕ) : ZMod (2 * m)) (projSp m x) = x := by
            rw [← h1, ZMod.natCast_zmod_val, embedSite_projSp]
          simp only [assembleConfig, hp, hn, ↓reduceDIte, h1, ite_true, hemb]
        · have hne : (x 0).val ≠ m - 1 := by
            intro heq
            exact absurd (h2.symm.trans heq) (by omega)
          have hemb : embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) (projSp m x) = x := by
            rw [← h2, ZMod.natCast_zmod_val, embedSite_projSp]
          simp only [assembleConfig, hp, hn, ↓reduceDIte, hne, ite_false, hemb]
  measurable_toFun := Measurable.of_eval (fun e => by
    change Measurable (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
      ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
      assembleConfig m p.1.1 p.1.2 p.2.1 p.2.2 e)
    by_cases hp : isPosLink m e
    · have hfun : (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
          ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
          assembleConfig m p.1.1 p.1.2 p.2.1 p.2.2 e) =
          (fun p => p.1.1 ⟨e, hp⟩) := by funext p; simp [assembleConfig, hp]
      rw [hfun]
      exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    · by_cases hn : isNegLink m e
      · by_cases h0 : e.2 = 0
        · have hfun : (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
              ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
              assembleConfig m p.1.1 p.1.2 p.2.1 p.2.2 e) =
              (Inv.inv ∘ fun p => p.1.2 ⟨θLink m e, (isPosLink_θLink_iff m e).mpr hn⟩) := by
            funext p; simp [assembleConfig, hp, hn, h0]
          rw [hfun]
          exact continuous_inv.measurable.comp
            ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
        · have hfun : (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
              ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
              assembleConfig m p.1.1 p.1.2 p.2.1 p.2.2 e) =
              (fun p => p.1.2 ⟨θLink m e, (isPosLink_θLink_iff m e).mpr hn⟩) := by
            funext p; simp [assembleConfig, hp, hn, h0]
          rw [hfun]
          exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
      · by_cases h1 : (e.1 0).val = m - 1
        · have hfun : (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
              ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
              assembleConfig m p.1.1 p.1.2 p.2.1 p.2.2 e) =
              (fun p => p.2.1 (projSp m e.1)) := by funext p; simp [assembleConfig, hp, hn, h1]
          rw [hfun]
          exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
        · have hfun : (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
              ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
              assembleConfig m p.1.1 p.1.2 p.2.1 p.2.2 e) =
              (fun p => p.2.2 (projSp m e.1)) := by funext p; simp [assembleConfig, hp, hn, h1]
          rw [hfun]
          exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
  measurable_invFun := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_)
    · exact Measurable.of_eval (fun e => measurable_pi_apply e.1)
    · exact Measurable.of_eval (fun e => by
        by_cases h0 : e.1.2 = 0
        · have hfun : (fun U : Config4D (2 * m) R.Carrier => θConfig m U e.1) =
              (Inv.inv ∘ fun U => U (θLink m e.1)) := by funext U; simp [θConfig, h0]
          rw [hfun]; exact continuous_inv.measurable.comp (measurable_pi_apply _)
        · have hfun : (fun U : Config4D (2 * m) R.Carrier => θConfig m U e.1) =
              (fun U => U (θLink m e.1)) := by funext U; simp [θConfig, h0]
          rw [hfun]; exact measurable_pi_apply _)
    · exact Measurable.of_eval (fun s => measurable_pi_apply _)
    · exact Measurable.of_eval (fun s => measurable_pi_apply _)

/-- Exact measure preservation of `splitToConfigMeasEquiv` for the literal product Haar measure
`latticeHaarMeasure R (2 * m)`. -/
lemma measurePreserving_splitToConfigMeasEquiv {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero m] [NeZero (2 * m)] :
    MeasurePreserving (splitToConfigMeasEquiv m R)
      (((Measure.pi fun _ : PosLink m => R.haarProb).prod
        (Measure.pi fun _ : PosLink m => R.haarProb)).prod
       ((Measure.pi fun _ : SpSite m => R.haarProb).prod
        (Measure.pi fun _ : SpSite m => R.haarProb)))
      (latticeHaarMeasure R (2 * m)) := by
  have : R.haarProb.IsInvInvariant := isInvInvariant_haarProb R
  let μ_pos := Measure.pi (fun _ : PosLink m => R.haarProb)
  let μ_sp := Measure.pi (fun _ : SpSite m => R.haarProb)
  let eLink : (PosLink m ⊕ PosLink m) ⊕ (SpSite m ⊕ SpSite m) ≃ Link4D (2 * m) :=
    { toFun := fun
        | Sum.inl (Sum.inl e) => e.1
        | Sum.inl (Sum.inr e) => θLink m e.1
        | Sum.inr (Sum.inl s) => (embedSite m ((m - 1 : ℕ) : ZMod (2 * m)) s, 0)
        | Sum.inr (Sum.inr s) => (embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) s, 0)
      invFun := fun e =>
        if hp : isPosLink m e then Sum.inl (Sum.inl ⟨e, hp⟩)
        else if hn : isNegLink m e then
          Sum.inl (Sum.inr ⟨θLink m e, (isPosLink_θLink_iff m e).mpr hn⟩)
        else if (e.1 0).val = m - 1 then Sum.inr (Sum.inl (projSp m e.1))
        else Sum.inr (Sum.inr (projSp m e.1))
      left_inv := fun s => by
        have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
        match s with
        | Sum.inl (Sum.inl e) => simp [e.2]
        | Sum.inl (Sum.inr e) =>
            have hn : isNegLink m (θLink m e.1) := (isNegLink_θLink_iff m e.1).mpr e.2
            have hp : ¬ isPosLink m (θLink m e.1) :=
              fun h => isPosLink_disjoint_isNegLink m _ ⟨h, hn⟩
            simp [hp, hn, θLink_involutive]
        | Sum.inr (Sum.inl s) =>
            have hv : (embedSite m ((m - 1 : ℕ) : ZMod (2 * m)) s 0).val = m - 1 := by
              simp [embedSite, ZMod.val_natCast_of_lt (show m - 1 < 2 * m by omega)]
            have hc : isCrossLink m (embedSite m ((m - 1 : ℕ) : ZMod (2 * m)) s, 0) :=
              ⟨rfl, Or.inl hv⟩
            have hp : ¬ isPosLink m _ := fun h => isPosLink_disjoint_isCrossLink m _ ⟨h, hc⟩
            have hn : ¬ isNegLink m _ := fun h => isNegLink_disjoint_isCrossLink m _ ⟨h, hc⟩
            simp [hp, hn, hv, projSp_embedSite]
        | Sum.inr (Sum.inr s) =>
            have hv : (embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) s 0).val = 2 * m - 1 := by
              simp [embedSite, ZMod.val_natCast_of_lt (show 2 * m - 1 < 2 * m by omega)]
            have hc : isCrossLink m (embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) s, 0) :=
              ⟨rfl, Or.inr hv⟩
            have hp : ¬ isPosLink m _ := fun h => isPosLink_disjoint_isCrossLink m _ ⟨h, hc⟩
            have hn : ¬ isNegLink m _ := fun h => isNegLink_disjoint_isCrossLink m _ ⟨h, hc⟩
            have hne : (embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) s 0).val ≠ m - 1 := by omega
            simp [hp, hn, hne, projSp_embedSite]
      right_inv := fun e => by
        have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
        by_cases hp : isPosLink m e
        · simp [hp]
        · by_cases hn : isNegLink m e
          · simp [hp, hn, θLink_involutive]
          · have hc : isCrossLink m e := by
              rcases link_partition m e with h | h | h
              · exact absurd h hp
              · exact absurd h hn
              · exact h
            rcases e with ⟨x, μ⟩
            have hx : (x 0).val < 2 * m := ZMod.val_lt (x 0)
            rcases hc with ⟨rfl, h1 | h2⟩
            · have hemb : embedSite m ((m - 1 : ℕ) : ZMod (2 * m)) (projSp m x) = x := by
                rw [← h1, ZMod.natCast_zmod_val, embedSite_projSp]
              simp only [hp, hn, ↓reduceDIte, h1, ite_true, hemb]
            · have hne : (x 0).val ≠ m - 1 := by
                intro heq
                exact absurd (h2.symm.trans heq) (by omega)
              have hemb : embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) (projSp m x) = x := by
                rw [← h2, ZMod.natCast_zmod_val, embedSite_projSp]
              simp only [hp, hn, ↓reduceDIte, hne, ite_false, hemb] }
  let e1 := MeasurableEquiv.sumPiEquivProdPi
    (fun _ : (PosLink m ⊕ PosLink m) ⊕ (SpSite m ⊕ SpSite m) => R.Carrier)
  let e2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : PosLink m ⊕ PosLink m => R.Carrier)
  let e3 := MeasurableEquiv.sumPiEquivProdPi (fun _ : SpSite m ⊕ SpSite m => R.Carrier)
  let eProd := e1.trans (e2.prodCongr e3)
  have hmp1 := measurePreserving_sumPiEquivProdPi
    (fun _ : (PosLink m ⊕ PosLink m) ⊕ (SpSite m ⊕ SpSite m) => R.haarProb)
  have hmp2 := measurePreserving_sumPiEquivProdPi (fun _ : PosLink m ⊕ PosLink m => R.haarProb)
  have hmp3 := measurePreserving_sumPiEquivProdPi (fun _ : SpSite m ⊕ SpSite m => R.haarProb)
  have hmp_prod : MeasurePreserving eProd
      (Measure.pi fun _ : (PosLink m ⊕ PosLink m) ⊕ (SpSite m ⊕ SpSite m) => R.haarProb)
      ((μ_pos.prod μ_pos).prod (μ_sp.prod μ_sp)) :=
    (hmp2.prod hmp3).comp hmp1
  let invTemp : (PosLink m → R.Carrier) → (PosLink m → R.Carrier) :=
    fun v e => if e.1.2 = 0 then (v e)⁻¹ else v e
  have hmp_invTemp : MeasurePreserving invTemp μ_pos μ_pos := by
    refine ⟨Measurable.of_eval (fun e => by
      by_cases h0 : e.1.2 = 0
      · have hcomp : (fun v : PosLink m → R.Carrier => invTemp v e) =
            (Inv.inv ∘ fun v => v e) := by funext v; simp [invTemp, h0]
        rw [hcomp]
        exact continuous_inv.measurable.comp (measurable_pi_apply e)
      · have hcomp : (fun v : PosLink m → R.Carrier => invTemp v e) = (fun v => v e) := by
          funext v; simp [invTemp, h0]
        rw [hcomp]
        exact measurable_pi_apply e), ?_⟩
    rw [Measure.pi_map_pi (f := fun (e : PosLink m) (x : R.Carrier) =>
        if e.1.2 = 0 then x⁻¹ else x) (fun e => by
      by_cases h0 : e.1.2 = 0
      · simp only [h0, ite_true]; exact continuous_inv.measurable.aemeasurable
      · simp only [h0, ite_false]; exact measurable_id.aemeasurable)]
    congr 1; funext e
    by_cases h0 : e.1.2 = 0
    · simp only [h0, ite_true]; exact Measure.map_inv_eq_self R.haarProb
    · simp [h0]
  have hmp_reidx := measurePreserving_piCongrLeft
    (fun _ : Link4D (2 * m) => R.haarProb) eLink
  have hA : MeasurePreserving
      (fun p : (PosLink m → R.Carrier) × (PosLink m → R.Carrier) => (p.1, invTemp p.2))
      (μ_pos.prod μ_pos) (μ_pos.prod μ_pos) :=
    (MeasurePreserving.id μ_pos).prod hmp_invTemp
  have hB : MeasurePreserving
      (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
        ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
        ((p.1.1, invTemp p.1.2), p.2))
      ((μ_pos.prod μ_pos).prod (μ_sp.prod μ_sp))
      ((μ_pos.prod μ_pos).prod (μ_sp.prod μ_sp)) :=
    hA.prod (MeasurePreserving.id (μ_sp.prod μ_sp))
  have hfull := (hmp_reidx.comp (hmp_prod.symm eProd)).comp hB
  have heq_fun : (splitToConfigMeasEquiv m R : _ → _) =
      (fun p => (MeasurableEquiv.piCongrLeft (fun _ : Link4D (2 * m) => R.Carrier) eLink)
        (eProd.symm ((p.1.1, invTemp p.1.2), p.2))) := by
    funext ⟨⟨u, v⟩, ⟨g₁, g₂⟩⟩
    funext e
    change assembleConfig m u v g₁ g₂ e = _
    have hpi : (MeasurableEquiv.piCongrLeft (fun _ : Link4D (2 * m) => R.Carrier) eLink)
        (eProd.symm ((u, invTemp v), g₁, g₂)) e =
        eProd.symm ((u, invTemp v), g₁, g₂) (eLink.symm e) := by
      have h0 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => R.Carrier) eLink
        (eProd.symm ((u, invTemp v), g₁, g₂)) (eLink.symm e)
      rw [eLink.apply_symm_apply] at h0
      exact h0
    rw [hpi]
    by_cases hp : isPosLink m e
    · simp only [assembleConfig, hp, ↓reduceDIte]
      have : eLink.symm e = Sum.inl (Sum.inl ⟨e, hp⟩) := by simp [eLink, hp]
      rw [this]; rfl
    · by_cases hn : isNegLink m e
      · have hθ0 : (θLink m e).2 = 0 ↔ e.2 = 0 := by
          rcases e with ⟨x, μ⟩; by_cases hμ : μ = 0 <;> simp [θLink, hμ]
        have : eLink.symm e = Sum.inl (Sum.inr ⟨θLink m e, (isPosLink_θLink_iff m e).mpr hn⟩) := by
          simp [eLink, hp, hn]
        rw [this]
        simp only [assembleConfig, hp, hn, ↓reduceDIte]
        change (if e.2 = 0 then (v ⟨θLink m e, _⟩)⁻¹ else v ⟨θLink m e, _⟩) =
          invTemp v ⟨θLink m e, _⟩
        simp [invTemp, hθ0]
      · by_cases h1 : (e.1 0).val = m - 1
        · have : eLink.symm e = Sum.inr (Sum.inl (projSp m e.1)) := by
            simp [eLink, hp, hn, h1]
          rw [this]
          simp only [assembleConfig, hp, hn, ↓reduceDIte, h1, ite_true]
          rfl
        · have : eLink.symm e = Sum.inr (Sum.inr (projSp m e.1)) := by
            simp [eLink, hp, hn, h1]
          rw [this]
          simp only [assembleConfig, hp, hn, ↓reduceDIte, h1, ite_false]
          rfl
  rw [heq_fun]
  exact hfull

/-- Boundary spatial slice restriction at time `t` (`t < m`, so in `PosLink m`). -/
def sliceRestrict (m : ℕ) [NeZero m] {Carrier : Type*}
    (t : ℕ) (ht : t < m) (u : PosLink m → Carrier) : SpLink m → Carrier :=
  fun e => u ⟨(embedSite m (t : ZMod (2 * m)) e.1, e.2.1), by
    simp only [isPosLink, e.2.2, ite_false, embedSite_zero]
    rw [ZMod.val_natCast_of_lt (by omega)]
    exact ht⟩

lemma continuous_sliceRestrict (m : ℕ) [NeZero m] {Carrier : Type*} [TopologicalSpace Carrier]
    (t : ℕ) (ht : t < m) :
    Continuous (sliceRestrict m (Carrier := Carrier) t ht) :=
  continuous_pi (fun _ => continuous_apply _)

/-- **Exact factorization of the crossing Boltzmann factor into two independent slice kernels!**
Valid for **all** `m ≥ 1`, including `m = 1` (`L = 2`) where `ρ₁ = ρ₂`! -/
lemma S_cross_assembleConfig {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero m] [NeZero (2 * m)] (β : ℝ)
    (u v : PosLink m → R.Carrier) (g₁ g₂ : SpSite m → R.Carrier) :
    Real.exp (-S_cross R m β (assembleConfig m u v g₁ g₂)) =
      Real.exp (-2 * β * (Fintype.card (SpLink m) : ℝ)) *
        sliceExpKernel R m β
          (sliceGaugeAct m g₁
            (sliceRestrict m (m - 1) (by have := Nat.pos_of_ne_zero (NeZero.ne m); omega) v))
          (sliceRestrict m (m - 1) (by have := Nat.pos_of_ne_zero (NeZero.ne m); omega) u) *
        sliceExpKernel R m β
          (sliceGaugeAct m (fun s => (g₂ s)⁻¹)
            (sliceRestrict m 0 (Nat.pos_of_ne_zero (NeZero.ne m)) v))
          (sliceRestrict m 0 (Nat.pos_of_ne_zero (NeZero.ne m)) u) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let U := assembleConfig m u v g₁ g₂
  let ρ₁ := sliceRestrict m (Carrier := R.Carrier) (m - 1) (by omega)
  let ρ₂ := sliceRestrict m (Carrier := R.Carrier) 0 hm
  let eCut : SpLink m → Plaq4D (2 * m) := fun e =>
    (embedSite m ((m - 1 : ℕ) : ZMod (2 * m)) e.1,
     ⟨(0, e.2.1), Fin.pos_iff_ne_zero.mpr e.2.2⟩)
  let eCut2 : SpLink m → Plaq4D (2 * m) := fun e =>
    (embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) e.1,
     ⟨(0, e.2.1), Fin.pos_iff_ne_zero.mpr e.2.2⟩)
  have hcut1_eq : Finset.univ.filter (isCut1Plaq m) = Finset.univ.image eCut := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, isCut1Plaq]
    constructor
    · rintro ⟨h0, hv⟩
      have hν0 : p.2.1.2 ≠ 0 := plaqDir_snd_ne_zero p.2
      refine ⟨(projSp m p.1, ⟨p.2.1.2, hν0⟩), ?_⟩
      rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
      simp only at h0 hv ⊢
      subst h0
      simp only [eCut]
      congr 1
      rw [← hv, ZMod.natCast_zmod_val, embedSite_projSp]
    · rintro ⟨e, rfl⟩
      exact ⟨rfl, by simp [eCut, embedSite, ZMod.val_natCast_of_lt (show m - 1 < 2 * m by omega)]⟩
  have hcut2_eq : Finset.univ.filter (isCut2Plaq m) = Finset.univ.image eCut2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, isCut2Plaq]
    constructor
    · rintro ⟨h0, hv⟩
      have hν0 : p.2.1.2 ≠ 0 := plaqDir_snd_ne_zero p.2
      refine ⟨(projSp m p.1, ⟨p.2.1.2, hν0⟩), ?_⟩
      rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
      simp only at h0 hv ⊢
      subst h0
      simp only [eCut2]
      congr 1
      rw [← hv, ZMod.natCast_zmod_val, embedSite_projSp]
    · rintro ⟨e, rfl⟩
      exact ⟨rfl, by simp [eCut2, embedSite, ZMod.val_natCast_of_lt (show 2 * m - 1 < 2 * m by omega)]⟩
  have hcut1_inj : Function.Injective eCut := by
    intro a b hab
    have h1 := congrArg (fun p => projSp m p.1) hab
    have h2 := congrArg (fun p => p.2.1.2) hab
    simp only [eCut, projSp_embedSite] at h1 h2
    exact Prod.ext h1 (Subtype.ext h2)
  have hcut2_inj : Function.Injective eCut2 := by
    intro a b hab
    have h1 := congrArg (fun p => projSp m p.1) hab
    have h2 := congrArg (fun p => p.2.1.2) hab
    simp only [eCut2, projSp_embedSite] at h1 h2
    exact Prod.ext h1 (Subtype.ext h2)
  have hdisj : Disjoint (Finset.univ.filter (isCut1Plaq m)) (Finset.univ.filter (isCut2Plaq m)) :=
    Finset.disjoint_filter.mpr (fun p _ h1 h2 => isCut1Plaq_disjoint_isCut2Plaq m p ⟨h1, h2⟩)
  have hcross_eq : Finset.univ.filter (isCrossPlaq m) =
      Finset.univ.filter (isCut1Plaq m) ∪ Finset.univ.filter (isCut2Plaq m) := by
    ext p; simp [isCrossPlaq]
  have htrace1 : ∀ e : SpLink m,
      R.plaqTrace (plaqHolonomy (2 * m) U (eCut e)) =
        R.plaqTrace (sliceGaugeAct m g₁ (ρ₁ v) e * (ρ₁ u e)⁻¹) := by
    intro e
    let x := embedSite m ((m - 1 : ℕ) : ZMod (2 * m)) e.1
    have hx_val : (x 0).val = m - 1 := by
      simp [x, embedSite, ZMod.val_natCast_of_lt (show m - 1 < 2 * m by omega)]
    have hxν_val : (shiftSite (2 * m) x e.2.1 0).val = m - 1 := by
      rw [shiftSite_zero_spatial_eq m x e.2.2, hx_val]
    have hx0_eq : shiftSite (2 * m) x 0 = embedSite m (m : ZMod (2 * m)) e.1 := by
      funext μ
      refine Fin.cases ?_ ?_ μ
      · simp only [shiftSite, x, embedSite, ite_true, Fin.cons_zero]
        rw [show ((m - 1 : ℕ) : ZMod (2 * m)) + 1 = ((m - 1 + 1 : ℕ) : ZMod (2 * m)) by push_cast; rfl]
        rw [show m - 1 + 1 = m by omega]
      · intro i; simp [shiftSite, x, embedSite, Fin.succ_ne_zero]
    have hU1 : U (x, 0) = g₁ e.1 := by
      dsimp only [U]
      rw [assembleConfig_cut1 m u v g₁ g₂ x hx_val, projSp_embedSite]
    have hU3 : U (shiftSite (2 * m) x e.2.1, 0) = g₁ (shiftSp m e.1 e.2) := by
      dsimp only [U]
      rw [assembleConfig_cut1 m u v g₁ g₂ _ hxν_val]
      dsimp only [x]
      rw [shiftSite_embedSite_spatial, projSp_embedSite]
    have hU4 : U (x, e.2.1) = ρ₁ u e := by
      have hp : isPosLink m (x, e.2.1) := by
        simp [isPosLink, e.2.2, hx_val]; omega
      exact assembleConfig_pos m u v g₁ g₂ _ hp
    have hU2 : U (shiftSite (2 * m) x 0, e.2.1) = ρ₁ v e := by
      have hv0 : (shiftSite (2 * m) x 0 0).val = m := by
        rw [hx0_eq]; simp [embedSite, ZMod.val_natCast_of_lt (show m < 2 * m by omega)]
      have hn : isNegLink m (shiftSite (2 * m) x 0, e.2.1) := by
        simp [isNegLink, e.2.2, hv0]
      dsimp only [U]
      rw [assembleConfig_neg_spatial m u v g₁ g₂ _ hn e.2.2]
      have hθ : θLink m (shiftSite (2 * m) x 0, e.2.1) = (x, e.2.1) := by
        simp only [θLink, e.2.2, ite_false]
        congr 1
        rw [hx0_eq, θSite_embedSite]
        congr 1
        apply ZMod.val_injective
        rw [show (-↑m - 1 : ZMod (2 * m)) = θSite m (embedSite m (m : ZMod (2 * m)) e.1) 0 by
              simp [θSite, embedSite]]
        rw [θSite_val_zero]
        simp only [embedSite_zero, ZMod.val_natCast_of_lt (show m < 2 * m by omega),
          ZMod.val_natCast_of_lt (show m - 1 < 2 * m by omega)]
        omega
      congr 1; exact Subtype.ext hθ
    change R.plaqTrace (U (x, 0) * U (shiftSite (2 * m) x 0, e.2.1) *
      (U (shiftSite (2 * m) x e.2.1, 0))⁻¹ * (U (x, e.2.1))⁻¹) = _
    rw [hU1, hU2, hU3, hU4]
    rfl
  have htrace2 : ∀ e : SpLink m,
      R.plaqTrace (plaqHolonomy (2 * m) U (eCut2 e)) =
        R.plaqTrace (sliceGaugeAct m (fun s => (g₂ s)⁻¹) (ρ₂ v) e * (ρ₂ u e)⁻¹) := by
    intro e
    let x := embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) e.1
    have hx_val : (x 0).val = 2 * m - 1 := by
      simp [x, embedSite, ZMod.val_natCast_of_lt (show 2 * m - 1 < 2 * m by omega)]
    have hxν_val : (shiftSite (2 * m) x e.2.1 0).val = 2 * m - 1 := by
      rw [shiftSite_zero_spatial_eq m x e.2.2, hx_val]
    have hx0_eq : shiftSite (2 * m) x 0 = embedSite m ((0 : ℕ) : ZMod (2 * m)) e.1 := by
      funext μ
      refine Fin.cases ?_ ?_ μ
      · simp only [shiftSite, x, embedSite, ite_true, Fin.cons_zero]
        rw [show ((2 * m - 1 : ℕ) : ZMod (2 * m)) + 1 = ((2 * m - 1 + 1 : ℕ) : ZMod (2 * m)) by
              push_cast; rfl]
        rw [show 2 * m - 1 + 1 = 2 * m by omega, ZMod.natCast_self]
        simp
      · intro i; simp [shiftSite, x, embedSite, Fin.succ_ne_zero]
    have hU1 : U (x, 0) = g₂ e.1 := by
      dsimp only [U]
      rw [assembleConfig_cut2 m u v g₁ g₂ x hx_val, projSp_embedSite]
    have hU3 : U (shiftSite (2 * m) x e.2.1, 0) = g₂ (shiftSp m e.1 e.2) := by
      dsimp only [U]
      rw [assembleConfig_cut2 m u v g₁ g₂ _ hxν_val]
      dsimp only [x]
      rw [shiftSite_embedSite_spatial, projSp_embedSite]
    have hU2 : U (shiftSite (2 * m) x 0, e.2.1) = ρ₂ u e := by
      have hp : isPosLink m (shiftSite (2 * m) x 0, e.2.1) := by
        rw [hx0_eq]; simp [isPosLink, e.2.2, embedSite]; exact hm
      dsimp only [U]
      rw [assembleConfig_pos m u v g₁ g₂ _ hp]
      congr 1; exact Subtype.ext (by dsimp only; rw [hx0_eq])
    have hU4 : U (x, e.2.1) = ρ₂ v e := by
      have hn : isNegLink m (x, e.2.1) := by
        simp [isNegLink, e.2.2, hx_val]; omega
      dsimp only [U]
      rw [assembleConfig_neg_spatial m u v g₁ g₂ _ hn e.2.2]
      have hθ : θLink m (x, e.2.1) = (embedSite m ((0 : ℕ) : ZMod (2 * m)) e.1, e.2.1) := by
        simp only [θLink, e.2.2, ite_false]
        congr 1
        rw [show x = embedSite m ((2 * m - 1 : ℕ) : ZMod (2 * m)) e.1 from rfl, θSite_embedSite]
        congr 1
        apply ZMod.val_injective
        rw [show (-↑(2 * m - 1) - 1 : ZMod (2 * m)) = θSite m x 0 by simp [x, θSite, embedSite]]
        rw [θSite_val_zero, hx_val]
        simp
      have hpos_e : (embedSite m ((0 : ℕ) : ZMod (2 * m)) e.1, e.2.1) =
          (⟨(embedSite m ((0 : ℕ) : ZMod (2 * m)) e.1, e.2.1), by
            simp only [isPosLink, e.2.2, ite_false, embedSite_zero]
            rw [ZMod.val_natCast_of_lt (by omega)]; exact hm⟩ : PosLink m).1 := rfl
      congr 1
      exact Subtype.ext hθ
    change R.plaqTrace (U (x, 0) * U (shiftSite (2 * m) x 0, e.2.1) *
      (U (shiftSite (2 * m) x e.2.1, 0))⁻¹ * (U (x, e.2.1))⁻¹) = _
    rw [hU1, hU2, hU3, hU4, ← R.plaqTrace_inv]
    have hconj : (g₂ e.1 * ρ₂ u e * (g₂ (shiftSp m e.1 e.2))⁻¹ * (ρ₂ v e)⁻¹)⁻¹ =
        g₂ e.1 * ((g₂ e.1)⁻¹ * ρ₂ v e * ((g₂ (shiftSp m e.1 e.2))⁻¹)⁻¹ * (ρ₂ u e)⁻¹) *
          (g₂ e.1)⁻¹ := by group
    rw [hconj, R.plaqTrace_conj]
    rfl
  have hS : -S_cross R m β U =
      (-2 * β * (Fintype.card (SpLink m) : ℝ)) +
        β * ∑ e : SpLink m, R.plaqTrace (sliceGaugeAct m g₁ (ρ₁ v) e * (ρ₁ u e)⁻¹) +
        β * ∑ e : SpLink m,
          R.plaqTrace (sliceGaugeAct m (fun s => (g₂ s)⁻¹) (ρ₂ v) e * (ρ₂ u e)⁻¹) := by
    unfold S_cross
    rw [hcross_eq, Finset.sum_union hdisj, hcut1_eq, hcut2_eq,
      Finset.sum_image (fun a _ b _ h => hcut1_inj h),
      Finset.sum_image (fun a _ b _ h => hcut2_inj h)]
    have hs1 : ∑ e : SpLink m, (1 - R.plaqTrace (plaqHolonomy (2 * m) U (eCut e))) =
        (Fintype.card (SpLink m) : ℝ) -
          ∑ e : SpLink m, R.plaqTrace (sliceGaugeAct m g₁ (ρ₁ v) e * (ρ₁ u e)⁻¹) := by
      rw [Finset.sum_sub_distrib]; simp [htrace1]
    have hs2 : ∑ e : SpLink m, (1 - R.plaqTrace (plaqHolonomy (2 * m) U (eCut2 e))) =
        (Fintype.card (SpLink m) : ℝ) -
          ∑ e : SpLink m,
            R.plaqTrace (sliceGaugeAct m (fun s => (g₂ s)⁻¹) (ρ₂ v) e * (ρ₂ u e)⁻¹) := by
      rw [Finset.sum_sub_distrib]; simp [htrace2]
    rw [hs1, hs2]
    ring
  rw [show assembleConfig m u v g₁ g₂ = U from rfl, hS, Real.exp_add, Real.exp_add]
  rfl

/-- **Theorem 2 (Literal `MeasureTheory.integral` Osterwalder–Seiler Reflection Positivity):**
For every compact simple Lie group `G`, realization `R : CompactSimpleLieRealization G`,
even temporal extent `L = 2 * m` (`m ≥ 1`), non-negative inverse coupling `0 ≤ β`,
positive-definite plaquette trace `IsPosDefTrace R.plaqTrace`, and bounded measurable
positive-time observable `F : Config4D (2 * m) R.Carrier → ℝ`:
`0 ≤ wilsonExpectation R (2 * m) β (fun U => F (θConfig m U) * F U)`. -/
theorem literal_wilson_crossing_schur_kernel_os_rp {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (m : ℕ) [NeZero m] [NeZero (2 * m)]
    {β : ℝ} (hβ : 0 ≤ β)
    (hpd : IsPosDefTrace R.plaqTrace)
    (F : Config4D (2 * m) R.Carrier → ℝ)
    (hF_meas : Measurable F)
    (hF_bound : ∃ C : ℝ, ∀ U : Config4D (2 * m) R.Carrier, |F U| ≤ C)
    (hF_pos : ∀ U V : Config4D (2 * m) R.Carrier,
      (∀ e : Link4D (2 * m), isPosLink m e → U e = V e) → F U = F V) :
    0 ≤ wilsonExpectation R (2 * m) β (fun U => F (θConfig m U) * F U) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨CF, hCF⟩ := hF_bound
  unfold wilsonExpectation
  refine div_nonneg ?_ (le_of_lt (wilsonPartitionFn_pos R (2 * m) β))
  let μ_pos : Measure (PosLink m → R.Carrier) := Measure.pi (fun _ : PosLink m => R.haarProb)
  let μ_sp : Measure (SpSite m → R.Carrier) := Measure.pi (fun _ : SpSite m => R.haarProb)
  let ρ₁ := sliceRestrict m (Carrier := R.Carrier) (m - 1) (by omega)
  let ρ₂ := sliceRestrict m (Carrier := R.Carrier) 0 hm
  let extPos : (PosLink m → R.Carrier) → Config4D (2 * m) R.Carrier :=
    fun u e => if hp : isPosLink m e then u ⟨e, hp⟩ else 1
  have hextPos_cont : Continuous extPos := continuous_pi (fun e => by
    by_cases hp : isPosLink m e
    · simpa [extPos, hp] using continuous_apply (⟨e, hp⟩ : PosLink m)
    · simpa [extPos, hp] using
        (continuous_const : Continuous (fun _ : PosLink m → R.Carrier => (1 : R.Carrier))))
  let fPos : (PosLink m → R.Carrier) → ℝ := fun u => F (extPos u)
  let sPos : (PosLink m → R.Carrier) → ℝ := fun u => S_pos R m β (extPos u)
  have hfPos_meas : Measurable fPos := hF_meas.comp hextPos_cont.measurable
  have hSpos_cont : Continuous sPos := by
    unfold sPos S_pos
    refine continuous_const.mul (continuous_sum' _ (fun p _ => ?_))
    refine continuous_const.sub (R.plaqTrace_continuous.comp ?_)
    unfold plaqHolonomy
    have hca : ∀ e : Link4D (2 * m), Continuous (fun u => extPos u e) :=
      fun e => (continuous_apply e).comp hextPos_cont
    exact (((hca _).mul (hca _)).mul (hca _).inv).mul (hca _).inv
  let fEff : (PosLink m → R.Carrier) → ℝ := fun u => fPos u * Real.exp (-sPos u)
  have hfEff_meas : AEStronglyMeasurable fEff μ_pos :=
    (hfPos_meas.mul (Real.continuous_exp.comp hSpos_cont.neg).measurable).aestronglyMeasurable
  obtain ⟨Ce, hCe⟩ := (isCompact_univ : IsCompact (Set.univ : Set (PosLink m → R.Carrier)))
    |>.exists_bound_of_continuousOn (Real.continuous_exp.comp hSpos_cont.neg).continuousOn
  let C_eff : ℝ := max CF 0 * max Ce 0
  have hCnn : 0 ≤ C_eff := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hfEff_bound : ∀ u : PosLink m → R.Carrier, |fEff u| ≤ C_eff := by
    intro u
    change |F (extPos u) * Real.exp (-sPos u)| ≤ C_eff
    rw [abs_mul]
    have h1 : |F (extPos u)| ≤ max CF 0 := (hCF _).trans (le_max_left _ _)
    have h2 : |Real.exp (-sPos u)| ≤ max Ce 0 := by
      have := hCe u (Set.mem_univ _)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
  let hmp := measurePreserving_splitToConfigMeasEquiv R m
  let Φ : Config4D (2 * m) R.Carrier → ℝ := fun U =>
    F (θConfig m U) * F U * Real.exp (-wilsonAction4D R (2 * m) β U)
  let c0 : ℝ := Real.exp (-2 * β * (Fintype.card (SpLink m) : ℝ))
  have hc0_pos : 0 < c0 := Real.exp_pos _
  let B : ℝ := Real.exp (β * (Fintype.card (SpLink m) : ℝ))
  have hBnn : 0 ≤ B := le_of_lt (Real.exp_pos _)
  have hsplit_eq : (∫ U, Φ U ∂(latticeHaarMeasure R (2 * m))) =
      ∫ p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
             ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)),
        fEff p.1.1 * fEff p.1.2 * c0 *
          sliceExpKernel R m β (sliceGaugeAct m p.2.1 (ρ₁ p.1.2)) (ρ₁ p.1.1) *
          sliceExpKernel R m β (sliceGaugeAct m (fun s => (p.2.2 s)⁻¹) (ρ₂ p.1.2)) (ρ₂ p.1.1)
        ∂((μ_pos.prod μ_pos).prod (μ_sp.prod μ_sp)) := by
    rw [← hmp.integral_comp' Φ]
    congr 1
    funext ⟨⟨u, v⟩, ⟨g₁, g₂⟩⟩
    change F (θConfig m (assembleConfig m u v g₁ g₂)) *
        F (assembleConfig m u v g₁ g₂) *
        Real.exp (-wilsonAction4D R (2 * m) β (assembleConfig m u v g₁ g₂)) = _
    have h3 := (half_lattice_time_reflection_and_three_way_action_split R m β).2.2.2.2.1
      (assembleConfig m u v g₁ g₂)
    have hSpos_u : S_pos R m β (assembleConfig m u v g₁ g₂) = sPos u :=
      (half_lattice_time_reflection_and_three_way_action_split R m β).2.2.2.2.2 _ _
        (fun e he => by simp [assembleConfig, extPos, he])
    have hSpos_v : S_pos R m β (θConfig m (assembleConfig m u v g₁ g₂)) = sPos v :=
      (half_lattice_time_reflection_and_three_way_action_split R m β).2.2.2.2.2 _ _
        (fun e he => by
          rw [θConfig_assembleConfig_pos m u v g₁ g₂ e he]
          simp [extPos, he])
    have hFu : F (assembleConfig m u v g₁ g₂) = fPos u :=
      hF_pos _ _ (fun e he => by simp [assembleConfig, extPos, he])
    have hFv : F (θConfig m (assembleConfig m u v g₁ g₂)) = fPos v :=
      hF_pos _ _ (fun e he => by
        rw [θConfig_assembleConfig_pos m u v g₁ g₂ e he]
        simp [extPos, he])
    rw [h3, hSpos_u, hSpos_v, hFu, hFv]
    rw [show -(sPos u + sPos v + S_cross R m β (assembleConfig m u v g₁ g₂)) =
        -sPos u + (-sPos v) + (-S_cross R m β (assembleConfig m u v g₁ g₂)) by ring]
    rw [Real.exp_add, Real.exp_add, S_cross_assembleConfig R m β u v g₁ g₂]
    dsimp only [fEff, c0, ρ₁, ρ₂]
    ring
  rw [hsplit_eq]
  let K_cross : (PosLink m → R.Carrier) → (PosLink m → R.Carrier) → ℝ :=
    fun u v => cutKernel R m β (ρ₁ u) (ρ₁ v) * cutKernel R m β (ρ₂ u) (ρ₂ v)
  have hcomp_int : Integrable
      (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
               ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
        fEff p.1.1 * fEff p.1.2 * c0 *
          sliceExpKernel R m β (sliceGaugeAct m p.2.1 (ρ₁ p.1.2)) (ρ₁ p.1.1) *
          sliceExpKernel R m β (sliceGaugeAct m (fun s => (p.2.2 s)⁻¹) (ρ₂ p.1.2)) (ρ₂ p.1.1))
      ((μ_pos.prod μ_pos).prod (μ_sp.prod μ_sp)) := by
    have hmeas1 : AEStronglyMeasurable
        (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
                 ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
          fEff p.1.1 * fEff p.1.2 * c0)
        ((μ_pos.prod μ_pos).prod (μ_sp.prod μ_sp)) :=
      ((hfEff_meas.comp_fst.comp_fst).mul (hfEff_meas.comp_snd.comp_fst)).mul
        aestronglyMeasurable_const
    have hcontE1 : Continuous (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
        ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
        sliceExpKernel R m β (sliceGaugeAct m p.2.1 (ρ₁ p.1.2)) (ρ₁ p.1.1)) :=
      continuous_sliceExpKernel_comp R m β
        (continuous_sliceGaugeAct_comp m R (continuous_fst.comp continuous_snd)
          ((continuous_sliceRestrict m (m - 1) (by omega)).comp
            (continuous_snd.comp continuous_fst)))
        ((continuous_sliceRestrict m (m - 1) (by omega)).comp
          (continuous_fst.comp continuous_fst))
    have hcontE2 : Continuous (fun p : ((PosLink m → R.Carrier) × (PosLink m → R.Carrier)) ×
        ((SpSite m → R.Carrier) × (SpSite m → R.Carrier)) =>
        sliceExpKernel R m β (sliceGaugeAct m (fun s => (p.2.2 s)⁻¹) (ρ₂ p.1.2)) (ρ₂ p.1.1)) :=
      continuous_sliceExpKernel_comp R m β
        (continuous_sliceGaugeAct_comp m R
          (continuous_pi fun s => ((continuous_apply s).comp
            (continuous_snd.comp continuous_snd)).inv)
          ((continuous_sliceRestrict m 0 hm).comp
            (continuous_snd.comp continuous_fst)))
        ((continuous_sliceRestrict m 0 hm).comp
          (continuous_fst.comp continuous_fst))
    refine (integrable_const (C_eff * C_eff * c0 * B * B)).mono'
      ((hmeas1.mul hcontE1.aestronglyMeasurable).mul hcontE2.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hc0_pos]
    have hb1 := sliceExpKernel_le R m hβ (sliceGaugeAct m p.2.1 (ρ₁ p.1.2)) (ρ₁ p.1.1)
    have hb2 := sliceExpKernel_le R m hβ
      (sliceGaugeAct m (fun s => (p.2.2 s)⁻¹) (ρ₂ p.1.2)) (ρ₂ p.1.1)
    rw [abs_of_nonneg hb1.1, abs_of_nonneg hb2.1]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (hfEff_bound p.1.1) (hfEff_bound p.1.2)
      (abs_nonneg _) hCnn) le_rfl (le_of_lt hc0_pos) (mul_nonneg hCnn hCnn))
      hb1.2 hb1.1 (mul_nonneg (mul_nonneg hCnn hCnn) (le_of_lt hc0_pos)))
      hb2.2 hb2.1 (mul_nonneg (mul_nonneg (mul_nonneg hCnn hCnn) (le_of_lt hc0_pos)) hBnn)
  rw [integral_prod _ hcomp_int]
  have hinner_eval : ∀ uv : (PosLink m → R.Carrier) × (PosLink m → R.Carrier),
      (∫ g : (SpSite m → R.Carrier) × (SpSite m → R.Carrier),
        fEff uv.1 * fEff uv.2 * c0 *
          sliceExpKernel R m β (sliceGaugeAct m g.1 (ρ₁ uv.2)) (ρ₁ uv.1) *
          sliceExpKernel R m β (sliceGaugeAct m (fun s => (g.2 s)⁻¹) (ρ₂ uv.2)) (ρ₂ uv.1)
        ∂(μ_sp.prod μ_sp)) =
      c0 * (fEff uv.1 * fEff uv.2 * K_cross uv.1 uv.2) := by
    intro ⟨u, v⟩
    let E1 : (SpSite m → R.Carrier) → ℝ :=
      fun g₁ => sliceExpKernel R m β (sliceGaugeAct m g₁ (ρ₁ v)) (ρ₁ u)
    let E2 : (SpSite m → R.Carrier) → ℝ :=
      fun g₂ => sliceExpKernel R m β (sliceGaugeAct m (fun s => (g₂ s)⁻¹) (ρ₂ v)) (ρ₂ u)
    have hE1_cont : Continuous E1 :=
      continuous_sliceExpKernel_comp R m β
        (continuous_sliceGaugeAct_comp m R continuous_id continuous_const) continuous_const
    have hE2_cont : Continuous E2 :=
      continuous_sliceExpKernel_comp R m β
        (continuous_sliceGaugeAct_comp m R
          (continuous_pi fun s => (continuous_apply s).inv) continuous_const)
        continuous_const
    have hE2_int : (∫ g₂, E2 g₂ ∂μ_sp) = cutKernel R m β (ρ₂ u) (ρ₂ v) := by
      have hmp_inv := measurePreserving_piInvEquiv R (ι := SpSite m)
      exact hmp_inv.integral_comp'
        (fun g₂ => sliceExpKernel R m β (sliceGaugeAct m g₂ (ρ₂ v)) (ρ₂ u))
    have hprod_int : Integrable (fun g : (SpSite m → R.Carrier) × (SpSite m → R.Carrier) =>
        E1 g.1 * E2 g.2) (μ_sp.prod μ_sp) :=
      (integrable_const (B * B)).mono'
        ((hE1_cont.comp continuous_fst).mul (hE2_cont.comp continuous_snd)).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun g => by
          have hb1 := sliceExpKernel_le R m hβ (sliceGaugeAct m g.1 (ρ₁ v)) (ρ₁ u)
          have hb2 := sliceExpKernel_le R m hβ
            (sliceGaugeAct m (fun s => (g.2 s)⁻¹) (ρ₂ v)) (ρ₂ u)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1]
          exact mul_le_mul hb1.2 hb2.2 hb2.1 hBnn))
    calc (∫ g, fEff u * fEff v * c0 * E1 g.1 * E2 g.2 ∂(μ_sp.prod μ_sp))
        = (fEff u * fEff v * c0) * ∫ g, E1 g.1 * E2 g.2 ∂(μ_sp.prod μ_sp) := by
            rw [← integral_const_mul]; congr 1; funext g; ring
      _ = (fEff u * fEff v * c0) * ((∫ g₁, E1 g₁ ∂μ_sp) * (∫ g₂, E2 g₂ ∂μ_sp)) := by
            congr 1
            rw [integral_prod _ hprod_int]
            simp_rw [integral_const_mul, integral_mul_const]
      _ = c0 * (fEff u * fEff v * K_cross u v) := by
            rw [hE2_int]; dsimp only [K_cross, cutKernel, E1]; ring
  simp_rw [hinner_eval]
  rw [integral_const_mul]
  refine mul_nonneg (le_of_lt hc0_pos) ?_
  let K_cross_N : ℕ → (PosLink m → R.Carrier) → (PosLink m → R.Carrier) → ℝ :=
    fun N u v => cutKernelApprox R m β N (ρ₁ u) (ρ₁ v) * cutKernelApprox R m β N (ρ₂ u) (ρ₂ v)
  have hK_N_nonneg : ∀ N : ℕ,
      0 ≤ ∫ uv : (PosLink m → R.Carrier) × (PosLink m → R.Carrier),
        fEff uv.1 * fEff uv.2 * K_cross_N N uv.1 uv.2 ∂(μ_pos.prod μ_pos) := by
    intro N
    have hpd1 := (cutKernelApprox_isFinRankPD R m hβ hpd N).comp
      (continuous_sliceRestrict m (m - 1) (by omega))
    have hpd2 := (cutKernelApprox_isFinRankPD R m hβ hpd N).comp
      (continuous_sliceRestrict m 0 hm)
    have hpdN : IsFinRankPD (K_cross_N N) := hpd1.mul hpd2
    have hKN_int : Integrable (fun uv : (PosLink m → R.Carrier) × (PosLink m → R.Carrier) =>
        fEff uv.1 * fEff uv.2 * K_cross_N N uv.1 uv.2) (μ_pos.prod μ_pos) := by
      refine (integrable_const (C_eff * C_eff * B * B)).mono'
        ((hfEff_meas.comp_fst.mul hfEff_meas.comp_snd).mul hpdN.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun uv => ?_))
      dsimp only [K_cross_N]
      rw [Real.norm_eq_abs]
      have h12 : |fEff uv.1| * |fEff uv.2| ≤ C_eff * C_eff :=
        mul_le_mul (hfEff_bound uv.1) (hfEff_bound uv.2) (abs_nonneg _) hCnn
      have h34 : |cutKernelApprox R m β N (ρ₁ uv.1) (ρ₁ uv.2)| *
          |cutKernelApprox R m β N (ρ₂ uv.1) (ρ₂ uv.2)| ≤ B * B :=
        mul_le_mul (cutKernelApprox_bound R m hβ N _ _) (cutKernelApprox_bound R m hβ N _ _)
          (abs_nonneg _) hBnn
      calc |fEff uv.1 * fEff uv.2 * (cutKernelApprox R m β N (ρ₁ uv.1) (ρ₁ uv.2) *
              cutKernelApprox R m β N (ρ₂ uv.1) (ρ₂ uv.2))|
          = |fEff uv.1 * fEff uv.2| * |cutKernelApprox R m β N (ρ₁ uv.1) (ρ₁ uv.2) *
              cutKernelApprox R m β N (ρ₂ uv.1) (ρ₂ uv.2)| := abs_mul _ _
        _ = (|fEff uv.1| * |fEff uv.2|) * (|cutKernelApprox R m β N (ρ₁ uv.1) (ρ₁ uv.2)| *
              |cutKernelApprox R m β N (ρ₂ uv.1) (ρ₂ uv.2)|) :=
              congrArg₂ (· * ·) (abs_mul _ _) (abs_mul _ _)
        _ ≤ (C_eff * C_eff) * (B * B) :=
            mul_le_mul h12 h34 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hCnn hCnn)
        _ = C_eff * C_eff * B * B := by ring
    rw [integral_prod _ hKN_int]
    exact hpdN.integral_nonneg μ_pos hfEff_meas hfEff_bound
  have hDCT : Tendsto
      (fun N => ∫ uv : (PosLink m → R.Carrier) × (PosLink m → R.Carrier),
        fEff uv.1 * fEff uv.2 * K_cross_N N uv.1 uv.2 ∂(μ_pos.prod μ_pos))
      atTop
      (nhds (∫ uv : (PosLink m → R.Carrier) × (PosLink m → R.Carrier),
        fEff uv.1 * fEff uv.2 * K_cross uv.1 uv.2 ∂(μ_pos.prod μ_pos))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C_eff * C_eff * B * B) ?_
      (integrable_const _) ?_ ?_
    · intro N
      have hpdN := ((cutKernelApprox_isFinRankPD R m hβ hpd N).comp
        (continuous_sliceRestrict m (m - 1) (by omega))).mul
        ((cutKernelApprox_isFinRankPD R m hβ hpd N).comp
          (continuous_sliceRestrict m 0 hm))
      exact (hfEff_meas.comp_fst.mul hfEff_meas.comp_snd).mul hpdN.continuous.aestronglyMeasurable
    · intro N
      refine Filter.Eventually.of_forall (fun uv => ?_)
      dsimp only [K_cross_N]
      rw [Real.norm_eq_abs]
      have h12 : |fEff uv.1| * |fEff uv.2| ≤ C_eff * C_eff :=
        mul_le_mul (hfEff_bound uv.1) (hfEff_bound uv.2) (abs_nonneg _) hCnn
      have h34 : |cutKernelApprox R m β N (ρ₁ uv.1) (ρ₁ uv.2)| *
          |cutKernelApprox R m β N (ρ₂ uv.1) (ρ₂ uv.2)| ≤ B * B :=
        mul_le_mul (cutKernelApprox_bound R m hβ N _ _) (cutKernelApprox_bound R m hβ N _ _)
          (abs_nonneg _) hBnn
      calc |fEff uv.1 * fEff uv.2 * (cutKernelApprox R m β N (ρ₁ uv.1) (ρ₁ uv.2) *
              cutKernelApprox R m β N (ρ₂ uv.1) (ρ₂ uv.2))|
          = |fEff uv.1 * fEff uv.2| * |cutKernelApprox R m β N (ρ₁ uv.1) (ρ₁ uv.2) *
              cutKernelApprox R m β N (ρ₂ uv.1) (ρ₂ uv.2)| := abs_mul _ _
        _ = (|fEff uv.1| * |fEff uv.2|) * (|cutKernelApprox R m β N (ρ₁ uv.1) (ρ₁ uv.2)| *
              |cutKernelApprox R m β N (ρ₂ uv.1) (ρ₂ uv.2)|) :=
              congrArg₂ (· * ·) (abs_mul _ _) (abs_mul _ _)
        _ ≤ (C_eff * C_eff) * (B * B) :=
            mul_le_mul h12 h34 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hCnn hCnn)
        _ = C_eff * C_eff * B * B := by ring
    · refine Filter.Eventually.of_forall (fun uv => ?_)
      exact tendsto_const_nhds.mul
        ((tendsto_cutKernelApprox R m hβ (ρ₁ uv.1) (ρ₁ uv.2)).mul
         (tendsto_cutKernelApprox R m hβ (ρ₂ uv.1) (ρ₂ uv.2)))
  exact ge_of_tendsto hDCT (Filter.Eventually.of_forall hK_N_nonneg)

/-! ## Section 5: Concrete Unitary Matrix Trace Positive-Definiteness (`SU(N)` / `U(N)`) -/

/-- **Theorem 3 (Concrete Unitary Matrix Trace Positive-Definiteness):**
For every `N : ℕ`, the real part of the fundamental complex matrix trace `(Matrix.trace (U * Vᴴ)).re`
admits the exact `2 * N²`-channel continuous positive-definite factorization obtained by splitting
each matrix entry `U i j` into its real and imaginary parts. -/
theorem concrete_unitary_matrix_trace_is_pos_def (N : ℕ) :
    ∃ φ : Fin (2 * N * N) → Matrix (Fin N) (Fin N) ℂ → ℝ,
      (∀ r : Fin (2 * N * N), Continuous (φ r)) ∧
      ∀ U V : Matrix (Fin N) (Fin N) ℂ,
        (Matrix.trace (U * Vᴴ)).re = ∑ r : Fin (2 * N * N), φ r U * φ r V := by
  let e : (Fin 2 × Fin N × Fin N) ≃ Fin (2 * N * N) :=
    (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans
      (finProdFinEquiv.trans (finCongr (by ring)))
  let φRaw : (Fin 2 × Fin N × Fin N) → Matrix (Fin N) (Fin N) ℂ → ℝ :=
    fun ⟨b, i, j⟩ U => if b = 0 then (U i j).re else (U i j).im
  let φ : Fin (2 * N * N) → Matrix (Fin N) (Fin N) ℂ → ℝ := fun r => φRaw (e.symm r)
  refine ⟨φ, ?_, ?_⟩
  · intro r
    dsimp only [φ, φRaw]
    cases e.symm r with
    | mk b p =>
      rcases p with ⟨i, j⟩
      have hentry : Continuous (fun U : Matrix (Fin N) (Fin N) ℂ => U i j) :=
        (continuous_apply j).comp (continuous_apply i)
      by_cases hb : b = 0
      · simp only [hb, ite_true]
        exact Complex.continuous_re.comp hentry
      · simp only [hb, ite_false]
        exact Complex.continuous_im.comp hentry
  · intro U V
    have hsum : ∑ r : Fin (2 * N * N), φ r U * φ r V =
        ∑ p : Fin 2 × Fin N × Fin N, φRaw p U * φRaw p V := by
      have := (Equiv.sum_comp e (fun r => φ r U * φ r V)).symm
      simpa [φ] using this
    rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∀ p : Fin N × Fin N, φRaw (0, p) U * φRaw (0, p) V =
        (U p.1 p.2).re * (V p.1 p.2).re := fun _ => rfl
    have h1 : ∀ p : Fin N × Fin N, φRaw (1, p) U * φRaw (1, p) V =
        (U p.1 p.2).im * (V p.1 p.2).im := fun _ => by
      simp [φRaw]
    simp_rw [h0, h1, ← Finset.sum_add_distrib]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add]
    rw [Fintype.sum_prod_type]

/-- Exact `IsPosDefTrace` instance for the fundamental trace on `Matrix.unitaryGroup (Fin N) ℂ`
(and hence on every closed subgroup including `SU(N)`!). -/
theorem unitaryGroup_trace_is_pos_def (N : ℕ) :
    IsPosDefTrace (fun U : Matrix.unitaryGroup (Fin N) ℂ => (Matrix.trace U.1).re) := by
  obtain ⟨φ, hcont, hfac⟩ := concrete_unitary_matrix_trace_is_pos_def N
  have hval : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ => U.1) := continuous_subtypeVal
  refine ⟨2 * N * N, fun r U => φ r U.1, fun r => (hcont r).comp hval, fun U V => ?_⟩
  have hmul_inv : (U * V⁻¹).1 = U.1 * V.1ᴴ := by
    change U.1 * (star V).1 = U.1 * V.1ᴴ
    rfl
  dsimp only
  rw [hmul_inv]
  exact hfac U.1 V.1

/-- Normalized `1 / N` trace `IsPosDefTrace` corollary for `SU(N)` / `U(N)` Wilson gauge theory. -/
theorem unitaryGroup_normalized_trace_is_pos_def (N : ℕ) :
    IsPosDefTrace (fun U : Matrix.unitaryGroup (Fin N) ℂ => (Matrix.trace U.1).re / (N : ℝ)) := by
  obtain ⟨M, φ, hcont, hfac⟩ := unitaryGroup_trace_is_pos_def N
  let c : ℝ := Real.sqrt ((N : ℝ)⁻¹)
  refine ⟨M, fun r U => c * φ r U, fun r => continuous_const.mul (hcont r), fun U V => ?_⟩
  dsimp only
  dsimp only at hfac
  rw [div_eq_mul_inv, hfac U V, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hc : c * c = (N : ℝ)⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg N))
  calc φ r U * φ r V * (N : ℝ)⁻¹
      = (c * c) * (φ r U * φ r V) := by rw [hc]; ring
    _ = (c * φ r U) * (c * φ r V) := by ring

end SubGoal2LiteralHaarOSRP

#print axioms SubGoal2LiteralHaarOSRP.half_lattice_time_reflection_and_three_way_action_split
#print axioms SubGoal2LiteralHaarOSRP.literal_wilson_crossing_schur_kernel_os_rp
#print axioms SubGoal2LiteralHaarOSRP.concrete_unitary_matrix_trace_is_pos_def
#print axioms SubGoal2LiteralHaarOSRP.unitaryGroup_trace_is_pos_def
#print axioms SubGoal2LiteralHaarOSRP.unitaryGroup_normalized_trace_is_pos_def
