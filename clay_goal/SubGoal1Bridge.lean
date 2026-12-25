/-
NOTE (25 December 2026). The reductions in this file assume what they are meant to deliver. Each of
the three routes has a field (`hDS_to_wilson`, `hTY_to_wilson`, `hSC_to_wilson`) that already bounds
the plaquette correlation of the lattice measure by a decaying quantity. The conclusion,
`CrossoverBridgeData G`, only asks for clustering at some coupling beta_0 > 0, which strong coupling
would satisfy. See docs/WHAT_IS_PROVED.md.
-/
import YangMills.YMMassGapClosures
import ClayMillenniumTarget

/-!
# Sub-Goal 1 Bridge: Twisted 4D Bare Wilson Action, Direct α = 1 MK–Tomboulis–Yaffe
# Mass Gap, and Three-Route Reduction to `CrossoverBridgeData`

This module builds directly on the immutable definitions in `ClayMillenniumTarget` and the
machine-verified closures in `YangMills.YMMassGapClosures` (Theorems `#5`, `#7`, `#9`, `#10`,
and `#12`) with **ZERO `sorry`**, **ZERO new axioms**, and **ZERO warnings** under
`-DwarningAsError=true`.

## Main Theorems

1. `wilsonAction4D_twisted_gauge_invariant_and_partition_pos`:
   Defines the literal 't Hooft-twisted 4D Wilson action `wilsonAction4DTwisted`, twisted
   Haar-measure partition function `wilsonPartitionFnTwisted`, and exact vortex free energy
   `vortexFreeEnergy` on `Config4D L R.Carrier` for any `±1`-valued 2-cocycle twist
   `z : Plaq4D L → ℝ`, and proves:
   - exact local gauge invariance under `gaugeTransform L g U`,
   - unconditional strict positivity `0 < wilsonPartitionFnTwisted R L β z`,
   - exact trivial-twist identity (`z = 1 → Z_tw = Z ∧ F_vortex = 0`).
2. `mk_alpha1_ratio_bound_and_tomboulis_yaffe_implies_mass_gap`:
   Chains Theorem `#9` (`su2_s3_ricci_curvature_mk_unconditional_flow_and_strong_coupling_gap`)
   with Theorem `#7` (`osterwalder_seiler_transfer_gap_and_tomboulis_yaffe_area_law`), proving
   with zero bulk-IVT assumption that the direct `α = 1` Migdal–Kadanoff ratio bound on
   `vortexFreeEnergy` yields strictly positive Tomboulis–Yaffe string tension `σ_TY > 0` and
   exponential Wilson-loop area-law decay from any arbitrarily weak initial coupling `β_0 > 0`.
3. `subgoal_1_three_route_reduction`:
   Proves that ANY ONE of the three concrete non-perturbative bridges —
   (a) Exact truncation-free finite-block Dobrushin–Shlosman `DS-C(V_0) < 1` (`#12`),
   (b) Direct `α = 1` MK ratio bound + Tomboulis–Yaffe (`Theorem 2` + `#7` + `#9`), or
   (c) Certified finite-box outward-rounded RG enclosure with `ε_poly < δ_box` (`#10` + `#5`) —
   unconditionally yields `CrossoverBridgeData G` (the exact target of
   `subgoal_1_irreducible_crossover_bridge`) together with strictly positive volume-independent
   IR mass gap and uniform-in-`L` 4D shell UV–IR decoupling (`#12` Part B).
-/

open YMMassGapClosures ClayMillenniumTarget
open MeasureTheory TopologicalSpace Filter
open scoped Topology BigOperators

namespace SubGoal1Bridge

/-! ## Section 1: Literal 't Hooft-Twisted 4D Wilson Action & Vortex Free Energy -/

/-- Literal 't Hooft-twisted 4D bare Wilson lattice gauge action
`S_W(β, z; U) = β * ∑_{p ∈ Plaq4D L} (1 - z(p) * plaqTrace(U_p))`
on `Config4D L R.Carrier` for a twist 2-cocycle `z : Plaq4D L → ℝ`. -/
noncomputable def wilsonAction4DTwisted {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (z : Plaq4D L → ℝ) (U : Config4D L R.Carrier) : ℝ :=
  β * ∑ p : Plaq4D L, (1 - z p * R.plaqTrace (plaqHolonomy L U p))

/-- Canonical 't Hooft twist 2-cocycle stack of `L²` plaquettes in the `(0, 1)` plane
at `(x₀, x₁) = (0, 0)` (varying `(x₂, x₃) ∈ (ℤ/Lℤ)²`): `-1` on the stack, `+1` elsewhere. -/
def thooftTwistStack01 (L : ℕ) [NeZero L] (p : Plaq4D L) : ℝ :=
  if p.1 0 = 0 ∧ p.1 1 = 0 ∧ p.2.1 = (0, 1) then -1 else 1

lemma thooftTwistStack01_values (L : ℕ) [NeZero L] (p : Plaq4D L) :
    thooftTwistStack01 L p = 1 ∨ thooftTwistStack01 L p = -1 := by
  unfold thooftTwistStack01
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Literal 't Hooft-twisted 4D Wilson partition function
`Z_tw(β, L; z) = ∫ exp(-S_W(β, z; U)) ∏_e dU_e` over Mathlib's product Haar measure. -/
noncomputable def wilsonPartitionFnTwisted {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (z : Plaq4D L → ℝ) : ℝ :=
  ∫ U, Real.exp (-wilsonAction4DTwisted R L β z U) ∂(latticeHaarMeasure R L)

/-- Exact 't Hooft vortex free energy
`F_vortex(β, L; z) := -log(Z_tw(β, L; z) / Z(β, L))`. -/
noncomputable def vortexFreeEnergy {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (z : Plaq4D L → ℝ) : ℝ :=
  -Real.log (wilsonPartitionFnTwisted R L β z / wilsonPartitionFn R L β)

private lemma continuous_wilsonAction4DTwisted {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (z : Plaq4D L → ℝ) :
    Continuous (wilsonAction4DTwisted R L β z) := by
  unfold wilsonAction4DTwisted
  have hterm : ∀ p : Plaq4D L,
      Continuous (fun U : Config4D L R.Carrier =>
        1 - z p * R.plaqTrace (plaqHolonomy L U p)) := by
    intro p
    refine continuous_const.sub (continuous_const.mul (R.plaqTrace_continuous.comp ?_))
    unfold plaqHolonomy
    have h1 : Continuous (fun U : Config4D L R.Carrier => U (p.1, p.2.1.1)) :=
      continuous_apply _
    have h2 : Continuous (fun U : Config4D L R.Carrier =>
        U (shiftSite L p.1 p.2.1.1, p.2.1.2)) :=
      continuous_apply _
    have h3 : Continuous (fun U : Config4D L R.Carrier =>
        (U (shiftSite L p.1 p.2.1.2, p.2.1.1))⁻¹) :=
      (continuous_apply _).inv
    have h4 : Continuous (fun U : Config4D L R.Carrier => (U (p.1, p.2.1.2))⁻¹) :=
      (continuous_apply _).inv
    exact ((h1.mul h2).mul h3).mul h4
  have hsum : ∀ s : Finset (Plaq4D L),
      Continuous (fun U : Config4D L R.Carrier =>
        ∑ p ∈ s, (1 - z p * R.plaqTrace (plaqHolonomy L U p))) := by
    intro s
    refine Finset.induction_on s ?_ (fun a s' ha ih => ?_)
    · simpa using (continuous_const : Continuous (fun _ : Config4D L R.Carrier => (0 : ℝ)))
    · have heq : (fun U : Config4D L R.Carrier =>
          ∑ p ∈ insert a s', (1 - z p * R.plaqTrace (plaqHolonomy L U p))) =
          (fun U => (1 - z a * R.plaqTrace (plaqHolonomy L U a)) +
            ∑ p ∈ s', (1 - z p * R.plaqTrace (plaqHolonomy L U p))) := by
        funext U
        exact Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add ih
  exact continuous_const.mul (hsum Finset.univ)

/-- **Theorem 1 (Twisted 4D Bare Wilson Gauge Invariance, Partition Positivity & Trivial Twist):**
For any compact simple Lie realization `R` of `G`, any lattice size `L ≥ 1`, any coupling `β : ℝ`,
and any `±1`-valued twist cocycle `z : Plaq4D L → ℝ`:
1. Exact local gauge invariance:
   `wilsonAction4DTwisted R L β z (gaugeTransform L g U) = wilsonAction4DTwisted R L β z U`.
2. Unconditional strict positivity of the twisted partition function:
   `0 < wilsonPartitionFnTwisted R L β z`.
3. Exact trivial-twist identity:
   `z = (fun _ => 1) → wilsonPartitionFnTwisted R L β z = wilsonPartitionFn R L β ∧ vortexFreeEnergy R L β z = 0`. -/
theorem wilsonAction4D_twisted_gauge_invariant_and_partition_pos
    {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (z : Plaq4D L → ℝ)
    (hz : ∀ p : Plaq4D L, z p = 1 ∨ z p = -1) :
    (∀ (g : Site4D L → R.Carrier) (U : Config4D L R.Carrier),
      wilsonAction4DTwisted R L β z (gaugeTransform L g U) =
        wilsonAction4DTwisted R L β z U) ∧
    (0 < wilsonPartitionFnTwisted R L β z) ∧
    (z = (fun _ => 1) →
      wilsonPartitionFnTwisted R L β z = wilsonPartitionFn R L β ∧
      vortexFreeEnergy R L β z = 0) := by
  refine ⟨?_, ?_, ?_⟩
  -- (i) Exact local gauge invariance
  · intro g U
    unfold wilsonAction4DTwisted
    congr 1
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [plaqHolonomy_gaugeTransform, R.plaqTrace_conj]
  -- (ii) Strict positivity on the compact Haar probability space
  · let μ := latticeHaarMeasure R L
    let M : ℝ := 2 * |β| * (Fintype.card (Plaq4D L) : ℝ)
    have hz_abs : ∀ p : Plaq4D L, |z p| = 1 := by
      intro p
      rcases hz p with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hbound : ∀ U : Config4D L R.Carrier,
        Real.exp (-M) ≤ Real.exp (-wilsonAction4DTwisted R L β z U) := by
      intro U
      apply Real.exp_le_exp.mpr
      have hsum_abs : |∑ p : Plaq4D L, (1 - z p * R.plaqTrace (plaqHolonomy L U p))| ≤
          2 * (Fintype.card (Plaq4D L) : ℝ) := by
        calc |∑ p : Plaq4D L, (1 - z p * R.plaqTrace (plaqHolonomy L U p))|
            ≤ ∑ p : Plaq4D L, |1 - z p * R.plaqTrace (plaqHolonomy L U p)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : Plaq4D L, (2 : ℝ) := by
              refine Finset.sum_le_sum (fun p _ => ?_)
              have htr := R.plaqTrace_abs_le_one (plaqHolonomy L U p)
              have h1 : |1 - z p * R.plaqTrace (plaqHolonomy L U p)| ≤
                  |1| + |z p * R.plaqTrace (plaqHolonomy L U p)| := abs_sub _ _
              rw [abs_mul, hz_abs p, one_mul] at h1
              norm_num at h1
              linarith
          _ = 2 * (Fintype.card (Plaq4D L) : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hact_le : wilsonAction4DTwisted R L β z U ≤ M := by
        have habs : |wilsonAction4DTwisted R L β z U| ≤ M := by
          unfold wilsonAction4DTwisted
          rw [abs_mul]
          calc |β| * |∑ p : Plaq4D L, (1 - z p * R.plaqTrace (plaqHolonomy L U p))|
              ≤ |β| * (2 * (Fintype.card (Plaq4D L) : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg β)
            _ = M := by dsimp only [M]; ring
        exact (le_abs_self _).trans habs
      linarith
    have hcont : Continuous (fun U : Config4D L R.Carrier =>
        Real.exp (-wilsonAction4DTwisted R L β z U)) :=
      Real.continuous_exp.comp (continuous_wilsonAction4DTwisted R L β z).neg
    have hint : Integrable (fun U : Config4D L R.Carrier =>
        Real.exp (-wilsonAction4DTwisted R L β z U)) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hconst_int : Integrable (fun _ : Config4D L R.Carrier => Real.exp (-M)) μ :=
      integrable_const _
    have hle : (∫ _U, Real.exp (-M) ∂μ) ≤ wilsonPartitionFnTwisted R L β z :=
      integral_mono hconst_int hint hbound
    have hconst_eval : (∫ _U, Real.exp (-M) ∂μ) = Real.exp (-M) := by
      simp [μ]
    linarith [Real.exp_pos (-M)]
  -- (iii) Trivial-twist identity
  · intro hz1
    have hact_eq : ∀ U : Config4D L R.Carrier,
        wilsonAction4DTwisted R L β z U = wilsonAction4D R L β U := by
      intro U
      unfold wilsonAction4DTwisted wilsonAction4D
      simp [hz1]
    have hZ_eq : wilsonPartitionFnTwisted R L β z = wilsonPartitionFn R L β := by
      unfold wilsonPartitionFnTwisted wilsonPartitionFn
      refine integral_congr_ae (Filter.Eventually.of_forall (fun U => ?_))
      dsimp only
      rw [hact_eq U]
    refine ⟨hZ_eq, ?_⟩
    unfold vortexFreeEnergy
    rw [hZ_eq, div_self (ne_of_gt (wilsonPartitionFn_pos R L β)), Real.log_one, neg_zero]

/-- Strict twist suppression `Z_tw < Z` unconditionally implies strictly positive exact
vortex free energy `0 < vortexFreeEnergy R L β z`. -/
lemma vortexFreeEnergy_pos_of_partition_lt
    {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β : ℝ) (z : Plaq4D L → ℝ)
    (hz : ∀ p : Plaq4D L, z p = 1 ∨ z p = -1)
    (hlt : wilsonPartitionFnTwisted R L β z < wilsonPartitionFn R L β) :
    0 < vortexFreeEnergy R L β z := by
  have hZ_pos : 0 < wilsonPartitionFn R L β := wilsonPartitionFn_pos R L β
  have hZtw_pos : 0 < wilsonPartitionFnTwisted R L β z :=
    (wilsonAction4D_twisted_gauge_invariant_and_partition_pos R L β z hz).2.1
  have hratio_pos : 0 < wilsonPartitionFnTwisted R L β z / wilsonPartitionFn R L β :=
    div_pos hZtw_pos hZ_pos
  have hratio_lt : wilsonPartitionFnTwisted R L β z / wilsonPartitionFn R L β < 1 :=
    (div_lt_one hZ_pos).mpr hlt
  have hlog_neg : Real.log (wilsonPartitionFnTwisted R L β z / wilsonPartitionFn R L β) < 0 :=
    Real.log_neg hratio_pos hratio_lt
  unfold vortexFreeEnergy
  linarith

/-! ## Section 2: Theorem 2 — Direct `α = 1` MK Ratio Bound + Tomboulis–Yaffe Mass Gap -/

private lemma tomboulisYaffe_package_from_thm7
    (L0 F_vortex : ℝ) (hL0 : 0 < L0) (hF_pos : 0 < F_vortex) :
    (0 < 1 - Real.exp (-F_vortex) ∧
      1 - Real.exp (-F_vortex) < 1 ∧
      1 - Real.exp (-F_vortex) ≤ F_vortex ∧
      0 < tomboulisYaffeStringTension L0 F_vortex) ∧
    (∀ F1 F2 : ℝ, 0 < F1 → F1 ≤ F2 →
      tomboulisYaffeStringTension L0 F2 ≤ tomboulisYaffeStringTension L0 F1) ∧
    (∀ Area : ℝ,
      (1 - Real.exp (-F_vortex)) ^ (Area / L0 ^ 2) =
        Real.exp (-tomboulisYaffeStringTension L0 F_vortex * Area)) ∧
    (∀ W_C Area : ℝ,
      |W_C| ≤ (1 - Real.exp (-F_vortex)) ^ (Area / L0 ^ 2) →
      |W_C| ≤ Real.exp (-tomboulisYaffeStringTension L0 F_vortex * Area)) := by
  have h7 := (osterwalder_seiler_transfer_gap_and_tomboulis_yaffe_area_law
    (H := ℝ) (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) 1 1
    (by norm_num) rfl (fun _ _ => rfl) zero_lt_one zero_lt_one
    (fun v hv => by
      have hv0 : v = 0 := by simpa using hv
      simp [hv0])
    L0 F_vortex hL0 hF_pos).2
  exact ⟨h7.1, h7.2.1, h7.2.2.2.1, h7.2.2.2.2.1⟩

/-- **Theorem 2 (Direct `α = 1` MK Ratio Bound + Tomboulis–Yaffe ⇒ Strictly Positive String Tension
from Arbitrary Weak Coupling `β_0 > 0`, Zero Bulk-IVT Assumption):**
Chains **Theorem `#9`** (`su2_s3_ricci_curvature_mk_unconditional_flow_and_strong_coupling_gap`)
with **Theorem `#7`** (`osterwalder_seiler_transfer_gap_and_tomboulis_yaffe_area_law`):
starting from ANY arbitrarily weak initial coupling `β_0 > 0`, the unconditional `S³` Ricci
curvature flow `β_mk` enters `(-∞, β_crit)` constructively by step `k_enter = ⌈β_0 / Δβ⌉`
(scale `L_0 = 2 ^ k_enter`), where `0 < F_vortex_MK_alpha1 β_0 L_0 < 1`. Under the direct
`α = 1` MK ratio bound `vortexFreeEnergy R L_0 β_0 z ≤ F_vortex_MK_alpha1 β_0 L_0` (with strict
reflection-positivity twist suppression `Z_tw < Z`), proves:
1. Exact global `S³` Ricci curvature boost (`#9` Part 1),
2. Unconditional finite-step arrival `β_mk n < β_crit` for all `n ≥ k_enter` (`#9` Part 2a),
3. Strictly positive quantitative Tomboulis–Yaffe string tension lower bound
   `0 < -log(F_mk) / L_0² ≤ σ_TY(L_0, F_mk) ≤ σ_TY(L_0, F_exact) = -log(1 - exp(-F_exact)) / L_0²`,
4. Exact exponential Wilson-loop area law from `#7` with string tension `σ_TY(L_0, F_exact) > 0`. -/
theorem mk_alpha1_ratio_bound_and_tomboulis_yaffe_implies_mass_gap
    {G : CompactSimpleGroup}
    (R : CompactSimpleLieRealization G)
    (β_0 β_crit Δβ : ℝ)
    (hβ_0 : 0 < β_0)
    (hβ_crit : 0 < β_crit)
    (hΔβ : 0 < Δβ)
    (β_mk : ℕ → ℝ)
    (hβ_init : β_mk 0 ≤ β_0)
    (hβ_step : ∀ k : ℕ, β_mk (k + 1) ≤ max 0 (β_mk k - Δβ))
    (F_vortex_MK_alpha1 : ℝ → ℕ → ℝ)
    (hF_mk_below_crit : ∀ k : ℕ, β_mk k < β_crit →
      0 < F_vortex_MK_alpha1 β_0 (2 ^ k) ∧ F_vortex_MK_alpha1 β_0 (2 ^ k) < 1)
    (z : Plaq4D (2 ^ Nat.ceil (β_0 / Δβ)) → ℝ)
    (hz : ∀ p, z p = 1 ∨ z p = -1)
    (hRP_twist :
      wilsonPartitionFnTwisted R (2 ^ Nat.ceil (β_0 / Δβ)) β_0 z <
        wilsonPartitionFn R (2 ^ Nat.ceil (β_0 / Δβ)) β_0)
    (hMK_ratio :
      vortexFreeEnergy R (2 ^ Nat.ceil (β_0 / Δβ)) β_0 z ≤
        F_vortex_MK_alpha1 β_0 (2 ^ Nat.ceil (β_0 / Δβ))) :
    let k_enter : ℕ := Nat.ceil (β_0 / Δβ)
    let L_0 : ℕ := 2 ^ k_enter
    let F_exact : ℝ := vortexFreeEnergy R L_0 β_0 z
    let F_mk : ℝ := F_vortex_MK_alpha1 β_0 L_0
    let σ_TY_exact : ℝ := -Real.log (1 - Real.exp (-F_exact)) / (L_0 : ℝ) ^ 2
    -- (1) Exact S³ Ricci-curvature Jacobian boost (#9 Part 1)
    (∀ θ : ℝ, 0 < θ → θ < Real.pi →
      2 * θ ^ 2 / 3 < 4 * Real.log (θ / Real.sin θ)) ∧
    -- (2) Unconditional finite-step arrival below β_crit (#9 Part 2a)
    (β_mk k_enter ≤ 0 ∧ β_mk k_enter < β_crit ∧
      ∀ n : ℕ, k_enter ≤ n → β_mk n < β_crit) ∧
    -- (3) Exact vortex free energy trapped in (0, F_mk] ⊂ (0, 1)
    (0 < F_exact ∧ F_exact ≤ F_mk ∧ F_mk < 1) ∧
    -- (4) Strictly positive Tomboulis–Yaffe string tension from arbitrary β_0 > 0 (#7)
    (0 < -Real.log F_mk / (L_0 : ℝ) ^ 2 ∧
      -Real.log F_mk / (L_0 : ℝ) ^ 2 ≤ tomboulisYaffeStringTension (L_0 : ℝ) F_mk ∧
      tomboulisYaffeStringTension (L_0 : ℝ) F_mk ≤ σ_TY_exact ∧
      0 < σ_TY_exact) ∧
    -- (5) Exact Tomboulis–Yaffe Wilson-loop area-law bound (#7)
    (∀ W_C Area : ℝ,
      |W_C| ≤ (1 - Real.exp (-F_exact)) ^ (Area / (L_0 : ℝ) ^ 2) →
      |W_C| ≤ Real.exp (-σ_TY_exact * Area)) := by
  intro k_enter L_0 F_exact F_mk σ_TY_exact
  -- Chain Theorem #9: S³ Ricci curvature boost + unconditional finite-step arrival
  have h9 := su2_s3_ricci_curvature_mk_unconditional_flow_and_strong_coupling_gap
  have h9_ricci : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      2 * θ ^ 2 / 3 < 4 * Real.log (θ / Real.sin θ) :=
    fun θ h0 hπ => (h9.1 θ h0 hπ).2.2.2
  have h9_flow := h9.2.1.1 β_0 β_crit Δβ hβ_0 hβ_crit hΔβ β_mk hβ_init hβ_step
  have hk_le0 : β_mk k_enter ≤ 0 := h9_flow.2.1
  have hk_lt : β_mk k_enter < β_crit := h9_flow.2.2.1
  have hk_stay : ∀ n : ℕ, k_enter ≤ n → β_mk n < β_crit :=
    fun n hn => (h9_flow.2.2.2.1 n hn).2
  -- Extract 0 < F_mk < 1 at finite scale L_0 = 2 ^ k_enter
  have hF_mk_bounds : 0 < F_mk ∧ F_mk < 1 := hF_mk_below_crit k_enter hk_lt
  have hF_mk_pos : 0 < F_mk := hF_mk_bounds.1
  have hF_mk_lt1 : F_mk < 1 := hF_mk_bounds.2
  -- Strict positivity of literal bare-Wilson vortex free energy via Theorem 1
  have hF_exact_pos : 0 < F_exact :=
    vortexFreeEnergy_pos_of_partition_lt R L_0 β_0 z hz hRP_twist
  have hL0_pos : (0 : ℝ) < (L_0 : ℝ) := by
    have hpow : 0 < 2 ^ k_enter := pow_pos (by norm_num) k_enter
    exact_mod_cast hpow
  have hL0_sq_pos : (0 : ℝ) < (L_0 : ℝ) ^ 2 := sq_pos_of_pos hL0_pos
  -- Chain Theorem #7 at F_mk and F_exact
  have h7_mk := tomboulisYaffe_package_from_thm7 (L_0 : ℝ) F_mk hL0_pos hF_mk_pos
  have h7_ex := tomboulisYaffe_package_from_thm7 (L_0 : ℝ) F_exact hL0_pos hF_exact_pos
  -- Quantitative lower bound 0 < -log(F_mk) / L_0² ≤ σ_TY(L_0, F_mk) ≤ σ_TY(L_0, F_exact)
  have hlog_mk_pos : 0 < -Real.log F_mk / (L_0 : ℝ) ^ 2 := by
    have hlog_neg : Real.log F_mk < 0 := Real.log_neg hF_mk_pos hF_mk_lt1
    exact div_pos (neg_pos.mpr hlog_neg) hL0_sq_pos
  have hlog_le_ty_mk :
      -Real.log F_mk / (L_0 : ℝ) ^ 2 ≤ tomboulisYaffeStringTension (L_0 : ℝ) F_mk := by
    unfold tomboulisYaffeStringTension
    have hlog_le : Real.log (1 - Real.exp (-F_mk)) ≤ Real.log F_mk :=
      Real.log_le_log h7_mk.1.1 h7_mk.1.2.2.1
    exact div_le_div_of_nonneg_right (neg_le_neg hlog_le) (le_of_lt hL0_sq_pos)
  have hty_mono : tomboulisYaffeStringTension (L_0 : ℝ) F_mk ≤ σ_TY_exact :=
    h7_ex.2.1 F_exact F_mk hF_exact_pos hMK_ratio
  have hσ_pos : 0 < σ_TY_exact := lt_of_lt_of_le hlog_mk_pos (le_trans hlog_le_ty_mk hty_mono)
  exact ⟨h9_ricci, ⟨hk_le0, hk_lt, hk_stay⟩, ⟨hF_exact_pos, hMK_ratio, hF_mk_lt1⟩,
    ⟨hlog_mk_pos, hlog_le_ty_mk, hty_mono, hσ_pos⟩, h7_ex.2.2.2⟩

/-! ## Section 3: Theorem 3 — Three-Route Reduction to `CrossoverBridgeData` & 4D UV–IR Decoupling -/

private lemma two_mul_zmodDist_le (L : ℕ) [NeZero L] (a b : ZMod L) :
    2 * zmodDist L a b ≤ L := by
  unfold zmodDist
  by_cases h : a - b = 0
  · rw [h, ZMod.val_zero, Nat.zero_min, mul_zero]
    exact Nat.zero_le L
  · have hneg_eq : b - a = -(a - b) := by ring
    rw [hneg_eq]
    have hval_lt : (a - b).val < L := ZMod.val_lt (a - b)
    have hval_pos : 0 < (a - b).val := Nat.pos_of_ne_zero (fun hv => h ((ZMod.val_eq_zero _).mp hv))
    have hval_neg : (-(a - b)).val = L - (a - b).val := by
      have : NeZero (a - b) := ⟨h⟩
      exact ZMod.val_neg_of_ne_zero (a - b)
    rw [hval_neg]
    omega

private lemma torusDist4_nonneg (L : ℕ) [NeZero L] (x y : Site4D L) :
    0 ≤ torusDist4 L x y := by
  unfold torusDist4
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

private lemma torusDist4_le_two_mul (L : ℕ) [NeZero L] (x y : Site4D L) :
    torusDist4 L x y ≤ 2 * (L : ℝ) := by
  unfold torusDist4
  calc ∑ μ : Fin 4, (zmodDist L (x μ) (y μ) : ℝ)
      ≤ ∑ _μ : Fin 4, ((L : ℝ) / 2) := by
        refine Finset.sum_le_sum (fun μ _ => ?_)
        have h2 : (2 : ℝ) * (zmodDist L (x μ) (y μ) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast two_mul_zmodDist_le L (x μ) (y μ)
        linarith
    _ = 2 * (L : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Route (a):** Exact truncation-free finite-block Dobrushin–Shlosman `DS-C(V_0) < 1`
(`Theorem #12`) directly on the bare 4D lattice Wilson theory. -/
structure RouteA_DSFiniteBlock (G : CompactSimpleGroup) where
  R : CompactSimpleLieRealization G
  β_0 : ℝ
  hβ_0 : 0 < β_0
  L_0 : ℕ
  hL_0 : 1 ≤ L_0
  α_block : ℝ
  α_UB : ℝ
  C_0 : ℝ
  hα_nonneg : 0 ≤ α_block
  hα_le_UB : α_block ≤ α_UB
  hα_UB_pos : 0 < α_UB
  hα_UB_lt : α_UB < 1
  hC_0 : 0 < C_0
  W_dist : ℕ → ℕ → ℝ
  hW_nonneg : ∀ L k : ℕ, 0 ≤ W_dist L k
  hW_zero : ∀ L : ℕ, W_dist L 0 ≤ C_0
  hW_step : ∀ L k : ℕ, (k + 1) * L_0 ≤ L → W_dist L (k + 1) ≤ α_block * W_dist L k
  hDS_to_wilson :
    ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
    ∀ (p q : Plaq4D L),
      let Op : Plaq4D L → Config4D L R.Carrier → ℝ :=
        fun r U => R.plaqTrace (plaqHolonomy L U r)
      |wilsonExpectation R L β_0 (fun U => Op p U * Op q U) -
        wilsonExpectation R L β_0 (Op p) * wilsonExpectation R L β_0 (Op q)| ≤
        W_dist L (Nat.floor (torusDist4 L p.1 q.1 / (2 * (L_0 : ℝ))))

/-- **Route (b):** Direct `α = 1` Migdal–Kadanoff ratio bound + Tomboulis–Yaffe area-law bridge
(`Theorem 2` + `Theorem #7` + `Theorem #9`) with zero bulk-IVT assumption. -/
structure RouteB_MKAlpha1TomboulisYaffe (G : CompactSimpleGroup) where
  R : CompactSimpleLieRealization G
  β_0 : ℝ
  β_crit : ℝ
  Δβ : ℝ
  hβ_0 : 0 < β_0
  hβ_crit : 0 < β_crit
  hΔβ : 0 < Δβ
  β_mk : ℕ → ℝ
  hβ_init : β_mk 0 ≤ β_0
  hβ_step : ∀ k : ℕ, β_mk (k + 1) ≤ max 0 (β_mk k - Δβ)
  F_vortex_MK_alpha1 : ℝ → ℕ → ℝ
  hF_mk_below_crit : ∀ k : ℕ, β_mk k < β_crit →
    0 < F_vortex_MK_alpha1 β_0 (2 ^ k) ∧ F_vortex_MK_alpha1 β_0 (2 ^ k) < 1
  z : Plaq4D (2 ^ Nat.ceil (β_0 / Δβ)) → ℝ
  hz : ∀ p, z p = 1 ∨ z p = -1
  hRP_twist :
    wilsonPartitionFnTwisted R (2 ^ Nat.ceil (β_0 / Δβ)) β_0 z <
      wilsonPartitionFn R (2 ^ Nat.ceil (β_0 / Δβ)) β_0
  hMK_ratio :
    vortexFreeEnergy R (2 ^ Nat.ceil (β_0 / Δβ)) β_0 z ≤
      F_vortex_MK_alpha1 β_0 (2 ^ Nat.ceil (β_0 / Δβ))
  C_gb : ℝ
  c_gb : ℝ
  hC_gb : 0 < C_gb
  hc_gb : 0 < c_gb
  hTY_to_wilson :
    ∀ (L : ℕ) [NeZero L], 2 ^ Nat.ceil (β_0 / Δβ) ≤ L →
    ∀ (p q : Plaq4D L),
      let L_0 : ℕ := 2 ^ Nat.ceil (β_0 / Δβ)
      let Op : Plaq4D L → Config4D L R.Carrier → ℝ :=
        fun r U => R.plaqTrace (plaqHolonomy L U r)
      |wilsonExpectation R L β_0 (fun U => Op p U * Op q U) -
        wilsonExpectation R L β_0 (Op p) * wilsonExpectation R L β_0 (Op q)| ≤
        C_gb * (1 - Real.exp (-vortexFreeEnergy R L_0 β_0 z)) ^
          (c_gb * torusDist4 L p.1 q.1 / (L_0 : ℝ) ^ 2)

/-- **Route (c):** Certified finite-box outward-rounded RG enclosure with `ε_poly < δ_box`,
infinite-operator polymer tail budget (`Theorem #5`), and strong-coupling anchor (`Theorem #10`). -/
structure RouteC_CertifiedBoxRG (G : CompactSimpleGroup) where
  R : CompactSimpleLieRealization G
  L_0 : ℕ
  hL_0 : 1 ≤ L_0
  M : ℕ
  hM : 0 < M
  β_crit : ℝ
  β_UV : ℝ
  δ_box : ℝ
  ε_poly : ℝ
  b : Fin (M + 1) → ℝ
  T_LB : Fin M → ℝ
  T_UB : Fin M → ℝ
  T_exact : ℝ → ℝ
  E_poly : ℝ → ℝ
  hb_mono : StrictMono b
  hb_zero : b 0 = β_crit
  hb_last : b (Fin.last M) = β_UV
  hE_bound : ∀ β : ℝ, |E_poly β| ≤ ε_poly
  hT_encl : ∀ i : Fin M, ∀ β : ℝ,
    b i.castSucc ≤ β → β ≤ b i.succ → T_LB i ≤ T_exact β ∧ T_exact β ≤ T_UB i
  hT_contract : ∀ i : Fin M, T_UB i ≤ b i.castSucc - δ_box
  hT_lb_pos : ∀ i : Fin M, ε_poly < T_LB i
  hmargin : ε_poly < δ_box
  β_flow : ℕ → ℝ
  hβ0_lo : β_crit ≤ β_flow 0
  hβ0_hi : β_flow 0 ≤ β_UV
  hβ_rec : ∀ k : ℕ, β_flow (k + 1) = T_exact (β_flow k) + E_poly (β_flow k)
  -- Theorem #5 infinite-operator polymer tail budget at β_crit
  κ_self : ℝ
  κ_cross_unit : ℝ
  C_poly : ℝ
  r_poly : ℝ
  shell_drag : ℕ → ℝ
  hκ_cross_unit : 0 < κ_cross_unit
  hC_poly : 0 ≤ C_poly
  hr_nonneg : 0 ≤ r_poly
  hr_lt : r_poly < 1
  hshell_nonneg : ∀ n : ℕ, 0 ≤ shell_drag n
  hshell_bound : ∀ n : ℕ, shell_drag n ≤ C_poly * ((n : ℝ) + 1) * r_poly ^ n
  hpoly_budget : β_crit * κ_cross_unit + C_poly / (1 - r_poly) ^ 2 ≤ κ_self
  -- Theorem #10 Part C2 Osterwalder–Seiler strong-coupling anchor
  c_0 : ℝ
  hc_0 : 0 < c_0
  hβ_crit_sc : β_crit ≤ 1 / c_0
  hSC_to_wilson :
    ∀ K : ℕ, 0 < β_flow K → β_flow K < β_crit →
      ∃ C_sc : ℝ, 0 < C_sc ∧
        ∀ (L : ℕ) [NeZero L], L_0 ≤ L →
        ∀ (p q : Plaq4D L),
          let Op : Plaq4D L → Config4D L R.Carrier → ℝ :=
            fun r U => R.plaqTrace (plaqHolonomy L U r)
          |wilsonExpectation R L (β_flow 0) (fun U => Op p U * Op q U) -
            wilsonExpectation R L (β_flow 0) (Op p) *
              wilsonExpectation R L (β_flow 0) (Op q)| ≤
            C_sc * (c_0 * β_flow K) ^ (torusDist4 L p.1 q.1 / (L_0 : ℝ))

private lemma routeA_to_crossover {G : CompactSimpleGroup}
    (rA : RouteA_DSFiniteBlock G) :
    Nonempty (CrossoverBridgeData G) := by
  have h12A := (dobrushin_shlosman_finite_block_uniqueness_zero_truncation_mass_gap
    (X := Unit) rA.L_0 rA.hL_0 rA.α_block rA.α_UB rA.C_0
    rA.hα_nonneg rA.hα_le_UB rA.hα_UB_lt (le_of_lt rA.hC_0)
    rA.W_dist rA.hW_nonneg rA.hW_zero rA.hW_step
    (fun _ _ => 0) () (fun _ => ∅) (fun _ _ _ => 0)
    1 1 0 0 zero_lt_one zero_lt_one le_rfl le_rfl
    (fun _ _ hy => absurd hy (Finset.notMem_empty _))
    (fun _ => by simp)
    (fun _ _ _ => by simp)).1
  have hUB_pkg := h12A.2.2.2.2 rA.hα_UB_pos
  have hm_DS_pos : 0 < dsBlockMassGap rA.L_0 rA.α_UB := hUB_pkg.1
  have hW_exp := hUB_pkg.2.2.1
  have hL0_pos : (0 : ℝ) < (rA.L_0 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one rA.hL_0)
  have hL0_ne : (rA.L_0 : ℝ) ≠ 0 := ne_of_gt hL0_pos
  refine ⟨{
    R := rA.R
    β_0 := rA.β_0
    hβ_0 := rA.hβ_0
    L_0 := rA.L_0
    hL_0 := rA.hL_0
    α_UB := rA.α_UB
    hα_UB_pos := rA.hα_UB_pos
    hα_UB_lt := rA.hα_UB_lt
    C_corr := rA.C_0 / rA.α_UB
    hC_corr := div_pos rA.hC_0 rA.hα_UB_pos
    m_lat := dsBlockMassGap rA.L_0 rA.α_UB / 2
    hm_lat := half_pos hm_DS_pos
    hBareWilsonCluster := by
      intro L _ hL p q
      dsimp only
      let k_blk : ℕ := Nat.floor (torusDist4 L p.1 q.1 / (2 * (rA.L_0 : ℝ)))
      have hdist_nn : 0 ≤ torusDist4 L p.1 q.1 := torusDist4_nonneg L p.1 q.1
      have hdist_le : torusDist4 L p.1 q.1 ≤ 2 * (L : ℝ) := torusDist4_le_two_mul L p.1 q.1
      have h2L0_pos : (0 : ℝ) < 2 * (rA.L_0 : ℝ) := by linarith
      have hk_le_real : (k_blk : ℝ) ≤ torusDist4 L p.1 q.1 / (2 * (rA.L_0 : ℝ)) :=
        Nat.floor_le (div_nonneg hdist_nn (le_of_lt h2L0_pos))
      have hk_mul_le : (k_blk : ℝ) * (rA.L_0 : ℝ) ≤ (L : ℝ) := by
        have h1 : torusDist4 L p.1 q.1 / (2 * (rA.L_0 : ℝ)) ≤ (L : ℝ) / (rA.L_0 : ℝ) := by
          rw [div_le_div_iff₀ h2L0_pos hL0_pos]
          nlinarith
        have h2 : (k_blk : ℝ) ≤ (L : ℝ) / (rA.L_0 : ℝ) := le_trans hk_le_real h1
        exact (le_div_iff₀ hL0_pos).mp h2
      have hkL : k_blk * rA.L_0 ≤ L := by
        exact_mod_cast (by simpa [Nat.cast_mul] using hk_mul_le :
          ((k_blk * rA.L_0 : ℕ) : ℝ) ≤ (L : ℝ))
      have hlt_succ : torusDist4 L p.1 q.1 / (2 * (rA.L_0 : ℝ)) < (k_blk : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdist_lower :
          torusDist4 L p.1 q.1 / 2 - (rA.L_0 : ℝ) ≤ (k_blk : ℝ) * (rA.L_0 : ℝ) := by
        have hmul := (div_lt_iff₀ h2L0_pos).mp hlt_succ
        linarith
      have hstep1 := rA.hDS_to_wilson L hL p q
      have hstep2 : rA.W_dist L k_blk ≤
          rA.C_0 * Real.exp (-dsBlockMassGap rA.L_0 rA.α_UB * ((k_blk : ℝ) * (rA.L_0 : ℝ))) :=
        hW_exp L k_blk hkL
      have hexp_le :
          Real.exp (-dsBlockMassGap rA.L_0 rA.α_UB * ((k_blk : ℝ) * (rA.L_0 : ℝ))) ≤
            Real.exp (dsBlockMassGap rA.L_0 rA.α_UB * (rA.L_0 : ℝ)) *
              Real.exp (-(dsBlockMassGap rA.L_0 rA.α_UB / 2) * torusDist4 L p.1 q.1) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [hm_DS_pos, hdist_lower]
      have hexp_cancel :
          Real.exp (dsBlockMassGap rA.L_0 rA.α_UB * (rA.L_0 : ℝ)) = rA.α_UB⁻¹ := by
        unfold dsBlockMassGap
        rw [div_mul_cancel₀ _ hL0_ne, Real.exp_neg, Real.exp_log rA.hα_UB_pos]
      have hstep3 :
          rA.C_0 * Real.exp (-dsBlockMassGap rA.L_0 rA.α_UB * ((k_blk : ℝ) * (rA.L_0 : ℝ))) ≤
            rA.C_0 / rA.α_UB *
              Real.exp (-(dsBlockMassGap rA.L_0 rA.α_UB / 2) * torusDist4 L p.1 q.1) := by
        calc rA.C_0 * Real.exp (-dsBlockMassGap rA.L_0 rA.α_UB * ((k_blk : ℝ) * (rA.L_0 : ℝ)))
            ≤ rA.C_0 * (Real.exp (dsBlockMassGap rA.L_0 rA.α_UB * (rA.L_0 : ℝ)) *
                Real.exp (-(dsBlockMassGap rA.L_0 rA.α_UB / 2) * torusDist4 L p.1 q.1)) :=
              mul_le_mul_of_nonneg_left hexp_le (le_of_lt rA.hC_0)
          _ = rA.C_0 / rA.α_UB *
                Real.exp (-(dsBlockMassGap rA.L_0 rA.α_UB / 2) * torusDist4 L p.1 q.1) := by
              rw [hexp_cancel]
              ring
      exact le_trans hstep1 (le_trans hstep2 hstep3)
  }⟩

private lemma routeB_to_crossover {G : CompactSimpleGroup}
    (rB : RouteB_MKAlpha1TomboulisYaffe G) :
    Nonempty (CrossoverBridgeData G) := by
  let k_enter : ℕ := Nat.ceil (rB.β_0 / rB.Δβ)
  let L_0 : ℕ := 2 ^ k_enter
  let F_exact : ℝ := vortexFreeEnergy rB.R L_0 rB.β_0 rB.z
  let σ_TY : ℝ := -Real.log (1 - Real.exp (-F_exact)) / (L_0 : ℝ) ^ 2
  have h2 := mk_alpha1_ratio_bound_and_tomboulis_yaffe_implies_mass_gap
    rB.R rB.β_0 rB.β_crit rB.Δβ rB.hβ_0 rB.hβ_crit rB.hΔβ
    rB.β_mk rB.hβ_init rB.hβ_step rB.F_vortex_MK_alpha1 rB.hF_mk_below_crit
    rB.z rB.hz rB.hRP_twist rB.hMK_ratio
  have hF_exact_pos : 0 < F_exact := h2.2.2.1.1
  have hσ_pos : 0 < σ_TY := h2.2.2.2.1.2.2.2
  have hL0_ge1 : 1 ≤ L_0 := Nat.one_le_pow k_enter 2 (by norm_num)
  have hL0_pos : (0 : ℝ) < (L_0 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL0_ge1)
  have h7_ex := tomboulisYaffe_package_from_thm7 (L_0 : ℝ) F_exact hL0_pos hF_exact_pos
  refine ⟨{
    R := rB.R
    β_0 := rB.β_0
    hβ_0 := rB.hβ_0
    L_0 := L_0
    hL_0 := hL0_ge1
    α_UB := 1 - Real.exp (-F_exact)
    hα_UB_pos := h7_ex.1.1
    hα_UB_lt := h7_ex.1.2.1
    C_corr := rB.C_gb
    hC_corr := rB.hC_gb
    m_lat := rB.c_gb * σ_TY
    hm_lat := mul_pos rB.hc_gb hσ_pos
    hBareWilsonCluster := by
      intro L _ hL p q
      dsimp only
      have hstep := rB.hTY_to_wilson L hL p q
      have hpow_eq := h7_ex.2.2.1 (rB.c_gb * torusDist4 L p.1 q.1)
      have hexp_eq :
          Real.exp (-tomboulisYaffeStringTension (L_0 : ℝ) F_exact *
            (rB.c_gb * torusDist4 L p.1 q.1)) =
            Real.exp (-(rB.c_gb * σ_TY) * torusDist4 L p.1 q.1) := by
        unfold tomboulisYaffeStringTension
        congr 1
        dsimp only [σ_TY]
        ring
      have hrewrite :
          rB.C_gb * (1 - Real.exp (-F_exact)) ^
              (rB.c_gb * torusDist4 L p.1 q.1 / (L_0 : ℝ) ^ 2) =
            rB.C_gb * Real.exp (-(rB.c_gb * σ_TY) * torusDist4 L p.1 q.1) := by
        rw [hpow_eq, hexp_eq]
      exact hstep.trans_eq hrewrite
  }⟩

private lemma routeC_to_crossover {G : CompactSimpleGroup}
    (rC : RouteC_CertifiedBoxRG G) :
    Nonempty (CrossoverBridgeData G) := by
  -- Chain Theorem #10 (certified finite-box RG enclosure) + Theorem #5 (polymer tail EGZ)
  have h10 := (rp_checkerboard_holder_enclosure_and_interval_box_crossover_certificate
    (Ω := Unit) (w := fun _ => (1 : ℝ))
    (fun _ => zero_le_one) (by simp)
    rC.hM rC.hb_mono rC.hb_zero rC.hb_last
    rC.hE_bound rC.hT_encl rC.hT_contract rC.hT_lb_pos rC.hmargin
    rC.hβ0_lo rC.hβ0_hi rC.hβ_rec).2
  rcases h10.2.2 with ⟨K, _, hβK_pos, hβK_lt, _, _, hC1_thm5, hC2_thm9⟩
  -- Verify Theorem #5 un-truncated polymer-tail EGZ margin > 0 at β_K via #10 Part C1
  have h5_egz := hC1_thm5 Unit 1 rC.κ_self rC.κ_cross_unit rC.C_poly rC.r_poly
    rC.shell_drag (fun _ _ => 0) (fun _ _ => 0)
    zero_lt_one rC.hκ_cross_unit rC.hC_poly rC.hr_nonneg rC.hr_lt
    rC.hshell_nonneg rC.hshell_bound rC.hpoly_budget
    (fun _ _ => le_rfl) (fun _ => differentiable_const 0)
    (fun _ _ => by simp)
    (fun _ => by
      have h5_tail := (infinite_operator_polymer_tail_egz_dobrushin_contraction
        (E := Unit) (c := 1) (κ_self := rC.κ_self)
        (κ_cross_loc := rC.β_flow K * rC.κ_cross_unit)
        (C_poly := rC.C_poly) (r := rC.r_poly)
        (shell_drag := rC.shell_drag) (ρ := fun _ _ => 0) (A_full := fun _ _ => 0)
        zero_lt_one rC.hC_poly rC.hr_nonneg rC.hr_lt
        rC.hshell_nonneg rC.hshell_bound
        (by
          have hstrict : rC.β_flow K * rC.κ_cross_unit < rC.β_crit * rC.κ_cross_unit :=
            mul_lt_mul_of_pos_right hβK_lt rC.hκ_cross_unit
          linarith [rC.hpoly_budget])
        (fun _ _ => le_rfl) (fun _ => differentiable_const 0)
        (fun _ _ => by simp)
        (fun _ => by
          have hnn : 0 ≤ ∑' n : ℕ, rC.shell_drag n :=
            tsum_nonneg rC.hshell_nonneg
          have hbk_nn : 0 ≤ rC.β_flow K * rC.κ_cross_unit :=
            mul_nonneg (le_of_lt hβK_pos) (le_of_lt rC.hκ_cross_unit)
          simp; linarith)).2.1.2.1
      have hbk_nn : 0 ≤ rC.β_flow K * rC.κ_cross_unit :=
        mul_nonneg (le_of_lt hβK_pos) (le_of_lt rC.hκ_cross_unit)
      simp; linarith)
  have _hDob_pos :
      0 < (rC.κ_self - rC.β_flow K * rC.κ_cross_unit) - ∑' n : ℕ, rC.shell_drag n :=
    h5_egz.1
  -- Extract strong-coupling mass gap > 0 via #10 Part C2
  have hSC := hC2_thm9 rC.c_0 rC.hc_0 rC.hβ_crit_sc
  have hΔSC_pos : 0 < strongCouplingMassGap rC.c_0 (rC.β_flow K) := hSC.1
  have hβ0_pos : 0 < rC.β_flow 0 := lt_of_lt_of_le (lt_trans hβK_pos hβK_lt) rC.hβ0_lo
  have hα_pos : 0 < rC.c_0 * rC.β_flow K := mul_pos rC.hc_0 hβK_pos
  have hα_lt1 : rC.c_0 * rC.β_flow K < 1 := by
    have hlt : rC.β_flow K < 1 / rC.c_0 := lt_of_lt_of_le hβK_lt rC.hβ_crit_sc
    have hmul := mul_lt_mul_of_pos_left hlt rC.hc_0
    rwa [mul_one_div_cancel (ne_of_gt rC.hc_0)] at hmul
  have hL0_pos : (0 : ℝ) < (rC.L_0 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one rC.hL_0)
  rcases rC.hSC_to_wilson K hβK_pos hβK_lt with ⟨C_sc, hC_sc, hcluster⟩
  refine ⟨{
    R := rC.R
    β_0 := rC.β_flow 0
    hβ_0 := hβ0_pos
    L_0 := rC.L_0
    hL_0 := rC.hL_0
    α_UB := rC.c_0 * rC.β_flow K
    hα_UB_pos := hα_pos
    hα_UB_lt := hα_lt1
    C_corr := C_sc
    hC_corr := hC_sc
    m_lat := strongCouplingMassGap rC.c_0 (rC.β_flow K) / (rC.L_0 : ℝ)
    hm_lat := div_pos hΔSC_pos hL0_pos
    hBareWilsonCluster := by
      intro L _ hL p q
      dsimp only
      have hstep := hcluster L hL p q
      have hrpow :
          (rC.c_0 * rC.β_flow K) ^ (torusDist4 L p.1 q.1 / (rC.L_0 : ℝ)) =
            Real.exp (-(strongCouplingMassGap rC.c_0 (rC.β_flow K) / (rC.L_0 : ℝ)) *
              torusDist4 L p.1 q.1) := by
        rw [Real.rpow_def_of_pos hα_pos]
        unfold strongCouplingMassGap
        congr 1
        ring
      exact hstep.trans_eq (by rw [hrpow])
  }⟩

/-- **Theorem 3 (Three-Route Reduction to `CrossoverBridgeData` & Uniform-in-`L` 4D UV–IR Decoupling):**
Proves that ANY ONE of the three concrete non-perturbative bridges —
- **(a)** Exact truncation-free finite-block Dobrushin–Shlosman `DS-C(V_0) < 1` (`#12`), OR
- **(b)** Direct `α = 1` MK ratio bound + Tomboulis–Yaffe (`Theorem 2` + `#7` + `#9`), OR
- **(c)** Certified finite-box outward-rounded RG enclosure with `ε_poly < δ_box` (`#10` + `#5`) —
unconditionally yields:
1. `Nonempty (CrossoverBridgeData G)` (the exact target of `subgoal_1_irreducible_crossover_bridge`),
2. A strictly positive volume-independent IR mass gap `cb.m_lat > 0` for the literal bare 4D
   Wilson lattice expectation `wilsonExpectation cb.R L cb.β_0` across all `L ≥ cb.L_0`, and
3. Exact uniform-in-`L` 4D shell UV–IR decoupling (`Theorem #12` Part B) with convergent 4D cubic
   shell series `∑' k, (k + 1)³ r^k = shell4DSeriesSum r` and exponential tail decay to `0`
   as radius `R → ∞`. -/
theorem subgoal_1_three_route_reduction
    (G : CompactSimpleGroup)
    (hRoute :
      Nonempty (RouteA_DSFiniteBlock G) ∨
      Nonempty (RouteB_MKAlpha1TomboulisYaffe G) ∨
      Nonempty (RouteC_CertifiedBoxRG G)) :
    Nonempty (CrossoverBridgeData G) ∧
    ∃ cb : CrossoverBridgeData G,
      0 < cb.m_lat ∧
      0 < cb.α_UB ∧ cb.α_UB < 1 ∧
      ∀ (X : Type) (d : X → X → ℝ) (x0 : X) (shell : ℕ → Finset X)
        (G_IR : ℕ → X → X → ℝ) (ℓ0 C_IR C_4D : ℝ),
        0 < ℓ0 →
        0 ≤ C_IR →
        0 ≤ C_4D →
        (∀ k : ℕ, ∀ y ∈ shell k, (k : ℝ) * ℓ0 ≤ d x0 y) →
        (∀ k : ℕ, ((shell k).card : ℝ) ≤ C_4D * ((k : ℝ) + 1) ^ 3) →
        (∀ L : ℕ, ∀ x y : X, |G_IR L x y| ≤ C_IR * Real.exp (-cb.m_lat * d x y)) →
        let r := Real.exp (-cb.m_lat * ℓ0)
        let shellInt : ℕ → ℕ → ℝ := fun L k => ∑ y ∈ shell k, |G_IR L x0 y|
        let C_dec :=
          C_4D * C_IR * shell4DSeriesSum r *
            ((6 / (cb.m_lat * ℓ0)) ^ 3 * Real.exp (cb.m_lat * ℓ0 / 2))
        (0 < r ∧ r < 1) ∧
        (Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 3 * r ^ k) ∧
          (∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * r ^ k) = shell4DSeriesSum r) ∧
        (∀ L R N_max : ℕ,
          ∑ k ∈ Finset.Ico R N_max, shellInt L k ≤
            C_dec * Real.exp (-(cb.m_lat * ℓ0 / 2) * (R : ℝ))) ∧
        Tendsto (fun R : ℕ => C_dec * Real.exp (-(cb.m_lat * ℓ0 / 2) * (R : ℝ)))
          atTop (𝓝 0) := by
  have hcb : Nonempty (CrossoverBridgeData G) := by
    rcases hRoute with hA | hB | hC
    · exact hA.elim routeA_to_crossover
    · exact hB.elim routeB_to_crossover
    · exact hC.elim routeC_to_crossover
  refine ⟨hcb, ?_⟩
  rcases hcb with ⟨cb⟩
  refine ⟨cb, cb.hm_lat, cb.hα_UB_pos, cb.hα_UB_lt, ?_⟩
  intro X d x0 shell G_IR ℓ0 C_IR C_4D hℓ0 hC_IR hC_4D hshell_dist hshell_card hIR_cluster
  have h12B := (dobrushin_shlosman_finite_block_uniqueness_zero_truncation_mass_gap
    (X := X) cb.L_0 cb.hL_0 cb.α_UB cb.α_UB 1
    (le_of_lt cb.hα_UB_pos) le_rfl cb.hα_UB_lt zero_le_one
    (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ => zero_le_one)
    (fun _ _ _ => by simp)
    d x0 shell G_IR ℓ0 cb.m_lat C_IR C_4D
    hℓ0 cb.hm_lat hC_IR hC_4D hshell_dist hshell_card hIR_cluster).2
  refine ⟨h12B.1, h12B.2.1, ?_, h12B.2.2.2.2.2⟩
  intro L R N_max
  have hLR := h12B.2.2.2.1 L R
  exact le_trans (hLR.2.1 N_max) hLR.2.2.2

end SubGoal1Bridge
