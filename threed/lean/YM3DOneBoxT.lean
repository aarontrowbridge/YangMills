import Mathlib

/-
Credit. The criterion formalised here is not new. A test on one box for three-dimensional SU(2) lattice gauge theory is due
to Sussman and Alpöge (2026, unvetted manuscript); see also Francescato (hexagon:2612.00919) and Rémondière
(Zenodo 24287758). The purity argument goes back to OpenAI and Grover (arXiv:2611.07400), the idea of steps by one unit to
SYLforge. What this file adds is a formal proof for countable spectra, with the thresholds stated below.
That the Wilson theory satisfies `BoxSystem3D` is known but not formalised. The hypothesis on the box number is open in
the continuum. File names of internal notes in the comments refer to an unpublished workspace.
-/

/-!
# Complete 3D One-Box Criterion (`Module T`) & Cube-Only Telescoping Theorem

Self-contained Lean 4 formalization of Item 1 of `CLOSE3D.md` (with polymorphic
sector-reusable operator trace inequalities for both slab and flux-aware tests):

1. **Section 1 — Elementary Box Functions (`phi`, `phiInv`, `U_step`, `barrierC`):**
   Exact properties of `φ(r) = 2 ln(1 + r) − ln(1 + r²)`, its closed-form inverse
   `φ⁻¹(a) = (1 − √(2 e⁻ᵃ − 1)) / (1 + √(2 e⁻ᵃ − 1))`, the spatial-stretch map
   `U_u(r) = φ⁻¹(2u ln(1 + r) − ln(1 + r²ᵘ))`, and the Lyapunov barrier function
   `C(b) = ((1+b)/(1−b)) ((1+b²)/b ln(1+b) − b ln b)`, including:
   - `strictMonoOn_phi`, `phi_phiInv`, `phiInv_phi`, `strictMonoOn_phiInv`
   - `barrierC_strictMonoOn` on `(0, 1/4]`
   - `log_U_step_le_barrierC`: exact differential bound `ln(U_u(r)) − ln r ≤ (u − 1) C(b)`
     whenever `0 < r ≤ 1/4`, `1 ≤ u`, and `U_u(r) ≤ b ≤ 1/4`.

2. **Section 2 — Polymorphic Positive Spectrum & Countable Trace-Class Operator Traces:**
   Formulated first for finite nonnegative spectra `S : PosSpectrum ι`, then lifted cleanly
   via finite truncations `S.truncShift n → S` to ANY countable trace-class nonnegative
   spectrum `S : TraceClassSpectrum` (including the infinite-dimensional 3D `SU(2)` Wilson
   transfer matrix, arbitrary `Countable ι` via `TraceClassSpectrum.ofCountable`, and any
   symmetry / centre-flux subsector via `TraceClassSpectrum.restrict`):
   - `defect_nonneg`: `D_T(t) = 2 ln Tr(T^t) − ln Tr(T^{2t}) ≥ 0`
   - `log_Z_rpow_le`: Hölder / subadditivity `ln Tr(T^{ut}) ≤ u ln Tr(T^t)` for `u ≥ 1`
   - `excitedSum_le_effRatio`: `D_T(t) < ln 2 → ∑_{j ≠ top} (λ_j / λ_top)^t ≤ r_T(t) < 1`
   - `spectral_gap_of_defect_le_phi`: strict positive mass gap `−ln(λ_j / λ_top) ≥ −ln r / t`
   - `lemma_time`: `D_T(t) < ln 2 → r_T(ut) ≤ r_T(t)^u` for all `u ≥ 1`
   - `lemma_loss`: `D_T(t) < ln 2 ∧ r_T(t) ≤ 1/4 → u ln Z(2t) − ln Z(2ut) ≤ u ln(1 + r²) − ln(1 + r²ᵘ)`

3. **Section 3 — Complete 3D Two-Axis Step, Lyapunov Barrier & Certified Thresholds:**
   For any 3D reflection-positive symmetric trace-class box system `B : BoxSystem3D`:
   - `two_axis_step_3d`: passes `D_slab(s) ≤ φ(r)` to `D_slab(s + 1) ≤ φ((U_u(U_u(r)))^u)`
   - `lyapunov_barrier_induction_3d`: general analytic Lyapunov barrier for any `L ≥ 1`
     proving `HasUniformMassGap L μ` (uniform spectral gap `≥ μ > 0` and exponential
     decay `D_slab(s) ≤ φ(exp(−μ s))` for EVERY `s ≥ L`)
   - Sound rational `atanh` log-sandwich certificate checker (`checkFullCert`).

4. **Section 4 — Cube-Only Version `Δ_cube(L) = 8 ln Z(L³) − ln Z((2L)³)` (C187):**
   - `cube_telescoping_identity`: `Δ_cube(L) = 4 D₁(L) + 2 D₂(L) + D_slab(L)`
   - `cube_dominates_slab`: `D_slab(L) ≤ Δ_cube(L)` by reflection positivity alone
   - `checkFullCert_cube_sound`: the EXACT SAME sharp thresholds suffice for `Δ_cube(L)` alone.

5. **Section 7 — Concrete Infinite-Dimensional Trace-Class `BoxSystem3D` Witnesses:**
   - `geomBoxSystem3D`: geometric-series 3D box system `Z(a,b,c) = ∑_{n=0}^∞ q^{n a b c}`
     with infinitely many strictly positive eigenvalues, certified at `L = 2` (`q = 1/2`).
   - `su2CasimirBoxSystem3D`: exact `SU(2)` Casimir heat-kernel 3D box system
     `Z(a,b,c) = ∑_{n=0}^∞ exp(-α n(n+2) a b c)`, certified at `L = 2` (`α = 1`).
-/

set_option autoImplicit false

namespace YM3DOneBoxT

open scoped BigOperators
open Finset Set Real

/-! ## Section 1: Elementary Box Functions (`phi`, `phiInv`, `U_step`, `barrierC`) -/

/-- Two-level box defect function `φ(r) = 2 ln(1 + r) − ln(1 + r²)`. -/
noncomputable def phi (r : ℝ) : ℝ :=
  2 * Real.log (1 + r) - Real.log (1 + r ^ 2)

/-- Closed-form inverse of `φ` on `[0, ln 2)`. -/
noncomputable def phiInv (a : ℝ) : ℝ :=
  (1 - Real.sqrt (2 * Real.exp (-a) - 1)) / (1 + Real.sqrt (2 * Real.exp (-a) - 1))

/-- Raw stretched defect `y_u(r) = 2u ln(1 + r) − ln(1 + r²ᵘ)`. -/
noncomputable def stretchY (u r : ℝ) : ℝ :=
  2 * u * Real.log (1 + r) - Real.log (1 + r ^ (2 * u))

/-- One transverse spatial stretch `U_u(r) = φ⁻¹(2u ln(1 + r) − ln(1 + r²ᵘ))`. -/
noncomputable def U_step (u r : ℝ) : ℝ :=
  phiInv (stretchY u r)

/-- Auxiliary factor `H(b) = ((1 + b²)/b) ln(1 + b) − b ln b` inside the Lyapunov barrier. -/
noncomputable def barrierH (b : ℝ) : ℝ :=
  (1 + b ^ 2) / b * Real.log (1 + b) - b * Real.log b

/-- Analytic Lyapunov barrier constant `C(b) = ((1 + b)/(1 − b)) H(b)`. -/
noncomputable def barrierC (b : ℝ) : ℝ :=
  (1 + b) / (1 - b) * barrierH b

lemma phi_zero : phi 0 = 0 := by
  simp [phi]

lemma phi_one : phi 1 = Real.log 2 := by
  unfold phi
  norm_num
  ring

lemma phi_eq_neg_log_purity {r : ℝ} (hr : -1 < r) :
    phi r = -Real.log ((1 + r ^ 2) / (1 + r) ^ 2) := by
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < 1 + r ^ 2 := by positivity
  unfold phi
  rw [Real.log_div h2.ne' (pow_pos h1 2).ne', Real.log_pow]
  push_cast
  ring

lemma exp_neg_phi {r : ℝ} (hr : -1 < r) :
    Real.exp (-phi r) = (1 + r ^ 2) / (1 + r) ^ 2 := by
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < 1 + r ^ 2 := by positivity
  rw [phi_eq_neg_log_purity hr, neg_neg, Real.exp_log (div_pos h2 (pow_pos h1 2))]

lemma hasDerivAt_phi {r : ℝ} (hr : -1 < r) :
    HasDerivAt phi (2 * (1 - r) / ((1 + r) * (1 + r ^ 2))) r := by
  have h1 : 1 + r ≠ 0 := by linarith
  have h2 : 1 + r ^ 2 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun x : ℝ => 2 * Real.log (1 + x)) (2 * (1 / (1 + r))) r := by
    have := ((hasDerivAt_id r).const_add 1).log h1
    simpa [one_div] using this.const_mul 2
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2)) (2 * r / (1 + r ^ 2)) r := by
    have hsq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).const_add 1)
    simpa using hsq.log h2
  have hsub : HasDerivAt phi (2 * (1 / (1 + r)) - 2 * r / (1 + r ^ 2)) r := hd1.sub hd2
  refine hsub.congr_deriv ?_
  field_simp [h1, h2]
  ring

lemma continuousAt_phi {r : ℝ} (hr : -1 < r) : ContinuousAt phi r :=
  (hasDerivAt_phi hr).continuousAt

lemma continuousOn_phi : ContinuousOn phi (Set.Icc 0 1) := by
  intro r hr
  exact (continuousAt_phi (by linarith [hr.1])).continuousWithinAt

lemma strictMonoOn_phi : StrictMonoOn phi (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuousOn_phi
  intro r hr
  rw [interior_Icc] at hr
  rw [(hasDerivAt_phi (by linarith [hr.1])).deriv]
  have h1 : 0 < 1 - r := by linarith [hr.2]
  have h2 : 0 < 1 + r := by linarith [hr.1]
  have h3 : 0 < 1 + r ^ 2 := by positivity
  positivity

lemma phi_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ phi r := by
  rw [← phi_zero]
  exact strictMonoOn_phi.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1⟩ hr0

lemma phi_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : 0 < phi r := by
  rw [← phi_zero]
  exact strictMonoOn_phi ⟨le_rfl, zero_le_one⟩ ⟨hr0.le, hr1⟩ hr0

lemma phi_lt_log_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : phi r < Real.log 2 := by
  rw [← phi_one]
  exact strictMonoOn_phi ⟨hr0, hr1.le⟩ ⟨zero_le_one, le_rfl⟩ hr1

lemma two_exp_neg_sub_one_pos {a : ℝ} (ha : a < Real.log 2) :
    0 < 2 * Real.exp (-a) - 1 := by
  have h1 : Real.exp a < 2 := by
    calc Real.exp a < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ha
      _ = 2 := Real.exp_log (by norm_num)
  have hpos : 0 < Real.exp a := Real.exp_pos a
  have h2 : 1 < 2 * Real.exp (-a) := by
    rw [Real.exp_neg]
    calc 1 = Real.exp a * (Real.exp a)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ < 2 * (Real.exp a)⁻¹ := by nlinarith [inv_pos.mpr hpos]
  linarith

lemma sqrt_two_exp_neg_sub_one_le_one {a : ℝ} (ha0 : 0 ≤ a) :
    Real.sqrt (2 * Real.exp (-a) - 1) ≤ 1 := by
  have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc Real.sqrt (2 * Real.exp (-a) - 1) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one

lemma phiInv_zero : phiInv 0 = 0 := by
  unfold phiInv
  norm_num

lemma phiInv_mem_Ico {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < Real.log 2) :
    0 ≤ phiInv a ∧ phiInv a < 1 := by
  set s := Real.sqrt (2 * Real.exp (-a) - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (two_exp_neg_sub_one_pos ha1)
  have hs_le : s ≤ 1 := sqrt_two_exp_neg_sub_one_le_one ha0
  unfold phiInv
  change 0 ≤ (1 - s) / (1 + s) ∧ (1 - s) / (1 + s) < 1
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

lemma phiInv_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < Real.log 2) : 0 < phiInv a := by
  set s := Real.sqrt (2 * Real.exp (-a) - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (two_exp_neg_sub_one_pos ha1)
  have hlt : 2 * Real.exp (-a) - 1 < 1 := by
    have : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hs_lt : s < 1 := by
    calc s < Real.sqrt 1 := Real.sqrt_lt_sqrt (two_exp_neg_sub_one_pos ha1).le hlt
      _ = 1 := Real.sqrt_one
  unfold phiInv
  change 0 < (1 - s) / (1 + s)
  exact div_pos (by linarith) (by linarith)

lemma phi_phiInv {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < Real.log 2) : phi (phiInv a) = a := by
  set s := Real.sqrt (2 * Real.exp (-a) - 1)
  have hpos : 0 < 2 * Real.exp (-a) - 1 := two_exp_neg_sub_one_pos ha1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 2 * Real.exp (-a) - 1 := Real.sq_sqrt hpos.le
  have hr := phiInv_mem_Ico ha0 ha1
  rw [phi_eq_neg_log_purity (by linarith [hr.1])]
  have halg : (1 + phiInv a ^ 2) / (1 + phiInv a) ^ 2 = Real.exp (-a) := by
    unfold phiInv
    change (1 + ((1 - s) / (1 + s)) ^ 2) / (1 + (1 - s) / (1 + s)) ^ 2 = Real.exp (-a)
    have h1s : 1 + s ≠ 0 := by linarith
    field_simp [h1s]
    nlinarith [hs_sq]
  rw [halg, Real.log_exp]
  ring

lemma phiInv_phi {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : phiInv (phi r) = r := by
  have ha0 : 0 ≤ phi r := phi_nonneg hr0 hr1.le
  have ha1 : phi r < Real.log 2 := phi_lt_log_two hr0 hr1
  have hr' := phiInv_mem_Ico ha0 ha1
  exact strictMonoOn_phi.injOn ⟨hr'.1, hr'.2.le⟩ ⟨hr0, hr1.le⟩ (phi_phiInv ha0 ha1)

lemma strictMonoOn_phiInv : StrictMonoOn phiInv (Set.Ico 0 (Real.log 2)) := by
  intro a ha b hb hab
  by_contra h
  push Not at h
  have hra := phiInv_mem_Ico ha.1 ha.2
  have hrb := phiInv_mem_Ico hb.1 hb.2
  have hphi := strictMonoOn_phi.monotoneOn ⟨hrb.1, hrb.2.le⟩ ⟨hra.1, hra.2.le⟩ h
  rw [phi_phiInv hb.1 hb.2, phi_phiInv ha.1 ha.2] at hphi
  linarith

lemma continuousAt_phiInv {a : ℝ} (ha : a < Real.log 2) : ContinuousAt phiInv a := by
  have hpos : 0 < 2 * Real.exp (-a) - 1 := two_exp_neg_sub_one_pos ha
  have hs_pos : 0 < Real.sqrt (2 * Real.exp (-a) - 1) := Real.sqrt_pos.mpr hpos
  have hinner : ContinuousAt (fun x : ℝ => Real.sqrt (2 * Real.exp (-x) - 1)) a :=
    (((Real.continuous_exp.comp continuous_neg).const_mul 2).sub continuous_const).sqrt.continuousAt
  exact (continuousAt_const.sub hinner).div (continuousAt_const.add hinner) (by linarith)

lemma hasDerivAt_phiInv {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < Real.log 2) :
    HasDerivAt phiInv
      (((1 + phiInv a) * (1 + phiInv a ^ 2)) / (2 * (1 - phiInv a))) a := by
  set s := Real.sqrt (2 * Real.exp (-a) - 1)
  have hpos : 0 < 2 * Real.exp (-a) - 1 := two_exp_neg_sub_one_pos ha1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 2 * Real.exp (-a) - 1 := Real.sq_sqrt hpos.le
  have h1s : 1 + s ≠ 0 := by linarith
  have hd_inner : HasDerivAt (fun x : ℝ => 2 * Real.exp (-x) - 1) (-2 * Real.exp (-a)) a := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) a := (hasDerivAt_id a).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-a) * (-1)) a :=
      (Real.hasDerivAt_exp (-a)).comp a hneg
    have hmul := hexp.const_mul 2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul.sub_const 1
  have hd_s : HasDerivAt (fun x : ℝ => Real.sqrt (2 * Real.exp (-x) - 1))
      ((-2 * Real.exp (-a)) / (2 * s)) a :=
    hd_inner.sqrt hpos.ne'
  have hd_phiInv : HasDerivAt phiInv
      ((-( -2 * Real.exp (-a) / (2 * s)) * (1 + s) -
        (1 - s) * (-2 * Real.exp (-a) / (2 * s))) / (1 + s) ^ 2) a := by
    have hnum : HasDerivAt (fun x : ℝ => 1 - Real.sqrt (2 * Real.exp (-x) - 1))
        (-((-2 * Real.exp (-a)) / (2 * s))) a := hd_s.const_sub 1
    have hden : HasDerivAt (fun x : ℝ => 1 + Real.sqrt (2 * Real.exp (-x) - 1))
        ((-2 * Real.exp (-a)) / (2 * s)) a := hd_s.const_add 1
    exact hnum.div hden h1s
  refine hd_phiInv.congr_deriv ?_
  have hr := phiInv_mem_Ico ha0 ha1
  have h1mr : 1 - phiInv a ≠ 0 := by linarith [hr.2]
  unfold phiInv at h1mr ⊢
  change _ = ((1 + (1 - s) / (1 + s)) * (1 + ((1 - s) / (1 + s)) ^ 2)) /
      (2 * (1 - (1 - s) / (1 + s)))
  field_simp [h1s, hs_pos.ne']
  nlinarith [hs_sq]

lemma stretchY_one {r : ℝ} : stretchY 1 r = phi r := by
  unfold stretchY phi
  have : r ^ (2 * (1 : ℝ)) = r ^ (2 : ℕ) := by norm_num
  rw [this]
  ring

lemma stretchY_zero {u : ℝ} (hu : 0 < u) : stretchY u 0 = 0 := by
  unfold stretchY
  rw [Real.zero_rpow (by linarith)]
  simp

lemma hasDerivAt_stretchY_v {r v : ℝ} (hr0 : 0 < r) :
    HasDerivAt (fun t : ℝ => stretchY t r)
      (2 * Real.log (1 + r) - 2 * r ^ (2 * v) * Real.log r / (1 + r ^ (2 * v))) v := by
  have hden : 1 + r ^ (2 * v) ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun t : ℝ => 2 * t * Real.log (1 + r)) (2 * Real.log (1 + r)) v := by
    have := ((hasDerivAt_id v).const_mul 2).mul_const (Real.log (1 + r))
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hd_pow : HasDerivAt (fun t : ℝ => 1 + r ^ (2 * t))
      (2 * r ^ (2 * v) * Real.log r) v := by
    have h1 : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 v := by
      simpa using (hasDerivAt_id v).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ => r ^ ((2 : ℝ) * t)) (Real.log r * 2 * r ^ (2 * v)) v :=
      HasDerivAt.const_rpow hr0 h1
    exact (h2.const_add 1).congr_deriv (by ring)
  exact hd1.sub (hd_pow.log hden)

lemma stretchY_strictMono_v {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictMonoOn (fun t : ℝ => stretchY t r) (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · exact fun v _ => (hasDerivAt_stretchY_v (v := v) hr0).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ici] at hv
    rw [(hasDerivAt_stretchY_v (v := v) hr0).deriv]
    have h1 : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
    have h2 : Real.log r < 0 := Real.log_neg hr0 hr1
    have h3 : 0 < r ^ (2 * v) := Real.rpow_pos_of_pos hr0 _
    have h4 : 0 < 1 + r ^ (2 * v) := by positivity
    have h5 : 0 < -(2 * r ^ (2 * v) * Real.log r / (1 + r ^ (2 * v))) := by
      have : 2 * r ^ (2 * v) * Real.log r / (1 + r ^ (2 * v)) < 0 :=
        div_neg_of_neg_of_pos (by nlinarith) h4
      linarith
    linarith

lemma stretchY_mono_r {u r₁ r₂ : ℝ} (hu : 1 ≤ u) (hr1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1) :
    stretchY u r₁ ≤ stretchY u r₂ := by
  let f : ℝ → ℝ := fun r => stretchY u r
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    intro r hr
    unfold f stretchY
    have h1r : (1 : ℝ) + r ≠ 0 := by linarith [hr.1]
    have h1 : ContinuousAt (fun x : ℝ => 2 * u * Real.log (1 + x)) r :=
      continuousAt_const.mul
        ((continuousAt_id.const_add 1).log (by simpa using h1r))
    have h2 : ContinuousAt (fun x : ℝ => Real.log (1 + x ^ (2 * u))) r := by
      have hp : ContinuousAt (fun x : ℝ => x ^ (2 * u)) r :=
        ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr (by linarith))
      have hden : (1 : ℝ) + r ^ (2 * u) ≠ 0 := by
        have := Real.rpow_nonneg hr.1 (2 * u)
        linarith
      exact (continuousAt_const.add hp).log (by simpa using hden)
    exact (h1.sub h2).continuousWithinAt
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (2 * u / (1 + r) - 2 * u * r ^ (2 * u - 1) / (1 + r ^ (2 * u))) r := by
    intro r hr
    have h1r : 1 + r ≠ 0 := by linarith [hr.1]
    have hden : 1 + r ^ (2 * u) ≠ 0 := by
      have := Real.rpow_nonneg hr.1.le (2 * u)
      linarith
    have hd1 : HasDerivAt (fun x : ℝ => 2 * u * Real.log (1 + x)) (2 * u / (1 + r)) r := by
      have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + r)) r := by
        simpa [one_div] using ((hasDerivAt_id r).const_add 1).log h1r
      exact (hlog.const_mul (2 * u)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => 1 + x ^ (2 * u)) (2 * u * r ^ (2 * u - 1)) r := by
      have := Real.hasDerivAt_rpow_const (p := 2 * u) (Or.inl hr.1.ne')
      exact this.const_add 1
    exact hd1.sub (hd2.log hden)
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    · intro r hr
      rw [interior_Icc] at hr
      exact (hderiv r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hderiv r hr).deriv]
      have h1r : 0 < 1 + r := by linarith [hr.1]
      have hden : 0 < 1 + r ^ (2 * u) := by
        have := Real.rpow_nonneg hr.1.le (2 * u)
        linarith
      have hpow_le : r ^ (2 * u - 1) ≤ 1 :=
        Real.rpow_le_one hr.1.le hr.2.le (by linarith)
      have hmul : r ^ (2 * u - 1) * r = r ^ (2 * u) := by
        rw [← Real.rpow_add_one hr.1.ne']
        ring_nf
      rw [sub_nonneg, div_le_div_iff₀ hden h1r]
      nlinarith [hr.1, hu, hpow_le, hmul]
  exact hmono ⟨hr1, le_trans h12 hr2⟩ ⟨le_trans hr1 h12, hr2⟩ h12

lemma stretchY_nonneg {u r : ℝ} (hu : 1 ≤ u) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ stretchY u r := by
  calc (0 : ℝ) = stretchY u 0 := (stretchY_zero (by linarith)).symm
    _ ≤ stretchY u r := stretchY_mono_r hu le_rfl hr0 hr1

lemma U_step_mono_r {u r₁ r₂ : ℝ} (hu : 1 ≤ u) (hr1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1)
    (hy2 : stretchY u r₂ < Real.log 2) :
    U_step u r₁ ≤ U_step u r₂ := by
  have hy12 := stretchY_mono_r hu hr1 h12 hr2
  have hy1_nn := stretchY_nonneg hu hr1 (le_trans h12 hr2)
  have hy2_nn := stretchY_nonneg hu (le_trans hr1 h12) hr2
  exact strictMonoOn_phiInv.monotoneOn ⟨hy1_nn, lt_of_le_of_lt hy12 hy2⟩ ⟨hy2_nn, hy2⟩ hy12

lemma U_step_ge_self {u r : ℝ} (hu : 1 ≤ u) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hy : stretchY u r < Real.log 2) :
    r ≤ U_step u r := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · unfold U_step
    rw [stretchY_zero (by linarith), phiInv_zero]
  · have h1 : phi r ≤ stretchY u r := by
      rw [← stretchY_one (r := r)]
      exact (stretchY_strictMono_v hrpos hr1).monotoneOn (Set.mem_Ici.mpr le_rfl) hu hu
    have hphi_nn : 0 ≤ phi r := phi_nonneg hr0 hr1.le
    have hphi_lt : phi r < Real.log 2 := phi_lt_log_two hr0 hr1
    have h2 : phiInv (phi r) ≤ phiInv (stretchY u r) :=
      strictMonoOn_phiInv.monotoneOn ⟨hphi_nn, hphi_lt⟩ ⟨le_trans hphi_nn h1, hy⟩ h1
    rwa [phiInv_phi hr0 hr1] at h2

/-- Exact derivative of the barrier helper `H(b)`. -/
lemma hasDerivAt_barrierH {b : ℝ} (hb : 0 < b) :
    HasDerivAt barrierH
      ((b / (1 + b) - Real.log (1 + b)) / b ^ 2 + Real.log (1 + b) +
        b / (1 + b) - Real.log b - 1) b := by
  have h1b : 0 < 1 + b := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => (1 + x ^ 2) / x) (1 - 1 / b ^ 2) b := by
    have hnum : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * b) b := by
      simpa using (hasDerivAt_pow 2 b).const_add 1
    have hq : HasDerivAt (fun x : ℝ => (1 + x ^ 2) / x)
        ((2 * b * b - (1 + b ^ 2) * 1) / b ^ 2) b :=
      hnum.div (hasDerivAt_id b) hb.ne'
    refine hq.congr_deriv ?_
    field_simp [hb.ne']
    ring
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + b)) b := by
    simpa [one_div] using ((hasDerivAt_id b).const_add 1).log h1b.ne'
  have hd3 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log b + 1) b := by
    have hm : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log b + b * b⁻¹) b :=
      (hasDerivAt_id b).mul (Real.hasDerivAt_log hb.ne')
    refine hm.congr_deriv ?_
    field_simp [hb.ne']
  have hd : HasDerivAt barrierH
      ((1 - 1 / b ^ 2) * Real.log (1 + b) + (1 + b ^ 2) / b * (1 / (1 + b)) - (Real.log b + 1)) b :=
    (hd1.mul hd2).sub hd3
  refine hd.congr_deriv ?_
  field_simp [hb.ne', h1b.ne']
  ring

/-- Elementary lower bound `(b / (1 + b) - log (1 + b)) ≥ -b² / 2` for `b ≥ 0`. -/
lemma div_sub_log_ge_neg_half_sq {b : ℝ} (hb : 0 ≤ b) :
    -(b ^ 2 / 2) ≤ b / (1 + b) - Real.log (1 + b) := by
  let f : ℝ → ℝ := fun x => x / (1 + x) - Real.log (1 + x) + x ^ 2 / 2
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (x ^ 2 * (2 + x) / (1 + x) ^ 2) x := by
    intro x hx
    have h1x : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ => t / (1 + t)) (1 / (1 + x) ^ 2) x := by
      have hq : HasDerivAt (fun t : ℝ => t / (1 + t))
          ((1 * (1 + x) - x * 1) / (1 + x) ^ 2) x :=
        (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) h1x.ne'
      refine hq.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa [one_div] using ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have hp := (hasDerivAt_pow 2 x).div_const 2
      refine hp.congr_deriv ?_
      ring
    refine ((h1.sub h2).add h3).congr_deriv ?_
    field_simp [h1x.ne']
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x (Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [(hderiv x (Set.mem_Ici.mpr hx0.le)).deriv]
      positivity
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hb hb
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- Elementary bound `x / (1 + x) ≤ log (1 + x)` for `x ≥ 0`. -/
lemma div_one_add_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have h := Real.add_one_le_exp (-Real.log (1 + x))
  rw [Real.exp_neg, Real.exp_log h1x] at h
  have halg : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [h1x.ne']
    ring
  linarith

lemma log_four_gt_138 : (138 / 100 : ℝ) < Real.log 4 := by
  have h2 : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    push_cast
    ring
  linarith

lemma log_five_gt_3_div_2 : (3 / 2 : ℝ) < Real.log 5 := by
  have he : Real.exp 1 < 272 / 100 := by
    linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp (3 / 2) ^ 2 < 25 := by
    rw [← Real.exp_natCast_mul]
    have hmul : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * (1 : ℝ) := by norm_num
    rw [hmul, Real.exp_natCast_mul]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 := by gcongr
      _ < 25 := by norm_num
  have hlt : Real.exp (3 / 2) < 5 := by
    nlinarith [Real.exp_pos (3 / 2)]
  calc (3 / 2 : ℝ) = Real.log (Real.exp (3 / 2)) := (Real.log_exp _).symm
    _ < Real.log 5 := Real.log_lt_log (Real.exp_pos _) hlt

lemma barrierH_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 4) : 0 < barrierH b := by
  unfold barrierH
  have hlog1 : 0 < Real.log (1 + b) := Real.log_pos (by linarith)
  have hlogb : Real.log b < 0 := Real.log_neg hb0 (by linarith)
  have h1 : 0 < (1 + b ^ 2) / b * Real.log (1 + b) := by positivity
  nlinarith

lemma barrierH_strictMonoOn : StrictMonoOn barrierH (Set.Ioc 0 (1 / 4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 4))
  · intro b hb
    exact (hasDerivAt_barrierH hb.1).continuousAt.continuousWithinAt
  · intro b hb
    rw [interior_Ioc] at hb
    rw [(hasDerivAt_barrierH hb.1).deriv]
    have h1 : -(1 / 2 : ℝ) ≤ (b / (1 + b) - Real.log (1 + b)) / b ^ 2 := by
      have hsq : 0 < b ^ 2 := sq_pos_of_pos hb.1
      rw [le_div_iff₀ hsq]
      linarith [div_sub_log_ge_neg_half_sq hb.1.le]
    have h2 : b / (1 + b) ≤ Real.log (1 + b) := div_one_add_le_log_one_add hb.1.le
    by_cases h5 : b ≤ 1 / 5
    · have hlog : Real.log b ≤ -Real.log 5 := by
        rw [← Real.log_inv]
        exact Real.log_le_log hb.1 (by norm_num; exact h5)
      have hnn : 0 ≤ b / (1 + b) := div_nonneg hb.1.le (by linarith [hb.1])
      linarith [log_five_gt_3_div_2]
    · push Not at h5
      have hlog : Real.log b ≤ -Real.log 4 := by
        rw [← Real.log_inv]
        exact Real.log_le_log hb.1 (by norm_num; linarith [hb.2])
      have hfrac : (1 / 6 : ℝ) ≤ b / (1 + b) := by
        rw [le_div_iff₀ (by linarith [hb.1])]
        linarith
      linarith [log_four_gt_138]

lemma barrierC_strictMonoOn : StrictMonoOn barrierC (Set.Ioc 0 (1 / 4)) := by
  intro a ha b hb hab
  unfold barrierC
  have haH : 0 < barrierH a := barrierH_pos ha.1 ha.2
  have hH : barrierH a < barrierH b := barrierH_strictMonoOn ha hb hab
  have hF1 : 0 < (1 + a) / (1 - a) := div_pos (by linarith [ha.1]) (by linarith [ha.2])
  have hF : (1 + a) / (1 - a) < (1 + b) / (1 - b) := by
    rw [div_lt_div_iff₀ (by linarith [ha.2]) (by linarith [hb.2])]
    nlinarith
  nlinarith

lemma barrierC_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 4) : 0 < barrierC b := by
  unfold barrierC
  exact mul_pos (div_pos (by linarith) (by linarith)) (barrierH_pos hb0 hb1)

/-- Monotonicity of `x ↦ x² (-ln x) / (1 + x²)` on `(0, 1/4]`. -/
lemma sq_neg_log_div_one_add_sq_mono {r g : ℝ} (hr0 : 0 < r) (hrg : r ≤ g) (hg : g ≤ 1 / 4) :
    r ^ 2 * (-Real.log r) / (1 + r ^ 2) ≤ g ^ 2 * (-Real.log g) / (1 + g ^ 2) := by
  let f : ℝ → ℝ := fun x => x ^ 2 * (-Real.log x) / (1 + x ^ 2)
  have hderiv : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 4),
      HasDerivAt f (x * (2 * (-Real.log x) - 1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2 * (-Real.log t))
        (2 * x * (-Real.log x) + x ^ 2 * (-(1 / x))) x := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h2 : HasDerivAt (fun t : ℝ => -Real.log t) (-(1 / x)) x := by
        exact ((Real.hasDerivAt_log hx0.ne').neg).congr_deriv (by simp [one_div])
      exact h1.mul h2
    have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    refine (hnum.div hden h1x).congr_deriv ?_
    field_simp [hx0.ne', h1x]
    ring
  have hmono : MonotoneOn f (Set.Ioc 0 (1 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 4))
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hderiv x ⟨hx.1, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hderiv x ⟨hx.1, hx.2.le⟩).deriv]
      have hlog : Real.log 4 ≤ -Real.log x := by
        have : Real.log x ≤ -Real.log 4 := by
          rw [← Real.log_inv]
          exact Real.log_le_log hx.1 (by norm_num; linarith [hx.2])
        linarith
      have hnum_nn : 0 ≤ 2 * (-Real.log x) - 1 - x ^ 2 := by
        have hxsq : x ^ 2 ≤ 1 / 16 := by nlinarith [hx.1, hx.2]
        linarith [log_four_gt_138]
      exact div_nonneg (mul_nonneg hx.1.le hnum_nn) (sq_nonneg _)
  exact hmono ⟨hr0, le_trans hrg hg⟩ ⟨lt_of_lt_of_le hr0 hrg, hg⟩ hrg

/-- Exact differential bound on one spatial stretch:
if `0 < r ≤ 1/4`, `1 ≤ u`, `stretchY u r < ln 2`, and `U_step u r ≤ b ≤ 1/4`,
then `ln(U_step u r) − ln r ≤ (u − 1) C(b)`. -/
theorem log_U_step_le_barrierC {r u b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) (hu : 1 ≤ u)
    (hy_lt : stretchY u r < Real.log 2) (hUb : U_step u r ≤ b) (hb : b ≤ 1 / 4) :
    Real.log (U_step u r) - Real.log r ≤ (u - 1) * barrierC b := by
  let y : ℝ → ℝ := fun v => stretchY v r
  let g : ℝ → ℝ := fun v => U_step v r
  have hr_lt1 : r < 1 := by linarith
  have hy_mono := stretchY_strictMono_v hr0 hr_lt1
  have hy_bounds : ∀ v ∈ Set.Icc 1 u, 0 < y v ∧ y v < Real.log 2 := by
    intro v hv
    have hlo : phi r ≤ y v := by
      rw [← stretchY_one (r := r)]
      exact hy_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) hv.1 hv.1
    have hhi : y v ≤ y u := hy_mono.monotoneOn hv.1 hu hv.2
    exact ⟨lt_of_lt_of_le (phi_pos hr0 hr_lt1.le) hlo, lt_of_le_of_lt hhi hy_lt⟩
  have hg_bounds : ∀ v ∈ Set.Icc 1 u, r ≤ g v ∧ g v ≤ b := by
    intro v hv
    have hyv := hy_bounds v hv
    have hlo : r ≤ g v := U_step_ge_self hv.1 hr0.le hr_lt1 hyv.2
    have hyvu : y v ≤ y u := hy_mono.monotoneOn hv.1 hu hv.2
    have hhi : g v ≤ U_step u r :=
      strictMonoOn_phiInv.monotoneOn ⟨hyv.1.le, hyv.2⟩ ⟨(hy_bounds u ⟨hu, le_rfl⟩).1.le, hy_lt⟩ hyvu
    exact ⟨hlo, le_trans hhi hUb⟩
  let F : ℝ → ℝ := fun v => v * barrierC b - Real.log (g v)
  have hderiv : ∀ v ∈ Set.Icc 1 u,
      HasDerivAt F
        (barrierC b -
          (((1 + g v) * (1 + g v ^ 2)) / (g v * (1 - g v)) *
            (Real.log (1 + r) - r ^ (2 * v) * Real.log r / (1 + r ^ (2 * v))))) v := by
    intro v hv
    have hyv := hy_bounds v hv
    have hgv := hg_bounds v hv
    have hgv_pos : 0 < g v := lt_of_lt_of_le hr0 hgv.1
    have h1mg : 1 - g v ≠ 0 := by linarith [hgv.2]
    have hdy := hasDerivAt_stretchY_v (v := v) hr0
    have hdphi := hasDerivAt_phiInv hyv.1.le hyv.2
    have hdg : HasDerivAt g
        ((((1 + g v) * (1 + g v ^ 2)) / (2 * (1 - g v))) *
          (2 * Real.log (1 + r) - 2 * r ^ (2 * v) * Real.log r / (1 + r ^ (2 * v)))) v :=
      hdphi.comp v hdy
    have hdlog : HasDerivAt (fun t : ℝ => Real.log (g t))
        (((((1 + g v) * (1 + g v ^ 2)) / (2 * (1 - g v))) *
          (2 * Real.log (1 + r) - 2 * r ^ (2 * v) * Real.log r / (1 + r ^ (2 * v)))) / g v) v :=
      hdg.log hgv_pos.ne'
    have hdlin : HasDerivAt (fun t : ℝ => t * barrierC b) (barrierC b) v := by
      simpa using (hasDerivAt_id v).mul_const (barrierC b)
    refine (hdlin.sub hdlog).congr_deriv ?_
    field_simp [hgv_pos.ne', h1mg]
  have hmonoF : MonotoneOn F (Set.Icc 1 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 1 u)
    · exact fun v hv => (hderiv v hv).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      exact (hderiv v ⟨hv.1.le, hv.2.le⟩).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hv_mem : v ∈ Set.Icc 1 u := ⟨hv.1.le, hv.2.le⟩
      rw [(hderiv v hv_mem).deriv, sub_nonneg]
      have hgv := hg_bounds v hv_mem
      have hgv_pos : 0 < g v := lt_of_lt_of_le hr0 hgv.1
      have hgv_le : g v ≤ 1 / 4 := le_trans hgv.2 hb
      have h1mg : 0 < 1 - g v := by linarith
      have hstep1 : ((1 + g v) * (1 + g v ^ 2)) / (g v * (1 - g v)) *
          (Real.log (1 + r) - r ^ (2 * v) * Real.log r / (1 + r ^ (2 * v))) ≤
          barrierC (g v) := by
        unfold barrierC barrierH
        have hfac : ((1 + g v) * (1 + g v ^ 2)) / (g v * (1 - g v)) =
            (1 + g v) / (1 - g v) * ((1 + g v ^ 2) / g v) := by
          field_simp [hgv_pos.ne', h1mg.ne']
        rw [hfac, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) h1mg.le)
        have hlog1 : Real.log (1 + r) ≤ Real.log (1 + g v) :=
          Real.log_le_log (by linarith) (by linarith [hgv.1])
        have hlog1_term : (1 + g v ^ 2) / g v * Real.log (1 + r) ≤
            (1 + g v ^ 2) / g v * Real.log (1 + g v) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
        have hrpow_le : r ^ (2 * v) ≤ r ^ (2 : ℕ) := by
          have : r ^ (2 : ℕ) = r ^ (2 : ℝ) := by norm_cast
          rw [this]
          exact Real.rpow_le_rpow_of_exponent_ge hr0 hr_lt1.le (by linarith [hv.1])
        have hfrac_le : r ^ (2 * v) / (1 + r ^ (2 * v)) ≤ r ^ 2 / (1 + r ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hneg_log_r : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le hr_lt1.le)
        have hmon := sq_neg_log_div_one_add_sq_mono hr0 hgv.1 hgv_le
        have hterm2 : (1 + g v ^ 2) / g v * (-(r ^ (2 * v) * Real.log r / (1 + r ^ (2 * v)))) ≤
            -(g v * Real.log (g v)) := by
          have hA : -(r ^ (2 * v) * Real.log r / (1 + r ^ (2 * v))) =
              (r ^ (2 * v) / (1 + r ^ (2 * v))) * (-Real.log r) := by ring
          rw [hA]
          have hB : (r ^ (2 * v) / (1 + r ^ (2 * v))) * (-Real.log r) ≤
              r ^ 2 * (-Real.log r) / (1 + r ^ 2) := by
            have hm := mul_le_mul_of_nonneg_right hfrac_le hneg_log_r
            have hre : r ^ 2 / (1 + r ^ 2) * (-Real.log r) = r ^ 2 * (-Real.log r) / (1 + r ^ 2) := by ring
            linarith
          have hC : (r ^ (2 * v) / (1 + r ^ (2 * v))) * (-Real.log r) ≤
              g v ^ 2 * (-Real.log (g v)) / (1 + g v ^ 2) := le_trans hB hmon
          have hD := mul_le_mul_of_nonneg_left hC (show 0 ≤ (1 + g v ^ 2) / g v by positivity)
          have hsimp : (1 + g v ^ 2) / g v * (g v ^ 2 * (-Real.log (g v)) / (1 + g v ^ 2)) =
              -(g v * Real.log (g v)) := by
            have h1g2 : 1 + g v ^ 2 ≠ 0 := by positivity
            field_simp [hgv_pos.ne', h1g2]
          linarith
        linarith
      have hstep2 : barrierC (g v) ≤ barrierC b :=
        barrierC_strictMonoOn.monotoneOn ⟨hgv_pos, hgv_le⟩
          ⟨lt_of_lt_of_le hgv_pos hgv.2, hb⟩ hgv.2
      exact le_trans hstep1 hstep2
  have hFu := hmonoF ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  have hg1 : g 1 = r := by
    unfold g U_step
    rw [stretchY_one, phiInv_phi hr0.le hr_lt1]
  dsimp only [F] at hFu
  rw [hg1] at hFu
  linarith

/-! ## Section 2: Polymorphic Positive Spectrum & Transfer Operator Trace Inequalities -/

/-- A finite nonnegative spectrum with a strictly positive top eigenvalue.
Applies polymorphically to ANY finite-dimensional positive semi-definite self-adjoint
transfer operator `T`, or to `T` restricted to ANY symmetry / centre-flux sector. -/
structure PosSpectrum (ι : Type*) [Fintype ι] where
  eig : ι → ℝ
  nonneg : ∀ i, 0 ≤ eig i
  topIdx : ι
  top_pos : 0 < eig topIdx
  top_max : ∀ i, eig i ≤ eig topIdx

namespace PosSpectrum

variable {ι : Type*} [Fintype ι]

/-- Construct a `PosSpectrum` from any nonnegative eigenvalue family with at least one
positive eigenvalue. -/
noncomputable def ofNonnegExistsPos (eig : ι → ℝ) (hnn : ∀ i, 0 ≤ eig i)
    (hpos : ∃ i, 0 < eig i) : PosSpectrum ι :=
  let hne : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨i, _⟩ := hpos
    exact ⟨i, Finset.mem_univ i⟩
  let hex := Finset.exists_max_image Finset.univ eig hne
  let top := Classical.choose hex
  have hmax : ∀ i, eig i ≤ eig top := fun i => (Classical.choose_spec hex).2 i (Finset.mem_univ i)
  have htop_pos : 0 < eig top := by
    obtain ⟨i, hi⟩ := hpos
    exact lt_of_lt_of_le hi (hmax i)
  ⟨eig, hnn, top, htop_pos, hmax⟩

/-- Restrict a `PosSpectrum` to any symmetry / centre-flux subsector `{i : ι // P i}`
containing at least one positive eigenvalue. -/
noncomputable def restrict (S : PosSpectrum ι) (P : ι → Prop) [DecidablePred P]
    (hpos : ∃ i, P i ∧ 0 < S.eig i) : PosSpectrum {i : ι // P i} :=
  ofNonnegExistsPos (fun x => S.eig x.1) (fun x => S.nonneg x.1)
    (by obtain ⟨i, hP, hi⟩ := hpos; exact ⟨⟨i, hP⟩, hi⟩)

variable (S : PosSpectrum ι)

/-- Trace partition function `Z(t) = Tr(T^t) = ∑_i λ_i^t`. -/
noncomputable def Z (t : ℝ) : ℝ :=
  ∑ i : ι, S.eig i ^ t

/-- Purity `P(t) = Z(2t) / Z(t)²`. -/
noncomputable def purity (t : ℝ) : ℝ :=
  S.Z (2 * t) / S.Z t ^ 2

/-- Box defect `D_T(t) = 2 ln Z(t) − ln Z(2t)`. -/
noncomputable def defect (t : ℝ) : ℝ :=
  2 * Real.log (S.Z t) - Real.log (S.Z (2 * t))

/-- Normalized eigenvalue `x_i = λ_i / λ_top ∈ [0, 1]`. -/
noncomputable def normEig (i : ι) : ℝ :=
  S.eig i / S.eig S.topIdx

/-- Effective 2-level ratio `r_T(t) = φ⁻¹(D_T(t))`. -/
noncomputable def effRatio (t : ℝ) : ℝ :=
  phiInv (S.defect t)

/-- Finset of all strictly positive excited indices `i ≠ topIdx`. -/
noncomputable def posExcited : Finset ι := by
  classical
  exact (Finset.univ.erase S.topIdx).filter (fun i => 0 < S.normEig i)

/-- Total excited spectral weight `A_t = ∑_{i ≠ top} (λ_i / λ_top)^t`. -/
noncomputable def excitedSum (t : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.erase S.topIdx, S.normEig i ^ t

/-- Quadratic excited spectral weight `B_t = ∑_{i ≠ top} (λ_i / λ_top)^{2t}`. -/
noncomputable def excitedSqSum (t : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.erase S.topIdx, S.normEig i ^ (2 * t)

lemma normEig_nonneg (i : ι) : 0 ≤ S.normEig i :=
  div_nonneg (S.nonneg i) S.top_pos.le

lemma normEig_le_one (i : ι) : S.normEig i ≤ 1 :=
  (div_le_one S.top_pos).mpr (S.top_max i)

lemma normEig_top : S.normEig S.topIdx = 1 :=
  div_self S.top_pos.ne'

lemma Z_eq_top_mul (t : ℝ) :
    S.Z t = S.eig S.topIdx ^ t * (1 + S.excitedSum t) := by
  classical
  unfold Z excitedSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.topIdx)]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold normEig
  rw [Real.div_rpow (S.nonneg i) S.top_pos.le]
  have hpos : S.eig S.topIdx ^ t ≠ 0 := (Real.rpow_pos_of_pos S.top_pos t).ne'
  field_simp [hpos]

lemma Z_two_eq_top_mul (t : ℝ) :
    S.Z (2 * t) = S.eig S.topIdx ^ (2 * t) * (1 + S.excitedSqSum t) := by
  simpa [excitedSum, excitedSqSum] using S.Z_eq_top_mul (2 * t)

lemma excitedSum_nonneg (t : ℝ) : 0 ≤ S.excitedSum t := by
  classical
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (S.normEig_nonneg i) t

lemma excitedSqSum_nonneg (t : ℝ) : 0 ≤ S.excitedSqSum t := by
  classical
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (S.normEig_nonneg i) (2 * t)

lemma excitedSum_eq_posExcited {t : ℝ} (ht : 0 < t) :
    S.excitedSum t = ∑ i ∈ S.posExcited, S.normEig i ^ t := by
  classical
  unfold excitedSum posExcited
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
  simp only [Finset.mem_filter, hi, true_and, not_lt] at hnot
  have h0 : S.normEig i = 0 := le_antisymm hnot (S.normEig_nonneg i)
  rw [h0, Real.zero_rpow ht.ne']

lemma excitedSqSum_eq_posExcited {t : ℝ} (ht : 0 < t) :
    S.excitedSqSum t = ∑ i ∈ S.posExcited, S.normEig i ^ (2 * t) := by
  classical
  unfold excitedSqSum posExcited
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
  simp only [Finset.mem_filter, hi, true_and, not_lt] at hnot
  have h0 : S.normEig i = 0 := le_antisymm hnot (S.normEig_nonneg i)
  rw [h0, Real.zero_rpow (by linarith)]

lemma Z_pos (t : ℝ) : 0 < S.Z t := by
  rw [S.Z_eq_top_mul t]
  have h1 : 0 < S.eig S.topIdx ^ t := Real.rpow_pos_of_pos S.top_pos t
  have h2 : 0 < 1 + S.excitedSum t := by linarith [S.excitedSum_nonneg t]
  exact mul_pos h1 h2

lemma purity_eq_excited (t : ℝ) :
    S.purity t = (1 + S.excitedSqSum t) / (1 + S.excitedSum t) ^ 2 := by
  unfold purity
  rw [S.Z_two_eq_top_mul t, S.Z_eq_top_mul t]
  have htop : S.eig S.topIdx ^ (2 * t) = (S.eig S.topIdx ^ t) ^ 2 := by
    rw [mul_comm, Real.rpow_mul S.top_pos.le]
    norm_cast
  have htop_ne : S.eig S.topIdx ^ t ≠ 0 := (Real.rpow_pos_of_pos S.top_pos t).ne'
  rw [htop, mul_pow]
  field_simp [htop_ne]

lemma purity_pos (t : ℝ) : 0 < S.purity t :=
  div_pos (S.Z_pos (2 * t)) (sq_pos_of_pos (S.Z_pos t))

/-- Elementary superadditivity of `x ↦ x^u` for `u ≥ 1` on nonnegative finite sums:
`∑_i a_i^u ≤ (∑_i a_i)^u`. -/
lemma sum_rpow_le_rpow_sum {α : Type*} (s : Finset α) (a : α → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    {u : ℝ} (hu : 1 ≤ u) :
    ∑ i ∈ s, a i ^ u ≤ (∑ i ∈ s, a i) ^ u := by
  set M := ∑ i ∈ s, a i
  have hM : 0 ≤ M := Finset.sum_nonneg ha
  rcases eq_or_lt_of_le hM with hM0 | hMpos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hM0.symm i hi
    have hlhs : ∑ i ∈ s, a i ^ u = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, Real.zero_rpow (by linarith)]
    rw [hlhs, ← hM0, Real.zero_rpow (by linarith)]
  · have hstep : ∀ i ∈ s, a i ^ u ≤ a i * M ^ (u - 1) := by
      intro i hi
      have hai : 0 ≤ a i := ha i hi
      have hle : a i ≤ M := Finset.single_le_sum ha hi
      rcases eq_or_lt_of_le hai with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · have h1 : a i ^ (u - 1) ≤ M ^ (u - 1) :=
          Real.rpow_le_rpow hai hle (by linarith)
        have h2 : a i ^ u = a i * a i ^ (u - 1) := by
          rw [← Real.rpow_one_add' hai (by linarith : (1 : ℝ) + (u - 1) ≠ 0)]
          ring_nf
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 hai
    calc ∑ i ∈ s, a i ^ u ≤ ∑ i ∈ s, a i * M ^ (u - 1) := Finset.sum_le_sum hstep
      _ = M * M ^ (u - 1) := by rw [← Finset.sum_mul]
      _ = M ^ u := by
        rw [← Real.rpow_one_add' hM (by linarith : (1 : ℝ) + (u - 1) ≠ 0)]
        ring_nf

/-- Hölder / subadditivity of log-trace: `ln Z(u t) ≤ u ln Z(t)` for `u ≥ 1`, `t > 0`. -/
theorem log_Z_rpow_le {t u : ℝ} (_ht : 0 < t) (hu : 1 ≤ u) :
    Real.log (S.Z (u * t)) ≤ u * Real.log (S.Z t) := by
  have hZ : S.Z (u * t) ≤ S.Z t ^ u := by
    unfold Z
    have hpt : ∀ i ∈ (Finset.univ : Finset ι), S.eig i ^ (u * t) = (S.eig i ^ t) ^ u := by
      intro i _
      rw [mul_comm, Real.rpow_mul (S.nonneg i)]
    rw [Finset.sum_congr rfl hpt]
    exact sum_rpow_le_rpow_sum Finset.univ (fun i => S.eig i ^ t)
      (fun i _ => Real.rpow_nonneg (S.nonneg i) t) hu
  calc Real.log (S.Z (u * t)) ≤ Real.log (S.Z t ^ u) :=
        Real.log_le_log (S.Z_pos (u * t)) hZ
    _ = u * Real.log (S.Z t) := Real.log_rpow (S.Z_pos t) u

lemma purity_le_one (t : ℝ) : S.purity t ≤ 1 := by
  unfold purity
  rw [div_le_one (sq_pos_of_pos (S.Z_pos t))]
  have h := sum_rpow_le_rpow_sum Finset.univ (fun i => S.eig i ^ t)
    (fun i _ => Real.rpow_nonneg (S.nonneg i) t) (by norm_num : (1 : ℝ) ≤ 2)
  have hZ2 : S.Z (2 * t) = ∑ i : ι, (S.eig i ^ t) ^ (2 : ℝ) := by
    unfold Z
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Real.rpow_mul (S.nonneg i)]
  rw [hZ2]
  simpa [Z, Real.rpow_two] using h

lemma defect_eq_neg_log_purity (t : ℝ) :
    S.defect t = -Real.log (S.purity t) := by
  unfold defect purity
  rw [Real.log_div (S.Z_pos (2 * t)).ne' (sq_pos_of_pos (S.Z_pos t)).ne', Real.log_pow]
  push_cast
  ring

/-- Positivity of box defect `D_T(t) = 2 ln Z(t) − ln Z(2t) ≥ 0` for any positive spectrum. -/
theorem defect_nonneg (t : ℝ) : 0 ≤ S.defect t := by
  rw [S.defect_eq_neg_log_purity t, neg_nonneg]
  exact Real.log_nonpos (S.purity_pos t).le (S.purity_le_one t)

lemma excitedSqSum_le_excitedSum {t : ℝ} (ht : 0 < t) :
    S.excitedSqSum t ≤ S.excitedSum t := by
  classical
  unfold excitedSqSum excitedSum
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 := S.normEig_nonneg i
  have h1 := S.normEig_le_one i
  rcases eq_or_lt_of_le h0 with hzero | hpos
  · rw [← hzero, Real.zero_rpow (by linarith), Real.zero_rpow ht.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos h1 (by linarith)

lemma excitedSqSum_le_sq_excitedSum (t : ℝ) :
    S.excitedSqSum t ≤ S.excitedSum t ^ 2 := by
  classical
  have h := sum_rpow_le_rpow_sum (Finset.univ.erase S.topIdx) (fun i => S.normEig i ^ t)
    (fun i _ => Real.rpow_nonneg (S.normEig_nonneg i) t) (by norm_num : (1 : ℝ) ≤ 2)
  have heq : S.excitedSqSum t = ∑ i ∈ Finset.univ.erase S.topIdx, (S.normEig i ^ t) ^ (2 : ℝ) := by
    unfold excitedSqSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Real.rpow_mul (S.normEig_nonneg i)]
  rw [heq]
  simpa [excitedSum, Real.rpow_two] using h

lemma purity_gt_half_iff (t : ℝ) :
    1 / 2 < S.purity t ↔ S.defect t < Real.log 2 := by
  rw [S.defect_eq_neg_log_purity t]
  constructor
  · intro h
    have : Real.log (1 / 2) < Real.log (S.purity t) :=
      Real.log_lt_log (by norm_num) h
    rw [one_div, Real.log_inv] at this
    linarith
  · intro h
    have : Real.log (1 / 2) < Real.log (S.purity t) := by
      rw [one_div, Real.log_inv]
      linarith
    exact (Real.log_lt_log_iff (by norm_num) (S.purity_pos t)).mp this

/-- **Mass-gap & excited-weight extraction**: if `D_T(t) < ln 2`, then
`∑_{i ≠ top} (λ_i / λ_top)^t ≤ r_T(t) < 1`. -/
theorem excitedSum_le_effRatio {t : ℝ} (ht : 0 < t) (hD : S.defect t < Real.log 2) :
    S.excitedSum t ≤ S.effRatio t ∧ S.effRatio t < 1 := by
  have hP : 1 / 2 < S.purity t := (S.purity_gt_half_iff t).mpr hD
  have hA_nn : 0 ≤ S.excitedSum t := S.excitedSum_nonneg t
  have hP_le : S.purity t ≤ 1 / (1 + S.excitedSum t) := by
    rw [S.purity_eq_excited t]
    have hden : 0 < 1 + S.excitedSum t := by linarith
    have hsq := S.excitedSqSum_le_excitedSum ht
    rw [div_le_div_iff₀ (sq_pos_of_pos hden) hden]
    nlinarith
  have hA_lt1 : S.excitedSum t < 1 := by
    have h1 : 1 / 2 < 1 / (1 + S.excitedSum t) := lt_of_lt_of_le hP hP_le
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)] at h1
    linarith
  have hphi_le : phi (S.excitedSum t) ≤ S.defect t := by
    rw [phi_eq_neg_log_purity (by linarith), S.defect_eq_neg_log_purity t, neg_le_neg_iff]
    refine Real.log_le_log (S.purity_pos t) ?_
    rw [S.purity_eq_excited t]
    exact div_le_div_of_nonneg_right (by linarith [S.excitedSqSum_le_sq_excitedSum t]) (sq_nonneg _)
  have hr := phiInv_mem_Ico (S.defect_nonneg t) hD
  have hle : S.excitedSum t ≤ S.effRatio t := by
    unfold effRatio
    rw [← phiInv_phi hA_nn hA_lt1]
    exact strictMonoOn_phiInv.monotoneOn
      ⟨phi_nonneg hA_nn hA_lt1.le, phi_lt_log_two hA_nn hA_lt1⟩
      ⟨S.defect_nonneg t, hD⟩ hphi_le
  exact ⟨hle, hr.2⟩

/-- Explicit spectral gap extraction from `D_T(t) ≤ φ(r)`:
every excited eigenvalue ratio satisfies `λ_i / λ_top ≤ r^{1/t}`, and if `λ_i > 0`
then `-ln(λ_i / λ_top) ≥ (-ln r) / t`. -/
theorem spectral_gap_of_defect_le_phi {t r : ℝ} (ht : 0 < t) (hr0 : 0 < r) (hr1 : r < 1)
    (hD : S.defect t ≤ phi r) (i : ι) (hi : i ≠ S.topIdx) :
    S.normEig i ≤ r ^ (1 / t) ∧
      (0 < S.eig i → -Real.log r / t ≤ -Real.log (S.normEig i)) := by
  classical
  have hD_lt : S.defect t < Real.log 2 := lt_of_le_of_lt hD (phi_lt_log_two hr0.le hr1)
  have hA := (S.excitedSum_le_effRatio ht hD_lt).1
  have hr_le : S.effRatio t ≤ r := by
    unfold effRatio
    rw [← phiInv_phi hr0.le hr1]
    exact strictMonoOn_phiInv.monotoneOn
      ⟨S.defect_nonneg t, hD_lt⟩ ⟨phi_nonneg hr0.le hr1.le, phi_lt_log_two hr0.le hr1⟩ hD
  have hmem : i ∈ Finset.univ.erase S.topIdx := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
  have hterm : S.normEig i ^ t ≤ r := by
    calc S.normEig i ^ t ≤ S.excitedSum t :=
          Finset.single_le_sum (fun j _ => Real.rpow_nonneg (S.normEig_nonneg j) t) hmem
      _ ≤ S.effRatio t := hA
      _ ≤ r := hr_le
  have hratio : S.normEig i ≤ r ^ (1 / t) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (S.normEig_nonneg i) t) hterm (by positivity : 0 ≤ 1 / t)
    rwa [← Real.rpow_mul (S.normEig_nonneg i), mul_one_div_cancel ht.ne', Real.rpow_one] at hpow
  refine ⟨hratio, fun hpos => ?_⟩
  have hnorm_pos : 0 < S.normEig i := div_pos hpos S.top_pos
  have hlog : Real.log (S.normEig i) ≤ Real.log (r ^ (1 / t)) := Real.log_le_log hnorm_pos hratio
  rw [Real.log_rpow hr0] at hlog
  have h1 : Real.log (S.normEig i) ≤ Real.log r / t := by
    simpa [one_div, div_eq_mul_inv, mul_comm] using hlog
  have h2 : -(Real.log r / t) ≤ -Real.log (S.normEig i) := neg_le_neg h1
  rwa [← neg_div] at h2

/-- Core infinitesimal differential inequality behind **Lemma time**. -/
private lemma lemma_time_deriv_ineq {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hne : S.posExcited.Nonempty) (hP : 1 / 2 < S.purity (v * t)) :
    let A := S.excitedSum (v * t)
    let B := S.excitedSqSum (v * t)
    let r := S.effRatio (v * t)
    let P_deriv :=
      ((2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (v * t)) * Real.log (S.normEig i)) *
          (1 + A) -
        (1 + B) * (2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (v * t) * Real.log (S.normEig i))) /
      (1 + A) ^ 3
    0 < r ∧ r < 1 ∧
      HasDerivAt (fun s : ℝ => S.purity (s * t)) P_deriv v ∧
      2 * (-Real.log r) / v * (r * (1 - r) / ((1 + r) * (1 + r ^ 2))) * S.purity (v * t) ≤
        P_deriv := by
  classical
  have hvt : 0 < v * t := mul_pos hv ht
  have hD_lt : S.defect (v * t) < Real.log 2 := (S.purity_gt_half_iff (v * t)).mp hP
  have hA_le_r := S.excitedSum_le_effRatio hvt hD_lt
  set A := S.excitedSum (v * t)
  set B := S.excitedSqSum (v * t)
  set r := S.effRatio (v * t)
  have hA_pos : 0 < A := by
    obtain ⟨i0, hi0⟩ := hne
    have hi0_pos : 0 < S.normEig i0 := (Finset.mem_filter.mp hi0).2
    have hsub : S.normEig i0 ^ (v * t) ≤ A := by
      rw [show A = ∑ i ∈ S.posExcited, S.normEig i ^ (v * t) from S.excitedSum_eq_posExcited hvt]
      exact Finset.single_le_sum (fun i _ => Real.rpow_nonneg (S.normEig_nonneg i) _) hi0
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi0_pos _) hsub
  have hr_pos : 0 < r := lt_of_lt_of_le hA_pos hA_le_r.1
  have hr_lt1 : r < 1 := hA_le_r.2
  have hA_lt1 : A < 1 := lt_of_le_of_lt hA_le_r.1 hr_lt1
  have h1A_pos : 0 < 1 + A := by linarith
  have h1B_pos : 0 < 1 + B := by linarith [S.excitedSqSum_nonneg (v * t)]
  have hAeq : ∑ i ∈ S.posExcited, S.normEig i ^ (v * t) = A :=
    (S.excitedSum_eq_posExcited hvt).symm
  have hBeq : ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (v * t)) = B :=
    (S.excitedSqSum_eq_posExcited hvt).symm
  -- Derivatives of the numerator and denominator of purity
  have hA_deriv : HasDerivAt (fun s : ℝ => 1 + ∑ i ∈ S.posExcited, S.normEig i ^ (s * t))
      (t * ∑ i ∈ S.posExcited, S.normEig i ^ (v * t) * Real.log (S.normEig i)) v := by
    have hterm : ∀ i ∈ S.posExcited,
        HasDerivAt (fun s : ℝ => S.normEig i ^ (s * t))
          (S.normEig i ^ (v * t) * Real.log (S.normEig i) * t) v := by
      intro i hi
      have hi_pos : 0 < S.normEig i := (Finset.mem_filter.mp hi).2
      have hlin : HasDerivAt (fun s : ℝ => s * t) t v := by
        simpa using (hasDerivAt_id v).mul_const t
      exact (HasDerivAt.const_rpow hi_pos hlin).congr_deriv (by ring)
    have hsum : HasDerivAt (fun s : ℝ => ∑ i ∈ S.posExcited, S.normEig i ^ (s * t))
        (∑ i ∈ S.posExcited, S.normEig i ^ (v * t) * Real.log (S.normEig i) * t) v := by
      simpa using HasDerivAt.fun_sum hterm
    refine (hsum.const_add 1).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hB_deriv : HasDerivAt (fun s : ℝ => 1 + ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (s * t)))
      (2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (v * t)) * Real.log (S.normEig i)) v := by
    have hterm : ∀ i ∈ S.posExcited,
        HasDerivAt (fun s : ℝ => S.normEig i ^ (2 * (s * t)))
          (S.normEig i ^ (2 * (v * t)) * Real.log (S.normEig i) * (2 * t)) v := by
      intro i hi
      have hi_pos : 0 < S.normEig i := (Finset.mem_filter.mp hi).2
      have hlin : HasDerivAt (fun s : ℝ => 2 * (s * t)) (2 * t) v := by
        have := ((hasDerivAt_id v).mul_const t).const_mul 2
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      exact (HasDerivAt.const_rpow hi_pos hlin).congr_deriv (by ring)
    have hsum : HasDerivAt (fun s : ℝ => ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (s * t)))
        (∑ i ∈ S.posExcited, S.normEig i ^ (2 * (v * t)) * Real.log (S.normEig i) * (2 * t)) v := by
      simpa using HasDerivAt.fun_sum hterm
    refine (hsum.const_add 1).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hA2_deriv : HasDerivAt (fun s : ℝ => (1 + ∑ i ∈ S.posExcited, S.normEig i ^ (s * t)) ^ 2)
      (2 * (1 + A) * (t * ∑ i ∈ S.posExcited, S.normEig i ^ (v * t) * Real.log (S.normEig i))) v := by
    have hp := hA_deriv.pow 2
    refine hp.congr_deriv ?_
    rw [hAeq]
    norm_num
  have hP_deriv_raw : HasDerivAt (fun s : ℝ => S.purity (s * t))
      (((2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (v * t)) * Real.log (S.normEig i)) *
          (1 + A) -
        (1 + B) * (2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (v * t) * Real.log (S.normEig i))) /
      (1 + A) ^ 3) v := by
    have hden_ne : (1 + ∑ i ∈ S.posExcited, S.normEig i ^ (v * t)) ^ 2 ≠ 0 := by
      rw [hAeq]; exact (pow_pos h1A_pos 2).ne'
    have hq := hB_deriv.div hA2_deriv hden_ne
    have hloc : (fun s : ℝ => S.purity (s * t)) =ᶠ[nhds v]
        fun s : ℝ => (1 + ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (s * t))) /
          (1 + ∑ i ∈ S.posExcited, S.normEig i ^ (s * t)) ^ 2 := by
      filter_upwards [eventually_gt_nhds hv] with s hs
      have hst : 0 < s * t := mul_pos hs ht
      rw [S.purity_eq_excited (s * t), S.excitedSum_eq_posExcited hst, S.excitedSqSum_eq_posExcited hst]
    have hq' := hq.congr_of_eventuallyEq hloc
    refine hq'.congr_deriv ?_
    rw [hAeq, hBeq]
    field_simp [h1A_pos.ne']
  refine ⟨hr_pos, hr_lt1, hP_deriv_raw, ?_⟩
  let a : ι → ℝ := fun i => S.normEig i ^ (v * t)
  have hA_eq : ∑ i ∈ S.posExcited, a i = A := hAeq
  have hB_eq : ∑ i ∈ S.posExcited, a i ^ 2 = B := by
    rw [← hBeq]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (S.normEig_nonneg i)]
    push_cast
    ring_nf
  have hpt : ∀ i ∈ S.posExcited,
      (a i / (1 + A) - a i ^ 2 / (1 + B)) * (-Real.log r) ≤
      (a i / (1 + A) - a i ^ 2 / (1 + B)) * (-Real.log (a i)) := by
    intro i hi
    have hi_pos : 0 < S.normEig i := (Finset.mem_filter.mp hi).2
    have hai_pos : 0 < a i := Real.rpow_pos_of_pos hi_pos _
    have hai_le_A : a i ≤ A := by
      rw [← hA_eq]
      exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (S.normEig_nonneg j) _) hi
    have hai_le_r : a i ≤ r := le_trans hai_le_A hA_le_r.1
    have hai_sq_le_B : a i ^ 2 ≤ B := by
      rw [← hB_eq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (a j)) hi
    have hcoeff_nn : 0 ≤ a i / (1 + A) - a i ^ 2 / (1 + B) := by
      rw [sub_nonneg, div_le_div_iff₀ h1B_pos h1A_pos]
      have hkey : a i * (1 + A) ≤ 1 + B := by
        have h1 : a i * (A - a i) ≤ A - a i := by nlinarith [hai_pos, hai_le_A, hA_lt1]
        nlinarith [hai_sq_le_B, hA_lt1]
      nlinarith [hai_pos]
    have hlog_ge : -Real.log r ≤ -Real.log (a i) := by
      linarith [Real.log_le_log hai_pos hai_le_r]
    exact mul_le_mul_of_nonneg_left hlog_ge hcoeff_nn
  have hsum_ineq : (A / (1 + A) - B / (1 + B)) * (-Real.log r) ≤
      ∑ i ∈ S.posExcited, (a i / (1 + A) - a i ^ 2 / (1 + B)) * (-Real.log (a i)) := by
    calc (A / (1 + A) - B / (1 + B)) * (-Real.log r)
        = (∑ i ∈ S.posExcited, (a i / (1 + A) - a i ^ 2 / (1 + B))) * (-Real.log r) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hA_eq, hB_eq]
      _ = ∑ i ∈ S.posExcited, (a i / (1 + A) - a i ^ 2 / (1 + B)) * (-Real.log r) :=
          Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum hpt
  have hP_eq_r : S.purity (v * t) = (1 + r ^ 2) / (1 + r) ^ 2 := by
    have h1 := phi_phiInv (S.defect_nonneg (v * t)) hD_lt
    have h2 : Real.exp (-phi r) = Real.exp (-S.defect (v * t)) := congrArg (fun x => Real.exp (-x)) h1
    rw [exp_neg_phi (by linarith), S.defect_eq_neg_log_purity (v * t), neg_neg,
      Real.exp_log (S.purity_pos (v * t))] at h2
    exact h2.symm
  have hP_pos : 0 < S.purity (v * t) := S.purity_pos (v * t)
  have hP_ex : S.purity (v * t) = (1 + B) / (1 + A) ^ 2 := S.purity_eq_excited (v * t)
  have hweight_ge : r * (1 - r) / ((1 + r) * (1 + r ^ 2)) ≤ A / (1 + A) - B / (1 + B) := by
    set w := 1 / (1 + A)
    set wr := 1 / (1 + r)
    set P := S.purity (v * t)
    have hw_ge : wr ≤ w := one_div_le_one_div_of_le h1A_pos (by linarith [hA_le_r.1])
    have h1B_eq : 1 / (1 + B) = w ^ 2 / P := by
      dsimp only [w]
      rw [show P = (1 + B) / (1 + A) ^ 2 from hP_ex]
      field_simp [h1A_pos.ne', h1B_pos.ne']
    have hlhs_eq : A / (1 + A) - B / (1 + B) = w ^ 2 / P - w := by
      rw [← h1B_eq]
      dsimp only [w]
      field_simp [h1A_pos.ne', h1B_pos.ne']
      ring
    have hrhs_eq : r * (1 - r) / ((1 + r) * (1 + r ^ 2)) = wr ^ 2 / P - wr := by
      rw [show P = (1 + r ^ 2) / (1 + r) ^ 2 from hP_eq_r]
      dsimp only [wr]
      have h1r : 1 + r ≠ 0 := by linarith
      have h1r2 : 1 + r ^ 2 ≠ 0 := by positivity
      field_simp [h1r, h1r2]
      ring
    rw [hlhs_eq, hrhs_eq, ← sub_nonneg]
    have hfactor : (w ^ 2 / P - w) - (wr ^ 2 / P - wr) = (w - wr) * ((w + wr) / P - 1) := by
      field_simp [hP_pos.ne']
      ring
    rw [hfactor]
    refine mul_nonneg (by linarith) ?_
    have h2wr : 1 ≤ 2 * wr / P := by
      rw [show P = (1 + r ^ 2) / (1 + r) ^ 2 from hP_eq_r]
      dsimp only [wr]
      have h1r : 0 < 1 + r := by linarith
      have h1r2 : 0 < 1 + r ^ 2 := by positivity
      have hsimp : 2 * (1 / (1 + r)) / ((1 + r ^ 2) / (1 + r) ^ 2) = 2 * (1 + r) / (1 + r ^ 2) := by
        field_simp [h1r.ne', h1r2.ne']
      rw [hsimp, one_le_div h1r2]
      nlinarith [hr_pos, hr_lt1]
    have hmono_w : 2 * wr / P ≤ (w + wr) / P :=
      div_le_div_of_nonneg_right (by linarith) hP_pos.le
    linarith
  have hneg_log_r_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr_pos.le hr_lt1.le)
  have hchain : r * (1 - r) / ((1 + r) * (1 + r ^ 2)) * (-Real.log r) ≤
      ∑ i ∈ S.posExcited, (a i / (1 + A) - a i ^ 2 / (1 + B)) * (-Real.log (a i)) :=
    le_trans (mul_le_mul_of_nonneg_right hweight_ge hneg_log_r_nn) hsum_ineq
  have hrhs_ident :
      ∑ i ∈ S.posExcited, (a i / (1 + A) - a i ^ 2 / (1 + B)) * (-Real.log (a i)) =
      v / (2 * S.purity (v * t)) *
        (((2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (v * t)) * Real.log (S.normEig i)) *
            (1 + A) -
          (1 + B) * (2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (v * t) * Real.log (S.normEig i))) /
        (1 + A) ^ 3) := by
    have hterm_rw : ∀ i ∈ S.posExcited,
        (a i / (1 + A) - a i ^ 2 / (1 + B)) * (-Real.log (a i)) =
        (v * t) * (S.normEig i ^ (2 * (v * t)) * Real.log (S.normEig i)) / (1 + B) -
        (v * t) * (S.normEig i ^ (v * t) * Real.log (S.normEig i)) / (1 + A) := by
      intro i hi
      have hi_pos : 0 < S.normEig i := (Finset.mem_filter.mp hi).2
      have hlog_a : Real.log (a i) = (v * t) * Real.log (S.normEig i) := Real.log_rpow hi_pos _
      have hsq_a : a i ^ 2 = S.normEig i ^ (2 * (v * t)) := by
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le]
        push_cast
        ring_nf
      rw [hlog_a, hsq_a]
      dsimp only [a]
      ring
    rw [Finset.sum_congr rfl hterm_rw, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.mul_sum, ← Finset.mul_sum, hP_ex]
    field_simp [h1A_pos.ne', h1B_pos.ne']
  rw [hrhs_ident] at hchain
  have hmul_pos : 0 < 2 * S.purity (v * t) / v := by positivity
  have hfinal := mul_le_mul_of_nonneg_left hchain hmul_pos.le
  have hcancel : 2 * S.purity (v * t) / v * (v / (2 * S.purity (v * t)) *
      (((2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (v * t)) * Real.log (S.normEig i)) *
          (1 + A) -
        (1 + B) * (2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (v * t) * Real.log (S.normEig i))) /
      (1 + A) ^ 3)) =
      (((2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (v * t)) * Real.log (S.normEig i)) *
          (1 + A) -
        (1 + B) * (2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (v * t) * Real.log (S.normEig i))) /
      (1 + A) ^ 3) := by
    field_simp [hP_pos.ne', hv.ne']
  rw [hcancel] at hfinal
  convert hfinal using 1
  ring

/-- **Lemma time (exact, polymorphic over ANY positive spectrum / sector):**
If `D_T(t) < ln 2` and `u ≥ 1`, then `D_T(ut) < ln 2` and `r_T(ut) ≤ r_T(t)^u`
(equivalently `D_T(ut) ≤ φ(r_T(t)^u)`). -/
theorem lemma_time {t u : ℝ} (ht : 0 < t) (hu : 1 ≤ u) (hD : S.defect t < Real.log 2) :
    S.defect (u * t) < Real.log 2 ∧ S.effRatio (u * t) ≤ S.effRatio t ^ u := by
  classical
  by_cases hne : S.posExcited.Nonempty
  · have hP1 : 1 / 2 < S.purity (1 * t) := by
      simpa using (S.purity_gt_half_iff t).mpr hD
    have hP_cont : ContinuousOn (fun s : ℝ => S.purity (s * t)) (Set.Icc 1 u) := by
      intro s hs
      have h1 : ContinuousAt (fun x : ℝ => 1 + ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (x * t))) s := by
        have hterm : ∀ i ∈ S.posExcited,
            HasDerivAt (fun x : ℝ => S.normEig i ^ (2 * (x * t)))
              (Real.log (S.normEig i) * (2 * t) * S.normEig i ^ (2 * (s * t))) s := by
          intro i hi
          have hi_pos : 0 < S.normEig i := (Finset.mem_filter.mp hi).2
          have hlin : HasDerivAt (fun x : ℝ => 2 * (x * t)) (2 * t) s := by
            have := ((hasDerivAt_id s).mul_const t).const_mul 2
            simpa [mul_comm, mul_left_comm, mul_assoc] using this
          exact HasDerivAt.const_rpow hi_pos hlin
        exact ((HasDerivAt.fun_sum hterm).const_add 1).continuousAt
      have h2 : ContinuousAt (fun x : ℝ => (1 + ∑ i ∈ S.posExcited, S.normEig i ^ (x * t)) ^ 2) s := by
        have hterm : ∀ i ∈ S.posExcited,
            HasDerivAt (fun x : ℝ => S.normEig i ^ (x * t))
              (Real.log (S.normEig i) * t * S.normEig i ^ (s * t)) s := by
          intro i hi
          have hi_pos : 0 < S.normEig i := (Finset.mem_filter.mp hi).2
          have hlin : HasDerivAt (fun x : ℝ => x * t) t s := by
            simpa using (hasDerivAt_id s).mul_const t
          exact HasDerivAt.const_rpow hi_pos hlin
        exact (((HasDerivAt.fun_sum hterm).const_add 1).pow 2).continuousAt
      have hden_ne : (1 + ∑ i ∈ S.posExcited, S.normEig i ^ (s * t)) ^ 2 ≠ 0 := by
        have : 0 ≤ ∑ i ∈ S.posExcited, S.normEig i ^ (s * t) :=
          Finset.sum_nonneg fun i _ => Real.rpow_nonneg (S.normEig_nonneg i) _
        positivity
      have hloc : (fun x : ℝ => S.purity (x * t)) =ᶠ[nhds s]
          fun x : ℝ => (1 + ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (x * t))) /
            (1 + ∑ i ∈ S.posExcited, S.normEig i ^ (x * t)) ^ 2 := by
        filter_upwards [eventually_gt_nhds (show (0 : ℝ) < s by linarith [hs.1])] with x hx
        have hxt : 0 < x * t := mul_pos hx ht
        rw [S.purity_eq_excited (x * t), S.excitedSum_eq_posExcited hxt, S.excitedSqSum_eq_posExcited hxt]
      exact ((h1.div h2 hden_ne).congr hloc.symm).continuousWithinAt
    have hP_gt : ∀ s ∈ Set.Icc 1 u, 1 / 2 < S.purity (s * t) := by
      by_contra hbad
      push Not at hbad
      obtain ⟨s₁, hs₁, hPs₁⟩ := hbad
      let K : Set ℝ := {s ∈ Set.Icc 1 s₁ | S.purity (s * t) ≤ 1 / 2}
      have hK_ne : K.Nonempty := ⟨s₁, ⟨hs₁.1, le_rfl⟩, hPs₁⟩
      have hK_closed : IsClosed K := by
        have hsub : Set.Icc 1 s₁ ⊆ Set.Icc 1 u := Set.Icc_subset_Icc_right hs₁.2
        exact (hP_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hK_comp : IsCompact K :=
        isCompact_Icc.of_isClosed_subset hK_closed (fun s hs => hs.1)
      have hs0_mem : sInf K ∈ K := hK_comp.sInf_mem hK_ne
      set s₀ := sInf K
      have hs0_gt1 : 1 < s₀ := by
        rcases eq_or_lt_of_le hs0_mem.1.1 with heq | hlt
        · exfalso
          have := hs0_mem.2
          rw [← heq] at this
          linarith [hP1]
        · exact hlt
      have hgt_below : ∀ s ∈ Set.Ioo 1 s₀, 1 / 2 < S.purity (s * t) := by
        intro s hs
        by_contra hle
        push Not at hle
        have hmemK : s ∈ K := ⟨⟨hs.1.le, le_trans hs.2.le hs0_mem.1.2⟩, hle⟩
        have := csInf_le hK_comp.bddBelow hmemK
        linarith [hs.2]
      have hmono : MonotoneOn (fun s : ℝ => S.purity (s * t)) (Set.Icc 1 s₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 s₀)
        · exact hP_cont.mono (Set.Icc_subset_Icc_right (le_trans hs0_mem.1.2 hs₁.2))
        · intro s hs
          rw [interior_Icc] at hs
          have hstep := S.lemma_time_deriv_ineq ht (by linarith [hs.1]) hne (hgt_below s hs)
          exact hstep.2.2.1.differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs_pos : 0 < s := by linarith [hs.1]
          have hstep := S.lemma_time_deriv_ineq ht hs_pos hne (hgt_below s hs)
          rw [hstep.2.2.1.deriv]
          have hr0 := hstep.1
          have hr1 := hstep.2.1
          have hlog : 0 ≤ -Real.log (S.effRatio (s * t)) :=
            neg_nonneg.mpr (Real.log_nonpos hr0.le hr1.le)
          have h1mr : 0 ≤ 1 - S.effRatio (s * t) := by linarith
          have hPpos := S.purity_pos (s * t)
          have hpos_rhs : 0 ≤ 2 * (-Real.log (S.effRatio (s * t))) / s *
              (S.effRatio (s * t) * (1 - S.effRatio (s * t)) /
                ((1 + S.effRatio (s * t)) * (1 + S.effRatio (s * t) ^ 2))) *
              S.purity (s * t) := by positivity
          exact le_trans hpos_rhs hstep.2.2.2
      have hge := hmono ⟨le_rfl, hs0_gt1.le⟩ ⟨hs0_gt1.le, le_rfl⟩ hs0_gt1.le
      linarith [hs0_mem.2, hP1]
    have hDu : S.defect (u * t) < Real.log 2 :=
      (S.purity_gt_half_iff (u * t)).mp (hP_gt u ⟨hu, le_rfl⟩)
    let g : ℝ → ℝ := fun s => -Real.log (S.effRatio (s * t)) / s
    have hg_deriv : ∀ s ∈ Set.Icc 1 u,
        ∃ d : ℝ, HasDerivAt g d s ∧ 0 ≤ d := by
      intro s hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hPs := hP_gt s hs
      have hstep := S.lemma_time_deriv_ineq ht hs_pos hne hPs
      set r := S.effRatio (s * t)
      set P := S.purity (s * t)
      have hr0 : 0 < r := hstep.1
      have hr1 : r < 1 := hstep.2.1
      have hP_pos : 0 < P := S.purity_pos (s * t)
      have hDs_nn : 0 ≤ S.defect (s * t) := S.defect_nonneg (s * t)
      have hDs_lt : S.defect (s * t) < Real.log 2 := (S.purity_gt_half_iff (s * t)).mp hPs
      have hdP := hstep.2.2.1
      set P' := ((2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (2 * (s * t)) * Real.log (S.normEig i)) *
            (1 + S.excitedSum (s * t)) -
          (1 + S.excitedSqSum (s * t)) *
            (2 * t * ∑ i ∈ S.posExcited, S.normEig i ^ (s * t) * Real.log (S.normEig i))) /
        (1 + S.excitedSum (s * t)) ^ 3
      have hdD : HasDerivAt (fun x : ℝ => S.defect (x * t)) (-(P' / P)) s := by
        have hloc : (fun x : ℝ => S.defect (x * t)) =ᶠ[nhds s]
            fun x : ℝ => -Real.log (S.purity (x * t)) :=
          Filter.Eventually.of_forall fun x => S.defect_eq_neg_log_purity (x * t)
        exact ((hdP.log hP_pos.ne').neg).congr_of_eventuallyEq hloc
      have hdr : HasDerivAt (fun x : ℝ => S.effRatio (x * t))
          (((1 + r) * (1 + r ^ 2)) / (2 * (1 - r)) * (-(P' / P))) s :=
        (hasDerivAt_phiInv hDs_nn hDs_lt).comp s hdD
      have hd_neg_log_r : HasDerivAt (fun x : ℝ => -Real.log (S.effRatio (x * t)))
          (-((((1 + r) * (1 + r ^ 2)) / (2 * (1 - r)) * (-(P' / P))) / r)) s :=
        (hdr.log hr0.ne').neg
      have hdg : HasDerivAt g
          ((-((((1 + r) * (1 + r ^ 2)) / (2 * (1 - r)) * (-(P' / P))) / r) * s -
            (-Real.log r) * 1) / s ^ 2) s :=
        (hd_neg_log_r.div (hasDerivAt_id s) hs_pos.ne').congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      refine ⟨_, hdg, ?_⟩
      have hbound := hstep.2.2.2
      have h1mr : 0 < 1 - r := by linarith
      have hfac_pos : 0 < (1 + r) * (1 + r ^ 2) / (2 * r * (1 - r) * P) := by positivity
      have hineq : (-Real.log r) / s ≤
          (1 + r) * (1 + r ^ 2) / (2 * r * (1 - r) * P) * P' := by
        have hm := mul_le_mul_of_nonneg_left hbound hfac_pos.le
        have hcancel : (1 + r) * (1 + r ^ 2) / (2 * r * (1 - r) * P) *
            (2 * (-Real.log r) / s * (r * (1 - r) / ((1 + r) * (1 + r ^ 2))) * P) =
            (-Real.log r) / s := by
          have h1r : 1 + r ≠ 0 := by linarith
          have h1r2 : 1 + r ^ 2 ≠ 0 := by positivity
          field_simp [hr0.ne', h1mr.ne', h1r, h1r2, hP_pos.ne', hs_pos.ne']
        linarith
      have hnum_eq :
          -((((1 + r) * (1 + r ^ 2)) / (2 * (1 - r)) * -(P' / P)) / r) * s -
            -Real.log r * 1 =
          s * ((1 + r) * (1 + r ^ 2) / (2 * r * (1 - r) * P) * P' - (-Real.log r) / s) := by
        have h1r : 1 + r ≠ 0 := by linarith
        have h1r2 : 1 + r ^ 2 ≠ 0 := by positivity
        field_simp [hr0.ne', h1mr.ne', h1r, h1r2, hP_pos.ne', hs_pos.ne']
      rw [hnum_eq]
      exact div_nonneg (mul_nonneg hs_pos.le (by linarith)) (sq_nonneg s)
    have hmono_g : MonotoneOn g (Set.Icc 1 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 1 u)
      · intro s hs
        obtain ⟨_, hd, _⟩ := hg_deriv s hs
        exact hd.continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨_, hd, _⟩ := hg_deriv s ⟨hs.1.le, hs.2.le⟩
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨d, hd, hdnn⟩ := hg_deriv s ⟨hs.1.le, hs.2.le⟩
        rwa [hd.deriv]
    have hgu := hmono_g ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp only [g] at hgu
    rw [one_mul, div_one] at hgu
    have hu_pos : 0 < u := by linarith
    have hlog_le : Real.log (S.effRatio (u * t)) ≤ u * Real.log (S.effRatio t) := by
      rw [le_div_iff₀ hu_pos] at hgu
      linarith
    have hr1_pos : 0 < S.effRatio t := by
      have hstep := S.lemma_time_deriv_ineq ht zero_lt_one hne hP1
      simpa using hstep.1
    have hru_pos : 0 < S.effRatio (u * t) := by
      have hstep := S.lemma_time_deriv_ineq ht hu_pos hne (hP_gt u ⟨hu, le_rfl⟩)
      exact hstep.1
    refine ⟨hDu, ?_⟩
    rw [← Real.exp_log hru_pos, ← Real.exp_log (Real.rpow_pos_of_pos hr1_pos u), Real.log_rpow hr1_pos]
    exact Real.exp_le_exp.mpr hlog_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hD_zero : ∀ s : ℝ, 0 < s → S.defect s = 0 := by
      intro s hs
      rw [S.defect_eq_neg_log_purity s, S.purity_eq_excited s,
        S.excitedSum_eq_posExcited hs, S.excitedSqSum_eq_posExcited hs, hne]
      simp
    have hut : 0 < u * t := mul_pos (by linarith) ht
    rw [hD_zero (u * t) hut]
    refine ⟨Real.log_pos (by norm_num), ?_⟩
    unfold effRatio
    rw [hD_zero (u * t) hut, hD_zero t ht, phiInv_zero, Real.zero_rpow (by linarith)]

private lemma log_seven_halves_gt_five_quarters : (5 / 4 : ℝ) < Real.log (7 / 2) := by
  have he : Real.exp 1 < 272 / 100 := by
    linarith [Real.exp_one_lt_d9]
  have h4 : Real.exp (5 / 4) ^ 4 < (7 / 2 : ℝ) ^ 4 := by
    rw [← Real.exp_natCast_mul]
    have hmul : ((4 : ℕ) : ℝ) * (5 / 4 : ℝ) = ((5 : ℕ) : ℝ) * (1 : ℝ) := by norm_num
    rw [hmul, Real.exp_natCast_mul]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 5 < (272 / 100 : ℝ) ^ 5 := by gcongr
      _ < (7 / 2 : ℝ) ^ 4 := by norm_num
  have hlt : Real.exp (5 / 4) < 7 / 2 := by
    by_contra h
    push Not at h
    have hge : (7 / 2 : ℝ) ^ 4 ≤ Real.exp (5 / 4) ^ 4 := by gcongr
    linarith
  calc (5 / 4 : ℝ) = Real.log (Real.exp (5 / 4)) := (Real.log_exp _).symm
    _ < Real.log (7 / 2) := Real.log_lt_log (Real.exp_pos _) hlt

/-- Auxiliary monotonicity for **Lemma loss** (valid up to `r ≤ 2/7`, strictly beyond `1/4`
so the trace-class limit passes cleanly even on the boundary `r = 1/4`). -/
private lemma loss_psi_le_at_r {r v x : ℝ} (hr0 : 0 < r) (hr7 : r ≤ 2 / 7) (hv : 1 ≤ v)
    (hx0 : 0 < x) (hxr : x ≤ r) :
    x ^ (2 * v - 1) * ((1 + r ^ (2 * v)) * (-Real.log x) - r ^ (2 * v) * (-Real.log r)) ≤
      r ^ (2 * v - 1) * (-Real.log r) := by
  let ψ : ℝ → ℝ := fun y =>
    y ^ (2 * v - 1) * ((1 + r ^ (2 * v)) * (-Real.log y) - r ^ (2 * v) * (-Real.log r))
  have hderiv : ∀ y ∈ Set.Ioc 0 r,
      HasDerivAt ψ
        (y ^ (2 * v - 2) *
          ((2 * v - 1) * ((1 + r ^ (2 * v)) * (-Real.log y) - r ^ (2 * v) * (-Real.log r)) -
            (1 + r ^ (2 * v)))) y := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have h1 : HasDerivAt (fun t : ℝ => t ^ (2 * v - 1)) ((2 * v - 1) * y ^ (2 * v - 2)) y := by
      have hp := Real.hasDerivAt_rpow_const (p := 2 * v - 1) (Or.inl hy0.ne')
      exact hp.congr_deriv (by ring_nf)
    have h2 : HasDerivAt (fun t : ℝ => (1 + r ^ (2 * v)) * (-Real.log t) - r ^ (2 * v) * (-Real.log r))
        ((1 + r ^ (2 * v)) * (-(1 / y))) y := by
      have hlog : HasDerivAt (fun t : ℝ => -Real.log t) (-(1 / y)) y :=
        ((Real.hasDerivAt_log hy0.ne').neg).congr_deriv (by simp [one_div])
      exact (hlog.const_mul (1 + r ^ (2 * v))).sub_const _
    refine (h1.mul h2).congr_deriv ?_
    have hpow : y ^ (2 * v - 1) * (1 / y) = y ^ (2 * v - 2) := by
      rw [mul_one_div, ← Real.rpow_sub_one hy0.ne']
      ring_nf
    calc (2 * v - 1) * y ^ (2 * v - 2) *
            ((1 + r ^ (2 * v)) * -Real.log y - r ^ (2 * v) * -Real.log r) +
          y ^ (2 * v - 1) * ((1 + r ^ (2 * v)) * -(1 / y))
        = (2 * v - 1) * y ^ (2 * v - 2) *
            ((1 + r ^ (2 * v)) * -Real.log y - r ^ (2 * v) * -Real.log r) -
          (y ^ (2 * v - 1) * (1 / y)) * (1 + r ^ (2 * v)) := by ring
      _ = _ := by rw [hpow]; ring
  have hmono : MonotoneOn ψ (Set.Ioc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 r)
    · exact fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioc] at hy
      exact (hderiv y ⟨hy.1, hy.2.le⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ioc] at hy
      rw [(hderiv y ⟨hy.1, hy.2.le⟩).deriv]
      refine mul_nonneg (Real.rpow_nonneg hy.1.le _) ?_
      have hlog_y : -Real.log r ≤ -Real.log y := by
        linarith [Real.log_le_log hy.1 hy.2.le]
      have hlog_r : Real.log (7 / 2) ≤ -Real.log r := by
        have : Real.log r ≤ -Real.log (7 / 2) := by
          rw [← Real.log_inv]
          exact Real.log_le_log hr0 (by norm_num; linarith)
        linarith
      have hrpow_le : r ^ (2 * v) ≤ 4 / 49 := by
        have h1 : r ^ (2 * v) ≤ r ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr0 (by linarith) (by linarith)
        have h2 : r ^ (2 : ℝ) = r ^ (2 : ℕ) := by norm_cast
        rw [h2] at h1
        nlinarith [hr0, hr7]
      have h1 : (1 + r ^ (2 * v)) * (-Real.log y) - r ^ (2 * v) * (-Real.log r) ≥ -Real.log r := by
        nlinarith [Real.rpow_nonneg hr0.le (2 * v)]
      have h2 : (2 * v - 1) * (-Real.log r) ≥ -Real.log r := by
        nlinarith [log_seven_halves_gt_five_quarters]
      nlinarith [log_seven_halves_gt_five_quarters]
  have hle := hmono ⟨hx0, hxr⟩ ⟨hr0, le_rfl⟩ hxr
  have hψr : ψ r = r ^ (2 * v - 1) * (-Real.log r) := by
    dsimp only [ψ]
    ring
  rwa [hψr] at hle

/-- **Lemma loss (extended up to `r ≤ 2/7`)**, used to pass the boundary `r = 1/4`
cleanly to the trace-class limit `N → ∞`. -/
theorem lemma_loss_le_two_sevenths {t u : ℝ} (ht : 0 < t) (hu : 1 ≤ u)
    (hD : S.defect t < Real.log 2) (hr7 : S.effRatio t ≤ 2 / 7) :
    u * Real.log (S.Z (2 * t)) - Real.log (S.Z (2 * (u * t))) ≤
      u * Real.log (1 + S.effRatio t ^ 2) - Real.log (1 + S.effRatio t ^ (2 * u)) := by
  classical
  set r := S.effRatio t
  have hr_nn : 0 ≤ r := (phiInv_mem_Ico (S.defect_nonneg t) hD).1
  have htop_cancel :
      u * Real.log (S.Z (2 * t)) - Real.log (S.Z (2 * (u * t))) =
      u * Real.log (1 + S.excitedSqSum t) - Real.log (1 + S.excitedSqSum (u * t)) := by
    have h1 := S.Z_two_eq_top_mul t
    have h2 := S.Z_two_eq_top_mul (u * t)
    have hne1 : 1 + S.excitedSqSum t ≠ 0 := by linarith [S.excitedSqSum_nonneg t]
    have hne2 : 1 + S.excitedSqSum (u * t) ≠ 0 := by linarith [S.excitedSqSum_nonneg (u * t)]
    rw [h1, h2,
      Real.log_mul (Real.rpow_pos_of_pos S.top_pos _).ne' hne1,
      Real.log_mul (Real.rpow_pos_of_pos S.top_pos _).ne' hne2,
      Real.log_rpow S.top_pos, Real.log_rpow S.top_pos]
    ring
  rw [htop_cancel]
  by_cases hne : S.posExcited.Nonempty
  · have hA_le_r : S.excitedSum t ≤ r := (S.excitedSum_le_effRatio ht hD).1
    have hr_pos : 0 < r := by
      obtain ⟨i0, hi0⟩ := hne
      have hi0_pos : 0 < S.normEig i0 := (Finset.mem_filter.mp hi0).2
      have : S.normEig i0 ^ t ≤ S.excitedSum t := by
        rw [S.excitedSum_eq_posExcited ht]
        exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (S.normEig_nonneg j) _) hi0
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi0_pos t) (le_trans this hA_le_r)
    let a : ι → ℝ := fun i => S.normEig i ^ t
    have ha_pos : ∀ i ∈ S.posExcited, 0 < a i := fun i hi =>
      Real.rpow_pos_of_pos (Finset.mem_filter.mp hi).2 t
    have ha_sum : ∑ i ∈ S.posExcited, a i ≤ r := by
      simpa [a, ← S.excitedSum_eq_posExcited ht] using hA_le_r
    have hB_eq : ∀ v : ℝ, 0 < v → S.excitedSqSum (v * t) = ∑ i ∈ S.posExcited, a i ^ (2 * v) := by
      intro v hv
      rw [S.excitedSqSum_eq_posExcited (mul_pos hv ht)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [a]
      rw [← Real.rpow_mul (S.normEig_nonneg i)]
      ring_nf
    let B1 : ℝ := ∑ i ∈ S.posExcited, a i ^ (2 : ℝ)
    have hB1_eq : S.excitedSqSum t = B1 := by
      simpa [B1] using hB_eq 1 zero_lt_one
    have hB1_le : B1 ≤ r ^ 2 := by
      have h1 := S.excitedSqSum_le_sq_excitedSum t
      rw [hB1_eq] at h1
      nlinarith [S.excitedSum_nonneg t, hA_le_r]
    let diff : ℝ → ℝ := fun v =>
      (v * Real.log (1 + r ^ 2) - Real.log (1 + r ^ (2 * v))) -
      (v * Real.log (1 + B1) - Real.log (1 + ∑ i ∈ S.posExcited, a i ^ (2 * v)))
    have hdiff_deriv : ∀ v ∈ Set.Icc 1 u,
        HasDerivAt diff
          ((Real.log (1 + r ^ 2) - Real.log (1 + B1)) +
            (2 * r ^ (2 * v) * (-Real.log r) / (1 + r ^ (2 * v)) -
              (∑ i ∈ S.posExcited, 2 * a i ^ (2 * v) * (-Real.log (a i))) /
                (1 + ∑ i ∈ S.posExcited, a i ^ (2 * v)))) v := by
      intro v _
      have hd_rpow : HasDerivAt (fun s : ℝ => 1 + r ^ (2 * s)) (2 * r ^ (2 * v) * Real.log r) v := by
        have hlin : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 v := by
          simpa using (hasDerivAt_id v).const_mul 2
        exact ((HasDerivAt.const_rpow hr_pos hlin).const_add 1).congr_deriv (by ring)
      have hd_R : HasDerivAt (fun s : ℝ => s * Real.log (1 + r ^ 2) - Real.log (1 + r ^ (2 * s)))
          (Real.log (1 + r ^ 2) - (2 * r ^ (2 * v) * Real.log r) / (1 + r ^ (2 * v))) v := by
        have hlin : HasDerivAt (fun s : ℝ => s * Real.log (1 + r ^ 2)) (Real.log (1 + r ^ 2)) v := by
          simpa using (hasDerivAt_id v).mul_const _
        exact hlin.sub (hd_rpow.log (by positivity))
      have hd_asum : HasDerivAt (fun s : ℝ => 1 + ∑ i ∈ S.posExcited, a i ^ (2 * s))
          (∑ i ∈ S.posExcited, 2 * a i ^ (2 * v) * Real.log (a i)) v := by
        have hterm : ∀ i ∈ S.posExcited,
            HasDerivAt (fun s : ℝ => a i ^ (2 * s)) (2 * a i ^ (2 * v) * Real.log (a i)) v := by
          intro i hi
          have hlin : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 v := by
            simpa using (hasDerivAt_id v).const_mul 2
          exact (HasDerivAt.const_rpow (ha_pos i hi) hlin).congr_deriv (by ring)
        have hsum : HasDerivAt (fun s : ℝ => ∑ i ∈ S.posExcited, a i ^ (2 * s))
            (∑ i ∈ S.posExcited, 2 * a i ^ (2 * v) * Real.log (a i)) v := by
          simpa using HasDerivAt.fun_sum hterm
        exact hsum.const_add 1
      have hden_a : 0 < 1 + ∑ i ∈ S.posExcited, a i ^ (2 * v) := by
        have : 0 ≤ ∑ i ∈ S.posExcited, a i ^ (2 * v) :=
          Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha_pos i hi).le _
        linarith
      have hd_L : HasDerivAt (fun s : ℝ => s * Real.log (1 + B1) - Real.log (1 + ∑ i ∈ S.posExcited, a i ^ (2 * s)))
          (Real.log (1 + B1) - (∑ i ∈ S.posExcited, 2 * a i ^ (2 * v) * Real.log (a i)) /
            (1 + ∑ i ∈ S.posExcited, a i ^ (2 * v))) v := by
        have hlin : HasDerivAt (fun s : ℝ => s * Real.log (1 + B1)) (Real.log (1 + B1)) v := by
          simpa using (hasDerivAt_id v).mul_const _
        exact hlin.sub (hd_asum.log hden_a.ne')
      refine (hd_R.sub hd_L).congr_deriv ?_
      have hneg_sum : ∑ i ∈ S.posExcited, 2 * a i ^ (2 * v) * (-Real.log (a i)) =
          -(∑ i ∈ S.posExcited, 2 * a i ^ (2 * v) * Real.log (a i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hneg_sum]
      ring
    have hmono : MonotoneOn diff (Set.Icc 1 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 1 u)
      · exact fun v hv => (hdiff_deriv v hv).continuousAt.continuousWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        exact (hdiff_deriv v ⟨hv.1.le, hv.2.le⟩).differentiableAt.differentiableWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        rw [(hdiff_deriv v ⟨hv.1.le, hv.2.le⟩).deriv]
        have hterm1 : 0 ≤ Real.log (1 + r ^ 2) - Real.log (1 + B1) := by
          have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha_pos i hi).le _
          linarith [Real.log_le_log (by linarith) (by linarith : 1 + B1 ≤ 1 + r ^ 2)]
        have hterm2 : 0 ≤ 2 * r ^ (2 * v) * (-Real.log r) / (1 + r ^ (2 * v)) -
            (∑ i ∈ S.posExcited, 2 * a i ^ (2 * v) * (-Real.log (a i))) /
              (1 + ∑ i ∈ S.posExcited, a i ^ (2 * v)) := by
          have hden_r : 0 < 1 + r ^ (2 * v) := by positivity
          have hden_a : 0 < 1 + ∑ i ∈ S.posExcited, a i ^ (2 * v) := by
            have : 0 ≤ ∑ i ∈ S.posExcited, a i ^ (2 * v) :=
              Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha_pos i hi).le _
            linarith
          rw [sub_nonneg, div_le_div_iff₀ hden_a hden_r]
          have hsum_psi :
              ∑ i ∈ S.posExcited,
                a i ^ (2 * v) * ((1 + r ^ (2 * v)) * (-Real.log (a i)) - r ^ (2 * v) * (-Real.log r)) ≤
              r ^ (2 * v) * (-Real.log r) := by
            have hpt : ∀ i ∈ S.posExcited,
                a i ^ (2 * v) * ((1 + r ^ (2 * v)) * (-Real.log (a i)) - r ^ (2 * v) * (-Real.log r)) ≤
                a i * (r ^ (2 * v - 1) * (-Real.log r)) := by
              intro i hi
              have hai_pos := ha_pos i hi
              have hai_le : a i ≤ r := le_trans
                (Finset.single_le_sum (fun j hj => (ha_pos j hj).le) hi) ha_sum
              have hpsi := loss_psi_le_at_r hr_pos hr7 hv.1.le hai_pos hai_le
              have hsplit : a i ^ (2 * v) = a i * a i ^ (2 * v - 1) := by
                rw [← Real.rpow_one_add' hai_pos.le (by linarith [hv.1] : (1 : ℝ) + (2 * v - 1) ≠ 0)]
                ring_nf
              rw [hsplit, mul_assoc]
              exact mul_le_mul_of_nonneg_left hpsi hai_pos.le
            calc ∑ i ∈ S.posExcited,
                    a i ^ (2 * v) * ((1 + r ^ (2 * v)) * (-Real.log (a i)) - r ^ (2 * v) * (-Real.log r))
                ≤ ∑ i ∈ S.posExcited, a i * (r ^ (2 * v - 1) * (-Real.log r)) := Finset.sum_le_sum hpt
              _ = (∑ i ∈ S.posExcited, a i) * (r ^ (2 * v - 1) * (-Real.log r)) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ r * (r ^ (2 * v - 1) * (-Real.log r)) := by
                  have hnn : 0 ≤ r ^ (2 * v - 1) * (-Real.log r) :=
                    mul_nonneg (Real.rpow_nonneg hr_pos.le _)
                      (neg_nonneg.mpr (Real.log_nonpos hr_pos.le (by linarith)))
                  exact mul_le_mul_of_nonneg_right ha_sum hnn
              _ = r ^ (2 * v) * (-Real.log r) := by
                  rw [← mul_assoc, ← Real.rpow_one_add' hr_pos.le (by linarith [hv.1] : (1 : ℝ) + (2 * v - 1) ≠ 0)]
                  ring_nf
          have hexpand :
              (∑ i ∈ S.posExcited, 2 * a i ^ (2 * v) * (-Real.log (a i))) * (1 + r ^ (2 * v)) -
              2 * r ^ (2 * v) * (-Real.log r) * (1 + ∑ i ∈ S.posExcited, a i ^ (2 * v)) =
              2 * (∑ i ∈ S.posExcited,
                a i ^ (2 * v) * ((1 + r ^ (2 * v)) * (-Real.log (a i)) - r ^ (2 * v) * (-Real.log r)) -
                r ^ (2 * v) * (-Real.log r)) := by
            have h1 : (∑ i ∈ S.posExcited, 2 * a i ^ (2 * v) * (-Real.log (a i))) * (1 + r ^ (2 * v)) =
                2 * ∑ i ∈ S.posExcited, a i ^ (2 * v) * ((1 + r ^ (2 * v)) * (-Real.log (a i))) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            have h2 : 2 * r ^ (2 * v) * (-Real.log r) * (∑ i ∈ S.posExcited, a i ^ (2 * v)) =
                2 * ∑ i ∈ S.posExcited, a i ^ (2 * v) * (r ^ (2 * v) * (-Real.log r)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            have h3 : ∑ i ∈ S.posExcited,
                a i ^ (2 * v) * ((1 + r ^ (2 * v)) * (-Real.log (a i)) - r ^ (2 * v) * (-Real.log r)) =
                (∑ i ∈ S.posExcited, a i ^ (2 * v) * ((1 + r ^ (2 * v)) * (-Real.log (a i)))) -
                (∑ i ∈ S.posExcited, a i ^ (2 * v) * (r ^ (2 * v) * (-Real.log r))) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            linarith
          linarith
        linarith
    have hdu := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    have hdiff1 : diff 1 = 0 := by
      dsimp only [diff, B1]
      have : r ^ (2 * (1 : ℝ)) = r ^ (2 : ℕ) := by norm_num
      rw [this]
      ring
    dsimp only [diff] at hdu
    rw [hB1_eq, hB_eq u (by linarith)]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [S.excitedSqSum_eq_posExcited ht, S.excitedSqSum_eq_posExcited (mul_pos (by linarith) ht), hne]
    simp only [Finset.sum_empty, add_zero, Real.log_one, mul_zero, sub_self]
    have h1 : 1 + r ^ (2 * u) ≤ (1 + r ^ 2) ^ u := by
      have hr2u : r ^ (2 * u) ≤ r ^ 2 := by
        rcases eq_or_lt_of_le hr_nn with hr0 | hrpos
        · rw [← hr0, Real.zero_rpow (by linarith)]
          norm_num
        · have : r ^ (2 : ℕ) = r ^ (2 : ℝ) := by norm_cast
          rw [this]
          exact Real.rpow_le_rpow_of_exponent_ge hrpos (by linarith) (by linarith)
      have h12 : 1 + r ^ 2 ≤ (1 + r ^ 2) ^ u := by
        calc 1 + r ^ 2 = (1 + r ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 + r ^ 2) ^ u := Real.rpow_le_rpow_of_exponent_le (by nlinarith) hu
      linarith
    have hlog : Real.log (1 + r ^ (2 * u)) ≤ u * Real.log (1 + r ^ 2) := by
      calc Real.log (1 + r ^ (2 * u)) ≤ Real.log ((1 + r ^ 2) ^ u) :=
            Real.log_le_log (by positivity) h1
        _ = u * Real.log (1 + r ^ 2) := Real.log_rpow (by positivity) u
    linarith

/-- **Lemma loss (exact, polymorphic over ANY positive spectrum / sector):**
If `D_T(t) < ln 2` and `r := r_T(t) ≤ 1/4`, then for every `u ≥ 1`:
`u ln Z(2t) − ln Z(2ut) ≤ u ln(1 + r²) − ln(1 + r²ᵘ)`. -/
theorem lemma_loss {t u : ℝ} (ht : 0 < t) (hu : 1 ≤ u)
    (hD : S.defect t < Real.log 2) (hr4 : S.effRatio t ≤ 1 / 4) :
    u * Real.log (S.Z (2 * t)) - Real.log (S.Z (2 * (u * t))) ≤
      u * Real.log (1 + S.effRatio t ^ 2) - Real.log (1 + S.effRatio t ^ (2 * u)) :=
  S.lemma_loss_le_two_sevenths ht hu hD (by linarith)

end PosSpectrum

/-! ## Section 2B: Countable Trace-Class Positive Spectrum (`TraceClassSpectrum`)

Lifts every finite-spectrum trace inequality cleanly to the `N → ∞` limit so that
`BoxSystem3D` applies directly to infinite-dimensional trace-class transfer operators
(such as the 3D `SU(2)` Wilson transfer matrix) and to any symmetry / centre-flux subsector. -/

/-- A countable trace-class nonnegative spectrum with at least one strictly positive eigenvalue. -/
structure TraceClassSpectrum where
  lam : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ lam j
  summable_one : Summable lam
  exists_pos : ∃ j, 0 < lam j

namespace TraceClassSpectrum

/-- Construct a `TraceClassSpectrum` from ANY `Countable` index type `ι` with summable
nonnegative eigenvalues and at least one strictly positive eigenvalue. -/
noncomputable def ofCountable {ι : Type*} [Countable ι] (eig : ι → ℝ)
    (hnn : ∀ i, 0 ≤ eig i) (hsum : Summable eig) (hpos : ∃ i, 0 < eig i) :
    TraceClassSpectrum := by
  classical
  let f : ι → ℕ := Classical.choose (Countable.exists_injective_nat ι)
  have hf : Function.Injective f := Classical.choose_spec (Countable.exists_injective_nat ι)
  let g : ℕ → ℝ := Function.extend f eig (fun _ => 0)
  have hg_zero : ∀ n, n ∉ Set.range f → g n = 0 := fun n hn =>
    Function.extend_apply' eig (fun _ => 0) n (by simpa [Set.mem_range] using hn)
  have hg_comp : g ∘ f = eig := by
    funext i
    exact hf.extend_apply eig (fun _ => 0) i
  have hg_sum : Summable g := by
    obtain ⟨a, ha⟩ := hsum
    refine ⟨a, (hf.hasSum_iff hg_zero).mp ?_⟩
    rwa [hg_comp]
  refine ⟨g, ?_, hg_sum, ?_⟩
  · intro n
    by_cases h : ∃ i, f i = n
    · obtain ⟨i, rfl⟩ := h
      change g (f i) ≥ 0
      rw [show g (f i) = eig i from congrFun hg_comp i]
      exact hnn i
    · rw [hg_zero n (by simpa [Set.mem_range] using h)]
  · obtain ⟨i, hi⟩ := hpos
    exact ⟨f i, by rwa [show g (f i) = eig i from congrFun hg_comp i]⟩

/-- Construct a `TraceClassSpectrum` from any finite `PosSpectrum ι`. -/
noncomputable def ofPosSpectrum {ι : Type*} [Fintype ι] (S : PosSpectrum ι) :
    TraceClassSpectrum :=
  ofCountable S.eig S.nonneg (hasSum_fintype S.eig).summable ⟨S.topIdx, S.top_pos⟩

/-- Restrict a `TraceClassSpectrum` to any symmetry / centre-flux subsector `P : ℕ → Prop`
containing at least one strictly positive eigenvalue. -/
noncomputable def restrict (S : TraceClassSpectrum) (P : ℕ → Prop)
    (hpos : ∃ j, P j ∧ 0 < S.lam j) : TraceClassSpectrum := by
  classical
  refine ⟨fun j => if P j then S.lam j else 0, ?_, ?_, ?_⟩
  · intro j
    split_ifs
    · exact S.nonneg j
    · exact le_rfl
  · refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> [exact S.nonneg j; exact le_rfl])
      (fun j => by split_ifs <;> [exact le_rfl; exact S.nonneg j]) S.summable_one
  · obtain ⟨j, hP, hj⟩ := hpos
    exact ⟨j, by simpa [hP] using hj⟩

variable (S : TraceClassSpectrum)

lemma tendsto_zero : Filter.Tendsto S.lam Filter.atTop (nhds 0) :=
  S.summable_one.tendsto_atTop_zero

/-- For every `t ≥ 1`, the `t`-th powers `λ_j^t` are summable (automatic from trace class
`∑ λ_j < ∞` and `λ_j ≥ 0`). -/
lemma summable_rpow {t : ℝ} (ht : 1 ≤ t) : Summable (fun j : ℕ => S.lam j ^ t) := by
  have hev : ∀ᶠ j in Filter.atTop, S.lam j < 1 :=
    S.tendsto_zero.eventually (gt_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually S.summable_one ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with j hj
  have hnn : 0 ≤ S.lam j := S.nonneg j
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn t)]
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith)]
  · calc S.lam j ^ t ≤ S.lam j ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hj.le ht
      _ = S.lam j := Real.rpow_one _

/-- Because `λ_j → 0` and some eigenvalue is strictly positive, the maximum eigenvalue
is attained at a finite index `i₀ : ℕ`. -/
lemma exists_max : ∃ i₀ : ℕ, 0 < S.lam i₀ ∧ ∀ j : ℕ, S.lam j ≤ S.lam i₀ := by
  obtain ⟨j₀, hj₀⟩ := S.exists_pos
  have hev : ∀ᶠ j in Filter.atTop, S.lam j < S.lam j₀ :=
    S.tendsto_zero.eventually (gt_mem_nhds hj₀)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let M : ℕ := max N (j₀ + 1)
  have hne : (Finset.range M).Nonempty := ⟨j₀, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image (Finset.range M) S.lam hne
  have hj₀_le : S.lam j₀ ≤ S.lam i₀ := hi₀_max j₀ (Finset.mem_range.mpr (by omega))
  refine ⟨i₀, lt_of_lt_of_le hj₀ hj₀_le, fun j => ?_⟩
  by_cases hj : j < M
  · exact hi₀_max j (Finset.mem_range.mpr hj)
  · have hge : N ≤ j := by omega
    exact le_trans (hN j hge).le hj₀_le

/-- Index attaining the maximum eigenvalue `λ_top > 0`. -/
noncomputable def topIdx : ℕ :=
  Classical.choose S.exists_max

lemma top_pos : 0 < S.lam S.topIdx :=
  (Classical.choose_spec S.exists_max).1

lemma top_max (j : ℕ) : S.lam j ≤ S.lam S.topIdx :=
  (Classical.choose_spec S.exists_max).2 j

/-- Normalized eigenvalue `x_j = λ_j / λ_top ∈ [0, 1]`. -/
noncomputable def normEig (j : ℕ) : ℝ :=
  S.lam j / S.lam S.topIdx

lemma normEig_nonneg (j : ℕ) : 0 ≤ S.normEig j :=
  div_nonneg (S.nonneg j) S.top_pos.le

lemma normEig_le_one (j : ℕ) : S.normEig j ≤ 1 :=
  (div_le_one S.top_pos).mpr (S.top_max j)

lemma normEig_top : S.normEig S.topIdx = 1 :=
  div_self S.top_pos.ne'

/-- Trace partition function `Z(t) = Tr(T^t) = ∑' j, λ_j^t`. -/
noncomputable def Z (t : ℝ) : ℝ :=
  ∑' j : ℕ, S.lam j ^ t

/-- Purity `P(t) = Z(2t) / Z(t)²`. -/
noncomputable def purity (t : ℝ) : ℝ :=
  S.Z (2 * t) / S.Z t ^ 2

/-- Box defect `D_T(t) = 2 ln Z(t) − ln Z(2t)`. -/
noncomputable def defect (t : ℝ) : ℝ :=
  2 * Real.log (S.Z t) - Real.log (S.Z (2 * t))

/-- Effective 2-level ratio `r_T(t) = φ⁻¹(D_T(t))`. -/
noncomputable def effRatio (t : ℝ) : ℝ :=
  phiInv (S.defect t)

/-- Total excited spectral weight `A_t = ∑'_{j ≠ top} (λ_j / λ_top)^t`. -/
noncomputable def excitedSum (t : ℝ) : ℝ :=
  ∑' j : ℕ, if j = S.topIdx then 0 else S.normEig j ^ t

/-- Quadratic excited spectral weight `B_t = ∑'_{j ≠ top} (λ_j / λ_top)^{2t}`. -/
noncomputable def excitedSqSum (t : ℝ) : ℝ :=
  ∑' j : ℕ, if j = S.topIdx then 0 else S.normEig j ^ (2 * t)

lemma ofCountable_Z {ι : Type*} [Countable ι] (eig : ι → ℝ)
    (hnn : ∀ i, 0 ≤ eig i) (hsum : Summable eig) (hpos : ∃ i, 0 < eig i)
    {t : ℝ} (ht : 0 < t) :
    (ofCountable eig hnn hsum hpos).Z t = ∑' i : ι, eig i ^ t := by
  classical
  unfold ofCountable Z
  dsimp only
  set f : ι → ℕ := Classical.choose (Countable.exists_injective_nat ι)
  have hf : Function.Injective f := Classical.choose_spec (Countable.exists_injective_nat ι)
  have hzero : ∀ n, n ∉ Set.range f → (Function.extend f eig (fun _ => 0) n) ^ t = 0 := by
    intro n hn
    rw [Function.extend_apply' eig (fun _ => 0) n (by simpa [Set.mem_range] using hn),
      Real.zero_rpow ht.ne']
  have hcomp : (fun n => (Function.extend f eig (fun _ => 0) n) ^ t) ∘ f = fun i => eig i ^ t := by
    funext i
    simp [hf.extend_apply]
  have hsupp : Function.support (fun n => (Function.extend f eig (fun _ => 0) n) ^ t) ⊆ Set.range f := by
    intro n hn
    by_contra h
    exact hn (hzero n h)
  rw [← hcomp]
  exact (hf.tsum_eq hsupp).symm

lemma ofPosSpectrum_Z {ι : Type*} [Fintype ι] (P : PosSpectrum ι) {t : ℝ} (ht : 0 < t) :
    (ofPosSpectrum P).Z t = P.Z t := by
  unfold ofPosSpectrum
  rw [ofCountable_Z _ _ _ _ ht, tsum_fintype]
  rfl

lemma restrict_Z (P : ℕ → Prop) [DecidablePred P] (hpos : ∃ j, P j ∧ 0 < S.lam j)
    {t : ℝ} (ht : 0 < t) :
    (S.restrict P hpos).Z t = ∑' j : ℕ, if P j then S.lam j ^ t else 0 := by
  unfold restrict Z
  dsimp only
  congr 1
  funext j
  by_cases hP : P j
  · simp [hP]
  · simp [hP, Real.zero_rpow ht.ne']

lemma summable_normEig_rpow {t : ℝ} (ht : 1 ≤ t) :
    Summable (fun j : ℕ => S.normEig j ^ t) := by
  have h : (fun j : ℕ => S.normEig j ^ t) = fun j => (S.lam S.topIdx ^ t)⁻¹ * S.lam j ^ t := by
    funext j
    unfold normEig
    rw [Real.div_rpow (S.nonneg j) S.top_pos.le, div_eq_inv_mul]
  rw [h]
  exact (S.summable_rpow ht).mul_left _

lemma summable_excited {t : ℝ} (ht : 1 ≤ t) :
    Summable (fun j : ℕ => if j = S.topIdx then 0 else S.normEig j ^ t) :=
  Summable.of_nonneg_of_le
    (fun j => by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (S.normEig_nonneg j) t])
    (fun j => by split_ifs <;> [exact Real.rpow_nonneg (S.normEig_nonneg j) t; exact le_rfl])
    (S.summable_normEig_rpow ht)

lemma excitedSum_nonneg (t : ℝ) : 0 ≤ S.excitedSum t :=
  tsum_nonneg fun j => by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (S.normEig_nonneg j) t]

lemma Z_eq_top_mul {t : ℝ} (ht : 1 ≤ t) :
    S.Z t = S.lam S.topIdx ^ t * (1 + S.excitedSum t) := by
  have hsum_norm : Summable (fun j : ℕ => S.normEig j ^ t) := S.summable_normEig_rpow ht
  have hsplit : ∑' j : ℕ, S.normEig j ^ t = 1 + S.excitedSum t := by
    have hpt : (fun j : ℕ => S.normEig j ^ t) =
        fun j => (if j = S.topIdx then (1 : ℝ) else 0) +
          (if j = S.topIdx then 0 else S.normEig j ^ t) := by
      funext j
      by_cases hj : j = S.topIdx
      · subst hj
        simp [S.normEig_top, Real.one_rpow]
      · simp [hj]
    rw [hpt, Summable.tsum_add (hasSum_ite_eq S.topIdx (1 : ℝ)).summable (S.summable_excited ht),
      tsum_ite_eq]
    rfl
  rw [← hsplit, ← tsum_mul_left]
  unfold Z
  congr 1
  funext j
  unfold normEig
  rw [Real.div_rpow (S.nonneg j) S.top_pos.le]
  have hpos : S.lam S.topIdx ^ t ≠ 0 := (Real.rpow_pos_of_pos S.top_pos t).ne'
  field_simp [hpos]

lemma Z_pos {t : ℝ} (ht : 1 ≤ t) : 0 < S.Z t := by
  rw [S.Z_eq_top_mul ht]
  exact mul_pos (Real.rpow_pos_of_pos S.top_pos t) (by linarith [S.excitedSum_nonneg t])

lemma purity_pos {t : ℝ} (ht : 1 ≤ t) : 0 < S.purity t :=
  div_pos (S.Z_pos (by linarith)) (sq_pos_of_pos (S.Z_pos ht))

lemma defect_eq_neg_log_purity {t : ℝ} (ht : 1 ≤ t) :
    S.defect t = -Real.log (S.purity t) := by
  unfold defect purity
  rw [Real.log_div (S.Z_pos (by linarith)).ne' (sq_pos_of_pos (S.Z_pos ht)).ne', Real.log_pow]
  push_cast
  ring

/-- Finite truncation of `S` to `Fin N` for any `N > S.topIdx`, preserving the exact
top eigenvalue `λ_top = S.lam S.topIdx`. -/
noncomputable def trunc (N : ℕ) (hN : S.topIdx < N) : PosSpectrum (Fin N) where
  eig j := S.lam j.1
  nonneg j := S.nonneg j.1
  topIdx := ⟨S.topIdx, hN⟩
  top_pos := S.top_pos
  top_max j := S.top_max j.1

/-- Total sequence of finite truncations `S.trunc (n + S.topIdx + 1)` for `n : ℕ`. -/
noncomputable def truncShift (n : ℕ) : PosSpectrum (Fin (n + (S.topIdx + 1))) :=
  S.trunc (n + (S.topIdx + 1)) (by omega)

lemma truncShift_Z_eq (n : ℕ) (t : ℝ) :
    (S.truncShift n).Z t = ∑ j ∈ Finset.range (n + (S.topIdx + 1)), S.lam j ^ t := by
  unfold truncShift trunc PosSpectrum.Z
  exact Fin.sum_univ_eq_sum_range (fun j => S.lam j ^ t) (n + (S.topIdx + 1))

lemma tendsto_truncShift_Z {t : ℝ} (ht : 1 ≤ t) :
    Filter.Tendsto (fun n : ℕ => (S.truncShift n).Z t) Filter.atTop (nhds (S.Z t)) := by
  have h1 : Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, S.lam j ^ t)
      Filter.atTop (nhds (S.Z t)) :=
    (S.summable_rpow ht).hasSum.tendsto_sum_nat
  have h2 := h1.comp (Filter.tendsto_add_atTop_nat (S.topIdx + 1))
  refine h2.congr fun n => ?_
  exact (S.truncShift_Z_eq n t).symm

lemma tendsto_truncShift_defect {t : ℝ} (ht : 1 ≤ t) :
    Filter.Tendsto (fun n : ℕ => (S.truncShift n).defect t) Filter.atTop (nhds (S.defect t)) := by
  unfold PosSpectrum.defect defect
  have h1 : Filter.Tendsto (fun n : ℕ => 2 * Real.log ((S.truncShift n).Z t))
      Filter.atTop (nhds (2 * Real.log (S.Z t))) :=
    ((Real.continuousAt_log (S.Z_pos ht).ne').tendsto.comp (S.tendsto_truncShift_Z ht)).const_mul 2
  have h2 : Filter.Tendsto (fun n : ℕ => Real.log ((S.truncShift n).Z (2 * t)))
      Filter.atTop (nhds (Real.log (S.Z (2 * t)))) :=
    (Real.continuousAt_log (S.Z_pos (by linarith)).ne').tendsto.comp
      (S.tendsto_truncShift_Z (by linarith))
  exact h1.sub h2

lemma tendsto_truncShift_effRatio {t : ℝ} (ht : 1 ≤ t) (hD : S.defect t < Real.log 2) :
    Filter.Tendsto (fun n : ℕ => (S.truncShift n).effRatio t) Filter.atTop (nhds (S.effRatio t)) :=
  (continuousAt_phiInv hD).tendsto.comp (S.tendsto_truncShift_defect ht)

lemma tendsto_truncShift_excitedSum {t : ℝ} (ht : 1 ≤ t) :
    Filter.Tendsto (fun n : ℕ => (S.truncShift n).excitedSum t) Filter.atTop (nhds (S.excitedSum t)) := by
  have htop_ne : S.lam S.topIdx ^ t ≠ 0 := (Real.rpow_pos_of_pos S.top_pos t).ne'
  have hlim : Filter.Tendsto (fun n : ℕ => (S.truncShift n).Z t / S.lam S.topIdx ^ t - 1)
      Filter.atTop (nhds (S.Z t / S.lam S.topIdx ^ t - 1)) :=
    ((S.tendsto_truncShift_Z ht).div_const _).sub_const 1
  have htarget : S.Z t / S.lam S.topIdx ^ t - 1 = S.excitedSum t := by
    rw [S.Z_eq_top_mul ht]
    field_simp [htop_ne]
    ring
  rw [htarget] at hlim
  refine hlim.congr fun n => ?_
  have hz := (S.truncShift n).Z_eq_top_mul t
  change (S.truncShift n).Z t = S.lam S.topIdx ^ t * (1 + (S.truncShift n).excitedSum t) at hz
  rw [hz]
  field_simp [htop_ne]
  ring

/-- Positivity of box defect `D_T(t) = 2 ln Z(t) − ln Z(2t) ≥ 0` for any trace-class spectrum. -/
theorem defect_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ S.defect t :=
  ge_of_tendsto (S.tendsto_truncShift_defect ht)
    (Filter.Eventually.of_forall fun n => (S.truncShift n).defect_nonneg t)

/-- Hölder / subadditivity of log-trace: `ln Z(u t) ≤ u ln Z(t)` for `t ≥ 1`, `u ≥ 1`. -/
theorem log_Z_rpow_le {t u : ℝ} (ht : 1 ≤ t) (hu : 1 ≤ u) :
    Real.log (S.Z (u * t)) ≤ u * Real.log (S.Z t) := by
  have hut : 1 ≤ u * t := by nlinarith
  have hlhs : Filter.Tendsto (fun n : ℕ => Real.log ((S.truncShift n).Z (u * t)))
      Filter.atTop (nhds (Real.log (S.Z (u * t)))) :=
    (Real.continuousAt_log (S.Z_pos hut).ne').tendsto.comp (S.tendsto_truncShift_Z hut)
  have hrhs : Filter.Tendsto (fun n : ℕ => u * Real.log ((S.truncShift n).Z t))
      Filter.atTop (nhds (u * Real.log (S.Z t))) :=
    ((Real.continuousAt_log (S.Z_pos ht).ne').tendsto.comp (S.tendsto_truncShift_Z ht)).const_mul u
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Filter.Eventually.of_forall fun n => (S.truncShift n).log_Z_rpow_le (by linarith) hu)

/-- **Mass-gap & excited-weight extraction (trace-class):**
if `t ≥ 1` and `D_T(t) < ln 2`, then `∑'_{j ≠ top} (λ_j / λ_top)^t ≤ r_T(t) < 1`. -/
theorem excitedSum_le_effRatio {t : ℝ} (ht : 1 ≤ t) (hD : S.defect t < Real.log 2) :
    S.excitedSum t ≤ S.effRatio t ∧ S.effRatio t < 1 := by
  have hev : ∀ᶠ n in Filter.atTop, (S.truncShift n).defect t < Real.log 2 :=
    (S.tendsto_truncShift_defect ht).eventually (gt_mem_nhds hD)
  have hle : S.excitedSum t ≤ S.effRatio t := by
    refine le_of_tendsto_of_tendsto (S.tendsto_truncShift_excitedSum ht)
      (S.tendsto_truncShift_effRatio ht hD) ?_
    filter_upwards [hev] with n hn
    exact ((S.truncShift n).excitedSum_le_effRatio (by linarith) hn).1
  exact ⟨hle, (phiInv_mem_Ico (S.defect_nonneg ht) hD).2⟩

/-- Explicit spectral gap extraction from `D_T(t) ≤ φ(r)` for any countable trace-class spectrum:
every excited eigenvalue `j ≠ topIdx` satisfies `λ_j / λ_top ≤ r^{1/t}`, and if `λ_j > 0`
then `-ln(λ_j / λ_top) ≥ (-ln r) / t`. -/
theorem spectral_gap_of_defect_le_phi {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 < r) (hr1 : r < 1)
    (hD : S.defect t ≤ phi r) (j : ℕ) (hj : j ≠ S.topIdx) :
    S.normEig j ≤ r ^ (1 / t) ∧
      (0 < S.lam j → -Real.log r / t ≤ -Real.log (S.normEig j)) := by
  have ht_pos : 0 < t := by linarith
  have hD_lt : S.defect t < Real.log 2 := lt_of_le_of_lt hD (phi_lt_log_two hr0.le hr1)
  have hA := (S.excitedSum_le_effRatio ht hD_lt).1
  have hr_le : S.effRatio t ≤ r := by
    unfold effRatio
    rw [← phiInv_phi hr0.le hr1]
    exact strictMonoOn_phiInv.monotoneOn
      ⟨S.defect_nonneg ht, hD_lt⟩ ⟨phi_nonneg hr0.le hr1.le, phi_lt_log_two hr0.le hr1⟩ hD
  have hterm : S.normEig j ^ t ≤ r := by
    have hsingle : (if j = S.topIdx then 0 else S.normEig j ^ t) ≤ S.excitedSum t :=
      (S.summable_excited ht).le_tsum j fun k _ => by
        split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (S.normEig_nonneg k) t]
    simp only [hj, ↓reduceIte] at hsingle
    exact le_trans hsingle (le_trans hA hr_le)
  have hratio : S.normEig j ≤ r ^ (1 / t) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (S.normEig_nonneg j) t) hterm
      (by positivity : 0 ≤ 1 / t)
    rwa [← Real.rpow_mul (S.normEig_nonneg j), mul_one_div_cancel ht_pos.ne', Real.rpow_one] at hpow
  refine ⟨hratio, fun hpos => ?_⟩
  have hnorm_pos : 0 < S.normEig j := div_pos hpos S.top_pos
  have hlog : Real.log (S.normEig j) ≤ Real.log (r ^ (1 / t)) := Real.log_le_log hnorm_pos hratio
  rw [Real.log_rpow hr0] at hlog
  have h1 : Real.log (S.normEig j) ≤ Real.log r / t := by
    simpa [one_div, div_eq_mul_inv, mul_comm] using hlog
  have h2 : -(Real.log r / t) ≤ -Real.log (S.normEig j) := neg_le_neg h1
  rwa [← neg_div] at h2

/-- **Lemma time (trace-class):**
If `t ≥ 1`, `u ≥ 1`, and `D_T(t) < ln 2`, then `D_T(ut) < ln 2` and `r_T(ut) ≤ r_T(t)^u`. -/
theorem lemma_time {t u : ℝ} (ht : 1 ≤ t) (hu : 1 ≤ u) (hD : S.defect t < Real.log 2) :
    S.defect (u * t) < Real.log 2 ∧ S.effRatio (u * t) ≤ S.effRatio t ^ u := by
  have hut : 1 ≤ u * t := by nlinarith
  have hr_mem : 0 ≤ S.effRatio t ∧ S.effRatio t < 1 := phiInv_mem_Ico (S.defect_nonneg ht) hD
  have hev : ∀ᶠ n in Filter.atTop, (S.truncShift n).defect t < Real.log 2 :=
    (S.tendsto_truncShift_defect ht).eventually (gt_mem_nhds hD)
  have hlim_rhs : Filter.Tendsto (fun n : ℕ => phi ((S.truncShift n).effRatio t ^ u))
      Filter.atTop (nhds (phi (S.effRatio t ^ u))) := by
    have hrpow_cont : ContinuousAt (fun x : ℝ => x ^ u) (S.effRatio t) :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr (by linarith))
    have hrpow_lim : Filter.Tendsto (fun n : ℕ => (S.truncShift n).effRatio t ^ u)
        Filter.atTop (nhds (S.effRatio t ^ u)) :=
      hrpow_cont.tendsto.comp (S.tendsto_truncShift_effRatio ht hD)
    have hphi_cont : ContinuousAt phi (S.effRatio t ^ u) :=
      continuousAt_phi (by linarith [Real.rpow_nonneg hr_mem.1 u])
    exact hphi_cont.tendsto.comp hrpow_lim
  have hD_le_phi : S.defect (u * t) ≤ phi (S.effRatio t ^ u) := by
    refine le_of_tendsto_of_tendsto (S.tendsto_truncShift_defect hut) hlim_rhs ?_
    filter_upwards [hev] with n hn
    have hfin := (S.truncShift n).lemma_time (by linarith) hu hn
    have hrn := phiInv_mem_Ico ((S.truncShift n).defect_nonneg t) hn
    have hrnu := phiInv_mem_Ico ((S.truncShift n).defect_nonneg (u * t)) hfin.1
    rw [← phi_phiInv ((S.truncShift n).defect_nonneg (u * t)) hfin.1]
    exact strictMonoOn_phi.monotoneOn ⟨hrnu.1, hrnu.2.le⟩
      ⟨Real.rpow_nonneg hrn.1 u, Real.rpow_le_one hrn.1 hrn.2.le (by linarith)⟩ hfin.2
  have hru_lt1 : S.effRatio t ^ u < 1 := by
    rcases eq_or_lt_of_le hr_mem.1 with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith)]; norm_num
    · calc S.effRatio t ^ u ≤ S.effRatio t ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hpos hr_mem.2.le hu
        _ = S.effRatio t := Real.rpow_one _
        _ < 1 := hr_mem.2
  have hDu_lt : S.defect (u * t) < Real.log 2 :=
    lt_of_le_of_lt hD_le_phi (phi_lt_log_two (Real.rpow_nonneg hr_mem.1 u) hru_lt1)
  refine ⟨hDu_lt, ?_⟩
  change phiInv (S.defect (u * t)) ≤ S.effRatio t ^ u
  rw [← phiInv_phi (Real.rpow_nonneg hr_mem.1 u) hru_lt1]
  exact strictMonoOn_phiInv.monotoneOn
    ⟨S.defect_nonneg hut, hDu_lt⟩
    ⟨phi_nonneg (Real.rpow_nonneg hr_mem.1 u) hru_lt1.le,
      phi_lt_log_two (Real.rpow_nonneg hr_mem.1 u) hru_lt1⟩
    hD_le_phi

/-- **Lemma loss (trace-class):**
If `t ≥ 1`, `u ≥ 1`, `D_T(t) < ln 2`, and `r := r_T(t) ≤ 1/4`, then
`u ln Z(2t) − ln Z(2ut) ≤ u ln(1 + r²) − ln(1 + r²ᵘ)`. -/
theorem lemma_loss {t u : ℝ} (ht : 1 ≤ t) (hu : 1 ≤ u)
    (hD : S.defect t < Real.log 2) (hr4 : S.effRatio t ≤ 1 / 4) :
    u * Real.log (S.Z (2 * t)) - Real.log (S.Z (2 * (u * t))) ≤
      u * Real.log (1 + S.effRatio t ^ 2) - Real.log (1 + S.effRatio t ^ (2 * u)) := by
  have h2t : 1 ≤ 2 * t := by linarith
  have h2ut : 1 ≤ 2 * (u * t) := by nlinarith
  have hr_nn : 0 ≤ S.effRatio t := (phiInv_mem_Ico (S.defect_nonneg ht) hD).1
  have hr_lt7 : S.effRatio t < 2 / 7 := by linarith
  have hevD : ∀ᶠ n in Filter.atTop, (S.truncShift n).defect t < Real.log 2 :=
    (S.tendsto_truncShift_defect ht).eventually (gt_mem_nhds hD)
  have hevR : ∀ᶠ n in Filter.atTop, (S.truncShift n).effRatio t < 2 / 7 :=
    (S.tendsto_truncShift_effRatio ht hD).eventually (gt_mem_nhds hr_lt7)
  have hlhs : Filter.Tendsto
      (fun n : ℕ => u * Real.log ((S.truncShift n).Z (2 * t)) -
        Real.log ((S.truncShift n).Z (2 * (u * t))))
      Filter.atTop
      (nhds (u * Real.log (S.Z (2 * t)) - Real.log (S.Z (2 * (u * t))))) := by
    have h1 := ((Real.continuousAt_log (S.Z_pos h2t).ne').tendsto.comp
      (S.tendsto_truncShift_Z h2t)).const_mul u
    have h2 := (Real.continuousAt_log (S.Z_pos h2ut).ne').tendsto.comp
      (S.tendsto_truncShift_Z h2ut)
    exact h1.sub h2
  have hrhs : Filter.Tendsto
      (fun n : ℕ => u * Real.log (1 + (S.truncShift n).effRatio t ^ 2) -
        Real.log (1 + (S.truncShift n).effRatio t ^ (2 * u)))
      Filter.atTop
      (nhds (u * Real.log (1 + S.effRatio t ^ 2) - Real.log (1 + S.effRatio t ^ (2 * u)))) := by
    have hlimR := S.tendsto_truncShift_effRatio ht hD
    have hcont1 : ContinuousAt (fun x : ℝ => u * Real.log (1 + x ^ 2)) (S.effRatio t) :=
      continuousAt_const.mul
        ((continuousAt_const.add (continuousAt_id.pow 2)).log
          (show (1 : ℝ) + S.effRatio t ^ 2 ≠ 0 by positivity))
    have hcont2 : ContinuousAt (fun x : ℝ => Real.log (1 + x ^ (2 * u))) (S.effRatio t) := by
      have hp : ContinuousAt (fun x : ℝ => x ^ (2 * u)) (S.effRatio t) :=
        ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr (by linarith))
      have hden : (1 : ℝ) + S.effRatio t ^ (2 * u) ≠ 0 := by
        have := Real.rpow_nonneg hr_nn (2 * u)
        linarith
      exact (continuousAt_const.add hp).log hden
    exact (hcont1.sub hcont2).tendsto.comp hlimR
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [hevD, hevR] with n hnD hnR
  exact (S.truncShift n).lemma_loss_le_two_sevenths (by linarith) hu hnD hnR.le

end TraceClassSpectrum

/-! ## Section 3: 3D Reflection-Positive Box System, Two-Axis Step & Lyapunov Barrier -/

/-- A 3D reflection-positive symmetric box partition function `Z(L₁, L₂, L₃)` on positive
integer box sizes `L₁, L₂, L₃ ≥ 1`, realized along every slice `(b, c)` by a countable
trace-class positive transfer spectrum (applying directly to infinite-dimensional transfer
operators such as the 3D `SU(2)` Wilson transfer matrix). -/
structure BoxSystem3D where
  Z : ℕ → ℕ → ℕ → ℝ
  symm12 : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → Z a b c = Z b a c
  symm13 : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → Z a b c = Z c b a
  transfer : ∀ b c, 1 ≤ b → 1 ≤ c →
    ∃ S : TraceClassSpectrum,
      ∀ a : ℕ, 1 ≤ a → Z a b c = S.Z (a : ℝ)

namespace BoxSystem3D

variable (B : BoxSystem3D)

/-- Slab box defect `D_slab(L) = 2 ln Z(L, 2L, 2L) − ln Z(2L, 2L, 2L)`. -/
noncomputable def D_slab (L : ℕ) : ℝ :=
  2 * Real.log (B.Z L (2 * L) (2 * L)) - Real.log (B.Z (2 * L) (2 * L) (2 * L))

/-- Cube-only doubling defect `Δ_cube(L) = 8 ln Z(L, L, L) − ln Z(2L, 2L, 2L)`. -/
noncomputable def Delta_cube (L : ℕ) : ℝ :=
  8 * Real.log (B.Z L L L) - Real.log (B.Z (2 * L) (2 * L) (2 * L))

/-- Uniform mass gap `≥ μ > 0` in every box of size `s ≥ L₀`. -/
def HasUniformMassGap (L₀ : ℕ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ s : ℕ, L₀ ≤ s →
    B.D_slab s ≤ phi (Real.exp (-μ * (s : ℝ))) ∧
    ∀ S : TraceClassSpectrum,
      (∀ a : ℕ, 1 ≤ a → B.Z a (2 * s) (2 * s) = S.Z (a : ℝ)) →
      ∀ j : ℕ, j ≠ S.topIdx → S.normEig j ≤ Real.exp (-μ)

lemma Z_pos {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : 0 < B.Z a b c := by
  obtain ⟨S, hS⟩ := B.transfer b c hb hc
  rw [hS a ha]
  exact S.Z_pos (by exact_mod_cast ha)

lemma axis1_defect_nonneg {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ 2 * Real.log (B.Z a b c) - Real.log (B.Z (2 * a) b c) := by
  obtain ⟨S, hS⟩ := B.transfer b c hb hc
  rw [hS a ha, hS (2 * a) (by omega)]
  have hcast : ((2 * a : ℕ) : ℝ) = 2 * (a : ℝ) := by push_cast; ring
  rw [hcast]
  exact S.defect_nonneg (by exact_mod_cast ha)

/-- Monotonicity of `x ↦ u ln(1 + x²) − ln(1 + x²ᵘ)` on `[0, 1]` for `u ≥ 1`. -/
private lemma loss_rhs_mono {u r0 r : ℝ} (hu : 1 ≤ u) (hr0 : 0 ≤ r0) (h01 : r0 ≤ r) (hr : r ≤ 1) :
    u * Real.log (1 + r0 ^ 2) - Real.log (1 + r0 ^ (2 * u)) ≤
      u * Real.log (1 + r ^ 2) - Real.log (1 + r ^ (2 * u)) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.log_one,
      mul_zero, sub_self, Real.zero_rpow (by linarith : 2 * u ≠ 0)]
    have h1 : 1 + r ^ (2 * u) ≤ (1 + r ^ 2) ^ u := by
      have hr2u : r ^ (2 * u) ≤ r ^ 2 := by
        rcases eq_or_lt_of_le h01 with rfl | hrp
        · rw [Real.zero_rpow (by linarith)]; norm_num
        · have : r ^ (2 : ℕ) = r ^ (2 : ℝ) := by norm_cast
          rw [this]
          exact Real.rpow_le_rpow_of_exponent_ge hrp hr (by linarith)
      have h12 : 1 + r ^ 2 ≤ (1 + r ^ 2) ^ u := by
        calc 1 + r ^ 2 = (1 + r ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 + r ^ 2) ^ u := Real.rpow_le_rpow_of_exponent_le (by nlinarith) hu
      linarith
    have hlog : Real.log (1 + r ^ (2 * u)) ≤ u * Real.log (1 + r ^ 2) := by
      calc Real.log (1 + r ^ (2 * u)) ≤ Real.log ((1 + r ^ 2) ^ u) :=
            Real.log_le_log (by positivity) h1
        _ = u * Real.log (1 + r ^ 2) := Real.log_rpow (by positivity) u
    linarith
  · let F : ℝ → ℝ := fun x => u * Real.log (1 + x ^ 2) - Real.log (1 + x ^ (2 * u))
    have hderiv : ∀ x ∈ Set.Icc r0 r,
        HasDerivAt F (2 * u * x * (1 - x ^ (2 * u - 2)) / ((1 + x ^ 2) * (1 + x ^ (2 * u)))) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hr0_pos hx.1
      have h1x2 : 1 + x ^ 2 ≠ 0 := by positivity
      have h1xu : 1 + x ^ (2 * u) ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun y : ℝ => u * Real.log (1 + y ^ 2))
          (u * (2 * x / (1 + x ^ 2))) x := by
        have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).const_add 1
        exact (hsq.log h1x2).const_mul u
      have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 + y ^ (2 * u)))
          (2 * u * x ^ (2 * u - 1) / (1 + x ^ (2 * u))) x := by
        have hp : HasDerivAt (fun y : ℝ => 1 + y ^ (2 * u)) (2 * u * x ^ (2 * u - 1)) x :=
          (Real.hasDerivAt_rpow_const (p := 2 * u) (Or.inl hx0.ne')).const_add 1
        exact hp.log h1xu
      refine (hd1.sub hd2).congr_deriv ?_
      have hpow1 : x * x ^ (2 * u - 2) = x ^ (2 * u - 1) := by
        rw [← Real.rpow_one_add' hx0.le (by linarith : (1 : ℝ) + (2 * u - 2) ≠ 0)]
        ring_nf
      have hpow2 : x ^ 2 * x ^ (2 * u - 1) = x * x ^ (2 * u) := by
        have h2 : x ^ (2 : ℕ) = x ^ (2 : ℝ) := by norm_cast
        rw [h2, ← Real.rpow_add hx0, ← Real.rpow_one_add' hx0.le (by linarith : (1 : ℝ) + 2 * u ≠ 0)]
        ring_nf
      rw [← mul_div_assoc, div_sub_div _ _ h1x2 h1xu]
      congr 1
      linear_combination 2 * u * hpow1 - 2 * u * hpow2
    have hmonoF : MonotoneOn F (Set.Icc r0 r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc r0 r)
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
        have hx0 : 0 < x := lt_of_lt_of_le hr0_pos hx.1.le
        have hx1 : x ≤ 1 := le_trans hx.2.le hr
        have hpow_le : x ^ (2 * u - 2) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by linarith)
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    exact hmonoF ⟨le_rfl, h01⟩ ⟨h01, le_rfl⟩ h01

/-- One transverse stretch along axis 2: `(s, 2s, c)` → `(s, 2(s+1), c)`. -/
private lemma stretch_axis2 {s c : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c) {r : ℝ}
    (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4)
    (hD : 2 * Real.log (B.Z s (2 * s) c) - Real.log (B.Z (2 * s) (2 * s) c) ≤ phi r) :
    let u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
    2 * Real.log (B.Z s (2 * (s + 1)) c) - Real.log (B.Z (2 * s) (2 * (s + 1)) c) ≤
      stretchY u r := by
  set u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hu : 1 ≤ u := by
    dsimp only [u]
    rw [one_le_div hs_pos]
    exact_mod_cast Nat.le_succ s
  have hHolder : Real.log (B.Z s (2 * (s + 1)) c) ≤ u * Real.log (B.Z s (2 * s) c) := by
    obtain ⟨S, hS⟩ := B.transfer s c hs hc
    rw [B.symm12 s (2 * (s + 1)) c hs (by omega) hc,
        B.symm12 s (2 * s) c hs (by omega) hc,
        hS (2 * (s + 1)) (by omega), hS (2 * s) (by omega)]
    have hcast : ((2 * (s + 1) : ℕ) : ℝ) = u * ((2 * s : ℕ) : ℝ) := by
      dsimp only [u]
      push_cast
      field_simp [hs_pos.ne']
    rw [hcast]
    exact S.log_Z_rpow_le (by exact_mod_cast (show 1 ≤ 2 * s by omega)) hu
  have hLoss : u * Real.log (B.Z (2 * s) (2 * s) c) - Real.log (B.Z (2 * s) (2 * (s + 1)) c) ≤
      u * Real.log (1 + r ^ 2) - Real.log (1 + r ^ (2 * u)) := by
    obtain ⟨S, hS⟩ := B.transfer (2 * s) c (by omega) hc
    have hZ_s : B.Z s (2 * s) c = S.Z (s : ℝ) := hS s hs
    have hZ_2s : B.Z (2 * s) (2 * s) c = S.Z (2 * (s : ℝ)) := by
      rw [hS (2 * s) (by omega)]
      congr 1; push_cast; ring
    have hZ_2s1 : B.Z (2 * s) (2 * (s + 1)) c = S.Z (2 * (u * (s : ℝ))) := by
      rw [B.symm12 (2 * s) (2 * (s + 1)) c (by omega) (by omega) hc, hS (2 * (s + 1)) (by omega)]
      congr 1
      dsimp only [u]
      push_cast
      field_simp [hs_pos.ne']
    rw [hZ_2s, hZ_2s1]
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hSD : S.defect (s : ℝ) ≤ phi r := by
      unfold TraceClassSpectrum.defect
      rw [← hZ_s, ← hZ_2s]
      exact hD
    have hSD_lt : S.defect (s : ℝ) < Real.log 2 :=
      lt_of_le_of_lt hSD (phi_lt_log_two hr0 (by linarith))
    have hSr_le : S.effRatio (s : ℝ) ≤ r := by
      unfold TraceClassSpectrum.effRatio
      rw [← phiInv_phi hr0 (by linarith)]
      exact strictMonoOn_phiInv.monotoneOn
        ⟨S.defect_nonneg hs_ge1, hSD_lt⟩
        ⟨phi_nonneg hr0 (by linarith), phi_lt_log_two hr0 (by linarith)⟩ hSD
    have hSr_nn : 0 ≤ S.effRatio (s : ℝ) := (phiInv_mem_Ico (S.defect_nonneg hs_ge1) hSD_lt).1
    exact le_trans (S.lemma_loss hs_ge1 hu hSD_lt (le_trans hSr_le hr4))
      (loss_rhs_mono hu hSr_nn hSr_le (by linarith))
  have hcomb :
      2 * Real.log (B.Z s (2 * (s + 1)) c) - Real.log (B.Z (2 * s) (2 * (s + 1)) c) ≤
      u * phi r + (u * Real.log (1 + r ^ 2) - Real.log (1 + r ^ (2 * u))) := by
    have hD_mul : u * (2 * Real.log (B.Z s (2 * s) c) - Real.log (B.Z (2 * s) (2 * s) c)) ≤
        u * phi r := mul_le_mul_of_nonneg_left hD (by linarith)
    linarith
  have hcancel : u * phi r + (u * Real.log (1 + r ^ 2) - Real.log (1 + r ^ (2 * u))) =
      stretchY u r := by
    unfold phi stretchY
    ring
  linarith

/-- **3D Two-Axis Step (`Module T` core):**
For any `s ≥ 1` and `r ∈ [0, 1/4]`, if `D_slab(s) ≤ φ(r)`, `r₁ := U_u(r) ≤ 1/4`, and
`r₂ := U_u(r₁) ≤ 1/4` (with `u = (s + 1)/s`), then `D_slab(s + 1) ≤ φ(r₂^u)`. -/
theorem two_axis_step_3d {s : ℕ} (hs : 1 ≤ s) {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4)
    (hD : B.D_slab s ≤ phi r)
    (hy1 : stretchY (((s + 1 : ℕ) : ℝ) / (s : ℝ)) r < Real.log 2)
    (hr1_le : U_step (((s + 1 : ℕ) : ℝ) / (s : ℝ)) r ≤ 1 / 4)
    (hy2 : stretchY (((s + 1 : ℕ) : ℝ) / (s : ℝ)) (U_step (((s + 1 : ℕ) : ℝ) / (s : ℝ)) r) < Real.log 2)
    (hr2_le : U_step (((s + 1 : ℕ) : ℝ) / (s : ℝ)) (U_step (((s + 1 : ℕ) : ℝ) / (s : ℝ)) r) ≤ 1 / 4) :
    let u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
    B.D_slab (s + 1) ≤ phi ((U_step u (U_step u r)) ^ u) := by
  set u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hu : 1 ≤ u := by
    dsimp only [u]; rw [one_le_div hs_pos]; exact_mod_cast Nat.le_succ s
  set r₁ := U_step u r
  set r₂ := U_step u r₁
  have hr1_nn : 0 ≤ r₁ := (phiInv_mem_Ico (stretchY_nonneg hu hr0 (by linarith)) hy1).1
  have hr2_nn : 0 ≤ r₂ := (phiInv_mem_Ico (stretchY_nonneg hu hr1_nn (by linarith)) hy2).1
  have h1 : 2 * Real.log (B.Z s (2 * (s + 1)) (2 * s)) -
      Real.log (B.Z (2 * s) (2 * (s + 1)) (2 * s)) ≤ phi r₁ := by
    have hraw := B.stretch_axis2 hs (by omega : 1 ≤ 2 * s) hr0 hr4 hD
    have hphi : stretchY u r = phi r₁ :=
      (phi_phiInv (stretchY_nonneg hu hr0 (by linarith)) hy1).symm
    linarith
  have h1_swapped :
      2 * Real.log (B.Z s (2 * s) (2 * (s + 1))) -
      Real.log (B.Z (2 * s) (2 * s) (2 * (s + 1))) ≤ phi r₁ := by
    have hs1 : B.Z s (2 * s) (2 * (s + 1)) = B.Z s (2 * (s + 1)) (2 * s) := by
      rw [B.symm12 s (2 * s) (2 * (s + 1)) hs (by omega) (by omega),
          B.symm13 (2 * s) s (2 * (s + 1)) (by omega) hs (by omega),
          B.symm12 (2 * (s + 1)) s (2 * s) (by omega) hs (by omega)]
    have hs2 : B.Z (2 * s) (2 * s) (2 * (s + 1)) = B.Z (2 * s) (2 * (s + 1)) (2 * s) := by
      rw [B.symm13 (2 * s) (2 * s) (2 * (s + 1)) (by omega) (by omega) (by omega),
          B.symm12 (2 * (s + 1)) (2 * s) (2 * s) (by omega) (by omega) (by omega)]
    rw [hs1, hs2]
    exact h1
  have h2 : 2 * Real.log (B.Z s (2 * (s + 1)) (2 * (s + 1))) -
      Real.log (B.Z (2 * s) (2 * (s + 1)) (2 * (s + 1))) ≤ phi r₂ := by
    have hraw := B.stretch_axis2 hs (by omega : 1 ≤ 2 * (s + 1)) hr1_nn hr1_le h1_swapped
    have hphi : stretchY u r₁ = phi r₂ :=
      (phi_phiInv (stretchY_nonneg hu hr1_nn (by linarith)) hy2).symm
    linarith
  obtain ⟨S, hS⟩ := B.transfer (2 * (s + 1)) (2 * (s + 1)) (by omega) (by omega)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hus_ge1 : (1 : ℝ) ≤ u * (s : ℝ) := by nlinarith
  have hSD : S.defect (s : ℝ) ≤ phi r₂ := by
    unfold TraceClassSpectrum.defect
    rw [← hS s hs]
    have h2s : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
    rw [← h2s, ← hS (2 * s) (by omega)]
    exact h2
  have hSD_lt : S.defect (s : ℝ) < Real.log 2 :=
    lt_of_le_of_lt hSD (phi_lt_log_two hr2_nn (by linarith))
  have hSr_le : S.effRatio (s : ℝ) ≤ r₂ := by
    unfold TraceClassSpectrum.effRatio
    rw [← phiInv_phi hr2_nn (by linarith)]
    exact strictMonoOn_phiInv.monotoneOn
      ⟨S.defect_nonneg hs_ge1, hSD_lt⟩
      ⟨phi_nonneg hr2_nn (by linarith), phi_lt_log_two hr2_nn (by linarith)⟩ hSD
  have hTime := S.lemma_time hs_ge1 hu hSD_lt
  have hSr_nn : 0 ≤ S.effRatio (s : ℝ) := (phiInv_mem_Ico (S.defect_nonneg hs_ge1) hSD_lt).1
  have hpow_le : S.effRatio (s : ℝ) ^ u ≤ r₂ ^ u :=
    Real.rpow_le_rpow hSr_nn hSr_le (by linarith)
  have hr2u_le1 : r₂ ^ u ≤ 1 := Real.rpow_le_one hr2_nn (by linarith) (by linarith)
  have hD_next : S.defect (u * (s : ℝ)) ≤ phi (r₂ ^ u) := by
    have h1 := phi_phiInv (S.defect_nonneg hus_ge1) hTime.1
    rw [← h1]
    exact strictMonoOn_phi.monotoneOn
      ⟨(phiInv_mem_Ico (S.defect_nonneg hus_ge1) hTime.1).1,
        (phiInv_mem_Ico (S.defect_nonneg hus_ge1) hTime.1).2.le⟩
      ⟨Real.rpow_nonneg hr2_nn u, hr2u_le1⟩
      (le_trans hTime.2 hpow_le)
  unfold D_slab
  have hu_s : u * (s : ℝ) = ((s + 1 : ℕ) : ℝ) := by
    dsimp only [u]; field_simp [hs_pos.ne']
  unfold TraceClassSpectrum.defect at hD_next
  rw [hu_s] at hD_next
  rw [hS (s + 1) (by omega), hS (2 * (s + 1)) (by omega)]
  have hcast2 : ((2 * (s + 1) : ℕ) : ℝ) = 2 * ((s + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast2]
  exact hD_next

/-- Single inductive step of the analytic 3D Lyapunov barrier (factored cleanly for speed). -/
private lemma lyapunov_step_3d {L s : ℕ} (hL : 1 ≤ L) (hLs : L ≤ s) {R b μ r : ℝ}
    (hR0 : 0 < R) (hR4 : R ≤ 1 / 4) (hb4 : b ≤ 1 / 4) (hμ : 0 < μ) (hC_pos : 0 < barrierC b)
    (hy1 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R < Real.log 2)
    (hy2 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) < Real.log 2)
    (hU2 : U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) ≤ b)
    (hr0 : 0 < r) (hrR : r ≤ R) (hDr : B.D_slab s ≤ phi r)
    (hbar_r : μ * (s : ℝ) + 2 * barrierC b * (((s + 1 : ℕ) : ℝ) / (s : ℝ)) ≤ -Real.log r) :
    ∃ r_next : ℝ, 0 < r_next ∧ r_next ≤ R ∧ B.D_slab (s + 1) ≤ phi r_next ∧
      μ * ((s + 1 : ℕ) : ℝ) + 2 * barrierC b * (((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        -Real.log r_next := by
  have hs : 1 ≤ s := le_trans hL hLs
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  set u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
  set uL : ℝ := ((L + 1 : ℕ) : ℝ) / (L : ℝ)
  have hu : 1 ≤ u := by dsimp only [u]; rw [one_le_div hs_pos]; exact_mod_cast Nat.le_succ s
  have hu_le : u ≤ uL := by
    dsimp only [u, uL]
    rw [div_le_div_iff₀ hs_pos hL_pos]
    push_cast
    have : (L : ℝ) ≤ (s : ℝ) := by exact_mod_cast hLs
    nlinarith
  have huL : 1 ≤ uL := le_trans hu hu_le
  have hr4 : r ≤ 1 / 4 := le_trans hrR hR4
  have hst1_le : stretchY u r ≤ stretchY uL R :=
    le_trans (stretchY_mono_r hu hr0.le hrR (by linarith))
      ((stretchY_strictMono_v hR0 (by linarith)).monotoneOn hu huL hu_le)
  have hy1_s : stretchY u r < Real.log 2 := lt_of_le_of_lt hst1_le hy1
  set r₁ := U_step u r
  set R₁ := U_step uL R
  have hr1_le_R1 : r₁ ≤ R₁ :=
    strictMonoOn_phiInv.monotoneOn
      ⟨stretchY_nonneg hu hr0.le (by linarith), hy1_s⟩
      ⟨stretchY_nonneg huL hR0.le (by linarith), hy1⟩ hst1_le
  have hR1_pos : 0 < R₁ := lt_of_lt_of_le hR0 (U_step_ge_self huL hR0.le (by linarith) hy1)
  have hR1_lt1 : R₁ < 1 := (phiInv_mem_Ico (stretchY_nonneg huL hR0.le (by linarith)) hy1).2
  have hR1_le_b : R₁ ≤ b := le_trans (U_step_ge_self huL hR1_pos.le hR1_lt1 hy2) hU2
  have hr1_pos : 0 < r₁ := lt_of_lt_of_le hr0 (U_step_ge_self hu hr0.le (by linarith) hy1_s)
  have hr1_le_b : r₁ ≤ b := le_trans hr1_le_R1 hR1_le_b
  have hr1_le_4 : r₁ ≤ 1 / 4 := le_trans hr1_le_b hb4
  have hst2_le : stretchY u r₁ ≤ stretchY uL R₁ :=
    le_trans (stretchY_mono_r hu hr1_pos.le hr1_le_R1 hR1_lt1.le)
      ((stretchY_strictMono_v hR1_pos hR1_lt1).monotoneOn hu huL hu_le)
  have hy2_s : stretchY u r₁ < Real.log 2 := lt_of_le_of_lt hst2_le hy2
  set r₂ := U_step u r₁
  have hr2_le_b : r₂ ≤ b := le_trans
    (strictMonoOn_phiInv.monotoneOn
      ⟨stretchY_nonneg hu hr1_pos.le (by linarith), hy2_s⟩
      ⟨stretchY_nonneg huL hR1_pos.le hR1_lt1.le, hy2⟩ hst2_le) hU2
  have hr2_pos : 0 < r₂ := lt_of_lt_of_le hr1_pos (U_step_ge_self hu hr1_pos.le (by linarith) hy2_s)
  have hr2_le_4 : r₂ ≤ 1 / 4 := le_trans hr2_le_b hb4
  have hstep := B.two_axis_step_3d hs hr0.le hr4 hDr hy1_s hr1_le_4 hy2_s hr2_le_4
  set r_next := r₂ ^ u
  have hr_next_pos : 0 < r_next := Real.rpow_pos_of_pos hr2_pos u
  have hlog1 := log_U_step_le_barrierC hr0 hr4 hu hy1_s hr1_le_b hb4
  have hlog2 := log_U_step_le_barrierC hr1_pos hr1_le_4 hu hy2_s hr2_le_b hb4
  have hlog_next : u * (-Real.log r - 2 * (u - 1) * barrierC b) ≤ -Real.log r_next := by
    have hln : Real.log r_next = u * Real.log r₂ := Real.log_rpow hr2_pos u
    rw [hln]
    nlinarith [hu, hlog1, hlog2]
  have hcancel :
      u * (μ * (s : ℝ) + 2 * barrierC b * u - 2 * (u - 1) * barrierC b) =
      μ * ((s + 1 : ℕ) : ℝ) + 2 * barrierC b * u := by
    have hus : u * (s : ℝ) = ((s + 1 : ℕ) : ℝ) := by dsimp only [u]; field_simp [hs_pos.ne']
    calc u * (μ * (s : ℝ) + 2 * barrierC b * u - 2 * (u - 1) * barrierC b)
        = μ * (u * (s : ℝ)) + 2 * barrierC b * u := by ring
      _ = _ := by rw [hus]
  have hu_dec : ((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ u := by
    dsimp only [u]
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hs1_pos hs_pos]
    push_cast
    nlinarith
  have hbar_next :
      μ * ((s + 1 : ℕ) : ℝ) + 2 * barrierC b * (((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        -Real.log r_next := by
    have h1 : u * (μ * (s : ℝ) + 2 * barrierC b * u - 2 * (u - 1) * barrierC b) ≤
        u * (-Real.log r - 2 * (u - 1) * barrierC b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 := le_trans h1 hlog_next
    rw [hcancel] at h2
    nlinarith [hC_pos, hu_dec]
  have hr_next_le_R : r_next ≤ R := by
    have h2 : u * (-Real.log r - 2 * (u - 1) * barrierC b) - (-Real.log r) =
        (u - 1) * (-Real.log r - 2 * u * barrierC b) := by ring
    have h3 : 0 ≤ (u - 1) * (-Real.log r - 2 * u * barrierC b) :=
      mul_nonneg (by linarith) (by nlinarith [hbar_r, hμ, hs_pos])
    have hlog_le : Real.log r_next ≤ Real.log r := by linarith
    exact le_trans ((Real.log_le_log_iff hr_next_pos hr0).mp hlog_le) hrR
  exact ⟨r_next, hr_next_pos, hr_next_le_R, hstep, hbar_next⟩

/-- **General Analytic 3D Lyapunov Barrier (`Module T`):**
For ANY initial box size `L ≥ 1`, any `R ∈ (0, 1/4]`, any envelope `b ∈ [R, 1/4]`,
and any mass-gap target `μ > 0`:
if `U_{1+1/L}(U_{1+1/L}(R)) ≤ b` and `-ln R ≥ μ L + 2 C(b) (1 + 1/L)`,
then `D_slab(L) ≤ φ(R)` implies `HasUniformMassGap L μ`. -/
theorem lyapunov_barrier_induction_3d {L : ℕ} (hL : 1 ≤ L) {R b μ : ℝ}
    (hR0 : 0 < R) (hR4 : R ≤ 1 / 4) (hb4 : b ≤ 1 / 4) (hμ : 0 < μ)
    (hy1 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R < Real.log 2)
    (hy2 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) < Real.log 2)
    (hU2 : U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) ≤ b)
    (hbar : μ * (L : ℝ) + 2 * barrierC b * (((L + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ -Real.log R)
    (hD0 : B.D_slab L ≤ phi R) :
    B.HasUniformMassGap L μ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hC_pos : 0 < barrierC b := by
    have huL : 1 ≤ ((L + 1 : ℕ) : ℝ) / (L : ℝ) := by
      rw [one_le_div hL_pos]; exact_mod_cast Nat.le_succ L
    have h1 := U_step_ge_self huL hR0.le (by linarith) hy1
    have hR1_lt1 : U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R < 1 :=
      (phiInv_mem_Ico (stretchY_nonneg huL hR0.le (by linarith)) hy1).2
    have h2 := U_step_ge_self huL (le_trans hR0.le h1) hR1_lt1 hy2
    exact barrierC_pos (lt_of_lt_of_le hR0 (le_trans h1 (le_trans h2 hU2))) hb4
  have hind : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ B.D_slab (L + k) ≤ phi r ∧
      μ * ((L + k : ℕ) : ℝ) + 2 * barrierC b * (((L + k + 1 : ℕ) : ℝ) / ((L + k : ℕ) : ℝ)) ≤
        -Real.log r := by
    intro k
    induction k with
    | zero =>
      exact ⟨R, hR0, le_rfl, by simpa using hD0, by simpa using hbar⟩
    | succ k ih =>
      obtain ⟨r, hr0, hrR, hDr, hbar_r⟩ := ih
      have hst := B.lyapunov_step_3d hL (Nat.le_add_right L k) hR0 hR4 hb4 hμ hC_pos
        hy1 hy2 hU2 hr0 hrR hDr hbar_r
      simpa [Nat.add_assoc] using hst
  refine ⟨hμ, fun s hs => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨r, hr0, hrR, hDr, hbar_r⟩ := hind k
  have hr_le_exp : r ≤ Real.exp (-μ * ((L + k : ℕ) : ℝ)) := by
    have hlog : Real.log r ≤ -μ * ((L + k : ℕ) : ℝ) := by
      have hu_pos : 0 < (((L + k + 1 : ℕ) : ℝ) / ((L + k : ℕ) : ℝ)) := by positivity
      nlinarith [hbar_r, hC_pos]
    rw [← Real.exp_log hr0]
    exact Real.exp_le_exp.mpr hlog
  have hexp_lt1 : Real.exp (-μ * ((L + k : ℕ) : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : (0 : ℝ) < ((L + k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L + k by omega)
    nlinarith
  have hD_exp : B.D_slab (L + k) ≤ phi (Real.exp (-μ * ((L + k : ℕ) : ℝ))) :=
    le_trans hDr (strictMonoOn_phi.monotoneOn ⟨hr0.le, by linarith⟩
      ⟨(Real.exp_pos _).le, hexp_lt1.le⟩ hr_le_exp)
  refine ⟨hD_exp, fun S hS j hj => ?_⟩
  have hs_ge1 : (1 : ℝ) ≤ ((L + k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L + k by omega)
  have hs_pos : (0 : ℝ) < ((L + k : ℕ) : ℝ) := by linarith
  have hSD : S.defect ((L + k : ℕ) : ℝ) ≤ phi (Real.exp (-μ * ((L + k : ℕ) : ℝ))) := by
    unfold TraceClassSpectrum.defect
    rw [← hS (L + k) (by omega)]
    have hcast : ((2 * (L + k) : ℕ) : ℝ) = 2 * ((L + k : ℕ) : ℝ) := by push_cast; ring
    rw [← hcast, ← hS (2 * (L + k)) (by omega)]
    exact hD_exp
  have hgap := (S.spectral_gap_of_defect_le_phi hs_ge1 (Real.exp_pos _) hexp_lt1 hSD j hj).1
  have hrpow : Real.exp (-μ * ((L + k : ℕ) : ℝ)) ^ (1 / ((L + k : ℕ) : ℝ)) = Real.exp (-μ) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hs_pos.ne']
  rwa [hrpow] at hgap

/-! ## Section 4: Cube-Only Telescoping Identity & Theorem (C187) -/

/-- **Exact 3-line reflection-positivity telescoping identity for 3D cubes:**
`Δ_cube(L) = 8 ln Z(L³) − ln Z((2L)³) = 4 D₁(L) + 2 D₂(L) + D_slab(L)`. -/
theorem cube_telescoping_identity (L : ℕ) (hL : 1 ≤ L) :
    B.Delta_cube L =
      4 * (2 * Real.log (B.Z L L L) - Real.log (B.Z (2 * L) L L)) +
      2 * (2 * Real.log (B.Z (2 * L) L L) - Real.log (B.Z (2 * L) (2 * L) L)) +
      B.D_slab L := by
  unfold Delta_cube D_slab
  have hsym : B.Z (2 * L) (2 * L) L = B.Z L (2 * L) (2 * L) :=
    B.symm13 (2 * L) (2 * L) L (by omega) (by omega) hL
  rw [hsym]
  ring

/-- **Reflection-Positivity Cube Dominance (`D_slab(L) ≤ Δ_cube(L)`):**
Every slab defect `D_slab(L)` is bounded above by the cube-only doubling defect
`Δ_cube(L) = 8 ln Z(L³) − ln Z((2L)³)` with ZERO extra loss! -/
theorem cube_dominates_slab (L : ℕ) (hL : 1 ≤ L) :
    B.D_slab L ≤ B.Delta_cube L := by
  rw [B.cube_telescoping_identity L hL]
  have hD1 : 0 ≤ 2 * Real.log (B.Z L L L) - Real.log (B.Z (2 * L) L L) :=
    B.axis1_defect_nonneg hL hL hL
  have hD2 : 0 ≤ 2 * Real.log (B.Z (2 * L) L L) - Real.log (B.Z (2 * L) (2 * L) L) := by
    rw [B.symm12 (2 * L) L L (by omega) hL hL,
        B.symm12 (2 * L) (2 * L) L (by omega) (by omega) hL]
    exact B.axis1_defect_nonneg hL (by omega) hL
  linarith

/-- Any cube-only bound `Δ_cube(L) ≤ θ` immediately implies the slab bound `D_slab(L) ≤ θ`. -/
theorem cube_implies_slab_le {L : ℕ} (hL : 1 ≤ L) {θ : ℝ} (h : B.Delta_cube L ≤ θ) :
    B.D_slab L ≤ θ :=
  le_trans (B.cube_dominates_slab L hL) h

end BoxSystem3D

/-! ## Section 5: Sound Rational `atanh` Log-Sandwich Certificate Engine -/

/-- Exact rational lower bound on `ln((1 + t)/(1 - t))` for `0 ≤ t ≤ 1/2`. -/
def atanh2Lo (t : ℚ) : ℚ :=
  2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)

/-- Exact rational upper bound on `ln((1 + t)/(1 - t))` for `0 ≤ t ≤ 1/2`. -/
def atanh2Hi (t : ℚ) : ℚ :=
  2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + (8 / 27) * t ^ 9

/-- Mathlib-certified 10-digit rational lower/upper bounds on `ln 2`. -/
def ln2Lo : ℚ := 6931471803 / 10000000000
def ln2Hi : ℚ := 6931471808 / 10000000000

lemma ln2Lo_le : (ln2Lo : ℝ) ≤ Real.log 2 := by
  unfold ln2Lo; push_cast; linarith [Real.log_two_gt_d9]

lemma le_ln2Hi : Real.log 2 ≤ (ln2Hi : ℝ) := by
  unfold ln2Hi; push_cast; linarith [Real.log_two_lt_d9]

lemma atanh2Lo_le_log {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun x =>
    Real.log ((1 + x) / (1 - x)) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (2 * x ^ 8 / (1 - x ^ 2)) x := by
    intro x hx
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hq : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      exact (h1.div h2 h1mx.ne').congr_deriv (by ring)
    have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y)))
        (2 / (1 - x ^ 2)) x := by
      refine (hq.log (div_pos h1px h1mx).ne').congr_deriv ?_
      field_simp [h1px.ne', h1mx.ne', h1mx2]
      ring
    have hpoly : HasDerivAt (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7))
        (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x :=
        ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by norm_num)
      have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x :=
        ((hasDerivAt_pow 5 x).div_const 5).congr_deriv (by norm_num)
      have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / 7) (x ^ 6) x :=
        ((hasDerivAt_pow 7 x).div_const 7).congr_deriv (by norm_num)
      exact (((h1.add h3).add h5).add h7).const_mul 2
    refine (hlog.sub hpoly).congr_deriv ?_
    field_simp [h1mx2]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

lemma log_le_atanh2Hi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + (8 / 27) * t ^ 9 := by
  let g : ℝ → ℝ := fun x =>
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7) + (8 / 27) * x ^ 9 -
      Real.log ((1 + x) / (1 - x))
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (x ^ 8 * (8 / 3 - 2 / (1 - x ^ 2))) x := by
    intro x hx
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hq : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      exact (h1.div h2 h1mx.ne').congr_deriv (by ring)
    have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y)))
        (2 / (1 - x ^ 2)) x := by
      refine (hq.log (div_pos h1px h1mx).ne').congr_deriv ?_
      field_simp [h1px.ne', h1mx.ne', h1mx2]
      ring
    have hpoly : HasDerivAt
        (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7) + (8 / 27) * y ^ 9)
        (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6) + (8 / 3) * x ^ 8) x := by
      have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x :=
        ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by norm_num)
      have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x :=
        ((hasDerivAt_pow 5 x).div_const 5).congr_deriv (by norm_num)
      have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / 7) (x ^ 6) x :=
        ((hasDerivAt_pow 7 x).div_const 7).congr_deriv (by norm_num)
      have h9 : HasDerivAt (fun y : ℝ => (8 / 27 : ℝ) * y ^ 9) ((8 / 3) * x ^ 8) x :=
        ((hasDerivAt_pow 9 x).const_mul (8 / 27 : ℝ)).congr_deriv (by norm_num; ring)
      exact ((((h1.add h3).add h5).add h7).const_mul 2).add h9
    refine (hpoly.sub hlog).congr_deriv ?_
    field_simp [h1mx2]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hden : (3 / 4 : ℝ) ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hdiv : 2 / (1 - x ^ 2) ≤ 8 / 3 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      exact mul_nonneg (by positivity) (by linarith)
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

/-- Heuristic dyadic shift exponent `k` placing `q * 2^k` in `[2/3, 4/3]`. -/
def findShiftK (q : ℚ) : ℤ :=
  let k0 : ℤ := (Nat.log 2 q.den : ℤ) - (Nat.log 2 q.num.natAbs : ℤ)
  let z0 : ℚ := q * (2 : ℚ) ^ k0
  if z0 > 4 / 3 then k0 - 1 else if z0 < 2 / 3 then k0 + 1 else k0

/-- Sound rational `(lo, hi)` enclosure for `Real.log q` (`q > 0`), with guard-checked shift. -/
def lnBoundsRat (q : ℚ) : Option (ℚ × ℚ) :=
  if 0 < q then
    let k := findShiftK q
    let z := q * (2 : ℚ) ^ k
    if 2 / 3 ≤ z ∧ z ≤ 4 / 3 then
      let kLn2Lo := if 0 ≤ k then (k : ℚ) * ln2Lo else (k : ℚ) * ln2Hi
      let kLn2Hi := if 0 ≤ k then (k : ℚ) * ln2Hi else (k : ℚ) * ln2Lo
      if 1 ≤ z then
        let t := (z - 1) / (z + 1)
        some (atanh2Lo t - kLn2Hi, atanh2Hi t - kLn2Lo)
      else
        let t := (1 - z) / (1 + z)
        some (-atanh2Hi t - kLn2Hi, -atanh2Lo t - kLn2Lo)
    else none
  else none

theorem lnBoundsRat_sound {q lo hi : ℚ} (h : lnBoundsRat q = some (lo, hi)) :
    0 < (q : ℝ) ∧ (lo : ℝ) ≤ Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ (hi : ℝ) := by
  unfold lnBoundsRat at h
  by_cases hq0 : 0 < q
  · simp only [hq0, ↓reduceIte] at h
    set k : ℤ := findShiftK q
    set z : ℚ := q * (2 : ℚ) ^ k
    by_cases hz : 2 / 3 ≤ z ∧ z ≤ 4 / 3
    · simp only [hz, and_self, ↓reduceIte] at h
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
      have hz_real : (z : ℝ) = (q : ℝ) * (2 : ℝ) ^ k := by dsimp only [z]; push_cast; rfl
      have hlog_q : Real.log (q : ℝ) = Real.log (z : ℝ) - (k : ℝ) * Real.log 2 := by
        have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h1 : Real.log (z : ℝ) = Real.log (q : ℝ) + Real.log ((2 : ℝ) ^ k) := by
          rw [hz_real, Real.log_mul hq_pos.ne' h2k.ne']
        rw [Real.log_zpow] at h1
        linarith
      have hk_bounds :
          ((if 0 ≤ k then (k : ℚ) * ln2Lo else (k : ℚ) * ln2Hi : ℚ) : ℝ) ≤ (k : ℝ) * Real.log 2 ∧
          (k : ℝ) * Real.log 2 ≤
            ((if 0 ≤ k then (k : ℚ) * ln2Hi else (k : ℚ) * ln2Lo : ℚ) : ℝ) := by
        split_ifs with hk
        · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          push_cast
          exact ⟨mul_le_mul_of_nonneg_left ln2Lo_le hk', mul_le_mul_of_nonneg_left le_ln2Hi hk'⟩
        · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
          push_cast
          exact ⟨mul_le_mul_of_nonpos_left le_ln2Hi hk', mul_le_mul_of_nonpos_left ln2Lo_le hk'⟩
      by_cases h1z : 1 ≤ z
      · simp only [h1z, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1z
        have hz2 : (z : ℝ) ≤ 4 / 3 := by
          have := (Rat.cast_le (K := ℝ)).mpr hz.2; norm_num at this; exact this
        set t : ℚ := (z - 1) / (z + 1)
        have ht_real : (t : ℝ) = ((z : ℝ) - 1) / ((z : ℝ) + 1) := by dsimp only [t]; push_cast; rfl
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := by rw [ht_real]; exact div_nonneg (by linarith) (by linarith)
        have ht1 : (t : ℝ) ≤ 1 / 2 := by rw [ht_real, div_le_iff₀ (by linarith)]; linarith
        have hz_eq_t : (z : ℝ) = (1 + (t : ℝ)) / (1 - (t : ℝ)) := by
          rw [ht_real]; have h1z' : (z : ℝ) + 1 ≠ 0 := by linarith
          field_simp [h1z']; ring
        have hlog_z_lo : (atanh2Lo t : ℝ) ≤ Real.log (z : ℝ) := by
          rw [hz_eq_t]; unfold atanh2Lo; push_cast; exact atanh2Lo_le_log ht0 ht1
        have hlog_z_hi : Real.log (z : ℝ) ≤ (atanh2Hi t : ℝ) := by
          rw [hz_eq_t]; unfold atanh2Hi; push_cast; exact log_le_atanh2Hi ht0 ht1
        refine ⟨hq_pos, ?_, ?_⟩
        · rw [← h.1, hlog_q]; push_cast; linarith [hlog_z_lo, hk_bounds.2]
        · rw [← h.2, hlog_q]; push_cast; linarith [hlog_z_hi, hk_bounds.1]
      · simp only [h1z, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        have hz1 : (2 / 3 : ℝ) ≤ (z : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr hz.1; norm_num at this; exact this
        have hz2 : (z : ℝ) ≤ 1 := by exact_mod_cast (le_of_not_ge h1z)
        set t : ℚ := (1 - z) / (1 + z)
        have ht_real : (t : ℝ) = (1 - (z : ℝ)) / (1 + (z : ℝ)) := by dsimp only [t]; push_cast; rfl
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := by rw [ht_real]; exact div_nonneg (by linarith) (by linarith)
        have ht1 : (t : ℝ) ≤ 1 / 2 := by rw [ht_real, div_le_iff₀ (by linarith)]; linarith
        have hz_eq_t : (z : ℝ) = ((1 + (t : ℝ)) / (1 - (t : ℝ)))⁻¹ := by
          rw [ht_real]; have h1z' : 1 + (z : ℝ) ≠ 0 := by linarith
          have hz0 : (z : ℝ) ≠ 0 := by linarith
          field_simp [h1z', hz0]; ring
        have hlog_z : Real.log (z : ℝ) = -Real.log ((1 + (t : ℝ)) / (1 - (t : ℝ))) := by
          rw [hz_eq_t, Real.log_inv]
        have hlog_z_lo : -(atanh2Hi t : ℝ) ≤ Real.log (z : ℝ) := by
          rw [hlog_z]; unfold atanh2Hi; push_cast; linarith [log_le_atanh2Hi ht0 ht1]
        have hlog_z_hi : Real.log (z : ℝ) ≤ -(atanh2Lo t : ℝ) := by
          rw [hlog_z]; unfold atanh2Lo; push_cast; linarith [atanh2Lo_le_log ht0 ht1]
        refine ⟨hq_pos, ?_, ?_⟩
        · rw [← h.1, hlog_q]; push_cast; linarith [hlog_z_lo, hk_bounds.2]
        · rw [← h.2, hlog_q]; push_cast; linarith [hlog_z_hi, hk_bounds.1]
    · simp only [hz, ↓reduceIte] at h; simp at h
  · simp only [hq0, ↓reduceIte] at h; simp at h

/-- Check one rational spatial-stretch bound `U_{1+1/s}(q) ≤ q1` with witness `w ≤ q^{2u}`. -/
def checkURat (s : ℕ) (q q1 w : ℚ) : Bool :=
  if 1 ≤ s ∧ 0 < q ∧ q ≤ q1 ∧ q1 ≤ 1 / 4 ∧ 0 < w ∧ w ≤ 1 then
    let u : ℚ := ((s + 1 : ℕ) : ℚ) / (s : ℚ)
    match lnBoundsRat q, lnBoundsRat w, lnBoundsRat (1 + q), lnBoundsRat (1 + w),
          lnBoundsRat (1 + q1), lnBoundsRat (1 + q1 * q1) with
    | some (lqLo, _), some (_, lwHi), some (_, l1qHi), some (l1wLo, _),
      some (l1q1Lo, _), some (_, l1q1sqHi) =>
      decide (lwHi ≤ 2 * u * lqLo ∧
              2 * u * l1qHi - l1wLo ≤ 2 * l1q1Lo - l1q1sqHi)
    | _, _, _, _, _, _ => false
  else false

theorem checkURat_sound {s : ℕ} {q q1 w : ℚ} (h : checkURat s q q1 w = true) :
    1 ≤ s ∧ (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (q1 : ℝ) ∧ (q1 : ℝ) ≤ 1 / 4 ∧
      stretchY (((s + 1 : ℕ) : ℝ) / (s : ℝ)) (q : ℝ) < Real.log 2 ∧
      U_step (((s + 1 : ℕ) : ℝ) / (s : ℝ)) (q : ℝ) ≤ (q1 : ℝ) := by
  unfold checkURat at h
  by_cases hr : 1 ≤ s ∧ 0 < q ∧ q ≤ q1 ∧ q1 ≤ 1 / 4 ∧ 0 < w ∧ w ≤ 1
  · simp only [hr, and_self, ↓reduceIte] at h
    match hq : lnBoundsRat q, hw : lnBoundsRat w, h1q : lnBoundsRat (1 + q),
          h1w : lnBoundsRat (1 + w), h1q1 : lnBoundsRat (1 + q1),
          h1q1s : lnBoundsRat (1 + q1 * q1) with
    | some (lqLo, _), some (_, lwHi), some (_, l1qHi), some (l1wLo, _),
      some (l1q1Lo, _), some (_, l1q1sqHi) =>
      rw [hq, hw, h1q, h1w, h1q1, h1q1s] at h
      simp only [decide_eq_true_eq] at h
      have sq := lnBoundsRat_sound hq
      have sw := lnBoundsRat_sound hw
      have s1q := lnBoundsRat_sound h1q
      have s1w := lnBoundsRat_sound h1w
      have s1q1 := lnBoundsRat_sound h1q1
      have s1q1s := lnBoundsRat_sound h1q1s
      set u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
      have hu_eq : ((s : ℝ) + 1) / (s : ℝ) = u := by dsimp only [u]; push_cast; rfl
      have hs : 1 ≤ s := hr.1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hr.2.1
      have hq_le_q1 : (q : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hr.2.2.1
      have hq1_le : (q1 : ℝ) ≤ 1 / 4 := by
        have := (Rat.cast_le (K := ℝ)).mpr hr.2.2.2.1; norm_num at this; exact this
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hr.2.2.2.2.1
      have h1 : Real.log (w : ℝ) ≤ 2 * u * Real.log (q : ℝ) := by
        have hrat : (lwHi : ℝ) ≤ 2 * u * (lqLo : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr h.1
          push_cast at this
          rwa [hu_eq] at this
        have hu_pos : 0 ≤ 2 * u := by dsimp only [u]; positivity
        have hmul := mul_le_mul_of_nonneg_left sq.2.1 hu_pos
        linarith [sw.2.2]
      have hw_le_qpow : (w : ℝ) ≤ (q : ℝ) ^ (2 * u) := by
        rw [← Real.exp_log hw_pos, ← Real.exp_log (Real.rpow_pos_of_pos hq_pos _), Real.log_rpow hq_pos]
        exact Real.exp_le_exp.mpr h1
      have hlog1w_le : Real.log (1 + (w : ℝ)) ≤ Real.log (1 + (q : ℝ) ^ (2 * u)) :=
        Real.log_le_log (by linarith) (by linarith)
      have h2 : stretchY u (q : ℝ) ≤ phi (q1 : ℝ) := by
        unfold stretchY phi
        have hrat : 2 * u * (l1qHi : ℝ) - (l1wLo : ℝ) ≤ 2 * (l1q1Lo : ℝ) - (l1q1sqHi : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr h.2
          push_cast at this
          rwa [hu_eq] at this
        have hu_nn : 0 ≤ 2 * u := by dsimp only [u]; positivity
        have h1q_cast : ((1 + q : ℚ) : ℝ) = 1 + (q : ℝ) := by push_cast; rfl
        have h1w_cast : ((1 + w : ℚ) : ℝ) = 1 + (w : ℝ) := by push_cast; rfl
        have h1q1_cast : ((1 + q1 : ℚ) : ℝ) = 1 + (q1 : ℝ) := by push_cast; rfl
        have h1q1s_cast : ((1 + q1 * q1 : ℚ) : ℝ) = 1 + (q1 : ℝ) ^ 2 := by push_cast; ring
        rw [h1q_cast] at s1q
        rw [h1w_cast] at s1w
        rw [h1q1_cast] at s1q1
        rw [h1q1s_cast] at s1q1s
        have hm := mul_le_mul_of_nonneg_left s1q.2.2 hu_nn
        linarith [s1w.2.1, s1q1.2.1, s1q1s.2.2, hlog1w_le]
      have hphi_lt : phi (q1 : ℝ) < Real.log 2 := phi_lt_log_two (by linarith) (by linarith)
      have hy_lt : stretchY u (q : ℝ) < Real.log 2 := lt_of_le_of_lt h2 hphi_lt
      have hu1 : 1 ≤ u := by
        dsimp only [u]
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
        rw [one_le_div hs_pos]; exact_mod_cast Nat.le_succ s
      have hU_le : U_step u (q : ℝ) ≤ (q1 : ℝ) := by
        unfold U_step
        rw [← phiInv_phi (by linarith : (0 : ℝ) ≤ (q1 : ℝ)) (by linarith : (q1 : ℝ) < 1)]
        exact strictMonoOn_phiInv.monotoneOn
          ⟨stretchY_nonneg hu1 hq_pos.le (by linarith), hy_lt⟩
          ⟨phi_nonneg (by linarith) (by linarith), hphi_lt⟩ h2
      exact ⟨hs, hq_pos, hq_le_q1, hq1_le, hy_lt, hU_le⟩
    | none, _, _, _, _, _ => rw [hq] at h; simp at h
    | some _, none, _, _, _, _ => rw [hq, hw] at h; simp at h
    | some _, some _, none, _, _, _ => rw [hq, hw, h1q] at h; simp at h
    | some _, some _, some _, none, _, _ => rw [hq, hw, h1q, h1w] at h; simp at h
    | some _, some _, some _, some _, none, _ => rw [hq, hw, h1q, h1w, h1q1] at h; simp at h
    | some _, some _, some _, some _, some _, none => rw [hq, hw, h1q, h1w, h1q1, h1q1s] at h; simp at h
  · simp only [hr, ↓reduceIte] at h; simp at h

/-- One step of a rational certificate chain: `(s, q, q1, w1, q2, w2, qNext)`. -/
structure CertStep where
  s : ℕ
  q : ℚ
  q1 : ℚ
  w1 : ℚ
  q2 : ℚ
  w2 : ℚ
  qNext : ℚ

/-- Check one rational step `s → s + 1`: `U_u(q) ≤ q1`, `U_u(q1) ≤ q2`, and `q2^u ≤ qNext ≤ 1/4`. -/
def checkStepRat (st : CertStep) : Bool :=
  if checkURat st.s st.q st.q1 st.w1 ∧ checkURat st.s st.q1 st.q2 st.w2 ∧
      0 < st.qNext ∧ st.qNext ≤ 1 / 4 then
    let u : ℚ := ((st.s + 1 : ℕ) : ℚ) / (st.s : ℚ)
    match lnBoundsRat st.q2, lnBoundsRat st.qNext with
    | some (_, l2Hi), some (lnLo, _) =>
      decide (u * l2Hi ≤ lnLo)
    | _, _ => false
  else false

theorem checkStepRat_sound (B : BoxSystem3D) {st : CertStep} (h : checkStepRat st = true)
    (hD : B.D_slab st.s ≤ phi (st.q : ℝ)) :
    1 ≤ st.s ∧ (0 : ℝ) < (st.qNext : ℝ) ∧ (st.qNext : ℝ) ≤ 1 / 4 ∧
      B.D_slab (st.s + 1) ≤ phi (st.qNext : ℝ) := by
  unfold checkStepRat at h
  by_cases hc : checkURat st.s st.q st.q1 st.w1 ∧ checkURat st.s st.q1 st.q2 st.w2 ∧
      0 < st.qNext ∧ st.qNext ≤ 1 / 4
  · simp only [hc, and_self, ↓reduceIte] at h
    match h2 : lnBoundsRat st.q2, hn : lnBoundsRat st.qNext with
    | some (_, l2Hi), some (lnLo, _) =>
      rw [h2, hn] at h
      simp only [decide_eq_true_eq] at h
      have sU1 := checkURat_sound hc.1
      have sU2 := checkURat_sound hc.2.1
      have sl2 := lnBoundsRat_sound h2
      have sln := lnBoundsRat_sound hn
      set u : ℝ := ((st.s + 1 : ℕ) : ℝ) / (st.s : ℝ)
      have hu_eq : ((st.s : ℝ) + 1) / (st.s : ℝ) = u := by dsimp only [u]; push_cast; rfl
      have hs_pos : (0 : ℝ) < (st.s : ℝ) := by exact_mod_cast sU1.1
      have hu : 1 ≤ u := by dsimp only [u]; rw [one_le_div hs_pos]; exact_mod_cast Nat.le_succ st.s
      have hU1_le_4 : U_step u (st.q : ℝ) ≤ 1 / 4 := le_trans sU1.2.2.2.2.2 sU1.2.2.2.1
      have hU1_nn : 0 ≤ U_step u (st.q : ℝ) :=
        (phiInv_mem_Ico (stretchY_nonneg hu sU1.2.1.le (by linarith [sU1.2.2.1, sU1.2.2.2.1])) sU1.2.2.2.2.1).1
      have hst2_le : stretchY u (U_step u (st.q : ℝ)) ≤ stretchY u (st.q1 : ℝ) :=
        stretchY_mono_r hu hU1_nn sU1.2.2.2.2.2 (by linarith [sU1.2.2.2.1])
      have hy2 : stretchY u (U_step u (st.q : ℝ)) < Real.log 2 :=
        lt_of_le_of_lt hst2_le sU2.2.2.2.2.1
      have hU2_le_q2 : U_step u (U_step u (st.q : ℝ)) ≤ (st.q2 : ℝ) :=
        le_trans (U_step_mono_r hu hU1_nn sU1.2.2.2.2.2 (by linarith [sU1.2.2.2.1]) sU2.2.2.2.2.1)
          sU2.2.2.2.2.2
      have hstep := B.two_axis_step_3d sU1.1 sU1.2.1.le (le_trans sU1.2.2.1 sU1.2.2.2.1) hD
        sU1.2.2.2.2.1 hU1_le_4 hy2 (le_trans hU2_le_q2 sU2.2.2.2.1)
      have hq2_pos : (0 : ℝ) < (st.q2 : ℝ) := lt_of_lt_of_le sU2.2.1 sU2.2.2.1
      have hqn_pos : (0 : ℝ) < (st.qNext : ℝ) := by exact_mod_cast hc.2.2.1
      have hqn_le : (st.qNext : ℝ) ≤ 1 / 4 := by
        have := (Rat.cast_le (K := ℝ)).mpr hc.2.2.2; norm_num at this; exact this
      have hlog_pow : u * Real.log (st.q2 : ℝ) ≤ Real.log (st.qNext : ℝ) := by
        have hrat : u * (l2Hi : ℝ) ≤ (lnLo : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr h
          push_cast at this
          rwa [hu_eq] at this
        have hm := mul_le_mul_of_nonneg_left sl2.2.2 (by linarith : 0 ≤ u)
        linarith [sln.2.1]
      have hq2u_le : (st.q2 : ℝ) ^ u ≤ (st.qNext : ℝ) := by
        rw [← Real.exp_log (Real.rpow_pos_of_pos hq2_pos u), ← Real.exp_log hqn_pos,
          Real.log_rpow hq2_pos]
        exact Real.exp_le_exp.mpr hlog_pow
      have hU2_nn : 0 ≤ U_step u (U_step u (st.q : ℝ)) :=
        (phiInv_mem_Ico (stretchY_nonneg hu hU1_nn (by linarith)) hy2).1
      have hpow_le : (U_step u (U_step u (st.q : ℝ))) ^ u ≤ (st.qNext : ℝ) :=
        le_trans (Real.rpow_le_rpow hU2_nn hU2_le_q2 (by linarith)) hq2u_le
      refine ⟨sU1.1, hqn_pos, hqn_le, ?_⟩
      exact le_trans hstep (strictMonoOn_phi.monotoneOn
        ⟨Real.rpow_nonneg hU2_nn u, by linarith⟩ ⟨hqn_pos.le, by linarith⟩ hpow_le)
    | none, _ => rw [h2] at h; simp at h
    | some _, none => rw [h2, hn] at h; simp at h
  · simp only [hc, ↓reduceIte] at h; simp at h

/-- Final barrier certificate `(s, q, q1, w1, b, w2, mu)`. -/
structure CertBarrier where
  s : ℕ
  q : ℚ
  q1 : ℚ
  w1 : ℚ
  b : ℚ
  w2 : ℚ
  mu : ℚ

/-- Check the final analytic Lyapunov barrier at `s` with positive gap `mu`. -/
def checkBarrierRat (bar : CertBarrier) : Bool :=
  if checkURat bar.s bar.q bar.q1 bar.w1 ∧ checkURat bar.s bar.q1 bar.b bar.w2 ∧ 0 < bar.mu then
    let u : ℚ := ((bar.s + 1 : ℕ) : ℚ) / (bar.s : ℚ)
    match lnBoundsRat bar.q, lnBoundsRat (1 + bar.b), lnBoundsRat bar.b with
    | some (_, lqHi), some (_, l1bHi), some (lbLo, _) =>
      let bC : ℚ := ((1 + bar.b) / (1 - bar.b)) *
        ((1 + bar.b * bar.b) / bar.b * l1bHi - bar.b * lbLo)
      decide (bar.mu * (bar.s : ℚ) + 2 * bC * u ≤ -lqHi ∧ bar.mu * (bar.s : ℚ) ≤ 1)
    | _, _, _ => false
  else false

theorem checkBarrierRat_sound (B : BoxSystem3D) {bar : CertBarrier} (h : checkBarrierRat bar = true)
    (hD : B.D_slab bar.s ≤ phi (bar.q : ℝ)) :
    1 ≤ bar.s ∧ (0 : ℝ) < (bar.mu : ℝ) ∧ (bar.mu : ℝ) * (bar.s : ℝ) ≤ 1 ∧
      B.HasUniformMassGap bar.s (bar.mu : ℝ) := by
  unfold checkBarrierRat at h
  by_cases hc : checkURat bar.s bar.q bar.q1 bar.w1 ∧ checkURat bar.s bar.q1 bar.b bar.w2 ∧ 0 < bar.mu
  · simp only [hc, and_self, ↓reduceIte] at h
    have hmu_pos : (0 : ℝ) < (bar.mu : ℝ) := by exact_mod_cast hc.2.2
    match hq : lnBoundsRat bar.q, h1b : lnBoundsRat (1 + bar.b), hb : lnBoundsRat bar.b with
    | some (_, lqHi), some (_, l1bHi), some (lbLo, _) =>
      rw [hq, h1b, hb] at h
      simp only [decide_eq_true_eq] at h
      have sU1 := checkURat_sound hc.1
      have sU2 := checkURat_sound hc.2.1
      have slq := lnBoundsRat_sound hq
      have sl1b := lnBoundsRat_sound h1b
      have slb := lnBoundsRat_sound hb
      set u : ℝ := ((bar.s + 1 : ℕ) : ℝ) / (bar.s : ℝ)
      have hu_eq : ((bar.s : ℝ) + 1) / (bar.s : ℝ) = u := by dsimp only [u]; push_cast; rfl
      have hs_pos : (0 : ℝ) < (bar.s : ℝ) := by exact_mod_cast sU1.1
      have hu : 1 ≤ u := by dsimp only [u]; rw [one_le_div hs_pos]; exact_mod_cast Nat.le_succ bar.s
      have hU1_nn : 0 ≤ U_step u (bar.q : ℝ) :=
        (phiInv_mem_Ico (stretchY_nonneg hu sU1.2.1.le (by linarith [sU1.2.2.1, sU1.2.2.2.1])) sU1.2.2.2.2.1).1
      have hy2 : stretchY u (U_step u (bar.q : ℝ)) < Real.log 2 :=
        lt_of_le_of_lt (stretchY_mono_r hu hU1_nn sU1.2.2.2.2.2 (by linarith [sU1.2.2.2.1])) sU2.2.2.2.2.1
      have hU2_le_b : U_step u (U_step u (bar.q : ℝ)) ≤ (bar.b : ℝ) :=
        le_trans (U_step_mono_r hu hU1_nn sU1.2.2.2.2.2 (by linarith [sU1.2.2.2.1]) sU2.2.2.2.2.1)
          sU2.2.2.2.2.2
      have hb_pos : (0 : ℝ) < (bar.b : ℝ) := lt_of_lt_of_le sU2.2.1 sU2.2.2.1
      have hb4 : (bar.b : ℝ) ≤ 1 / 4 := sU2.2.2.2.1
      set bC_real : ℝ := ((1 + (bar.b : ℝ)) / (1 - (bar.b : ℝ))) *
        ((1 + (bar.b : ℝ) * (bar.b : ℝ)) / (bar.b : ℝ) * (l1bHi : ℝ) - (bar.b : ℝ) * (lbLo : ℝ))
      have hC_le : barrierC (bar.b : ℝ) ≤ bC_real := by
        unfold barrierC barrierH
        dsimp only [bC_real]
        have h1b_cast : ((1 + bar.b : ℚ) : ℝ) = 1 + (bar.b : ℝ) := by push_cast; rfl
        rw [h1b_cast] at sl1b
        have hfac_nn : 0 ≤ (1 + (bar.b : ℝ)) / (1 - (bar.b : ℝ)) :=
          div_nonneg (by linarith) (by linarith)
        refine mul_le_mul_of_nonneg_left ?_ hfac_nn
        have h1 : (1 + (bar.b : ℝ) ^ 2) / (bar.b : ℝ) * Real.log (1 + (bar.b : ℝ)) ≤
            (1 + (bar.b : ℝ) * (bar.b : ℝ)) / (bar.b : ℝ) * (l1bHi : ℝ) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left sl1b.2.2 (by positivity)
        have h2 : (bar.b : ℝ) * (lbLo : ℝ) ≤ (bar.b : ℝ) * Real.log (bar.b : ℝ) :=
          mul_le_mul_of_nonneg_left slb.2.1 hb_pos.le
        linarith
      have hbar_ineq : (bar.mu : ℝ) * (bar.s : ℝ) + 2 * barrierC (bar.b : ℝ) * u ≤
          -Real.log (bar.q : ℝ) := by
        have hrat : (bar.mu : ℝ) * (bar.s : ℝ) + 2 * bC_real * u ≤ -(lqHi : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr h.1
          push_cast at this
          rwa [hu_eq] at this
        have hneg : -(lqHi : ℝ) ≤ -Real.log (bar.q : ℝ) := by linarith [slq.2.2]
        have hmul : 2 * barrierC (bar.b : ℝ) * u ≤ 2 * bC_real * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num)) (by linarith)
        linarith
      have hmus_le : (bar.mu : ℝ) * (bar.s : ℝ) ≤ 1 := by
        have := (Rat.cast_le (K := ℝ)).mpr h.2
        simpa using this
      refine ⟨sU1.1, hmu_pos, hmus_le, ?_⟩
      exact B.lyapunov_barrier_induction_3d sU1.1 sU1.2.1 (le_trans sU1.2.2.1 sU1.2.2.2.1)
        hb4 hmu_pos sU1.2.2.2.2.1 hy2 hU2_le_b hbar_ineq hD
    | none, _, _ => rw [hq] at h; simp at h
    | some _, none, _ => rw [hq, h1b] at h; simp at h
    | some _, some _, none => rw [hq, h1b, hb] at h; simp at h
  · simp only [hc, ↓reduceIte] at h; simp at h

/-- Check an initial threshold `D_thresh ≤ φ(q0)`. -/
def checkInitRat (D_thresh q0 : ℚ) : Bool :=
  if 0 < q0 ∧ q0 ≤ 1 / 4 then
    match lnBoundsRat (1 + q0), lnBoundsRat (1 + q0 * q0) with
    | some (l1Lo, _), some (_, l2Hi) => decide (D_thresh ≤ 2 * l1Lo - l2Hi)
    | _, _ => false
  else false

theorem checkInitRat_sound {D_thresh q0 : ℚ} (h : checkInitRat D_thresh q0 = true) :
    (0 : ℝ) < (q0 : ℝ) ∧ (q0 : ℝ) ≤ 1 / 4 ∧ (D_thresh : ℝ) ≤ phi (q0 : ℝ) := by
  unfold checkInitRat at h
  by_cases hq : 0 < q0 ∧ q0 ≤ 1 / 4
  · simp only [hq, and_self, ↓reduceIte] at h
    match h1 : lnBoundsRat (1 + q0), h2 : lnBoundsRat (1 + q0 * q0) with
    | some (l1Lo, _), some (_, l2Hi) =>
      rw [h1, h2] at h
      simp only [decide_eq_true_eq] at h
      have s1 := lnBoundsRat_sound h1
      have s2 := lnBoundsRat_sound h2
      have hc1 : ((1 + q0 : ℚ) : ℝ) = 1 + (q0 : ℝ) := by push_cast; rfl
      have hc2 : ((1 + q0 * q0 : ℚ) : ℝ) = 1 + (q0 : ℝ) ^ 2 := by push_cast; ring
      rw [hc1] at s1
      rw [hc2] at s2
      have hrat : (D_thresh : ℝ) ≤ 2 * (l1Lo : ℝ) - (l2Hi : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr h
        simpa using this
      have hq4 : (q0 : ℝ) ≤ 1 / 4 := by
        have := (Rat.cast_le (K := ℝ)).mpr hq.2; norm_num at this; exact this
      refine ⟨by exact_mod_cast hq.1, hq4, ?_⟩
      unfold phi
      linarith [s1.2.1, s2.2.2]
    | none, _ => rw [h1] at h; simp at h
    | some _, none => rw [h1, h2] at h; simp at h
  · simp only [hq, ↓reduceIte] at h; simp at h

/-- Verify a full rational certificate chain from `(s, q)` to `(sEnd, qEnd)`. -/
def checkChainSteps (s : ℕ) (q : ℚ) (steps : List CertStep) (sEnd : ℕ) (qEnd : ℚ) : Bool :=
  match steps with
  | [] => decide (s = sEnd ∧ q = qEnd)
  | st :: rest =>
    decide (st.s = s ∧ st.q = q) && checkStepRat st && checkChainSteps (s + 1) st.qNext rest sEnd qEnd

/-- Full machine-checkable certificate: initial threshold `D_thresh`, chain `steps`, and final
analytic Lyapunov barrier `bar`. -/
def checkFullCert (L : ℕ) (D_thresh q0 : ℚ) (steps : List CertStep) (bar : CertBarrier) : Bool :=
  decide (1 ≤ L) && checkInitRat D_thresh q0 &&
    checkChainSteps L q0 steps bar.s bar.q && checkBarrierRat bar

private lemma quarter_le_exp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have h : Real.log (1 / 4 : ℝ) ≤ -1 := by
    rw [one_div, Real.log_inv]
    linarith [log_four_gt_138]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
  exact Real.exp_le_exp.mpr h

private lemma checkChainSteps_sound (B : BoxSystem3D) :
    ∀ (steps : List CertStep) (s : ℕ) (q : ℚ) (sEnd : ℕ) (qEnd : ℚ) (μ : ℝ),
      checkChainSteps s q steps sEnd qEnd = true →
      1 ≤ s → (0 : ℝ) < (q : ℝ) → (q : ℝ) ≤ 1 / 4 →
      B.D_slab s ≤ phi (q : ℝ) →
      0 < μ → μ * (sEnd : ℝ) ≤ 1 →
      B.HasUniformMassGap sEnd μ →
      B.HasUniformMassGap s μ := by
  intro steps
  induction steps with
  | nil =>
    intro s q sEnd qEnd μ h _ _ _ _ _ _ hgap
    unfold checkChainSteps at h
    simp only [decide_eq_true_eq] at h
    rwa [h.1]
  | cons st rest ih =>
    intro s q sEnd qEnd μ h hs hq0 hq4 hDs hμ hmuEnd hgapEnd
    unfold checkChainSteps at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs_eq, hq_eq⟩, hst⟩, hrest⟩ := h
    subst hs_eq
    subst hq_eq
    have hstep := checkStepRat_sound B hst hDs
    have hgap_next := ih (st.s + 1) st.qNext sEnd qEnd μ hrest (by omega) hstep.2.1 hstep.2.2.1
      hstep.2.2.2 hμ hmuEnd hgapEnd
    have hs_le_sEnd : st.s ≤ sEnd := by
      have hlen : ∀ (l : List CertStep) (a : ℕ) (qa : ℚ),
          checkChainSteps a qa l sEnd qEnd = true → a ≤ sEnd := by
        intro l
        induction l with
        | nil =>
          intro a qa hl
          unfold checkChainSteps at hl
          simp only [decide_eq_true_eq] at hl
          omega
        | cons x xs ihx =>
          intro a qa hl
          unfold checkChainSteps at hl
          simp only [Bool.and_eq_true] at hl
          have := ihx (a + 1) x.qNext hl.2
          omega
      have := hlen rest (st.s + 1) st.qNext hrest
      omega
    refine ⟨hμ, fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht with rfl | hgt
    · have hmus : μ * (st.s : ℝ) ≤ 1 := by
        have hle : (st.s : ℝ) ≤ (sEnd : ℝ) := by exact_mod_cast hs_le_sEnd
        nlinarith
      have hq_le_exp : (st.q : ℝ) ≤ Real.exp (-μ * (st.s : ℝ)) := by
        calc (st.q : ℝ) ≤ 1 / 4 := hq4
          _ ≤ Real.exp (-1) := quarter_le_exp_neg_one
          _ ≤ Real.exp (-μ * (st.s : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have hexp_lt1 : Real.exp (-μ * (st.s : ℝ)) < 1 := by
        rw [Real.exp_lt_one_iff]
        have hs_pos : (0 : ℝ) < (st.s : ℝ) := by exact_mod_cast hs
        nlinarith
      have hD_exp : B.D_slab st.s ≤ phi (Real.exp (-μ * (st.s : ℝ))) :=
        le_trans hDs (strictMonoOn_phi.monotoneOn ⟨hq0.le, by linarith⟩
          ⟨(Real.exp_pos _).le, hexp_lt1.le⟩ hq_le_exp)
      refine ⟨hD_exp, fun S hS j hj => ?_⟩
      have hs_ge1 : (1 : ℝ) ≤ (st.s : ℝ) := by exact_mod_cast hs
      have hs_pos : (0 : ℝ) < (st.s : ℝ) := by linarith
      have hSD : S.defect (st.s : ℝ) ≤ phi (Real.exp (-μ * (st.s : ℝ))) := by
        unfold TraceClassSpectrum.defect
        rw [← hS st.s hs]
        have hcast : ((2 * st.s : ℕ) : ℝ) = 2 * (st.s : ℝ) := by push_cast; ring
        rw [← hcast, ← hS (2 * st.s) (by omega)]
        exact hD_exp
      have hgap := (S.spectral_gap_of_defect_le_phi hs_ge1 (Real.exp_pos _) hexp_lt1 hSD j hj).1
      have hrpow : Real.exp (-μ * (st.s : ℝ)) ^ (1 / (st.s : ℝ)) = Real.exp (-μ) := by
        rw [← Real.exp_mul]
        congr 1
        field_simp [hs_pos.ne']
      rwa [hrpow] at hgap
    · exact hgap_next.2 t hgt

/-- **Master Soundness Theorem of the Rational Certificate Engine:**
If `checkFullCert L D_thresh q0 steps bar = true`, then ANY 3D reflection-positive
symmetric box system `B` satisfying `D_slab(L) ≤ D_thresh` has a uniform positive
mass gap `≥ bar.mu > 0` in EVERY box of size `s ≥ L`! -/
theorem checkFullCert_sound (B : BoxSystem3D) {L : ℕ} {D_thresh q0 : ℚ}
    {steps : List CertStep} {bar : CertBarrier}
    (h : checkFullCert L D_thresh q0 steps bar = true)
    (hD : B.D_slab L ≤ (D_thresh : ℝ)) :
    B.HasUniformMassGap L (bar.mu : ℝ) := by
  unfold checkFullCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hL, hInit⟩, hChain⟩, hBar⟩ := h
  have sInit := checkInitRat_sound hInit
  have hD0 : B.D_slab L ≤ phi (q0 : ℝ) := le_trans hD sInit.2.2
  have hprop : ∀ (l : List CertStep) (a : ℕ) (qa : ℚ),
      checkChainSteps a qa l bar.s bar.q = true →
      B.D_slab a ≤ phi (qa : ℝ) → B.D_slab bar.s ≤ phi (bar.q : ℝ) := by
    intro l
    induction l with
    | nil =>
      intro a qa hl hDa
      unfold checkChainSteps at hl
      simp only [decide_eq_true_eq] at hl
      rwa [← hl.1, ← hl.2]
    | cons x xs ihx =>
      intro a qa hl hDa
      unfold checkChainSteps at hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨⟨⟨hxs, hxq⟩, hst⟩, hrest⟩ := hl
      subst hxs
      subst hxq
      exact ihx (x.s + 1) x.qNext hrest (checkStepRat_sound B hst hDa).2.2.2
  have hDend := hprop steps L q0 hChain hD0
  have sBar := checkBarrierRat_sound B hBar hDend
  exact checkChainSteps_sound B steps L q0 bar.s bar.q (bar.mu : ℝ)
    hChain hL sInit.1 sInit.2.1 hD0 sBar.2.1 sBar.2.2.1 sBar.2.2.2

/-- Cube-only wrapper for the Rational Certificate Engine (C187):
the EXACT SAME certificate certifies `Delta_cube(L) ≤ D_thresh → HasUniformMassGap L bar.mu`! -/
theorem checkFullCert_cube_sound (B : BoxSystem3D) {L : ℕ} {D_thresh q0 : ℚ}
    {steps : List CertStep} {bar : CertBarrier}
    (h : checkFullCert L D_thresh q0 steps bar = true)
    (hCube : B.Delta_cube L ≤ (D_thresh : ℝ)) :
    B.HasUniformMassGap L (bar.mu : ℝ) := by
  have hL : 1 ≤ L := by
    unfold checkFullCert at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  exact checkFullCert_sound B h (B.cube_implies_slab_le hL hCube)


/-! ## Section 6: Machine-Checked Sharp 3D Thresholds (Slab & Cube-Only) -/

private def steps_L2 : List CertStep := [
  ⟨2, (5891 / 100000), (9439 / 100000), (1 / 5000), (496 / 3125), (21 / 25000), (1581 / 25000)⟩,
  ⟨3, (1581 / 25000), (2229 / 25000), (63 / 100000), (12901 / 100000), (79 / 50000), (6519 / 100000)⟩,
  ⟨4, (6519 / 100000), (8551 / 100000), (27 / 25000), (57 / 500), (213 / 100000), (53 / 800)⟩,
  ⟨5, (53 / 800), (8293 / 100000), (37 / 25000), (10497 / 100000), (127 / 50000), (209 / 3125)⟩,
  ⟨6, (209 / 3125), (8101 / 100000), (181 / 100000), (9893 / 100000), (283 / 100000), (841 / 12500)⟩,
  ⟨7, (841 / 12500), (7953 / 100000), (209 / 100000), (473 / 5000), (153 / 50000), (1351 / 20000)⟩,
  ⟨8, (1351 / 20000), (1959 / 25000), (29 / 12500), (1827 / 20000), (81 / 25000), (3387 / 50000)⟩,
  ⟨9, (3387 / 50000), (7741 / 100000), (63 / 25000), (8881 / 100000), (339 / 100000), (6787 / 100000)⟩,
  ⟨10, (6787 / 100000), (3831 / 50000), (67 / 25000), (8677 / 100000), (351 / 100000), (1699 / 25000)⟩,
  ⟨11, (1699 / 25000), (3797 / 50000), (283 / 100000), (8509 / 100000), (9 / 2500), (3401 / 50000)⟩,
  ⟨12, (3401 / 50000), (471 / 6250), (59 / 20000), (523 / 6250), (369 / 100000), (3403 / 50000)⟩,
  ⟨13, (3403 / 50000), (1497 / 20000), (153 / 50000), (1031 / 12500), (3 / 800), (851 / 12500)⟩,
  ⟨14, (851 / 12500), (93 / 1250), (63 / 20000), (509 / 6250), (381 / 100000), (6809 / 100000)⟩,
  ⟨15, (6809 / 100000), (7399 / 100000), (81 / 25000), (8053 / 100000), (193 / 50000), (6809 / 100000)⟩,
  ⟨16, (6809 / 100000), (7363 / 100000), (331 / 100000), (7973 / 100000), (391 / 100000), (851 / 12500)⟩,
  ⟨17, (851 / 12500), (733 / 10000), (337 / 100000), (7901 / 100000), (79 / 20000), (3403 / 50000)⟩,
  ⟨18, (3403 / 50000), (7299 / 100000), (343 / 100000), (1959 / 25000), (199 / 50000), (6803 / 100000)⟩,
  ⟨19, (6803 / 100000), (727 / 10000), (87 / 25000), (7777 / 100000), (401 / 100000), (6799 / 100000)⟩,
  ⟨20, (6799 / 100000), (7243 / 100000), (353 / 100000), (7723 / 100000), (403 / 100000), (1359 / 20000)⟩,
  ⟨21, (1359 / 20000), (3609 / 50000), (357 / 100000), (7673 / 100000), (81 / 20000), (679 / 10000)⟩,
  ⟨22, (679 / 10000), (7193 / 100000), (361 / 100000), (3813 / 50000), (407 / 100000), (1357 / 20000)⟩,
  ⟨23, (1357 / 20000), (7171 / 100000), (91 / 25000), (237 / 3125), (51 / 12500), (339 / 5000)⟩,
  ⟨24, (339 / 5000), (143 / 2000), (367 / 100000), (943 / 12500), (41 / 10000), (3387 / 50000)⟩,
  ⟨25, (3387 / 50000), (7129 / 100000), (369 / 100000), (3753 / 50000), (411 / 100000), (423 / 6250)⟩,
  ⟨26, (423 / 6250), (7109 / 100000), (93 / 25000), (7471 / 100000), (103 / 25000), (3381 / 50000)⟩,
  ⟨27, (3381 / 50000), (709 / 10000), (187 / 50000), (7437 / 100000), (413 / 100000), (1351 / 20000)⟩,
  ⟨28, (1351 / 20000), (7071 / 100000), (47 / 12500), (1481 / 20000), (413 / 100000), (1687 / 25000)⟩,
  ⟨29, (1687 / 25000), (7053 / 100000), (189 / 50000), (59 / 800), (207 / 50000), (6741 / 100000)⟩,
  ⟨30, (6741 / 100000), (1759 / 25000), (379 / 100000), (3673 / 50000), (207 / 50000), (3367 / 50000)⟩,
  ⟨31, (3367 / 50000), (7019 / 100000), (381 / 100000), (3659 / 50000), (83 / 20000), (6727 / 100000)⟩,
  ⟨32, (6727 / 100000), (7003 / 100000), (191 / 50000), (1823 / 25000), (83 / 20000), (42 / 625)⟩,
  ⟨33, (42 / 625), (6987 / 100000), (383 / 100000), (7267 / 100000), (83 / 20000), (839 / 12500)⟩,
  ⟨34, (839 / 12500), (6971 / 100000), (12 / 3125), (3621 / 50000), (83 / 20000), (419 / 6250)⟩,
  ⟨35, (419 / 6250), (1391 / 20000), (77 / 20000), (3609 / 50000), (83 / 20000), (837 / 12500)⟩,
  ⟨36, (837 / 12500), (347 / 5000), (77 / 20000), (1439 / 20000), (83 / 20000), (209 / 3125)⟩,
  ⟨37, (209 / 3125), (277 / 4000), (193 / 50000), (1793 / 25000), (83 / 20000), (167 / 2500)⟩,
  ⟨38, (167 / 2500), (6911 / 100000), (193 / 50000), (447 / 6250), (207 / 50000), (6673 / 100000)⟩,
  ⟨39, (6673 / 100000), (3449 / 50000), (387 / 100000), (1783 / 25000), (207 / 50000), (3333 / 50000)⟩,
  ⟨40, (3333 / 50000), (1721 / 25000), (97 / 25000), (7111 / 100000), (207 / 50000), (6657 / 100000)⟩,
  ⟨41, (6657 / 100000), (687 / 10000), (97 / 25000), (7091 / 100000), (207 / 50000), (831 / 12500)⟩,
  ⟨42, (831 / 12500), (857 / 12500), (97 / 25000), (221 / 3125), (413 / 100000), (83 / 1250)⟩,
  ⟨43, (83 / 1250), (6843 / 100000), (97 / 25000), (7053 / 100000), (413 / 100000), (829 / 12500)⟩,
  ⟨44, (829 / 12500), (683 / 10000), (97 / 25000), (1407 / 20000), (103 / 25000), (207 / 3125)⟩,
  ⟨45, (207 / 3125), (6817 / 100000), (97 / 25000), (7017 / 100000), (103 / 25000), (1323 / 20000)⟩,
  ⟨46, (1323 / 20000), (1701 / 25000), (97 / 25000), (6999 / 100000), (411 / 100000), (3303 / 50000)⟩,
  ⟨47, (3303 / 50000), (6791 / 100000), (97 / 25000), (3491 / 50000), (411 / 100000), (3299 / 50000)⟩
]
private def bar_L2 : CertBarrier :=
  ⟨48, (3299 / 50000), (3389 / 50000), (97 / 25000), (1741 / 25000), (41 / 10000), (11 / 200000)⟩
private lemma cert_L2_ok : checkFullCert 2 (111 / 1000) (5891 / 100000) steps_L2 bar_L2 = true := by decide +kernel

/-- **3D One-Box Criterion at `L = 2` (slab version):** `D_slab(2) ≤ 111/1000` implies
uniform positive mass gap `≥ 11/200000` in every box `s ≥ 2`. -/
theorem one_box_3d_L2 (B : BoxSystem3D) (hD : B.D_slab 2 ≤ (111 / 1000 : ℝ)) :
    B.HasUniformMassGap 2 (11 / 200000 : ℝ) := by
  have h := checkFullCert_sound B cert_L2_ok (by push_cast; exact hD)
  simpa [bar_L2] using h

/-- **3D One-Box Criterion at `L = 2` (cube-only version, C187):** `Δ_cube(2) ≤ 111/1000`
implies uniform positive mass gap `≥ 11/200000` in every box `s ≥ 2`. -/
theorem cube_one_box_3d_L2 (B : BoxSystem3D) (hCube : B.Delta_cube 2 ≤ (111 / 1000 : ℝ)) :
    B.HasUniformMassGap 2 (11 / 200000 : ℝ) := by
  have h := checkFullCert_cube_sound B cert_L2_ok (by push_cast; exact hCube)
  simpa [bar_L2] using h

private def steps_L4 : List CertStep := [
  ⟨4, (1629 / 25000), (8547 / 100000), (27 / 25000), (5697 / 50000), (213 / 100000), (331 / 5000)⟩,
  ⟨5, (331 / 5000), (8287 / 100000), (147 / 100000), (10489 / 100000), (253 / 100000), (3341 / 50000)⟩,
  ⟨6, (3341 / 50000), (4047 / 50000), (181 / 100000), (2471 / 25000), (283 / 100000), (6721 / 100000)⟩,
  ⟨7, (6721 / 100000), (1589 / 20000), (13 / 6250), (189 / 2000), (153 / 50000), (6747 / 100000)⟩,
  ⟨8, (6747 / 100000), (3913 / 50000), (29 / 12500), (9123 / 100000), (323 / 100000), (1691 / 25000)⟩,
  ⟨9, (1691 / 25000), (7729 / 100000), (251 / 100000), (8867 / 100000), (169 / 50000), (271 / 4000)⟩,
  ⟨10, (271 / 4000), (239 / 3125), (267 / 100000), (8661 / 100000), (349 / 100000), (3391 / 50000)⟩,
  ⟨11, (3391 / 50000), (3789 / 50000), (281 / 100000), (849 / 10000), (359 / 100000), (1357 / 20000)⟩,
  ⟨12, (1357 / 20000), (1879 / 25000), (147 / 50000), (4173 / 50000), (183 / 50000), (3393 / 50000)⟩,
  ⟨13, (3393 / 50000), (3731 / 50000), (19 / 6250), (4111 / 50000), (373 / 100000), (1357 / 20000)⟩,
  ⟨14, (1357 / 20000), (3707 / 50000), (313 / 100000), (1623 / 20000), (379 / 100000), (6783 / 100000)⟩,
  ⟨15, (6783 / 100000), (737 / 10000), (321 / 100000), (401 / 5000), (383 / 100000), (6779 / 100000)⟩,
  ⟨16, (6779 / 100000), (733 / 10000), (41 / 12500), (248 / 3125), (387 / 100000), (3387 / 50000)⟩,
  ⟨17, (3387 / 50000), (7293 / 100000), (167 / 50000), (7861 / 100000), (39 / 10000), (6769 / 100000)⟩,
  ⟨18, (6769 / 100000), (7259 / 100000), (339 / 100000), (7793 / 100000), (393 / 100000), (6763 / 100000)⟩,
  ⟨19, (6763 / 100000), (7227 / 100000), (43 / 12500), (773 / 10000), (99 / 25000), (1689 / 25000)⟩,
  ⟨20, (1689 / 25000), (7197 / 100000), (87 / 25000), (7673 / 100000), (199 / 50000), (6749 / 100000)⟩,
  ⟨21, (6749 / 100000), (224 / 3125), (11 / 3125), (381 / 5000), (399 / 100000), (6741 / 100000)⟩,
  ⟨22, (6741 / 100000), (7141 / 100000), (71 / 20000), (757 / 10000), (401 / 100000), (6733 / 100000)⟩,
  ⟨23, (6733 / 100000), (1423 / 20000), (179 / 50000), (1881 / 25000), (201 / 50000), (1681 / 25000)⟩,
  ⟨24, (1681 / 25000), (709 / 10000), (361 / 100000), (187 / 2500), (403 / 100000), (3357 / 50000)⟩,
  ⟨25, (3357 / 50000), (1413 / 20000), (363 / 100000), (7439 / 100000), (403 / 100000), (1341 / 20000)⟩,
  ⟨26, (1341 / 20000), (3521 / 50000), (73 / 20000), (37 / 500), (101 / 25000), (1339 / 20000)⟩,
  ⟨27, (1339 / 20000), (7019 / 100000), (183 / 50000), (3681 / 50000), (101 / 25000), (1671 / 25000)⟩,
  ⟨28, (1671 / 25000), (1749 / 25000), (23 / 6250), (3663 / 50000), (101 / 25000), (3337 / 50000)⟩,
  ⟨29, (3337 / 50000), (279 / 4000), (369 / 100000), (7293 / 100000), (101 / 25000), (833 / 12500)⟩,
  ⟨30, (833 / 12500), (1391 / 20000), (37 / 10000), (7261 / 100000), (101 / 25000), (3327 / 50000)⟩,
  ⟨31, (3327 / 50000), (1387 / 20000), (371 / 100000), (723 / 10000), (101 / 25000), (6643 / 100000)⟩,
  ⟨32, (6643 / 100000), (3457 / 50000), (93 / 25000), (7199 / 100000), (101 / 25000), (6631 / 100000)⟩,
  ⟨33, (6631 / 100000), (3447 / 50000), (373 / 100000), (7169 / 100000), (101 / 25000), (6619 / 100000)⟩,
  ⟨34, (6619 / 100000), (3437 / 50000), (373 / 100000), (7141 / 100000), (403 / 100000), (413 / 6250)⟩,
  ⟨35, (413 / 6250), (1371 / 20000), (373 / 100000), (7113 / 100000), (403 / 100000), (1649 / 25000)⟩,
  ⟨36, (1649 / 25000), (1367 / 20000), (187 / 50000), (1417 / 20000), (201 / 50000), (6583 / 100000)⟩,
  ⟨37, (6583 / 100000), (1363 / 20000), (187 / 50000), (3529 / 50000), (401 / 100000), (657 / 10000)⟩,
  ⟨38, (657 / 10000), (1699 / 25000), (187 / 50000), (879 / 12500), (1 / 250), (3279 / 50000)⟩,
  ⟨39, (3279 / 50000), (3389 / 50000), (373 / 100000), (7007 / 100000), (1 / 250), (3273 / 50000)⟩,
  ⟨40, (3273 / 50000), (169 / 2500), (373 / 100000), (3491 / 50000), (399 / 100000), (6533 / 100000)⟩
]
private def bar_L4 : CertBarrier :=
  ⟨41, (6533 / 100000), (6741 / 100000), (373 / 100000), (6957 / 100000), (199 / 50000), (9 / 100000)⟩
private lemma cert_L4_ok : checkFullCert 4 (122 / 1000) (1629 / 25000) steps_L4 bar_L4 = true := by decide +kernel

/-- **3D One-Box Criterion at `L = 4` (slab version):** `D_slab(4) ≤ 122/1000` implies
uniform positive mass gap `≥ 9/100000` in every box `s ≥ 4`. -/
theorem one_box_3d_L4 (B : BoxSystem3D) (hD : B.D_slab 4 ≤ (122 / 1000 : ℝ)) :
    B.HasUniformMassGap 4 (9 / 100000 : ℝ) := by
  have h := checkFullCert_sound B cert_L4_ok (by push_cast; exact hD)
  simpa [bar_L4] using h

/-- **3D One-Box Criterion at `L = 4` (cube-only version, C187):** `Δ_cube(4) ≤ 122/1000`
implies uniform positive mass gap `≥ 9/100000` in every box `s ≥ 4`. -/
theorem cube_one_box_3d_L4 (B : BoxSystem3D) (hCube : B.Delta_cube 4 ≤ (122 / 1000 : ℝ)) :
    B.HasUniformMassGap 4 (9 / 100000 : ℝ) := by
  have h := checkFullCert_cube_sound B cert_L4_ok (by push_cast; exact hCube)
  simpa [bar_L4] using h

private def steps_L8_126 : List CertStep := [
  ⟨8, (1349 / 20000), (489 / 6250), (231 / 100000), (57 / 625), (323 / 100000), (6761 / 100000)⟩,
  ⟨9, (6761 / 100000), (3863 / 50000), (251 / 100000), (8863 / 100000), (337 / 100000), (6771 / 100000)⟩,
  ⟨10, (6771 / 100000), (7643 / 100000), (267 / 100000), (1731 / 20000), (349 / 100000), (6777 / 100000)⟩,
  ⟨11, (6777 / 100000), (1893 / 25000), (281 / 100000), (2121 / 25000), (179 / 50000), (339 / 5000)⟩,
  ⟨12, (339 / 5000), (7511 / 100000), (293 / 100000), (417 / 5000), (183 / 50000), (6781 / 100000)⟩,
  ⟨13, (6781 / 100000), (7457 / 100000), (303 / 100000), (8217 / 100000), (93 / 25000), (6781 / 100000)⟩,
  ⟨14, (6781 / 100000), (7409 / 100000), (313 / 100000), (8109 / 100000), (189 / 50000), (6777 / 100000)⟩,
  ⟨15, (6777 / 100000), (1841 / 25000), (2 / 625), (4007 / 50000), (191 / 50000), (6773 / 100000)⟩,
  ⟨16, (6773 / 100000), (7323 / 100000), (327 / 100000), (7929 / 100000), (193 / 50000), (423 / 6250)⟩,
  ⟨17, (423 / 6250), (3643 / 50000), (333 / 100000), (7853 / 100000), (39 / 10000), (3381 / 50000)⟩,
  ⟨18, (3381 / 50000), (1813 / 25000), (169 / 50000), (1557 / 20000), (49 / 12500), (1689 / 25000)⟩,
  ⟨19, (1689 / 25000), (361 / 5000), (343 / 100000), (3861 / 50000), (79 / 20000), (6749 / 100000)⟩,
  ⟨20, (6749 / 100000), (7189 / 100000), (347 / 100000), (479 / 6250), (397 / 100000), (6741 / 100000)⟩,
  ⟨21, (6741 / 100000), (179 / 2500), (351 / 100000), (7611 / 100000), (199 / 50000), (6733 / 100000)⟩,
  ⟨22, (6733 / 100000), (7133 / 100000), (177 / 50000), (7561 / 100000), (1 / 250), (1681 / 25000)⟩,
  ⟨23, (1681 / 25000), (3553 / 50000), (357 / 100000), (3757 / 50000), (401 / 100000), (1343 / 20000)⟩,
  ⟨24, (1343 / 20000), (177 / 2500), (9 / 2500), (7469 / 100000), (201 / 50000), (419 / 6250)⟩,
  ⟨25, (419 / 6250), (3527 / 50000), (181 / 50000), (7427 / 100000), (201 / 50000), (3347 / 50000)⟩,
  ⟨26, (3347 / 50000), (7031 / 100000), (363 / 100000), (1847 / 25000), (403 / 100000), (1671 / 25000)⟩,
  ⟨27, (1671 / 25000), (219 / 3125), (73 / 20000), (7351 / 100000), (403 / 100000), (3337 / 50000)⟩,
  ⟨28, (3337 / 50000), (1397 / 20000), (367 / 100000), (3657 / 50000), (403 / 100000), (3331 / 50000)⟩,
  ⟨29, (3331 / 50000), (3481 / 50000), (23 / 6250), (7279 / 100000), (403 / 100000), (6651 / 100000)⟩,
  ⟨30, (6651 / 100000), (6941 / 100000), (369 / 100000), (3623 / 50000), (403 / 100000), (6639 / 100000)⟩,
  ⟨31, (6639 / 100000), (6919 / 100000), (37 / 10000), (3607 / 50000), (201 / 50000), (1657 / 25000)⟩,
  ⟨32, (1657 / 25000), (6899 / 100000), (37 / 10000), (7183 / 100000), (201 / 50000), (827 / 12500)⟩,
  ⟨33, (827 / 12500), (3439 / 50000), (371 / 100000), (7153 / 100000), (201 / 50000), (1651 / 25000)⟩,
  ⟨34, (1651 / 25000), (3429 / 50000), (371 / 100000), (1781 / 25000), (401 / 100000), (206 / 3125)⟩,
  ⟨35, (206 / 3125), (3419 / 50000), (93 / 25000), (1419 / 20000), (401 / 100000), (6579 / 100000)⟩,
  ⟨36, (6579 / 100000), (3409 / 50000), (93 / 25000), (7067 / 100000), (1 / 250), (3283 / 50000)⟩,
  ⟨37, (3283 / 50000), (3399 / 50000), (93 / 25000), (44 / 625), (399 / 100000), (6553 / 100000)⟩,
  ⟨38, (6553 / 100000), (3389 / 50000), (93 / 25000), (7013 / 100000), (199 / 50000), (327 / 5000)⟩,
  ⟨39, (327 / 5000), (6759 / 100000), (371 / 100000), (6987 / 100000), (397 / 100000), (6527 / 100000)⟩
]
private def bar_L8_126 : CertBarrier :=
  ⟨40, (6527 / 100000), (337 / 5000), (371 / 100000), (3481 / 50000), (99 / 25000), (1 / 15625)⟩
private lemma cert_L8_126_ok : checkFullCert 8 (126 / 1000) (1349 / 20000) steps_L8_126 bar_L8_126 = true := by decide +kernel

/-- **3D One-Box Criterion at `L = 8` (slab version):** `D_slab(8) ≤ 126/1000` implies
uniform positive mass gap `≥ 1/15625` in every box `s ≥ 8`. -/
theorem one_box_3d_L8_126 (B : BoxSystem3D) (hD : B.D_slab 8 ≤ (126 / 1000 : ℝ)) :
    B.HasUniformMassGap 8 (1 / 15625 : ℝ) := by
  have h := checkFullCert_sound B cert_L8_126_ok (by push_cast; exact hD)
  simpa [bar_L8_126] using h

/-- **3D One-Box Criterion at `L = 8` (cube-only version, C187):** `Δ_cube(8) ≤ 126/1000`
implies uniform positive mass gap `≥ 1/15625` in every box `s ≥ 8`. -/
theorem cube_one_box_3d_L8_126 (B : BoxSystem3D) (hCube : B.Delta_cube 8 ≤ (126 / 1000 : ℝ)) :
    B.HasUniformMassGap 8 (1 / 15625 : ℝ) := by
  have h := checkFullCert_cube_sound B cert_L8_126_ok (by push_cast; exact hCube)
  simpa [bar_L8_126] using h

private def steps_L8_1268 : List CertStep := [
  ⟨8, (67907 / 1000000), (78781 / 1000000), (1177 / 500000), (45923 / 500000), (411 / 125000), (68147 / 1000000)⟩,
  ⟨9, (68147 / 1000000), (38941 / 500000), (639 / 250000), (44681 / 500000), (3439 / 1000000), (68331 / 1000000)⟩,
  ⟨10, (68331 / 1000000), (77143 / 1000000), (2729 / 1000000), (5461 / 62500), (891 / 250000), (2739 / 40000)⟩,
  ⟨11, (2739 / 40000), (38261 / 500000), (2879 / 1000000), (343 / 4000), (3669 / 1000000), (6859 / 100000)⟩,
  ⟨12, (6859 / 100000), (15199 / 200000), (3009 / 1000000), (21099 / 250000), (1879 / 500000), (68683 / 1000000)⟩,
  ⟨13, (68683 / 1000000), (3777 / 50000), (781 / 250000), (83249 / 1000000), (767 / 200000), (1719 / 25000)⟩,
  ⟨14, (1719 / 25000), (9393 / 125000), (129 / 40000), (16453 / 200000), (3901 / 1000000), (68823 / 1000000)⟩,
  ⟨15, (68823 / 1000000), (14959 / 200000), (663 / 200000), (81411 / 1000000), (3959 / 1000000), (17219 / 250000)⟩,
  ⟨16, (17219 / 250000), (37243 / 500000), (679 / 200000), (80663 / 1000000), (401 / 100000), (1723 / 25000)⟩,
  ⟨17, (1723 / 25000), (7421 / 100000), (3467 / 1000000), (80003 / 1000000), (811 / 200000), (34479 / 500000)⟩,
  ⟨18, (34479 / 500000), (36981 / 500000), (883 / 250000), (15883 / 200000), (819 / 200000), (6899 / 100000)⟩,
  ⟨19, (6899 / 100000), (9217 / 125000), (449 / 125000), (39443 / 500000), (1033 / 250000), (8627 / 125000)⟩,
  ⟨20, (8627 / 125000), (73531 / 1000000), (729 / 200000), (78411 / 1000000), (1041 / 250000), (863 / 12500)⟩,
  ⟨21, (863 / 12500), (1146 / 15625), (739 / 200000), (77979 / 1000000), (2097 / 500000), (69059 / 1000000)⟩,
  ⟨22, (69059 / 1000000), (73171 / 1000000), (187 / 50000), (15517 / 200000), (4221 / 1000000), (34537 / 500000)⟩,
  ⟨23, (34537 / 500000), (73011 / 1000000), (3781 / 1000000), (3089 / 40000), (849 / 200000), (2159 / 31250)⟩,
  ⟨24, (2159 / 31250), (72863 / 1000000), (191 / 50000), (76893 / 1000000), (4267 / 1000000), (34549 / 500000)⟩,
  ⟨25, (34549 / 500000), (2909 / 40000), (771 / 200000), (76587 / 1000000), (67 / 15625), (69107 / 1000000)⟩,
  ⟨26, (69107 / 1000000), (18149 / 250000), (243 / 62500), (38151 / 500000), (4307 / 1000000), (69113 / 1000000)⟩,
  ⟨27, (69113 / 1000000), (2899 / 40000), (1959 / 500000), (38019 / 500000), (1081 / 250000), (34559 / 500000)⟩,
  ⟨28, (34559 / 500000), (72361 / 1000000), (3947 / 1000000), (4737 / 62500), (217 / 50000), (69121 / 1000000)⟩,
  ⟨29, (69121 / 1000000), (36127 / 500000), (3973 / 1000000), (37781 / 500000), (871 / 200000), (17281 / 250000)⟩,
  ⟨30, (17281 / 250000), (36077 / 500000), (1999 / 500000), (75347 / 1000000), (4369 / 1000000), (553 / 8000)⟩,
  ⟨31, (553 / 8000), (36029 / 500000), (4021 / 1000000), (9393 / 125000), (4381 / 1000000), (553 / 8000)⟩,
  ⟨32, (553 / 8000), (71967 / 1000000), (4043 / 1000000), (74953 / 1000000), (4393 / 1000000), (17281 / 250000)⟩,
  ⟨33, (17281 / 250000), (71881 / 1000000), (4063 / 1000000), (74773 / 1000000), (1101 / 250000), (34561 / 500000)⟩,
  ⟨34, (34561 / 500000), (35899 / 500000), (2041 / 500000), (74601 / 1000000), (883 / 200000), (34559 / 500000)⟩,
  ⟨35, (34559 / 500000), (35859 / 500000), (41 / 10000), (37219 / 500000), (553 / 125000), (34557 / 500000)⟩,
  ⟨36, (34557 / 500000), (71643 / 1000000), (4117 / 1000000), (14857 / 200000), (4433 / 1000000), (6911 / 100000)⟩,
  ⟨37, (6911 / 100000), (71571 / 1000000), (4133 / 1000000), (74139 / 1000000), (4441 / 1000000), (13821 / 200000)⟩,
  ⟨38, (13821 / 200000), (71501 / 1000000), (1037 / 250000), (73999 / 1000000), (4449 / 1000000), (69099 / 1000000)⟩,
  ⟨39, (69099 / 1000000), (35717 / 500000), (4163 / 1000000), (36933 / 500000), (557 / 125000), (69093 / 1000000)⟩,
  ⟨40, (69093 / 1000000), (7137 / 100000), (261 / 62500), (73739 / 1000000), (4463 / 1000000), (34543 / 500000)⟩,
  ⟨41, (34543 / 500000), (71307 / 1000000), (4189 / 1000000), (4601 / 62500), (447 / 100000), (34539 / 500000)⟩,
  ⟨42, (34539 / 500000), (71247 / 1000000), (4201 / 1000000), (73499 / 1000000), (1119 / 250000), (6907 / 100000)⟩,
  ⟨43, (6907 / 100000), (17797 / 250000), (4213 / 1000000), (36693 / 500000), (4481 / 1000000), (69061 / 1000000)⟩,
  ⟨44, (69061 / 1000000), (71131 / 1000000), (4223 / 1000000), (73277 / 1000000), (2243 / 500000), (17263 / 250000)⟩,
  ⟨45, (17263 / 250000), (17769 / 250000), (2117 / 500000), (73173 / 1000000), (4491 / 1000000), (69043 / 1000000)⟩,
  ⟨46, (69043 / 1000000), (71023 / 1000000), (4243 / 1000000), (73073 / 1000000), (281 / 62500), (69033 / 1000000)⟩,
  ⟨47, (69033 / 1000000), (70971 / 1000000), (4253 / 1000000), (4561 / 62500), (9 / 2000), (69023 / 1000000)⟩,
  ⟨48, (69023 / 1000000), (70921 / 1000000), (4261 / 1000000), (36441 / 500000), (563 / 125000), (69013 / 1000000)⟩,
  ⟨49, (69013 / 1000000), (8859 / 125000), (427 / 100000), (9099 / 125000), (1127 / 250000), (34501 / 500000)⟩,
  ⟨50, (34501 / 500000), (70823 / 1000000), (2139 / 500000), (72703 / 1000000), (4511 / 1000000), (6899 / 100000)⟩,
  ⟨51, (6899 / 100000), (8847 / 125000), (857 / 200000), (36309 / 500000), (903 / 200000), (68979 / 1000000)⟩,
  ⟨52, (68979 / 1000000), (7073 / 100000), (4293 / 1000000), (14507 / 200000), (2259 / 500000), (68967 / 1000000)⟩,
  ⟨53, (68967 / 1000000), (14137 / 200000), (4299 / 1000000), (14491 / 200000), (113 / 25000), (13791 / 200000)⟩,
  ⟨54, (13791 / 200000), (70641 / 1000000), (2153 / 500000), (72377 / 1000000), (4523 / 1000000), (34471 / 500000)⟩,
  ⟨55, (34471 / 500000), (70597 / 1000000), (539 / 125000), (72301 / 1000000), (181 / 40000), (68929 / 1000000)⟩,
  ⟨56, (68929 / 1000000), (35277 / 500000), (2159 / 500000), (36113 / 500000), (283 / 62500), (13783 / 200000)⟩,
  ⟨57, (13783 / 200000), (4407 / 62500), (4323 / 1000000), (36077 / 500000), (453 / 100000), (34451 / 500000)⟩,
  ⟨58, (34451 / 500000), (70471 / 1000000), (4329 / 1000000), (72083 / 1000000), (1133 / 250000), (8611 / 125000)⟩,
  ⟨59, (8611 / 125000), (7043 / 100000), (2167 / 500000), (36007 / 500000), (4533 / 1000000), (34437 / 500000)⟩,
  ⟨60, (34437 / 500000), (7039 / 100000), (2169 / 500000), (71947 / 1000000), (907 / 200000), (3443 / 50000)⟩,
  ⟨61, (3443 / 50000), (70351 / 1000000), (4343 / 1000000), (35941 / 500000), (567 / 125000), (34423 / 500000)⟩,
  ⟨62, (34423 / 500000), (70313 / 1000000), (4347 / 1000000), (35909 / 500000), (2269 / 500000), (2151 / 31250)⟩,
  ⟨63, (2151 / 31250), (2811 / 40000), (4351 / 1000000), (14351 / 200000), (4539 / 1000000), (68817 / 1000000)⟩,
  ⟨64, (68817 / 1000000), (70237 / 1000000), (871 / 200000), (71693 / 1000000), (227 / 50000), (68801 / 1000000)⟩,
  ⟨65, (68801 / 1000000), (70199 / 1000000), (4359 / 1000000), (4477 / 62500), (4541 / 1000000), (13757 / 200000)⟩,
  ⟨66, (13757 / 200000), (35081 / 500000), (2181 / 500000), (71573 / 1000000), (4541 / 1000000), (6877 / 100000)⟩,
  ⟨67, (6877 / 100000), (35063 / 500000), (2183 / 500000), (14303 / 200000), (2271 / 500000), (13751 / 200000)⟩,
  ⟨68, (13751 / 200000), (70091 / 1000000), (4369 / 1000000), (35729 / 500000), (4543 / 1000000), (68739 / 1000000)⟩,
  ⟨69, (68739 / 1000000), (14011 / 200000), (1093 / 250000), (35701 / 500000), (4543 / 1000000), (68723 / 1000000)⟩,
  ⟨70, (68723 / 1000000), (3501 / 50000), (7 / 1600), (71347 / 1000000), (71 / 15625), (68707 / 1000000)⟩,
  ⟨71, (68707 / 1000000), (34993 / 500000), (4377 / 1000000), (35647 / 500000), (71 / 15625), (68691 / 1000000)⟩,
  ⟨72, (68691 / 1000000), (69951 / 1000000), (219 / 50000), (1781 / 25000), (71 / 15625), (34337 / 500000)⟩,
  ⟨73, (34337 / 500000), (69917 / 1000000), (2191 / 500000), (17797 / 250000), (71 / 15625), (34329 / 500000)⟩,
  ⟨74, (34329 / 500000), (17471 / 250000), (137 / 31250), (71137 / 1000000), (71 / 15625), (68641 / 1000000)⟩,
  ⟨75, (68641 / 1000000), (1397 / 20000), (2193 / 500000), (14217 / 200000), (71 / 15625), (68623 / 1000000)⟩,
  ⟨76, (68623 / 1000000), (8727 / 125000), (1097 / 250000), (35517 / 500000), (71 / 15625), (13721 / 200000)⟩,
  ⟨77, (13721 / 200000), (34891 / 500000), (439 / 100000), (8873 / 125000), (71 / 15625), (68587 / 1000000)⟩,
  ⟨78, (68587 / 1000000), (69749 / 1000000), (4391 / 1000000), (14187 / 200000), (4543 / 1000000), (6857 / 100000)⟩,
  ⟨79, (6857 / 100000), (69717 / 1000000), (4393 / 1000000), (70887 / 1000000), (4543 / 1000000), (8569 / 125000)⟩,
  ⟨80, (8569 / 125000), (17421 / 250000), (2197 / 500000), (70839 / 1000000), (4543 / 1000000), (34267 / 500000)⟩,
  ⟨81, (34267 / 500000), (17413 / 250000), (1099 / 250000), (8849 / 125000), (2271 / 500000), (17129 / 250000)⟩,
  ⟨82, (17129 / 250000), (3481 / 50000), (4397 / 1000000), (35373 / 500000), (4541 / 1000000), (34249 / 500000)⟩,
  ⟨83, (34249 / 500000), (17397 / 250000), (2199 / 500000), (70699 / 1000000), (4541 / 1000000), (34239 / 500000)⟩,
  ⟨84, (34239 / 500000), (13911 / 200000), (4399 / 1000000), (70653 / 1000000), (227 / 50000), (68459 / 1000000)⟩,
  ⟨85, (68459 / 1000000), (69523 / 1000000), (11 / 2500), (70607 / 1000000), (4539 / 1000000), (1711 / 25000)⟩,
  ⟨86, (1711 / 25000), (17373 / 250000), (11 / 2500), (70563 / 1000000), (2269 / 500000), (68421 / 1000000)⟩,
  ⟨87, (68421 / 1000000), (3473 / 50000), (4401 / 1000000), (35259 / 500000), (4537 / 1000000), (68401 / 1000000)⟩,
  ⟨88, (68401 / 1000000), (17357 / 250000), (4401 / 1000000), (35237 / 500000), (567 / 125000), (34191 / 500000)⟩,
  ⟨89, (34191 / 500000), (69397 / 1000000), (2201 / 500000), (70431 / 1000000), (907 / 200000), (68363 / 1000000)⟩,
  ⟨90, (68363 / 1000000), (34683 / 500000), (4403 / 1000000), (17597 / 250000), (2267 / 500000), (68343 / 1000000)⟩,
  ⟨91, (68343 / 1000000), (13867 / 200000), (4403 / 1000000), (14069 / 200000), (4533 / 1000000), (68323 / 1000000)⟩,
  ⟨92, (68323 / 1000000), (8663 / 125000), (4403 / 1000000), (35151 / 500000), (1133 / 250000), (68303 / 1000000)⟩,
  ⟨93, (68303 / 1000000), (69273 / 1000000), (4403 / 1000000), (3513 / 50000), (453 / 100000), (68283 / 1000000)⟩,
  ⟨94, (68283 / 1000000), (69243 / 1000000), (4403 / 1000000), (70219 / 1000000), (4529 / 1000000), (68263 / 1000000)⟩,
  ⟨95, (68263 / 1000000), (17303 / 250000), (4403 / 1000000), (70177 / 1000000), (283 / 62500), (34121 / 500000)⟩,
  ⟨96, (34121 / 500000), (69181 / 1000000), (4403 / 1000000), (8767 / 125000), (2263 / 500000), (34111 / 500000)⟩,
  ⟨97, (34111 / 500000), (69151 / 1000000), (4403 / 1000000), (4381 / 62500), (181 / 40000), (34101 / 500000)⟩,
  ⟨98, (34101 / 500000), (69121 / 1000000), (4403 / 1000000), (14011 / 200000), (1131 / 250000), (68181 / 1000000)⟩,
  ⟨99, (68181 / 1000000), (6909 / 100000), (4403 / 1000000), (14003 / 200000), (2261 / 500000), (213 / 3125)⟩,
  ⟨100, (213 / 3125), (3453 / 50000), (2201 / 500000), (2799 / 40000), (4521 / 1000000), (68139 / 1000000)⟩,
  ⟨101, (68139 / 1000000), (6903 / 100000), (2201 / 500000), (13987 / 200000), (4519 / 1000000), (34059 / 500000)⟩,
  ⟨102, (34059 / 500000), (69 / 1000), (4401 / 1000000), (8737 / 125000), (4517 / 1000000), (68097 / 1000000)⟩,
  ⟨103, (68097 / 1000000), (6897 / 100000), (4401 / 1000000), (69857 / 1000000), (1129 / 250000), (17019 / 250000)⟩,
  ⟨104, (17019 / 250000), (68941 / 1000000), (11 / 2500), (69819 / 1000000), (2257 / 500000), (13611 / 200000)⟩
]
private def bar_L8_1268 : CertBarrier :=
  ⟨105, (13611 / 200000), (68911 / 1000000), (11 / 2500), (3489 / 50000), (141 / 31250), (1 / 200000)⟩
private lemma cert_L8_1268_ok : checkFullCert 8 (1268 / 10000) (67907 / 1000000) steps_L8_1268 bar_L8_1268 = true := by decide +kernel

/-- **3D One-Box Criterion at `L = 8` (slab version):** `D_slab(8) ≤ 1268/10000` implies
uniform positive mass gap `≥ 1/200000` in every box `s ≥ 8`. -/
theorem one_box_3d_L8_1268 (B : BoxSystem3D) (hD : B.D_slab 8 ≤ (1268 / 10000 : ℝ)) :
    B.HasUniformMassGap 8 (1 / 200000 : ℝ) := by
  have h := checkFullCert_sound B cert_L8_1268_ok (by push_cast; exact hD)
  simpa [bar_L8_1268] using h

/-- **3D One-Box Criterion at `L = 8` (cube-only version, C187):** `Δ_cube(8) ≤ 1268/10000`
implies uniform positive mass gap `≥ 1/200000` in every box `s ≥ 8`. -/
theorem cube_one_box_3d_L8_1268 (B : BoxSystem3D) (hCube : B.Delta_cube 8 ≤ (1268 / 10000 : ℝ)) :
    B.HasUniformMassGap 8 (1 / 200000 : ℝ) := by
  have h := checkFullCert_cube_sound B cert_L8_1268_ok (by push_cast; exact hCube)
  simpa [bar_L8_1268] using h

private def steps_L16 : List CertStep := [
  ⟨16, (34299 / 500000), (74181 / 1000000), (1683 / 500000), (80327 / 1000000), (159 / 40000), (13723 / 200000)⟩,
  ⟨17, (13723 / 200000), (18469 / 250000), (687 / 200000), (79637 / 1000000), (251 / 62500), (4289 / 62500)⟩,
  ⟨18, (4289 / 62500), (36799 / 500000), (437 / 125000), (39509 / 500000), (4053 / 1000000), (34313 / 500000)⟩,
  ⟨19, (34313 / 500000), (36671 / 500000), (111 / 31250), (78459 / 1000000), (817 / 200000), (68623 / 1000000)⟩,
  ⟨20, (68623 / 1000000), (36553 / 500000), (1801 / 500000), (77951 / 1000000), (2057 / 500000), (13723 / 200000)⟩,
  ⟨21, (13723 / 200000), (72887 / 1000000), (3647 / 1000000), (77487 / 1000000), (4139 / 1000000), (34301 / 500000)⟩,
  ⟨22, (34301 / 500000), (72681 / 1000000), (461 / 125000), (77059 / 1000000), (2081 / 500000), (13717 / 200000)⟩,
  ⟨23, (13717 / 200000), (9061 / 125000), (1863 / 500000), (9583 / 125000), (2091 / 500000), (17141 / 250000)⟩,
  ⟨24, (17141 / 250000), (4519 / 62500), (47 / 12500), (9537 / 125000), (21 / 5000), (3427 / 50000)⟩,
  ⟨25, (3427 / 50000), (72131 / 1000000), (3791 / 1000000), (37977 / 500000), (843 / 200000), (68513 / 1000000)⟩,
  ⟨26, (68513 / 1000000), (35983 / 500000), (3819 / 1000000), (75633 / 1000000), (423 / 100000), (17121 / 250000)⟩,
  ⟨27, (17121 / 250000), (1122 / 15625), (769 / 200000), (75331 / 1000000), (2121 / 500000), (17113 / 250000)⟩,
  ⟨28, (17113 / 250000), (35829 / 500000), (967 / 250000), (9381 / 125000), (4253 / 1000000), (68419 / 1000000)⟩,
  ⟨29, (68419 / 1000000), (71513 / 1000000), (389 / 100000), (74779 / 1000000), (4263 / 1000000), (68383 / 1000000)⟩,
  ⟨30, (68383 / 1000000), (71373 / 1000000), (391 / 100000), (74523 / 1000000), (267 / 62500), (8543 / 125000)⟩,
  ⟨31, (8543 / 125000), (17809 / 250000), (491 / 125000), (74279 / 1000000), (4279 / 1000000), (4269 / 62500)⟩,
  ⟨32, (4269 / 62500), (14221 / 200000), (493 / 125000), (74047 / 1000000), (857 / 200000), (68263 / 1000000)⟩,
  ⟨33, (68263 / 1000000), (35489 / 500000), (99 / 25000), (2953 / 40000), (4291 / 1000000), (3411 / 50000)⟩,
  ⟨34, (3411 / 50000), (70853 / 1000000), (1987 / 500000), (73611 / 1000000), (537 / 125000), (34087 / 500000)⟩,
  ⟨35, (34087 / 500000), (70731 / 1000000), (1993 / 500000), (14681 / 200000), (43 / 10000), (68127 / 1000000)⟩,
  ⟨36, (68127 / 1000000), (17653 / 250000), (3997 / 1000000), (73207 / 1000000), (4303 / 1000000), (68079 / 1000000)⟩,
  ⟨37, (68079 / 1000000), (14099 / 200000), (501 / 125000), (9127 / 125000), (861 / 200000), (6803 / 100000)⟩,
  ⟨38, (6803 / 100000), (70381 / 1000000), (4017 / 1000000), (72831 / 1000000), (4307 / 1000000), (3399 / 50000)⟩,
  ⟨39, (3399 / 50000), (70269 / 1000000), (2013 / 500000), (18163 / 250000), (4309 / 1000000), (8491 / 125000)⟩,
  ⟨40, (8491 / 125000), (35079 / 500000), (4033 / 1000000), (36239 / 500000), (4309 / 1000000), (16969 / 250000)⟩,
  ⟨41, (16969 / 250000), (1401 / 20000), (101 / 25000), (72309 / 1000000), (431 / 100000), (33911 / 500000)⟩,
  ⟨42, (33911 / 500000), (69943 / 1000000), (2023 / 500000), (14429 / 200000), (4309 / 1000000), (8471 / 125000)⟩,
  ⟨43, (8471 / 125000), (69837 / 1000000), (1013 / 250000), (4499 / 62500), (4309 / 1000000), (1058 / 15625)⟩,
  ⟨44, (1058 / 15625), (69733 / 1000000), (507 / 125000), (71827 / 1000000), (1077 / 250000), (13531 / 200000)⟩,
  ⟨45, (13531 / 200000), (69629 / 1000000), (203 / 50000), (35837 / 500000), (2153 / 500000), (67597 / 1000000)⟩,
  ⟨46, (67597 / 1000000), (34763 / 500000), (127 / 31250), (71523 / 1000000), (269 / 62500), (33769 / 500000)⟩,
  ⟨47, (33769 / 500000), (2777 / 40000), (4067 / 1000000), (4461 / 62500), (2151 / 500000), (33739 / 500000)⟩,
  ⟨48, (33739 / 500000), (17331 / 250000), (4069 / 1000000), (71231 / 1000000), (43 / 10000), (67417 / 1000000)⟩,
  ⟨49, (67417 / 1000000), (69223 / 1000000), (4071 / 1000000), (71089 / 1000000), (537 / 125000), (13471 / 200000)⟩,
  ⟨50, (13471 / 200000), (17281 / 250000), (509 / 125000), (70949 / 1000000), (4293 / 1000000), (67293 / 1000000)⟩,
  ⟨51, (67293 / 1000000), (2761 / 40000), (4073 / 1000000), (70811 / 1000000), (429 / 100000), (67229 / 1000000)⟩,
  ⟨52, (67229 / 1000000), (34463 / 500000), (4073 / 1000000), (2827 / 40000), (2143 / 500000), (16791 / 250000)⟩,
  ⟨53, (16791 / 250000), (17207 / 250000), (4073 / 1000000), (70541 / 1000000), (2141 / 500000), (67099 / 1000000)⟩,
  ⟨54, (67099 / 1000000), (6873 / 100000), (4073 / 1000000), (70409 / 1000000), (4277 / 1000000), (67033 / 1000000)⟩,
  ⟨55, (67033 / 1000000), (68633 / 1000000), (509 / 125000), (70279 / 1000000), (4273 / 1000000), (66967 / 1000000)⟩,
  ⟨56, (66967 / 1000000), (8567 / 125000), (4071 / 1000000), (1403 / 20000), (1067 / 250000), (669 / 10000)⟩,
  ⟨57, (669 / 10000), (1711 / 25000), (407 / 100000), (70023 / 1000000), (4263 / 1000000), (4177 / 62500)⟩,
  ⟨58, (4177 / 62500), (8543 / 125000), (1017 / 250000), (69897 / 1000000), (2129 / 500000), (66763 / 1000000)⟩
]
private def bar_L16 : CertBarrier :=
  ⟨59, (66763 / 1000000), (68247 / 1000000), (2033 / 500000), (69771 / 1000000), (1063 / 250000), (1 / 1000000)⟩
private lemma cert_L16_ok : checkFullCert 16 (128 / 1000) (34299 / 500000) steps_L16 bar_L16 = true := by decide +kernel

/-- **3D One-Box Criterion at `L = 16` (slab version):** `D_slab(16) ≤ 128/1000` implies
uniform positive mass gap `≥ 1/1000000` in every box `s ≥ 16`. -/
theorem one_box_3d_L16 (B : BoxSystem3D) (hD : B.D_slab 16 ≤ (128 / 1000 : ℝ)) :
    B.HasUniformMassGap 16 (1 / 1000000 : ℝ) := by
  have h := checkFullCert_sound B cert_L16_ok (by push_cast; exact hD)
  simpa [bar_L16] using h

/-- **3D One-Box Criterion at `L = 16` (cube-only version, C187):** `Δ_cube(16) ≤ 128/1000`
implies uniform positive mass gap `≥ 1/1000000` in every box `s ≥ 16`. -/
theorem cube_one_box_3d_L16 (B : BoxSystem3D) (hCube : B.Delta_cube 16 ≤ (128 / 1000 : ℝ)) :
    B.HasUniformMassGap 16 (1 / 1000000 : ℝ) := by
  have h := checkFullCert_cube_sound B cert_L16_ok (by push_cast; exact hCube)
  simpa [bar_L16] using h

private def steps_L64 : List CertStep := [
]
private def bar_L64 : CertBarrier :=
  ⟨64, (209 / 3125), (3413 / 50000), (411 / 100000), (6967 / 100000), (107 / 25000), (21 / 500000)⟩
private lemma cert_L64_ok : checkFullCert 64 (125 / 1000) (209 / 3125) steps_L64 bar_L64 = true := by decide +kernel

/-- **3D One-Box Criterion at `L = 64` (slab version):** `D_slab(64) ≤ 125/1000` implies
uniform positive mass gap `≥ 21/500000` in every box `s ≥ 64`. -/
theorem one_box_3d_L64 (B : BoxSystem3D) (hD : B.D_slab 64 ≤ (125 / 1000 : ℝ)) :
    B.HasUniformMassGap 64 (21 / 500000 : ℝ) := by
  have h := checkFullCert_sound B cert_L64_ok (by push_cast; exact hD)
  simpa [bar_L64] using h

/-- **3D One-Box Criterion at `L = 64` (cube-only version, C187):** `Δ_cube(64) ≤ 125/1000`
implies uniform positive mass gap `≥ 21/500000` in every box `s ≥ 64`. -/
theorem cube_one_box_3d_L64 (B : BoxSystem3D) (hCube : B.Delta_cube 64 ≤ (125 / 1000 : ℝ)) :
    B.HasUniformMassGap 64 (21 / 500000 : ℝ) := by
  have h := checkFullCert_cube_sound B cert_L64_ok (by push_cast; exact hCube)
  simpa [bar_L64] using h

private def steps_L256 : List CertStep := [
]
private def bar_L256 : CertBarrier :=
  ⟨256, (3453 / 50000), (69419 / 1000000), (467 / 100000), (3489 / 50000), (4719 / 1000000), (3 / 1000000)⟩
private lemma cert_L256_ok : checkFullCert 256 (1288 / 10000) (3453 / 50000) steps_L256 bar_L256 = true := by decide +kernel

/-- **3D One-Box Criterion at `L = 256` (slab version):** `D_slab(256) ≤ 1288/10000` implies
uniform positive mass gap `≥ 3/1000000` in every box `s ≥ 256`. -/
theorem one_box_3d_L256 (B : BoxSystem3D) (hD : B.D_slab 256 ≤ (1288 / 10000 : ℝ)) :
    B.HasUniformMassGap 256 (3 / 1000000 : ℝ) := by
  have h := checkFullCert_sound B cert_L256_ok (by push_cast; exact hD)
  simpa [bar_L256] using h

/-- **3D One-Box Criterion at `L = 256` (cube-only version, C187):** `Δ_cube(256) ≤ 1288/10000`
implies uniform positive mass gap `≥ 3/1000000` in every box `s ≥ 256`. -/
theorem cube_one_box_3d_L256 (B : BoxSystem3D) (hCube : B.Delta_cube 256 ≤ (1288 / 10000 : ℝ)) :
    B.HasUniformMassGap 256 (3 / 1000000 : ℝ) := by
  have h := checkFullCert_cube_sound B cert_L256_ok (by push_cast; exact hCube)
  simpa [bar_L256] using h

/-! ## Section 7: Concrete Infinite-Dimensional Trace-Class `BoxSystem3D` Witnesses

Proves non-vacuity of the trace-class `BoxSystem3D` axioms AND of the certified
`one_box_3d_L2` / `cube_one_box_3d_L2` theorems via TWO explicit infinite-dimensional
models, each having infinitely many strictly positive eigenvalues:

1. **Geometric-series 3D box system (`geomBoxSystem3D`):**
   `Z(a, b, c) = ∑' n : ℕ, q^(n a b c) = (1 - q^(a b c))⁻¹` for any `q ∈ (0, 1)`.
   At `q = 1/2`, it satisfies `Δ_cube(2) ≤ 111/1000` and therefore `HasUniformMassGap 2 (11/200000)`.
2. **Exact `SU(2)` Casimir heat-kernel 3D box system (`su2CasimirBoxSystem3D`):**
   `Z(a, b, c) = ∑' n : ℕ, exp(-α n(n+2) a b c)` for any `α > 0`, matching the exact
   Migdal-Witten 2D `SU(2)` torus heat-kernel spectrum (`χ(T²) = 0`, Casimir `j(j+1) = n(n+2)/4`)
   lifted symmetrically to 3D via volume `a b c`.
   At `α = 1`, it satisfies `Δ_cube(2) ≤ 111/1000` and therefore `HasUniformMassGap 2 (11/200000)`.
-/

/-- Infinite-dimensional geometric trace-class spectrum `λ_n = r^n` (`0 < r < 1`). -/
noncomputable def geomSpectrum (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : TraceClassSpectrum where
  lam n := r ^ n
  nonneg n := pow_nonneg hr0.le n
  summable_one := summable_geometric_of_lt_one hr0.le hr1
  exists_pos := ⟨0, by simp⟩

lemma geomSpectrum_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    0 < (geomSpectrum r hr0 hr1).lam n :=
  pow_pos hr0 n

/-- Witness 1: Infinite-dimensional geometric-series 3D reflection-positive box system
`Z(a, b, c) = ∑' n : ℕ, (q^(a b c))^n = (1 - q^(a b c))⁻¹` for any `q ∈ (0, 1)`. -/
noncomputable def geomBoxSystem3D (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : BoxSystem3D where
  Z a b c := ∑' n : ℕ, (q ^ (a * b * c)) ^ n
  symm12 a b c _ _ _ := by
    have h : a * b * c = b * a * c := by ring
    rw [h]
  symm13 a b c _ _ _ := by
    have h : a * b * c = c * b * a := by ring
    rw [h]
  transfer b c hb hc := by
    have hbc : 0 < b * c := Nat.mul_pos hb hc
    have hr0 : 0 < q ^ (b * c) := pow_pos hq0 _
    have hr1 : q ^ (b * c) < 1 := pow_lt_one₀ hq0.le hq1 hbc.ne'
    refine ⟨geomSpectrum (q ^ (b * c)) hr0 hr1, fun a _ => ?_⟩
    unfold geomSpectrum TraceClassSpectrum.Z
    dsimp only
    congr 1
    funext n
    rw [Real.rpow_natCast, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring

lemma geomBoxSystem3D_Z_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (geomBoxSystem3D q hq0 hq1).Z a b c = (1 - q ^ (a * b * c))⁻¹ := by
  unfold geomBoxSystem3D
  dsimp only
  have habc : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  exact tsum_geometric_of_lt_one (pow_nonneg hq0.le _) (pow_lt_one₀ hq0.le hq1 habc.ne')

lemma one_le_geomBoxSystem3D_Z {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    1 ≤ (geomBoxSystem3D q hq0 hq1).Z a b c := by
  rw [geomBoxSystem3D_Z_eq hq0 hq1 ha hb hc]
  have habc : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hp0 : 0 ≤ q ^ (a * b * c) := pow_nonneg hq0.le _
  have hp1 : q ^ (a * b * c) < 1 := pow_lt_one₀ hq0.le hq1 habc.ne'
  exact (one_le_inv₀ (by linarith)).mpr (by linarith)

/-- Witness 1 satisfies the `L = 2` cube-only threshold `Δ_cube(2) ≤ 111/1000` at `q = 1/2`. -/
theorem witness_geom_delta_cube_L2 :
    (geomBoxSystem3D (1 / 2) (by norm_num) (by norm_num)).Delta_cube 2 ≤ (111 / 1000 : ℝ) := by
  unfold BoxSystem3D.Delta_cube
  have hZ2 : (geomBoxSystem3D (1 / 2) (by norm_num) (by norm_num)).Z 2 2 2 = 256 / 255 := by
    rw [geomBoxSystem3D_Z_eq (by norm_num) (by norm_num) (by omega) (by omega) (by omega)]
    norm_num
  have hZ4_ge1 : (1 : ℝ) ≤ (geomBoxSystem3D (1 / 2) (by norm_num) (by norm_num)).Z (2 * 2) (2 * 2) (2 * 2) :=
    one_le_geomBoxSystem3D_Z (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rw [hZ2]
  have hlog2 : Real.log (256 / 255 : ℝ) ≤ 1 / 255 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256 / 255)]
  have hlog4 : 0 ≤ Real.log ((geomBoxSystem3D (1 / 2) (by norm_num) (by norm_num)).Z (2 * 2) (2 * 2) (2 * 2)) :=
    Real.log_nonneg hZ4_ge1
  linarith

/-- Concrete end-to-end instantiation of `cube_one_box_3d_L2` on the infinite-dimensional
geometric 3D box system at `q = 1/2`. -/
theorem witness_geom_hasUniformMassGap :
    (geomBoxSystem3D (1 / 2) (by norm_num) (by norm_num)).HasUniformMassGap 2 (11 / 200000 : ℝ) :=
  cube_one_box_3d_L2 _ witness_geom_delta_cube_L2

/-- Infinite-dimensional `SU(2)` Casimir heat-kernel trace-class spectrum
`λ_n = exp(-β n(n+2))` (`β > 0`). -/
noncomputable def su2CasimirSpectrum (β : ℝ) (hβ : 0 < β) : TraceClassSpectrum where
  lam n := Real.exp (-β * ((n * (n + 2) : ℕ) : ℝ))
  nonneg n := (Real.exp_pos _).le
  summable_one := by
    have hr0 : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
    have hr1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hle : (n : ℝ) ≤ ((n * (n + 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right n (by omega : 0 < n + 2)
    nlinarith
  exists_pos := ⟨0, by simp⟩

lemma su2CasimirSpectrum_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    0 < (su2CasimirSpectrum β hβ).lam n :=
  Real.exp_pos _

/-- Witness 2: Infinite-dimensional exact `SU(2)` Casimir heat-kernel 3D box system
`Z(a, b, c) = ∑' n : ℕ, exp(-α n(n+2) a b c)` (`α > 0`), matching the exact Migdal-Witten
2D `SU(2)` torus heat-kernel spectrum lifted symmetrically to 3D via volume `a b c`. -/
noncomputable def su2CasimirBoxSystem3D (α : ℝ) (hα : 0 < α) : BoxSystem3D where
  Z a b c := ∑' n : ℕ, Real.exp (-α * ((n * (n + 2) : ℕ) : ℝ) * ((a * b * c : ℕ) : ℝ))
  symm12 a b c _ _ _ := by
    have h : a * b * c = b * a * c := by ring
    rw [h]
  symm13 a b c _ _ _ := by
    have h : a * b * c = c * b * a := by ring
    rw [h]
  transfer b c hb hc := by
    have hbc_pos : (0 : ℝ) < ((b * c : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hb hc
    have hβ : 0 < α * ((b * c : ℕ) : ℝ) := mul_pos hα hbc_pos
    refine ⟨su2CasimirSpectrum (α * ((b * c : ℕ) : ℝ)) hβ, fun a _ => ?_⟩
    unfold su2CasimirSpectrum TraceClassSpectrum.Z
    dsimp only
    congr 1
    funext n
    rw [← Real.exp_mul]
    congr 1
    push_cast
    ring

/-- Witness 2 satisfies the `L = 2` cube-only threshold `Δ_cube(2) ≤ 111/1000` at `α = 1`. -/
theorem witness_su2_casimir_delta_cube_L2 :
    (su2CasimirBoxSystem3D 1 zero_lt_one).Delta_cube 2 ≤ (111 / 1000 : ℝ) := by
  unfold BoxSystem3D.Delta_cube
  set z2 : ℝ := (su2CasimirBoxSystem3D 1 zero_lt_one).Z 2 2 2
  set z4 : ℝ := (su2CasimirBoxSystem3D 1 zero_lt_one).Z (2 * 2) (2 * 2) (2 * 2)
  have hexp_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) he
  have hexp8_le : Real.exp (-8 : ℝ) ≤ (1 / 2 : ℝ) ^ 8 := by
    have h8 : Real.exp (-8 : ℝ) = Real.exp (-1 : ℝ) ^ 8 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h8]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_lt_half.le 8
  have hZ2_le : z2 ≤ 256 / 255 := by
    dsimp only [z2, su2CasimirBoxSystem3D]
    have hsum_geom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ 8) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hpt : ∀ n : ℕ,
        Real.exp (-1 * ((n * (n + 2) : ℕ) : ℝ) * ((2 * 2 * 2 : ℕ) : ℝ)) ≤
          ((1 / 2 : ℝ) ^ 8) ^ n := by
      intro n
      have h1 : Real.exp (-1 * ((n * (n + 2) : ℕ) : ℝ) * ((2 * 2 * 2 : ℕ) : ℝ)) ≤
          Real.exp (-8 : ℝ) ^ n := by
        rw [← Real.exp_natCast_mul]
        apply Real.exp_le_exp.mpr
        have hle : (n : ℝ) ≤ ((n * (n + 2) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_right n (by omega : 0 < n + 2)
        have h8 : ((2 * 2 * 2 : ℕ) : ℝ) = 8 := by norm_num
        rw [h8]
        nlinarith
      exact le_trans h1 (pow_le_pow_left₀ (Real.exp_pos _).le hexp8_le n)
    have hsum_lhs : Summable (fun n : ℕ =>
        Real.exp (-1 * ((n * (n + 2) : ℕ) : ℝ) * ((2 * 2 * 2 : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hpt hsum_geom
    have htsum_le :
        (∑' n : ℕ, Real.exp (-1 * ((n * (n + 2) : ℕ) : ℝ) * ((2 * 2 * 2 : ℕ) : ℝ))) ≤
          ∑' n : ℕ, ((1 / 2 : ℝ) ^ 8) ^ n :=
      hsum_lhs.tsum_le_tsum hpt hsum_geom
    have hgeom_val : ∑' n : ℕ, ((1 / 2 : ℝ) ^ 8) ^ n = 256 / 255 := by
      rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    linarith
  have hZ2_pos : 0 < z2 :=
    (su2CasimirBoxSystem3D 1 zero_lt_one).Z_pos (by omega) (by omega) (by omega)
  have hZ4_ge1 : (1 : ℝ) ≤ z4 := by
    dsimp only [z4, su2CasimirBoxSystem3D]
    have hsum4 : Summable (fun n : ℕ =>
        Real.exp (-1 * ((n * (n + 2) : ℕ) : ℝ) * ((2 * 2 * (2 * 2) * (2 * 2) : ℕ) : ℝ))) := by
      have hspec := (su2CasimirSpectrum (1 * ((2 * 2 * (2 * 2) * (2 * 2) : ℕ) : ℝ)) (by norm_num)).summable_one
      refine hspec.congr fun n => ?_
      dsimp only [su2CasimirSpectrum]
      congr 1
      ring
    have h0 := hsum4.le_tsum (0 : ℕ) (fun n _ => (Real.exp_pos _).le)
    simpa using h0
  have hlog2 : Real.log z2 ≤ 1 / 255 := by
    calc Real.log z2 ≤ Real.log (256 / 255 : ℝ) := Real.log_le_log hZ2_pos hZ2_le
      _ ≤ 1 / 255 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256 / 255)]
  have hlog4 : 0 ≤ Real.log z4 := Real.log_nonneg hZ4_ge1
  linarith

/-- Concrete end-to-end instantiation of `cube_one_box_3d_L2` on the infinite-dimensional
`SU(2)` Casimir heat-kernel 3D box system at `α = 1`. -/
theorem witness_su2_casimir_hasUniformMassGap :
    (su2CasimirBoxSystem3D 1 zero_lt_one).HasUniformMassGap 2 (11 / 200000 : ℝ) :=
  cube_one_box_3d_L2 _ witness_su2_casimir_delta_cube_L2

/-! ## Section 8: Rectangular `(2 s₁) × (2 s₂)` & Fixed-Axis `L × (2 s)` Uniform Mass Gap

Closes §14 Weak Point (b): iterates the strictly tighter 1-axis stretch
`(s, 2s, c) ↦ (s + 1, 2(s + 1), c)` (holding axis 3 fixed at arbitrary `c ≥ 1`)
which maps `r ↦ (U_u(r))^u ≤ (U_u(U_u(r)))^u`, reusing the exact same machine-checked
`steps_L4` / `bar_L4` invariant verbatim for:
1. Every rectangular cross-section `(2 s₁) × (2 s₂)` with `s₁, s₂ ≥ 4`, and
2. Every `4 × (2 s)` cross-section with `s ≥ 4` (starting from `D_1(4, 8, 4) ≤ 61/1000`). -/

namespace TraceClassSpectrum

variable (S : TraceClassSpectrum)

/-- If `D_T(t) ≤ φ(r)` with `0 ≤ r < 1` and `t ≥ 1`, then the full excited spectral sum
satisfies `A_t = ∑'_{j ≠ top} (λ_j / λ_top)^t ≤ r`. -/
theorem excitedSum_le_of_defect_le_phi {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hD : S.defect t ≤ phi r) :
    S.excitedSum t ≤ r := by
  have hD_lt : S.defect t < Real.log 2 := lt_of_le_of_lt hD (phi_lt_log_two hr0 hr1)
  have hA := (S.excitedSum_le_effRatio ht hD_lt).1
  have hr_le : S.effRatio t ≤ r := by
    unfold effRatio
    rw [← phiInv_phi hr0 hr1]
    exact strictMonoOn_phiInv.monotoneOn
      ⟨S.defect_nonneg ht, hD_lt⟩ ⟨phi_nonneg hr0 hr1.le, phi_lt_log_two hr0 hr1⟩ hD
  exact le_trans hA hr_le

/-- If `D_T(n) ≤ φ(r)` for an integer `n ≥ 1` and `0 ≤ r < 1`, then every excited normalized
eigenvalue satisfies `(λ_j / λ_top)^n ≤ r`. -/
theorem normEig_pow_le_of_defect_le_phi {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hD : S.defect (n : ℝ) ≤ phi r) (j : ℕ) (hj : j ≠ S.topIdx) :
    S.normEig j ^ n ≤ r := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsingle : (if j = S.topIdx then 0 else S.normEig j ^ (n : ℝ)) ≤ S.excitedSum (n : ℝ) :=
    (S.summable_excited hn_ge1).le_tsum j fun k _ => by
      split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (S.normEig_nonneg k) (n : ℝ)]
  simp only [hj, ↓reduceIte, Real.rpow_natCast] at hsingle
  exact le_trans hsingle (S.excitedSum_le_of_defect_le_phi hn_ge1 hr0 hr1 hD)

end TraceClassSpectrum

namespace BoxSystem3D

variable (B : BoxSystem3D)

/-- Axis-1 doubling defect `D_1(a, b, c) = 2 ln Z(a, b, c) − ln Z(2 a, b, c)`. -/
noncomputable def D_1 (a b c : ℕ) : ℝ :=
  2 * Real.log (B.Z a b c) - Real.log (B.Z (2 * a) b c)

/-- Symmetry swapping axes 2 and 3, derived from `symm12` and `symm13`. -/
lemma symm23 (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    B.Z a b c = B.Z a c b := by
  rw [B.symm12 a b c ha hb hc, B.symm13 b a c hb ha hc, B.symm12 c a b hc ha hb]

lemma D_1_symm23 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    B.D_1 a b c = B.D_1 a c b := by
  unfold D_1
  rw [B.symm23 a b c ha hb hc, B.symm23 (2 * a) b c (by omega) hb hc]

lemma D_1_nonneg {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ B.D_1 a b c :=
  B.axis1_defect_nonneg ha hb hc

/-- Uniform mass gap `≥ μ > 0` on every fixed-`c` cross-section `(2 s) × c` (`s ≥ L₀`),
together with exponential decay of both `D_1(s, 2 s, c)` and `S.excitedSum s`. -/
def HasUniformOneAxisMassGap (L₀ c : ℕ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ s : ℕ, L₀ ≤ s →
    B.D_1 s (2 * s) c ≤ phi (Real.exp (-μ * (s : ℝ))) ∧
    ∀ S : TraceClassSpectrum,
      (∀ a : ℕ, 1 ≤ a → B.Z a (2 * s) c = S.Z (a : ℝ)) →
      (∀ j : ℕ, j ≠ S.topIdx → S.normEig j ≤ Real.exp (-μ)) ∧
      S.excitedSum (s : ℝ) ≤ Real.exp (-μ * (s : ℝ))

/-- Uniform mass gap `≥ μ > 0` on EVERY rectangular cross-section `(2 s₁) × (2 s₂)`
(`s₁, s₂ ≥ L₀`, with `s_max = max s₁ s₂`), together with exponential decay of both
`D_1(s_max, 2 s₁, 2 s₂)` and `S.excitedSum s_max`. -/
def HasUniformRectMassGap (L₀ : ℕ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ s₁ s₂ : ℕ, L₀ ≤ s₁ → L₀ ≤ s₂ →
    let sm : ℕ := max s₁ s₂
    B.D_1 sm (2 * s₁) (2 * s₂) ≤ phi (Real.exp (-μ * (sm : ℝ))) ∧
    ∀ S : TraceClassSpectrum,
      (∀ a : ℕ, 1 ≤ a → B.Z a (2 * s₁) (2 * s₂) = S.Z (a : ℝ)) →
      (∀ j : ℕ, j ≠ S.topIdx → S.normEig j ≤ Real.exp (-μ)) ∧
      S.excitedSum (sm : ℝ) ≤ Real.exp (-μ * (sm : ℝ))

/-- Extract both the per-eigenvalue spectral gap `λ_j / λ_top ≤ e^{-μ}` and the full excited
spectral sum bound `S.excitedSum s ≤ e^{-μ s}` from `D_1(s, b, c) ≤ φ(e^{-μ s})`. -/
lemma spectral_bounds_of_D_1_le_phi_exp {s b c : ℕ} (hs : 1 ≤ s) {μ : ℝ} (hμ : 0 < μ)
    (hD : B.D_1 s b c ≤ phi (Real.exp (-μ * (s : ℝ))))
    (S : TraceClassSpectrum) (hS : ∀ a : ℕ, 1 ≤ a → B.Z a b c = S.Z (a : ℝ)) :
    (∀ j : ℕ, j ≠ S.topIdx → S.normEig j ≤ Real.exp (-μ)) ∧
      S.excitedSum (s : ℝ) ≤ Real.exp (-μ * (s : ℝ)) := by
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hexp_pos : 0 < Real.exp (-μ * (s : ℝ)) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-μ * (s : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hSD : S.defect (s : ℝ) ≤ phi (Real.exp (-μ * (s : ℝ))) := by
    unfold TraceClassSpectrum.defect
    rw [← hS s hs]
    have hcast : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
    rw [← hcast, ← hS (2 * s) (by omega)]
    exact hD
  refine ⟨fun j hj => ?_, S.excitedSum_le_of_defect_le_phi hs_ge1 hexp_pos.le hexp_lt1 hSD⟩
  have hgap := (S.spectral_gap_of_defect_le_phi hs_ge1 hexp_pos hexp_lt1 hSD j hj).1
  have hrpow : Real.exp (-μ * (s : ℝ)) ^ (1 / (s : ℝ)) = Real.exp (-μ) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hs_pos.ne']
  rwa [hrpow] at hgap

/-- **3D One-Axis Step (strictly tighter than `two_axis_step_3d`):**
At ANY fixed third dimension `c ≥ 1`, stretching axis 2 (`stretch_axis2`) followed by
`lemma_time` along axis 1 maps `(s, 2 s, c) ↦ (s + 1, 2 (s + 1), c)` with
`r ↦ (U_u(r))^u` (where `u = (s + 1)/s`). -/
theorem one_axis_step_3d {s c : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c) {r : ℝ}
    (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4)
    (hD : B.D_1 s (2 * s) c ≤ phi r)
    (hy1 : stretchY (((s + 1 : ℕ) : ℝ) / (s : ℝ)) r < Real.log 2) :
    let u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
    B.D_1 (s + 1) (2 * (s + 1)) c ≤ phi ((U_step u r) ^ u) := by
  set u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hu : 1 ≤ u := by
    dsimp only [u]; rw [one_le_div hs_pos]; exact_mod_cast Nat.le_succ s
  set r₁ := U_step u r
  have hr1_mem : 0 ≤ r₁ ∧ r₁ < 1 := phiInv_mem_Ico (stretchY_nonneg hu hr0 (by linarith)) hy1
  have h1 : B.D_1 s (2 * (s + 1)) c ≤ phi r₁ := by
    have hraw := B.stretch_axis2 hs hc hr0 hr4 hD
    have hphi : stretchY u r = phi r₁ :=
      (phi_phiInv (stretchY_nonneg hu hr0 (by linarith)) hy1).symm
    unfold D_1
    linarith
  obtain ⟨S, hS⟩ := B.transfer (2 * (s + 1)) c (by omega) hc
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hus_ge1 : (1 : ℝ) ≤ u * (s : ℝ) := by nlinarith
  have hSD : S.defect (s : ℝ) ≤ phi r₁ := by
    unfold TraceClassSpectrum.defect
    rw [← hS s hs]
    have h2s : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
    rw [← h2s, ← hS (2 * s) (by omega)]
    exact h1
  have hSD_lt : S.defect (s : ℝ) < Real.log 2 :=
    lt_of_le_of_lt hSD (phi_lt_log_two hr1_mem.1 hr1_mem.2)
  have hSr_le : S.effRatio (s : ℝ) ≤ r₁ := by
    unfold TraceClassSpectrum.effRatio
    rw [← phiInv_phi hr1_mem.1 hr1_mem.2]
    exact strictMonoOn_phiInv.monotoneOn
      ⟨S.defect_nonneg hs_ge1, hSD_lt⟩
      ⟨phi_nonneg hr1_mem.1 hr1_mem.2.le, phi_lt_log_two hr1_mem.1 hr1_mem.2⟩ hSD
  have hTime := S.lemma_time hs_ge1 hu hSD_lt
  have hSr_nn : 0 ≤ S.effRatio (s : ℝ) := (phiInv_mem_Ico (S.defect_nonneg hs_ge1) hSD_lt).1
  have hpow_le : S.effRatio (s : ℝ) ^ u ≤ r₁ ^ u :=
    Real.rpow_le_rpow hSr_nn hSr_le (by linarith)
  have hr1u_le1 : r₁ ^ u ≤ 1 := Real.rpow_le_one hr1_mem.1 hr1_mem.2.le (by linarith)
  have hD_next : S.defect (u * (s : ℝ)) ≤ phi (r₁ ^ u) := by
    have hphi := phi_phiInv (S.defect_nonneg hus_ge1) hTime.1
    rw [← hphi]
    exact strictMonoOn_phi.monotoneOn
      ⟨(phiInv_mem_Ico (S.defect_nonneg hus_ge1) hTime.1).1,
        (phiInv_mem_Ico (S.defect_nonneg hus_ge1) hTime.1).2.le⟩
      ⟨Real.rpow_nonneg hr1_mem.1 u, hr1u_le1⟩
      (le_trans hTime.2 hpow_le)
  unfold D_1
  have hu_s : u * (s : ℝ) = ((s + 1 : ℕ) : ℝ) := by
    dsimp only [u]; field_simp [hs_pos.ne']
  unfold TraceClassSpectrum.defect at hD_next
  rw [hu_s] at hD_next
  rw [hS (s + 1) (by omega), hS (2 * (s + 1)) (by omega)]
  have hcast2 : ((2 * (s + 1) : ℕ) : ℝ) = 2 * ((s + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast2]
  exact hD_next

/-- The 1-axis step `(U_u(r))^u` is always bounded above by the 2-axis step `(U_u(U_u(r)))^u`,
so every 2-axis certificate (`steps_L4`, `bar_L4`, etc.) applies verbatim to fixed-`c` stretches. -/
theorem one_axis_step_3d_le_two_axis {s c : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c) {r : ℝ}
    (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4)
    (hD : B.D_1 s (2 * s) c ≤ phi r)
    (hy1 : stretchY (((s + 1 : ℕ) : ℝ) / (s : ℝ)) r < Real.log 2)
    (hy2 : stretchY (((s + 1 : ℕ) : ℝ) / (s : ℝ)) (U_step (((s + 1 : ℕ) : ℝ) / (s : ℝ)) r) < Real.log 2) :
    let u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
    B.D_1 (s + 1) (2 * (s + 1)) c ≤ phi ((U_step u (U_step u r)) ^ u) := by
  set u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hu : 1 ≤ u := by
    dsimp only [u]; rw [one_le_div hs_pos]; exact_mod_cast Nat.le_succ s
  have h1 := B.one_axis_step_3d hs hc hr0 hr4 hD hy1
  set r₁ := U_step u r
  set r₂ := U_step u r₁
  have hr1_mem := phiInv_mem_Ico (stretchY_nonneg hu hr0 (by linarith)) hy1
  have hr2_mem := phiInv_mem_Ico (stretchY_nonneg hu hr1_mem.1 hr1_mem.2.le) hy2
  have hr1_le_r2 : r₁ ≤ r₂ := U_step_ge_self hu hr1_mem.1 hr1_mem.2 hy2
  have hpow_le : r₁ ^ u ≤ r₂ ^ u := Real.rpow_le_rpow hr1_mem.1 hr1_le_r2 (by linarith)
  exact le_trans h1 (strictMonoOn_phi.monotoneOn
    ⟨Real.rpow_nonneg hr1_mem.1 u, Real.rpow_le_one hr1_mem.1 hr1_mem.2.le (by linarith)⟩
    ⟨Real.rpow_nonneg hr2_mem.1 u, Real.rpow_le_one hr2_mem.1 hr2_mem.2.le (by linarith)⟩
    hpow_le)

/-- Single inductive step of the analytic Lyapunov barrier along axis 1 + 2 with fixed axis 3 `c`. -/
private lemma lyapunov_step_3d_one_axis {L s c : ℕ} (hL : 1 ≤ L) (hLs : L ≤ s) (hc : 1 ≤ c)
    {R b μ r : ℝ}
    (hR0 : 0 < R) (hR4 : R ≤ 1 / 4) (hb4 : b ≤ 1 / 4) (hμ : 0 < μ) (hC_pos : 0 < barrierC b)
    (hy1 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R < Real.log 2)
    (hy2 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) < Real.log 2)
    (hU2 : U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) ≤ b)
    (hr0 : 0 < r) (hrR : r ≤ R) (hDr : B.D_1 s (2 * s) c ≤ phi r)
    (hbar_r : μ * (s : ℝ) + 2 * barrierC b * (((s + 1 : ℕ) : ℝ) / (s : ℝ)) ≤ -Real.log r) :
    ∃ r_next : ℝ, 0 < r_next ∧ r_next ≤ R ∧ B.D_1 (s + 1) (2 * (s + 1)) c ≤ phi r_next ∧
      μ * ((s + 1 : ℕ) : ℝ) + 2 * barrierC b * (((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        -Real.log r_next := by
  have hs : 1 ≤ s := le_trans hL hLs
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  set u : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℝ)
  set uL : ℝ := ((L + 1 : ℕ) : ℝ) / (L : ℝ)
  have hu : 1 ≤ u := by dsimp only [u]; rw [one_le_div hs_pos]; exact_mod_cast Nat.le_succ s
  have hu_le : u ≤ uL := by
    dsimp only [u, uL]
    rw [div_le_div_iff₀ hs_pos hL_pos]
    push_cast
    have : (L : ℝ) ≤ (s : ℝ) := by exact_mod_cast hLs
    nlinarith
  have huL : 1 ≤ uL := le_trans hu hu_le
  have hr4 : r ≤ 1 / 4 := le_trans hrR hR4
  have hst1_le : stretchY u r ≤ stretchY uL R :=
    le_trans (stretchY_mono_r hu hr0.le hrR (by linarith))
      ((stretchY_strictMono_v hR0 (by linarith)).monotoneOn hu huL hu_le)
  have hy1_s : stretchY u r < Real.log 2 := lt_of_le_of_lt hst1_le hy1
  set r₁ := U_step u r
  set R₁ := U_step uL R
  have hr1_le_R1 : r₁ ≤ R₁ :=
    strictMonoOn_phiInv.monotoneOn
      ⟨stretchY_nonneg hu hr0.le (by linarith), hy1_s⟩
      ⟨stretchY_nonneg huL hR0.le (by linarith), hy1⟩ hst1_le
  have hR1_pos : 0 < R₁ := lt_of_lt_of_le hR0 (U_step_ge_self huL hR0.le (by linarith) hy1)
  have hR1_lt1 : R₁ < 1 := (phiInv_mem_Ico (stretchY_nonneg huL hR0.le (by linarith)) hy1).2
  have hR1_le_b : R₁ ≤ b := le_trans (U_step_ge_self huL hR1_pos.le hR1_lt1 hy2) hU2
  have hr1_pos : 0 < r₁ := lt_of_lt_of_le hr0 (U_step_ge_self hu hr0.le (by linarith) hy1_s)
  have hr1_le_b : r₁ ≤ b := le_trans hr1_le_R1 hR1_le_b
  have hr1_le_4 : r₁ ≤ 1 / 4 := le_trans hr1_le_b hb4
  have hst2_le : stretchY u r₁ ≤ stretchY uL R₁ :=
    le_trans (stretchY_mono_r hu hr1_pos.le hr1_le_R1 hR1_lt1.le)
      ((stretchY_strictMono_v hR1_pos hR1_lt1).monotoneOn hu huL hu_le)
  have hy2_s : stretchY u r₁ < Real.log 2 := lt_of_le_of_lt hst2_le hy2
  set r₂ := U_step u r₁
  have hr2_le_b : r₂ ≤ b := le_trans
    (strictMonoOn_phiInv.monotoneOn
      ⟨stretchY_nonneg hu hr1_pos.le (by linarith), hy2_s⟩
      ⟨stretchY_nonneg huL hR1_pos.le hR1_lt1.le, hy2⟩ hst2_le) hU2
  have hr2_pos : 0 < r₂ := lt_of_lt_of_le hr1_pos (U_step_ge_self hu hr1_pos.le (by linarith) hy2_s)
  have hstep := B.one_axis_step_3d_le_two_axis hs hc hr0.le hr4 hDr hy1_s hy2_s
  set r_next := r₂ ^ u
  have hr_next_pos : 0 < r_next := Real.rpow_pos_of_pos hr2_pos u
  have hlog1 := log_U_step_le_barrierC hr0 hr4 hu hy1_s hr1_le_b hb4
  have hlog2 := log_U_step_le_barrierC hr1_pos hr1_le_4 hu hy2_s hr2_le_b hb4
  have hlog_next : u * (-Real.log r - 2 * (u - 1) * barrierC b) ≤ -Real.log r_next := by
    have hln : Real.log r_next = u * Real.log r₂ := Real.log_rpow hr2_pos u
    rw [hln]
    nlinarith [hu, hlog1, hlog2]
  have hcancel :
      u * (μ * (s : ℝ) + 2 * barrierC b * u - 2 * (u - 1) * barrierC b) =
      μ * ((s + 1 : ℕ) : ℝ) + 2 * barrierC b * u := by
    have hus : u * (s : ℝ) = ((s + 1 : ℕ) : ℝ) := by dsimp only [u]; field_simp [hs_pos.ne']
    calc u * (μ * (s : ℝ) + 2 * barrierC b * u - 2 * (u - 1) * barrierC b)
        = μ * (u * (s : ℝ)) + 2 * barrierC b * u := by ring
      _ = _ := by rw [hus]
  have hu_dec : ((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ u := by
    dsimp only [u]
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hs1_pos hs_pos]
    push_cast
    nlinarith
  have hbar_next :
      μ * ((s + 1 : ℕ) : ℝ) + 2 * barrierC b * (((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        -Real.log r_next := by
    have h1 : u * (μ * (s : ℝ) + 2 * barrierC b * u - 2 * (u - 1) * barrierC b) ≤
        u * (-Real.log r - 2 * (u - 1) * barrierC b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 := le_trans h1 hlog_next
    rw [hcancel] at h2
    nlinarith [hC_pos, hu_dec]
  have hr_next_le_R : r_next ≤ R := by
    have h2 : u * (-Real.log r - 2 * (u - 1) * barrierC b) - (-Real.log r) =
        (u - 1) * (-Real.log r - 2 * u * barrierC b) := by ring
    have h3 : 0 ≤ (u - 1) * (-Real.log r - 2 * u * barrierC b) :=
      mul_nonneg (by linarith) (by nlinarith [hbar_r, hμ, hs_pos])
    have hlog_le : Real.log r_next ≤ Real.log r := by linarith
    exact le_trans ((Real.log_le_log_iff hr_next_pos hr0).mp hlog_le) hrR
  exact ⟨r_next, hr_next_pos, hr_next_le_R, hstep, hbar_next⟩

/-- Analytic Lyapunov barrier induction along a single transverse axis (holding `c ≥ 1` fixed),
starting from any `s₀ ≥ L` satisfying the barrier invariant. -/
private lemma lyapunov_barrier_induction_3d_one_axis_from {L s₀ c : ℕ}
    (hL : 1 ≤ L) (hLs₀ : L ≤ s₀) (hc : 1 ≤ c) {R b μ r₀ : ℝ}
    (hR0 : 0 < R) (hR4 : R ≤ 1 / 4) (hb4 : b ≤ 1 / 4) (hμ : 0 < μ) (hC_pos : 0 < barrierC b)
    (hy1 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R < Real.log 2)
    (hy2 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) < Real.log 2)
    (hU2 : U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) ≤ b)
    (hr₀0 : 0 < r₀) (hr₀R : r₀ ≤ R) (hD0 : B.D_1 s₀ (2 * s₀) c ≤ phi r₀)
    (hbar₀ : μ * (s₀ : ℝ) + 2 * barrierC b * (((s₀ + 1 : ℕ) : ℝ) / (s₀ : ℝ)) ≤ -Real.log r₀) :
    B.HasUniformOneAxisMassGap s₀ c μ := by
  have hind : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ B.D_1 (s₀ + k) (2 * (s₀ + k)) c ≤ phi r ∧
      μ * ((s₀ + k : ℕ) : ℝ) + 2 * barrierC b * (((s₀ + k + 1 : ℕ) : ℝ) / ((s₀ + k : ℕ) : ℝ)) ≤
        -Real.log r := by
    intro k
    induction k with
    | zero =>
      exact ⟨r₀, hr₀0, hr₀R, by simpa using hD0, by simpa using hbar₀⟩
    | succ k ih =>
      obtain ⟨r, hr0, hrR, hDr, hbar_r⟩ := ih
      have hst := B.lyapunov_step_3d_one_axis hL (le_trans hLs₀ (Nat.le_add_right s₀ k)) hc
        hR0 hR4 hb4 hμ hC_pos hy1 hy2 hU2 hr0 hrR hDr hbar_r
      simpa [Nat.add_assoc] using hst
  refine ⟨hμ, fun s hs => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨r, hr0, hrR, hDr, hbar_r⟩ := hind k
  have hr_le_exp : r ≤ Real.exp (-μ * ((s₀ + k : ℕ) : ℝ)) := by
    have hlog : Real.log r ≤ -μ * ((s₀ + k : ℕ) : ℝ) := by
      have hsk_pos : (0 : ℝ) < ((s₀ + k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ s₀ + k by omega)
      have hu_pos : 0 < (((s₀ + k + 1 : ℕ) : ℝ) / ((s₀ + k : ℕ) : ℝ)) := by positivity
      nlinarith [hbar_r, hC_pos]
    rw [← Real.exp_log hr0]
    exact Real.exp_le_exp.mpr hlog
  have hexp_lt1 : Real.exp (-μ * ((s₀ + k : ℕ) : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : (0 : ℝ) < ((s₀ + k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ s₀ + k by omega)
    nlinarith
  have hD_exp : B.D_1 (s₀ + k) (2 * (s₀ + k)) c ≤ phi (Real.exp (-μ * ((s₀ + k : ℕ) : ℝ))) :=
    le_trans hDr (strictMonoOn_phi.monotoneOn ⟨hr0.le, by linarith⟩
      ⟨(Real.exp_pos _).le, hexp_lt1.le⟩ hr_le_exp)
  exact ⟨hD_exp, fun S hS =>
    B.spectral_bounds_of_D_1_le_phi_exp (show 1 ≤ s₀ + k by omega) hμ hD_exp S hS⟩

/-- Analytic Lyapunov barrier induction at fixed third dimension `c ≥ 1`. -/
theorem lyapunov_barrier_induction_3d_one_axis {L c : ℕ} (hL : 1 ≤ L) (hc : 1 ≤ c) {R b μ : ℝ}
    (hR0 : 0 < R) (hR4 : R ≤ 1 / 4) (hb4 : b ≤ 1 / 4) (hμ : 0 < μ)
    (hy1 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R < Real.log 2)
    (hy2 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) < Real.log 2)
    (hU2 : U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) ≤ b)
    (hbar : μ * (L : ℝ) + 2 * barrierC b * (((L + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ -Real.log R)
    (hD0 : B.D_1 L (2 * L) c ≤ phi R) :
    B.HasUniformOneAxisMassGap L c μ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hC_pos : 0 < barrierC b := by
    have huL : 1 ≤ ((L + 1 : ℕ) : ℝ) / (L : ℝ) := by
      rw [one_le_div hL_pos]; exact_mod_cast Nat.le_succ L
    have h1 := U_step_ge_self huL hR0.le (by linarith) hy1
    have hR1_lt1 : U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R < 1 :=
      (phiInv_mem_Ico (stretchY_nonneg huL hR0.le (by linarith)) hy1).2
    have h2 := U_step_ge_self huL (le_trans hR0.le h1) hR1_lt1 hy2
    exact barrierC_pos (lt_of_lt_of_le hR0 (le_trans h1 (le_trans h2 hU2))) hb4
  exact B.lyapunov_barrier_induction_3d_one_axis_from hL le_rfl hc hR0 hR4 hb4 hμ hC_pos
    hy1 hy2 hU2 hR0 le_rfl hD0 hbar

/-- Rectangular extension of the analytic Lyapunov barrier: from `D_slab(L) ≤ φ(R)` with the
same barrier hypotheses, EVERY square starting point `s₂ ≥ L` launches a 1-axis induction
`HasUniformOneAxisMassGap s₂ (2 * s₂) μ`. -/
private lemma lyapunov_barrier_induction_3d_all_squares {L : ℕ} (hL : 1 ≤ L) {R b μ : ℝ}
    (hR0 : 0 < R) (hR4 : R ≤ 1 / 4) (hb4 : b ≤ 1 / 4) (hμ : 0 < μ)
    (hy1 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R < Real.log 2)
    (hy2 : stretchY (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) < Real.log 2)
    (hU2 : U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) (U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R) ≤ b)
    (hbar : μ * (L : ℝ) + 2 * barrierC b * (((L + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ -Real.log R)
    (hD0 : B.D_slab L ≤ phi R) :
    ∀ s₂ : ℕ, L ≤ s₂ → B.HasUniformOneAxisMassGap s₂ (2 * s₂) μ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hC_pos : 0 < barrierC b := by
    have huL : 1 ≤ ((L + 1 : ℕ) : ℝ) / (L : ℝ) := by
      rw [one_le_div hL_pos]; exact_mod_cast Nat.le_succ L
    have h1 := U_step_ge_self huL hR0.le (by linarith) hy1
    have hR1_lt1 : U_step (((L + 1 : ℕ) : ℝ) / (L : ℝ)) R < 1 :=
      (phiInv_mem_Ico (stretchY_nonneg huL hR0.le (by linarith)) hy1).2
    have h2 := U_step_ge_self huL (le_trans hR0.le h1) hR1_lt1 hy2
    exact barrierC_pos (lt_of_lt_of_le hR0 (le_trans h1 (le_trans h2 hU2))) hb4
  have hind : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ B.D_slab (L + k) ≤ phi r ∧
      μ * ((L + k : ℕ) : ℝ) + 2 * barrierC b * (((L + k + 1 : ℕ) : ℝ) / ((L + k : ℕ) : ℝ)) ≤
        -Real.log r := by
    intro k
    induction k with
    | zero =>
      exact ⟨R, hR0, le_rfl, by simpa using hD0, by simpa using hbar⟩
    | succ k ih =>
      obtain ⟨r, hr0, hrR, hDr, hbar_r⟩ := ih
      have hst := B.lyapunov_step_3d hL (Nat.le_add_right L k) hR0 hR4 hb4 hμ hC_pos
        hy1 hy2 hU2 hr0 hrR hDr hbar_r
      simpa [Nat.add_assoc] using hst
  intro s₂ hs₂
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs₂
  obtain ⟨r, hr0, hrR, hDr, hbar_r⟩ := hind k
  exact B.lyapunov_barrier_induction_3d_one_axis_from hL (Nat.le_add_right L k)
    (show 1 ≤ 2 * (L + k) by omega) hR0 hR4 hb4 hμ hC_pos hy1 hy2 hU2 hr0 hrR hDr hbar_r

end BoxSystem3D

/-- Soundness of one rational certificate step along axis 1 + 2 at ANY fixed third dimension `c ≥ 1`. -/
private lemma checkStepRat_sound_one_axis (B : BoxSystem3D) {c : ℕ} (hc : 1 ≤ c)
    {st : CertStep} (h : checkStepRat st = true)
    (hD : B.D_1 st.s (2 * st.s) c ≤ phi (st.q : ℝ)) :
    1 ≤ st.s ∧ (0 : ℝ) < (st.qNext : ℝ) ∧ (st.qNext : ℝ) ≤ 1 / 4 ∧
      B.D_1 (st.s + 1) (2 * (st.s + 1)) c ≤ phi (st.qNext : ℝ) := by
  unfold checkStepRat at h
  by_cases hcond : checkURat st.s st.q st.q1 st.w1 ∧ checkURat st.s st.q1 st.q2 st.w2 ∧
      0 < st.qNext ∧ st.qNext ≤ 1 / 4
  · simp only [hcond, and_self, ↓reduceIte] at h
    match h2 : lnBoundsRat st.q2, hn : lnBoundsRat st.qNext with
    | some (_, l2Hi), some (lnLo, _) =>
      rw [h2, hn] at h
      simp only [decide_eq_true_eq] at h
      have sU1 := checkURat_sound hcond.1
      have sU2 := checkURat_sound hcond.2.1
      have sl2 := lnBoundsRat_sound h2
      have sln := lnBoundsRat_sound hn
      set u : ℝ := ((st.s + 1 : ℕ) : ℝ) / (st.s : ℝ)
      have hu_eq : ((st.s : ℝ) + 1) / (st.s : ℝ) = u := by dsimp only [u]; push_cast; rfl
      have hs_pos : (0 : ℝ) < (st.s : ℝ) := by exact_mod_cast sU1.1
      have hu : 1 ≤ u := by dsimp only [u]; rw [one_le_div hs_pos]; exact_mod_cast Nat.le_succ st.s
      have hU1_nn : 0 ≤ U_step u (st.q : ℝ) :=
        (phiInv_mem_Ico (stretchY_nonneg hu sU1.2.1.le (by linarith [sU1.2.2.1, sU1.2.2.2.1])) sU1.2.2.2.2.1).1
      have hst2_le : stretchY u (U_step u (st.q : ℝ)) ≤ stretchY u (st.q1 : ℝ) :=
        stretchY_mono_r hu hU1_nn sU1.2.2.2.2.2 (by linarith [sU1.2.2.2.1])
      have hy2 : stretchY u (U_step u (st.q : ℝ)) < Real.log 2 :=
        lt_of_le_of_lt hst2_le sU2.2.2.2.2.1
      have hU2_le_q2 : U_step u (U_step u (st.q : ℝ)) ≤ (st.q2 : ℝ) :=
        le_trans (U_step_mono_r hu hU1_nn sU1.2.2.2.2.2 (by linarith [sU1.2.2.2.1]) sU2.2.2.2.2.1)
          sU2.2.2.2.2.2
      have hstep := B.one_axis_step_3d_le_two_axis sU1.1 hc sU1.2.1.le (le_trans sU1.2.2.1 sU1.2.2.2.1) hD
        sU1.2.2.2.2.1 hy2
      have hq2_pos : (0 : ℝ) < (st.q2 : ℝ) := lt_of_lt_of_le sU2.2.1 sU2.2.2.1
      have hqn_pos : (0 : ℝ) < (st.qNext : ℝ) := by exact_mod_cast hcond.2.2.1
      have hqn_le : (st.qNext : ℝ) ≤ 1 / 4 := by
        have := (Rat.cast_le (K := ℝ)).mpr hcond.2.2.2; norm_num at this; exact this
      have hlog_pow : u * Real.log (st.q2 : ℝ) ≤ Real.log (st.qNext : ℝ) := by
        have hrat : u * (l2Hi : ℝ) ≤ (lnLo : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr h
          push_cast at this
          rwa [hu_eq] at this
        have hm := mul_le_mul_of_nonneg_left sl2.2.2 (by linarith : 0 ≤ u)
        linarith [sln.2.1]
      have hq2u_le : (st.q2 : ℝ) ^ u ≤ (st.qNext : ℝ) := by
        rw [← Real.exp_log (Real.rpow_pos_of_pos hq2_pos u), ← Real.exp_log hqn_pos,
          Real.log_rpow hq2_pos]
        exact Real.exp_le_exp.mpr hlog_pow
      have hU2_nn : 0 ≤ U_step u (U_step u (st.q : ℝ)) :=
        (phiInv_mem_Ico (stretchY_nonneg hu hU1_nn (by linarith)) hy2).1
      have hpow_le : (U_step u (U_step u (st.q : ℝ))) ^ u ≤ (st.qNext : ℝ) :=
        le_trans (Real.rpow_le_rpow hU2_nn hU2_le_q2 (by linarith)) hq2u_le
      refine ⟨sU1.1, hqn_pos, hqn_le, ?_⟩
      exact le_trans hstep (strictMonoOn_phi.monotoneOn
        ⟨Real.rpow_nonneg hU2_nn u, by linarith⟩ ⟨hqn_pos.le, by linarith⟩ hpow_le)
    | none, _ => rw [h2] at h; simp at h
    | some _, none => rw [h2, hn] at h; simp at h
  · simp only [hcond, ↓reduceIte] at h; simp at h

/-- Extract the analytic barrier hypotheses from `checkBarrierRat bar = true`. -/
private lemma checkBarrierRat_extract {bar : CertBarrier} (h : checkBarrierRat bar = true) :
    1 ≤ bar.s ∧ (0 : ℝ) < (bar.q : ℝ) ∧ (bar.q : ℝ) ≤ 1 / 4 ∧ (bar.b : ℝ) ≤ 1 / 4 ∧
      (0 : ℝ) < (bar.mu : ℝ) ∧ (bar.mu : ℝ) * (bar.s : ℝ) ≤ 1 ∧
      stretchY (((bar.s + 1 : ℕ) : ℝ) / (bar.s : ℝ)) (bar.q : ℝ) < Real.log 2 ∧
      stretchY (((bar.s + 1 : ℕ) : ℝ) / (bar.s : ℝ))
        (U_step (((bar.s + 1 : ℕ) : ℝ) / (bar.s : ℝ)) (bar.q : ℝ)) < Real.log 2 ∧
      U_step (((bar.s + 1 : ℕ) : ℝ) / (bar.s : ℝ))
        (U_step (((bar.s + 1 : ℕ) : ℝ) / (bar.s : ℝ)) (bar.q : ℝ)) ≤ (bar.b : ℝ) ∧
      (bar.mu : ℝ) * (bar.s : ℝ) +
        2 * barrierC (bar.b : ℝ) * (((bar.s + 1 : ℕ) : ℝ) / (bar.s : ℝ)) ≤
        -Real.log (bar.q : ℝ) := by
  unfold checkBarrierRat at h
  by_cases hc : checkURat bar.s bar.q bar.q1 bar.w1 ∧ checkURat bar.s bar.q1 bar.b bar.w2 ∧ 0 < bar.mu
  · simp only [hc, and_self, ↓reduceIte] at h
    have hmu_pos : (0 : ℝ) < (bar.mu : ℝ) := by exact_mod_cast hc.2.2
    match hq : lnBoundsRat bar.q, h1b : lnBoundsRat (1 + bar.b), hb : lnBoundsRat bar.b with
    | some (_, lqHi), some (_, l1bHi), some (lbLo, _) =>
      rw [hq, h1b, hb] at h
      simp only [decide_eq_true_eq] at h
      have sU1 := checkURat_sound hc.1
      have sU2 := checkURat_sound hc.2.1
      have slq := lnBoundsRat_sound hq
      have sl1b := lnBoundsRat_sound h1b
      have slb := lnBoundsRat_sound hb
      set u : ℝ := ((bar.s + 1 : ℕ) : ℝ) / (bar.s : ℝ)
      have hu_eq : ((bar.s : ℝ) + 1) / (bar.s : ℝ) = u := by dsimp only [u]; push_cast; rfl
      have hs_pos : (0 : ℝ) < (bar.s : ℝ) := by exact_mod_cast sU1.1
      have hu : 1 ≤ u := by dsimp only [u]; rw [one_le_div hs_pos]; exact_mod_cast Nat.le_succ bar.s
      have hU1_nn : 0 ≤ U_step u (bar.q : ℝ) :=
        (phiInv_mem_Ico (stretchY_nonneg hu sU1.2.1.le (by linarith [sU1.2.2.1, sU1.2.2.2.1])) sU1.2.2.2.2.1).1
      have hy2 : stretchY u (U_step u (bar.q : ℝ)) < Real.log 2 :=
        lt_of_le_of_lt (stretchY_mono_r hu hU1_nn sU1.2.2.2.2.2 (by linarith [sU1.2.2.2.1])) sU2.2.2.2.2.1
      have hU2_le_b : U_step u (U_step u (bar.q : ℝ)) ≤ (bar.b : ℝ) :=
        le_trans (U_step_mono_r hu hU1_nn sU1.2.2.2.2.2 (by linarith [sU1.2.2.2.1]) sU2.2.2.2.2.1)
          sU2.2.2.2.2.2
      have hb_pos : (0 : ℝ) < (bar.b : ℝ) := lt_of_lt_of_le sU2.2.1 sU2.2.2.1
      have hb4 : (bar.b : ℝ) ≤ 1 / 4 := sU2.2.2.2.1
      set bC_real : ℝ := ((1 + (bar.b : ℝ)) / (1 - (bar.b : ℝ))) *
        ((1 + (bar.b : ℝ) * (bar.b : ℝ)) / (bar.b : ℝ) * (l1bHi : ℝ) - (bar.b : ℝ) * (lbLo : ℝ))
      have hC_le : barrierC (bar.b : ℝ) ≤ bC_real := by
        unfold barrierC barrierH
        dsimp only [bC_real]
        have h1b_cast : ((1 + bar.b : ℚ) : ℝ) = 1 + (bar.b : ℝ) := by push_cast; rfl
        rw [h1b_cast] at sl1b
        have hfac_nn : 0 ≤ (1 + (bar.b : ℝ)) / (1 - (bar.b : ℝ)) :=
          div_nonneg (by linarith) (by linarith)
        refine mul_le_mul_of_nonneg_left ?_ hfac_nn
        have h1 : (1 + (bar.b : ℝ) ^ 2) / (bar.b : ℝ) * Real.log (1 + (bar.b : ℝ)) ≤
            (1 + (bar.b : ℝ) * (bar.b : ℝ)) / (bar.b : ℝ) * (l1bHi : ℝ) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left sl1b.2.2 (by positivity)
        have h2 : (bar.b : ℝ) * (lbLo : ℝ) ≤ (bar.b : ℝ) * Real.log (bar.b : ℝ) :=
          mul_le_mul_of_nonneg_left slb.2.1 hb_pos.le
        linarith
      have hbar_ineq : (bar.mu : ℝ) * (bar.s : ℝ) + 2 * barrierC (bar.b : ℝ) * u ≤
          -Real.log (bar.q : ℝ) := by
        have hrat : (bar.mu : ℝ) * (bar.s : ℝ) + 2 * bC_real * u ≤ -(lqHi : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr h.1
          push_cast at this
          rwa [hu_eq] at this
        have hneg : -(lqHi : ℝ) ≤ -Real.log (bar.q : ℝ) := by linarith [slq.2.2]
        have hmul : 2 * barrierC (bar.b : ℝ) * u ≤ 2 * bC_real * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num)) (by linarith)
        linarith
      have hmus_le : (bar.mu : ℝ) * (bar.s : ℝ) ≤ 1 := by
        have := (Rat.cast_le (K := ℝ)).mpr h.2
        simpa using this
      exact ⟨sU1.1, sU1.2.1, le_trans sU1.2.2.1 sU1.2.2.2.1, hb4, hmu_pos, hmus_le,
        sU1.2.2.2.2.1, hy2, hU2_le_b, hbar_ineq⟩
    | none, _, _ => rw [hq] at h; simp at h
    | some _, none, _ => rw [hq, h1b] at h; simp at h
    | some _, some _, none => rw [hq, h1b, hb] at h; simp at h
  · simp only [hc, ↓reduceIte] at h; simp at h

private lemma checkChainSteps_le_end :
    ∀ (steps : List CertStep) (s : ℕ) (q : ℚ) (sEnd : ℕ) (qEnd : ℚ),
      checkChainSteps s q steps sEnd qEnd = true → s ≤ sEnd := by
  intro steps
  induction steps with
  | nil =>
    intro s q sEnd qEnd hl
    unfold checkChainSteps at hl
    simp only [decide_eq_true_eq] at hl
    omega
  | cons x xs ih =>
    intro s q sEnd qEnd hl
    unfold checkChainSteps at hl
    simp only [Bool.and_eq_true] at hl
    have := ih (s + 1) x.qNext sEnd qEnd hl.2
    omega

private lemma checkChainSteps_prop_one_axis (B : BoxSystem3D) {c : ℕ} (hc : 1 ≤ c) :
    ∀ (steps : List CertStep) (s : ℕ) (q : ℚ) (sEnd : ℕ) (qEnd : ℚ),
      checkChainSteps s q steps sEnd qEnd = true →
      B.D_1 s (2 * s) c ≤ phi (q : ℝ) →
      B.D_1 sEnd (2 * sEnd) c ≤ phi (qEnd : ℝ) := by
  intro steps
  induction steps with
  | nil =>
    intro s q sEnd qEnd hl hDs
    unfold checkChainSteps at hl
    simp only [decide_eq_true_eq] at hl
    rwa [← hl.1, ← hl.2]
  | cons x xs ih =>
    intro s q sEnd qEnd hl hDs
    unfold checkChainSteps at hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨⟨hxs, hxq⟩, hst⟩, hrest⟩ := hl
    subst hxs
    subst hxq
    exact ih (x.s + 1) x.qNext sEnd qEnd hrest (checkStepRat_sound_one_axis B hc hst hDs).2.2.2

private lemma checkChainSteps_one_axis_sound (B : BoxSystem3D) {c : ℕ} (hc : 1 ≤ c) :
    ∀ (steps : List CertStep) (s : ℕ) (q : ℚ) (sEnd : ℕ) (qEnd : ℚ) (μ : ℝ),
      checkChainSteps s q steps sEnd qEnd = true →
      1 ≤ s → (0 : ℝ) < (q : ℝ) → (q : ℝ) ≤ 1 / 4 →
      B.D_1 s (2 * s) c ≤ phi (q : ℝ) →
      0 < μ → μ * (sEnd : ℝ) ≤ 1 →
      B.HasUniformOneAxisMassGap sEnd c μ →
      B.HasUniformOneAxisMassGap s c μ := by
  intro steps
  induction steps with
  | nil =>
    intro s q sEnd qEnd μ h _ _ _ _ _ _ hgap
    unfold checkChainSteps at h
    simp only [decide_eq_true_eq] at h
    rwa [h.1]
  | cons st rest ih =>
    intro s q sEnd qEnd μ h hs hq0 hq4 hDs hμ hmuEnd hgapEnd
    unfold checkChainSteps at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs_eq, hq_eq⟩, hst⟩, hrest⟩ := h
    subst hs_eq
    subst hq_eq
    have hstep := checkStepRat_sound_one_axis B hc hst hDs
    have hgap_next := ih (st.s + 1) st.qNext sEnd qEnd μ hrest (by omega) hstep.2.1 hstep.2.2.1
      hstep.2.2.2 hμ hmuEnd hgapEnd
    have hs_le_sEnd : st.s ≤ sEnd := by
      have := checkChainSteps_le_end rest (st.s + 1) st.qNext sEnd qEnd hrest
      omega
    refine ⟨hμ, fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht with rfl | hgt
    · have hmus : μ * (st.s : ℝ) ≤ 1 := by
        have hle : (st.s : ℝ) ≤ (sEnd : ℝ) := by exact_mod_cast hs_le_sEnd
        nlinarith
      have hq_le_exp : (st.q : ℝ) ≤ Real.exp (-μ * (st.s : ℝ)) := by
        calc (st.q : ℝ) ≤ 1 / 4 := hq4
          _ ≤ Real.exp (-1) := quarter_le_exp_neg_one
          _ ≤ Real.exp (-μ * (st.s : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have hexp_lt1 : Real.exp (-μ * (st.s : ℝ)) < 1 := by
        rw [Real.exp_lt_one_iff]
        have hs_pos : (0 : ℝ) < (st.s : ℝ) := by exact_mod_cast hs
        nlinarith
      have hD_exp : B.D_1 st.s (2 * st.s) c ≤ phi (Real.exp (-μ * (st.s : ℝ))) :=
        le_trans hDs (strictMonoOn_phi.monotoneOn ⟨hq0.le, by linarith⟩
          ⟨(Real.exp_pos _).le, hexp_lt1.le⟩ hq_le_exp)
      exact ⟨hD_exp, fun S hS => B.spectral_bounds_of_D_1_le_phi_exp hs hμ hD_exp S hS⟩
    · exact hgap_next.2 t hgt

/-- **Master Soundness Theorem for Fixed-Axis `(2 s) × c` Mass Gap:**
Any certified `checkFullCert L D_thresh q0 steps bar = true` proves
`B.HasUniformOneAxisMassGap L c bar.mu` for ANY fixed `c ≥ 1` whenever `B.D_1 L (2 L) c ≤ D_thresh`. -/
theorem checkFullCert_one_axis_sound (B : BoxSystem3D) {L c : ℕ} (hc : 1 ≤ c)
    {D_thresh q0 : ℚ} {steps : List CertStep} {bar : CertBarrier}
    (h : checkFullCert L D_thresh q0 steps bar = true)
    (hD : B.D_1 L (2 * L) c ≤ (D_thresh : ℝ)) :
    B.HasUniformOneAxisMassGap L c (bar.mu : ℝ) := by
  unfold checkFullCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hL, hInit⟩, hChain⟩, hBar⟩ := h
  have sInit := checkInitRat_sound hInit
  have hD0 : B.D_1 L (2 * L) c ≤ phi (q0 : ℝ) := le_trans hD sInit.2.2
  have hDend := checkChainSteps_prop_one_axis B hc steps L q0 bar.s bar.q hChain hD0
  obtain ⟨hbars, hq0, hq4, hb4, hmu, hmus, hy1, hy2, hU2, hbarIneq⟩ := checkBarrierRat_extract hBar
  have hgapEnd : B.HasUniformOneAxisMassGap bar.s c (bar.mu : ℝ) :=
    B.lyapunov_barrier_induction_3d_one_axis hbars hc hq0 hq4 hb4 hmu hy1 hy2 hU2 hbarIneq hDend
  exact checkChainSteps_one_axis_sound B hc steps L q0 bar.s bar.q (bar.mu : ℝ)
    hChain hL sInit.1 sInit.2.1 hD0 hmu hmus hgapEnd

private lemma checkChainSteps_all_squares_sound (B : BoxSystem3D) :
    ∀ (steps : List CertStep) (s : ℕ) (q : ℚ) (sEnd : ℕ) (qEnd : ℚ) (μ : ℝ),
      checkChainSteps s q steps sEnd qEnd = true →
      1 ≤ s → (0 : ℝ) < (q : ℝ) → (q : ℝ) ≤ 1 / 4 →
      B.D_slab s ≤ phi (q : ℝ) →
      0 < μ → μ * (sEnd : ℝ) ≤ 1 →
      (∀ c : ℕ, 1 ≤ c → B.D_1 sEnd (2 * sEnd) c ≤ phi (qEnd : ℝ) →
        B.HasUniformOneAxisMassGap sEnd c μ) →
      (∀ s₂ : ℕ, sEnd ≤ s₂ → B.HasUniformOneAxisMassGap s₂ (2 * s₂) μ) →
      ∀ s₂ : ℕ, s ≤ s₂ → B.HasUniformOneAxisMassGap s₂ (2 * s₂) μ := by
  intro steps
  induction steps with
  | nil =>
    intro s q sEnd qEnd μ h _ _ _ _ _ _ _ hall s₂ hs₂
    unfold checkChainSteps at h
    simp only [decide_eq_true_eq] at h
    exact hall s₂ (by omega)
  | cons st rest ih =>
    intro s q sEnd qEnd μ h hs hq0 hq4 hDs hμ hmuEnd hend hall s₂ hs₂
    have hchain : checkChainSteps s q (st :: rest) sEnd qEnd = true := h
    unfold checkChainSteps at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs_eq, hq_eq⟩, hst⟩, hrest⟩ := h
    subst hs_eq
    subst hq_eq
    rcases eq_or_lt_of_le hs₂ with rfl | hgt
    · have hc : 1 ≤ 2 * st.s := by omega
      have hD_end := checkChainSteps_prop_one_axis B hc (st :: rest) st.s st.q sEnd qEnd hchain hDs
      exact checkChainSteps_one_axis_sound B hc (st :: rest) st.s st.q sEnd qEnd μ
        hchain hs hq0 hq4 hDs hμ hmuEnd (hend (2 * st.s) hc hD_end)
    · have hstep := checkStepRat_sound B hst hDs
      exact ih (st.s + 1) st.qNext sEnd qEnd μ hrest (by omega) hstep.2.1 hstep.2.2.1
        hstep.2.2.2 hμ hmuEnd hend hall s₂ hgt

/-- **Master Soundness Theorem for Rectangular `(2 s₁) × (2 s₂)` Uniform Mass Gap:**
Any certified `checkFullCert L D_thresh q0 steps bar = true` proves
`B.HasUniformRectMassGap L bar.mu` from `B.D_slab L ≤ D_thresh`! -/
theorem checkFullCert_rect_sound (B : BoxSystem3D) {L : ℕ} {D_thresh q0 : ℚ}
    {steps : List CertStep} {bar : CertBarrier}
    (h : checkFullCert L D_thresh q0 steps bar = true)
    (hD : B.D_slab L ≤ (D_thresh : ℝ)) :
    B.HasUniformRectMassGap L (bar.mu : ℝ) := by
  unfold checkFullCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hL, hInit⟩, hChain⟩, hBar⟩ := h
  have sInit := checkInitRat_sound hInit
  have hD0 : B.D_slab L ≤ phi (q0 : ℝ) := le_trans hD sInit.2.2
  have hprop : ∀ (l : List CertStep) (a : ℕ) (qa : ℚ),
      checkChainSteps a qa l bar.s bar.q = true →
      B.D_slab a ≤ phi (qa : ℝ) → B.D_slab bar.s ≤ phi (bar.q : ℝ) := by
    intro l
    induction l with
    | nil =>
      intro a qa hl hDa
      unfold checkChainSteps at hl
      simp only [decide_eq_true_eq] at hl
      rwa [← hl.1, ← hl.2]
    | cons x xs ihx =>
      intro a qa hl hDa
      unfold checkChainSteps at hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨⟨⟨hxs, hxq⟩, hst⟩, hrest⟩ := hl
      subst hxs
      subst hxq
      exact ihx (x.s + 1) x.qNext hrest (checkStepRat_sound B hst hDa).2.2.2
  have hDend := hprop steps L q0 hChain hD0
  obtain ⟨hbars, hq0, hq4, hb4, hmu, hmus, hy1, hy2, hU2, hbarIneq⟩ := checkBarrierRat_extract hBar
  have hend : ∀ c : ℕ, 1 ≤ c → B.D_1 bar.s (2 * bar.s) c ≤ phi (bar.q : ℝ) →
      B.HasUniformOneAxisMassGap bar.s c (bar.mu : ℝ) := fun c hc hDc =>
    B.lyapunov_barrier_induction_3d_one_axis hbars hc hq0 hq4 hb4 hmu hy1 hy2 hU2 hbarIneq hDc
  have hall_tail : ∀ s₂ : ℕ, bar.s ≤ s₂ → B.HasUniformOneAxisMassGap s₂ (2 * s₂) (bar.mu : ℝ) :=
    B.lyapunov_barrier_induction_3d_all_squares hbars hq0 hq4 hb4 hmu hy1 hy2 hU2 hbarIneq hDend
  have hall : ∀ s₂ : ℕ, L ≤ s₂ → B.HasUniformOneAxisMassGap s₂ (2 * s₂) (bar.mu : ℝ) :=
    checkChainSteps_all_squares_sound B steps L q0 bar.s bar.q (bar.mu : ℝ)
      hChain hL sInit.1 sInit.2.1 hD0 hmu hmus hend hall_tail
  refine ⟨hmu, fun s₁ s₂ hs₁ hs₂ => ?_⟩
  by_cases hle : s₂ ≤ s₁
  · have hmax : max s₁ s₂ = s₁ := max_eq_left hle
    simpa [hmax] using (hall s₂ hs₂).2 s₁ hle
  · have hlt : s₁ ≤ s₂ := by omega
    have hmax : max s₁ s₂ = s₂ := max_eq_right hlt
    have hspec := (hall s₁ hs₁).2 s₂ hlt
    have hD_swap : B.D_1 s₂ (2 * s₁) (2 * s₂) = B.D_1 s₂ (2 * s₂) (2 * s₁) :=
      B.D_1_symm23 (by omega) (by omega) (by omega)
    dsimp only
    rw [hmax, hD_swap]
    refine ⟨hspec.1, fun S hS => hspec.2 S fun a ha => ?_⟩
    rw [B.symm23 a (2 * s₂) (2 * s₁) ha (by omega) (by omega)]
    exact hS a ha

/-- Cube-only wrapper for the rectangular `(2 s₁) × (2 s₂)` uniform mass-gap theorem. -/
theorem checkFullCert_cube_rect_sound (B : BoxSystem3D) {L : ℕ} {D_thresh q0 : ℚ}
    {steps : List CertStep} {bar : CertBarrier}
    (h : checkFullCert L D_thresh q0 steps bar = true)
    (hCube : B.Delta_cube L ≤ (D_thresh : ℝ)) :
    B.HasUniformRectMassGap L (bar.mu : ℝ) := by
  have hL : 1 ≤ L := by
    unfold checkFullCert at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  exact checkFullCert_rect_sound B h (B.cube_implies_slab_le hL hCube)

/-- **Theorem 1A (§14 Weak Point (b) — Rectangular `(2 s₁) × (2 s₂)` Uniform Mass Gap):**
From `Δ_cube(4) ≤ 122/1000`, EVERY rectangular cross-section `(2 s₁) × (2 s₂)` with `s₁, s₂ ≥ 4`
has `D_1(max s₁ s₂, 2 s₁, 2 s₂) ≤ φ(exp(-(9/100000) * max s₁ s₂))`, uniform spectral gap
`≥ 9/100000`, and excited spectral sum `≤ exp(-(9/100000) * max s₁ s₂)`. -/
theorem cube_one_box_3d_rect_L4 (B : BoxSystem3D) (hCube : B.Delta_cube 4 ≤ (122 / 1000 : ℝ)) :
    B.HasUniformRectMassGap 4 (9 / 100000 : ℝ) := by
  have h := checkFullCert_cube_rect_sound B cert_L4_ok (by push_cast; exact hCube)
  simpa [bar_L4] using h

/-- **Exact 3-term cube telescoping identity in `D_1` notation:**
`Δ_cube(L) = 4 D_1(L, L, L) + 2 D_1(L, L, 2L) + D_1(L, 2L, 2L)`. -/
theorem BoxSystem3D.cube_telescoping_D_1 (B : BoxSystem3D) (L : ℕ) (hL : 1 ≤ L) :
    B.Delta_cube L =
      4 * B.D_1 L L L + 2 * B.D_1 L L (2 * L) + B.D_1 L (2 * L) (2 * L) := by
  rw [B.cube_telescoping_identity L hL]
  unfold BoxSystem3D.D_1 BoxSystem3D.D_slab
  have h1 : B.Z (2 * L) L L = B.Z L L (2 * L) :=
    B.symm13 (2 * L) L L (by omega) hL hL
  have h2 : B.Z (2 * L) (2 * L) L = B.Z (2 * L) L (2 * L) :=
    B.symm23 (2 * L) (2 * L) L (by omega) (by omega) hL
  rw [h1, h2]

/-- **Theorem 1B (§14 Weak Point (b) — `L × (2 s)` Companion at `L = 4`):**
From `Δ_cube(4) ≤ 122/1000`, we have `D_1(4, 8, 4) ≤ 61/1000 ≤ 122/1000` by
`cube_telescoping_identity` and `symm23`, so EVERY `4 × (2 s)` cross-section (`s ≥ 4`)
has `D_1(s, 4, 2 s) ≤ φ(exp(-(9/100000) * s))`, uniform spectral gap `≥ 9/100000`,
and excited spectral sum `≤ exp(-(9/100000) * s)`. -/
theorem cube_one_box_3d_L4_by_2s (B : BoxSystem3D) (hCube : B.Delta_cube 4 ≤ (122 / 1000 : ℝ)) :
    ∀ s : ℕ, 4 ≤ s →
      B.D_1 s 4 (2 * s) ≤ phi (Real.exp (-(9 / 100000 : ℝ) * (s : ℝ))) ∧
      ∀ S : TraceClassSpectrum,
        (∀ a : ℕ, 1 ≤ a → B.Z a 4 (2 * s) = S.Z (a : ℝ)) →
        (∀ j : ℕ, j ≠ S.topIdx → S.normEig j ≤ Real.exp (-(9 / 100000 : ℝ))) ∧
        S.excitedSum (s : ℝ) ≤ Real.exp (-(9 / 100000 : ℝ) * (s : ℝ)) := by
  have htele := B.cube_telescoping_D_1 4 (by omega)
  have hnn1 : 0 ≤ B.D_1 4 4 4 := B.D_1_nonneg (by omega) (by omega) (by omega)
  have hnn3 : 0 ≤ B.D_1 4 8 8 := B.D_1_nonneg (by omega) (by omega) (by omega)
  have hD_4_4_8 : B.D_1 4 4 8 ≤ (61 / 1000 : ℝ) := by linarith
  have hD_4_8_4 : B.D_1 4 8 4 ≤ (122 / 1000 : ℝ) := by
    rw [B.D_1_symm23 (by omega) (by omega) (by omega)]
    linarith
  have hgap : B.HasUniformOneAxisMassGap 4 4 (9 / 100000 : ℝ) := by
    have h := checkFullCert_one_axis_sound B (c := 4) (by omega) cert_L4_ok (by push_cast; exact hD_4_8_4)
    simpa [bar_L4] using h
  intro s hs
  have hspec := hgap.2 s hs
  have hswap : B.D_1 s 4 (2 * s) = B.D_1 s (2 * s) 4 :=
    B.D_1_symm23 (by omega) (by omega) (by omega)
  rw [hswap]
  refine ⟨hspec.1, fun S hS => hspec.2 S fun a ha => ?_⟩
  rw [B.symm23 a (2 * s) 4 ha (by omega) (by omega)]
  exact hS a ha

/-! ## Section 9: Exact §14 Non-Triviality Bounds & Simultaneous 3-Cross-Section Gap

Closes §14 Weak Point (a) completely without any raw `Z(L³) ~ e^{±C}` assumption:
1. Pure reflection positivity gives `ln Θ(h) ≤ D_T(h)` and exact half-time cube upper bounds
   on `D_1(h, 2h, 2h)`, `D_1(h, 2h, 4h)`, `D_1(h, 4h, 4h)` in terms of `Δ_cube(h)` and `Δ_cube(2h)`.
2. Explicit non-triviality upper bound on the lightest excited state across
   `{(2h)², (2h)×(4h), (4h)²}` whenever `Δ_cube(2h) > 0`:
   `Δ_cube(2h) ≤ 2 C_h ρ^h`, guaranteeing an excited state `j ≠ topIdx` on at least one of the
   three cross-sections with `normEig j ^ h ≥ Δ_cube(2h) / (2 C_h) > 0`.
3. Simultaneous strict mass gap on ALL THREE cross-sections `{L², L×2L, (2L)²}` from
   `Δ_cube(L) ≤ 122/1000` (`normEig j ^ L` bounded by `16/1000`, `32/1000`, `66/1000`). -/

namespace TraceClassSpectrum

variable (S : TraceClassSpectrum)

/-- Vacuum-normalized trace `Θ(t) = Z(t) / λ_top^t = 1 + ∑'_{j ≠ top} (λ_j / λ_top)^t`. -/
noncomputable def Theta (t : ℝ) : ℝ :=
  1 + S.excitedSum t

lemma one_le_Theta (t : ℝ) : 1 ≤ S.Theta t := by
  unfold Theta
  linarith [S.excitedSum_nonneg t]

lemma Theta_pos (t : ℝ) : 0 < S.Theta t := by
  linarith [S.one_le_Theta t]

lemma excitedSum_antitone {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (h12 : t₁ ≤ t₂) :
    S.excitedSum t₂ ≤ S.excitedSum t₁ := by
  unfold excitedSum
  refine (S.summable_excited (le_trans ht₁ h12)).tsum_le_tsum ?_ (S.summable_excited ht₁)
  intro j
  by_cases hj : j = S.topIdx
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    rcases eq_or_lt_of_le (S.normEig_nonneg j) with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    · exact Real.rpow_le_rpow_of_exponent_ge hpos (S.normEig_le_one j) h12

lemma Theta_antitone {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (h12 : t₁ ≤ t₂) :
    S.Theta t₂ ≤ S.Theta t₁ := by
  unfold Theta
  linarith [S.excitedSum_antitone ht₁ h12]

lemma defect_eq_log_Theta {t : ℝ} (ht : 1 ≤ t) :
    S.defect t = 2 * Real.log (S.Theta t) - Real.log (S.Theta (2 * t)) := by
  unfold defect
  have h1 : S.Z t = S.lam S.topIdx ^ t * S.Theta t := S.Z_eq_top_mul ht
  have h2 : S.Z (2 * t) = S.lam S.topIdx ^ (2 * t) * S.Theta (2 * t) :=
    S.Z_eq_top_mul (by linarith)
  rw [h1, h2,
    Real.log_mul (Real.rpow_pos_of_pos S.top_pos t).ne' (S.Theta_pos t).ne',
    Real.log_mul (Real.rpow_pos_of_pos S.top_pos (2 * t)).ne' (S.Theta_pos (2 * t)).ne',
    Real.log_rpow S.top_pos, Real.log_rpow S.top_pos]
  ring

/-- **Pure-RP `ln Θ` upper bound:** for every `t ≥ 1`, `ln Θ(t) ≤ D_T(t)`. -/
theorem log_Theta_le_defect {t : ℝ} (ht : 1 ≤ t) :
    Real.log (S.Theta t) ≤ S.defect t := by
  rw [S.defect_eq_log_Theta ht]
  have hle : Real.log (S.Theta (2 * t)) ≤ Real.log (S.Theta t) :=
    Real.log_le_log (S.Theta_pos (2 * t)) (S.Theta_antitone ht (by linarith))
  linarith

lemma Theta_le_exp_defect {t : ℝ} (ht : 1 ≤ t) :
    S.Theta t ≤ Real.exp (S.defect t) := by
  rw [← Real.exp_log (S.Theta_pos t)]
  exact Real.exp_le_exp.mpr (S.log_Theta_le_defect ht)

lemma excitedSum_le_exp_defect_sub_one {t : ℝ} (ht : 1 ≤ t) :
    S.excitedSum t ≤ Real.exp (S.defect t) - 1 := by
  have h := S.Theta_le_exp_defect ht
  unfold Theta at h
  linarith

lemma defect_le_two_excitedSum {t : ℝ} (ht : 1 ≤ t) :
    S.defect t ≤ 2 * S.excitedSum t := by
  rw [S.defect_eq_log_Theta ht]
  have h1 : 0 ≤ Real.log (S.Theta (2 * t)) := Real.log_nonneg (S.one_le_Theta (2 * t))
  have h2 : Real.log (S.Theta t) ≤ S.excitedSum t := by
    have hlog := Real.log_le_sub_one_of_pos (S.Theta_pos t)
    unfold Theta at hlog ⊢
    linarith
  linarith

lemma excitedSum_two_mul_le {t ρ : ℝ} (ht : 1 ≤ t)
    (hbound : ∀ j : ℕ, j ≠ S.topIdx → S.normEig j ≤ ρ) :
    S.excitedSum (2 * t) ≤ ρ ^ t * S.excitedSum t := by
  unfold excitedSum
  rw [← tsum_mul_left]
  refine (S.summable_excited (by linarith)).tsum_le_tsum ?_
    ((S.summable_excited ht).mul_left (ρ ^ t))
  intro j
  by_cases hj : j = S.topIdx
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    have hnn : 0 ≤ S.normEig j := S.normEig_nonneg j
    have hpow_le : S.normEig j ^ t ≤ ρ ^ t :=
      Real.rpow_le_rpow hnn (hbound j hj) (by linarith)
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
    · have hsplit : S.normEig j ^ (2 * t) = S.normEig j ^ t * S.normEig j ^ t := by
        rw [two_mul, Real.rpow_add hpos]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hnn t)

/-- If every excited normalized eigenvalue satisfies `λ_j / λ_top ≤ ρ` (`0 ≤ ρ`), then for
every integer `h ≥ 1`, `D_T(2h) ≤ 2 (e^{D_T(h)} − 1) ρ^h`. -/
theorem defect_two_mul_le_of_excited_le {h : ℕ} (hh : 1 ≤ h) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hbound : ∀ j : ℕ, j ≠ S.topIdx → S.normEig j ≤ ρ) :
    S.defect (2 * (h : ℝ)) ≤ 2 * (Real.exp (S.defect (h : ℝ)) - 1) * ρ ^ h := by
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have h1 := S.defect_le_two_excitedSum (t := 2 * (h : ℝ)) (by linarith)
  have h2 := S.excitedSum_two_mul_le hh_ge1 hbound
  have h3 := S.excitedSum_le_exp_defect_sub_one hh_ge1
  rw [Real.rpow_natCast] at h2
  have hρh_nn : 0 ≤ ρ ^ h := pow_nonneg hρ0 h
  have hmul : ρ ^ h * S.excitedSum (h : ℝ) ≤ ρ ^ h * (Real.exp (S.defect (h : ℝ)) - 1) :=
    mul_le_mul_of_nonneg_left h3 hρh_nn
  nlinarith

/-- Because `λ_j → 0`, if every excited normalized eigenvalue is strictly below `ρ > 0`,
there exists a strictly smaller uniform upper bound `0 ≤ ρ' < ρ`. -/
lemma exists_lt_of_excited_lt {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ j : ℕ, j ≠ S.topIdx → S.normEig j < ρ) :
    ∃ ρ' : ℝ, 0 ≤ ρ' ∧ ρ' < ρ ∧ ∀ j : ℕ, j ≠ S.topIdx → S.normEig j ≤ ρ' := by
  have htend : Filter.Tendsto S.normEig Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun j => S.lam j * (S.lam S.topIdx)⁻¹) Filter.atTop (nhds (0 * (S.lam S.topIdx)⁻¹)) :=
      S.tendsto_zero.mul_const (S.lam S.topIdx)⁻¹
    rw [zero_mul] at h0
    exact h0.congr fun j => (div_eq_mul_inv (S.lam j) (S.lam S.topIdx)).symm
  have hev : ∀ᶠ j in Filter.atTop, S.normEig j < ρ / 2 :=
    htend.eventually (gt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let f : ℕ → ℝ := fun j => if j = S.topIdx then 0 else S.normEig j
  let s : Finset ℕ := Finset.range (N + 1)
  have hne : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image s f hne
  refine ⟨max (ρ / 2) (f j₀), le_trans (by linarith) (le_max_left _ _), ?_, ?_⟩
  · refine max_lt (by linarith) ?_
    dsimp only [f]
    split_ifs with htop
    · exact hρ
    · exact h j₀ htop
  · intro j hj
    by_cases hlt : j < N + 1
    · have hle := hj₀_max j (Finset.mem_range.mpr hlt)
      dsimp only [f] at hle
      simp only [hj, ↓reduceIte] at hle
      exact le_trans hle (le_max_right _ _)
    · exact le_trans (hN j (by omega)).le (le_max_left _ _)

end TraceClassSpectrum

namespace BoxSystem3D

variable (B : BoxSystem3D)

lemma Delta_cube_nonneg {L : ℕ} (hL : 1 ≤ L) : 0 ≤ B.Delta_cube L :=
  le_trans (B.axis1_defect_nonneg hL (by omega) (by omega)) (B.cube_dominates_slab L hL)

lemma log_Z_double_axis1_le {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Real.log (B.Z (2 * a) b c) ≤ 2 * Real.log (B.Z a b c) := by
  linarith [B.axis1_defect_nonneg ha hb hc]

lemma log_Z_double_axis2_le {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Real.log (B.Z a (2 * b) c) ≤ 2 * Real.log (B.Z a b c) := by
  rw [B.symm12 a (2 * b) c ha (by omega) hc, B.symm12 a b c ha hb hc]
  exact B.log_Z_double_axis1_le hb ha hc

lemma log_Z_double_axis3_le {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Real.log (B.Z a b (2 * c)) ≤ 2 * Real.log (B.Z a b c) := by
  rw [B.symm13 a b (2 * c) ha hb (by omega), B.symm13 a b c ha hb hc]
  exact B.log_Z_double_axis1_le hc hb ha

/-- **Half-time cube bound 1 (`L × L`):** `D_1(h, 2h, 2h) ≤ Δ_cube(h)` for all `h ≥ 1`. -/
theorem D_1_half_square_le {h : ℕ} (hh : 1 ≤ h) :
    B.D_1 h (2 * h) (2 * h) ≤ B.Delta_cube h :=
  B.cube_dominates_slab h hh

/-- **Half-time cube bound 2 (`L × 2L`):**
`D_1(h, 2h, 4h) ≤ 2 Δ_cube(h) + (1/4) Δ_cube(2h)` for all `h ≥ 1`. -/
theorem D_1_half_rect_le {h : ℕ} (hh : 1 ≤ h) :
    B.D_1 h (2 * h) (4 * h) ≤ 2 * B.Delta_cube h + (1 / 4 : ℝ) * B.Delta_cube (2 * h) := by
  unfold D_1 Delta_cube
  have h4 : 2 * (2 * h) = 4 * h := by omega
  rw [h4]
  have hu1 : Real.log (B.Z h (2 * h) (4 * h)) ≤ 2 * Real.log (B.Z h (2 * h) (2 * h)) := by
    rw [← h4]; exact B.log_Z_double_axis3_le hh (by omega) (by omega)
  have hu2 : Real.log (B.Z h (2 * h) (2 * h)) ≤ 2 * Real.log (B.Z h h (2 * h)) :=
    B.log_Z_double_axis2_le hh hh (by omega)
  have hu3 : Real.log (B.Z h h (2 * h)) ≤ 2 * Real.log (B.Z h h h) :=
    B.log_Z_double_axis3_le hh hh hh
  have hl1 : Real.log (B.Z (4 * h) (4 * h) (4 * h)) ≤ 2 * Real.log (B.Z (2 * h) (4 * h) (4 * h)) := by
    rw [← h4]; exact B.log_Z_double_axis1_le (by omega) (by omega) (by omega)
  have hl2 : Real.log (B.Z (2 * h) (4 * h) (4 * h)) ≤ 2 * Real.log (B.Z (2 * h) (2 * h) (4 * h)) := by
    rw [← h4]; exact B.log_Z_double_axis2_le (by omega) (by omega) (by omega)
  linarith

/-- **Half-time cube bound 3 (`2L × 2L`):**
`D_1(h, 4h, 4h) ≤ 4 Δ_cube(h) + (1/2) Δ_cube(2h)` for all `h ≥ 1`. -/
theorem D_1_half_double_le {h : ℕ} (hh : 1 ≤ h) :
    B.D_1 h (4 * h) (4 * h) ≤ 4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h) := by
  unfold D_1 Delta_cube
  have h4 : 2 * (2 * h) = 4 * h := by omega
  rw [h4]
  have hu0 : Real.log (B.Z h (4 * h) (4 * h)) ≤ 2 * Real.log (B.Z h (2 * h) (4 * h)) := by
    rw [← h4]; exact B.log_Z_double_axis2_le hh (by omega) (by omega)
  have hu1 : Real.log (B.Z h (2 * h) (4 * h)) ≤ 2 * Real.log (B.Z h (2 * h) (2 * h)) := by
    rw [← h4]; exact B.log_Z_double_axis3_le hh (by omega) (by omega)
  have hu2 : Real.log (B.Z h (2 * h) (2 * h)) ≤ 2 * Real.log (B.Z h h (2 * h)) :=
    B.log_Z_double_axis2_le hh hh (by omega)
  have hu3 : Real.log (B.Z h h (2 * h)) ≤ 2 * Real.log (B.Z h h h) :=
    B.log_Z_double_axis3_le hh hh hh
  have hl1 : Real.log (B.Z (4 * h) (4 * h) (4 * h)) ≤ 2 * Real.log (B.Z (2 * h) (4 * h) (4 * h)) := by
    rw [← h4]; exact B.log_Z_double_axis1_le (by omega) (by omega) (by omega)
  linarith

/-- Explicit pure-RP half-time trace constant
`C_h = 4 (e^{Δ(h)} − 1) + 2 (e^{2 Δ(h) + Δ(2h)/4} − 1) + (e^{4 Δ(h) + Δ(2h)/2} − 1)`. -/
noncomputable def nonTrivConst (h : ℕ) : ℝ :=
  4 * (Real.exp (B.Delta_cube h) - 1) +
  2 * (Real.exp (2 * B.Delta_cube h + (1 / 4 : ℝ) * B.Delta_cube (2 * h)) - 1) +
  (Real.exp (4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h)) - 1)

lemma nonTrivConst_le_seven_mul {h : ℕ} (hh : 1 ≤ h) :
    B.nonTrivConst h ≤
      7 * (Real.exp (4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h)) - 1) := by
  have hd1 : 0 ≤ B.Delta_cube h := B.Delta_cube_nonneg hh
  have hd2 : 0 ≤ B.Delta_cube (2 * h) := B.Delta_cube_nonneg (by omega)
  have he1 : Real.exp (B.Delta_cube h) ≤
      Real.exp (4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h)) :=
    Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (2 * B.Delta_cube h + (1 / 4 : ℝ) * B.Delta_cube (2 * h)) ≤
      Real.exp (4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h)) :=
    Real.exp_le_exp.mpr (by linarith)
  unfold nonTrivConst
  linarith

lemma Delta_cube_lt_two_mul_nonTrivConst {h : ℕ} (hh : 1 ≤ h) (hpos : 0 < B.Delta_cube (2 * h)) :
    B.Delta_cube (2 * h) < 2 * B.nonTrivConst h := by
  have hd1 : 0 ≤ B.Delta_cube h := B.Delta_cube_nonneg hh
  have hd3_pos : 0 < 4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h) := by linarith
  have he1 : 0 ≤ Real.exp (B.Delta_cube h) - 1 := by
    linarith [Real.add_one_le_exp (B.Delta_cube h)]
  have he2 : 0 ≤ Real.exp (2 * B.Delta_cube h + (1 / 4 : ℝ) * B.Delta_cube (2 * h)) - 1 := by
    linarith [Real.add_one_le_exp (2 * B.Delta_cube h + (1 / 4 : ℝ) * B.Delta_cube (2 * h))]
  have he3 : 4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h) <
      Real.exp (4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h)) - 1 := by
    linarith [Real.add_one_lt_exp hd3_pos.ne']
  unfold nonTrivConst
  linarith

/-- **Theorem 2A (§14 Weak Point (a) — Pure-RP Non-Triviality Upper Bound):**
For `h ≥ 1` and transfer-spectrum witnesses `S₁, S₂, S₃` on `(2h)×(2h)`, `(2h)×(4h)`, `(4h)×(4h)`,
if every excited eigenvalue of `S₁, S₂, S₃` satisfies `λ_j / λ_top ≤ ρ` (`0 ≤ ρ`), then
`Δ_cube(2h) ≤ 2 C_h ρ^h ≤ 14 (e^{4 Δ(h) + Δ(2h)/2} − 1) ρ^h`. -/
theorem delta_cube_two_mul_le_of_excited_le {h : ℕ} (hh : 1 ≤ h) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (S₁ S₂ S₃ : TraceClassSpectrum)
    (hS₁ : ∀ a : ℕ, 1 ≤ a → B.Z a (2 * h) (2 * h) = S₁.Z (a : ℝ))
    (hS₂ : ∀ a : ℕ, 1 ≤ a → B.Z a (2 * h) (4 * h) = S₂.Z (a : ℝ))
    (hS₃ : ∀ a : ℕ, 1 ≤ a → B.Z a (4 * h) (4 * h) = S₃.Z (a : ℝ))
    (hb₁ : ∀ j : ℕ, j ≠ S₁.topIdx → S₁.normEig j ≤ ρ)
    (hb₂ : ∀ j : ℕ, j ≠ S₂.topIdx → S₂.normEig j ≤ ρ)
    (hb₃ : ∀ j : ℕ, j ≠ S₃.topIdx → S₃.normEig j ≤ ρ) :
    B.Delta_cube (2 * h) ≤ 2 * B.nonTrivConst h * ρ ^ h ∧
      2 * B.nonTrivConst h * ρ ^ h ≤
        14 * (Real.exp (4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h)) - 1) * ρ ^ h := by
  have htele : B.Delta_cube (2 * h) =
      4 * B.D_1 (2 * h) (2 * h) (2 * h) +
      2 * B.D_1 (2 * h) (2 * h) (4 * h) +
      B.D_1 (2 * h) (4 * h) (4 * h) := by
    have ht := B.cube_telescoping_D_1 (2 * h) (by omega)
    have h4 : 2 * (2 * h) = 4 * h := by omega
    rwa [h4] at ht
  have hcast2 : ((2 * h : ℕ) : ℝ) = 2 * (h : ℝ) := by push_cast; ring
  have hcast4 : ((4 * h : ℕ) : ℝ) = 2 * (2 * (h : ℝ)) := by push_cast; ring
  have hD1_h : S₁.defect (h : ℝ) = B.D_1 h (2 * h) (2 * h) := by
    unfold TraceClassSpectrum.defect D_1
    rw [← hS₁ h hh, ← hcast2, ← hS₁ (2 * h) (by omega)]
  have hD2_h : S₂.defect (h : ℝ) = B.D_1 h (2 * h) (4 * h) := by
    unfold TraceClassSpectrum.defect D_1
    rw [← hS₂ h hh, ← hcast2, ← hS₂ (2 * h) (by omega)]
  have hD3_h : S₃.defect (h : ℝ) = B.D_1 h (4 * h) (4 * h) := by
    unfold TraceClassSpectrum.defect D_1
    rw [← hS₃ h hh, ← hcast2, ← hS₃ (2 * h) (by omega)]
  have hD1_2h : B.D_1 (2 * h) (2 * h) (2 * h) = S₁.defect (2 * (h : ℝ)) := by
    unfold TraceClassSpectrum.defect D_1
    have h4 : 2 * (2 * h) = 4 * h := by omega
    rw [h4, hS₁ (2 * h) (by omega), hS₁ (4 * h) (by omega), hcast2, hcast4]
  have hD2_2h : B.D_1 (2 * h) (2 * h) (4 * h) = S₂.defect (2 * (h : ℝ)) := by
    unfold TraceClassSpectrum.defect D_1
    have h4 : 2 * (2 * h) = 4 * h := by omega
    rw [h4, hS₂ (2 * h) (by omega), hS₂ (4 * h) (by omega), hcast2, hcast4]
  have hD3_2h : B.D_1 (2 * h) (4 * h) (4 * h) = S₃.defect (2 * (h : ℝ)) := by
    unfold TraceClassSpectrum.defect D_1
    have h4 : 2 * (2 * h) = 4 * h := by omega
    rw [h4, hS₃ (2 * h) (by omega), hS₃ (4 * h) (by omega), hcast2, hcast4]
  have hρh_nn : 0 ≤ ρ ^ h := pow_nonneg hρ0 h
  have hs1 : S₁.defect (2 * (h : ℝ)) ≤ 2 * (Real.exp (B.Delta_cube h) - 1) * ρ ^ h := by
    have hb := S₁.defect_two_mul_le_of_excited_le hh hρ0 hb₁
    have he : Real.exp (S₁.defect (h : ℝ)) ≤ Real.exp (B.Delta_cube h) := by
      rw [hD1_h]; exact Real.exp_le_exp.mpr (B.D_1_half_square_le hh)
    nlinarith
  have hs2 : S₂.defect (2 * (h : ℝ)) ≤
      2 * (Real.exp (2 * B.Delta_cube h + (1 / 4 : ℝ) * B.Delta_cube (2 * h)) - 1) * ρ ^ h := by
    have hb := S₂.defect_two_mul_le_of_excited_le hh hρ0 hb₂
    have he : Real.exp (S₂.defect (h : ℝ)) ≤
        Real.exp (2 * B.Delta_cube h + (1 / 4 : ℝ) * B.Delta_cube (2 * h)) := by
      rw [hD2_h]; exact Real.exp_le_exp.mpr (B.D_1_half_rect_le hh)
    nlinarith
  have hs3 : S₃.defect (2 * (h : ℝ)) ≤
      2 * (Real.exp (4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h)) - 1) * ρ ^ h := by
    have hb := S₃.defect_two_mul_le_of_excited_le hh hρ0 hb₃
    have he : Real.exp (S₃.defect (h : ℝ)) ≤
        Real.exp (4 * B.Delta_cube h + (1 / 2 : ℝ) * B.Delta_cube (2 * h)) := by
      rw [hD3_h]; exact Real.exp_le_exp.mpr (B.D_1_half_double_le hh)
    nlinarith
  constructor
  · rw [htele, hD1_2h, hD2_2h, hD3_2h]
    unfold nonTrivConst
    linarith
  · have h7 := B.nonTrivConst_le_seven_mul hh
    nlinarith

/-- **Theorem 2B (§14 Weak Point (a) — Quantitative Existence of a Light Excited State):**
Whenever `h ≥ 1` and `Δ_cube(2h) > 0`, at least one of the three cross-sections
`(2h)×(2h)`, `(2h)×(4h)`, `(4h)×(4h)` carries an excited state `j ≠ topIdx` with
`λ_j / λ_top > 0`, `(λ_j / λ_top)^h ≥ Δ_cube(2h) / (2 C_h) > 0`, and explicit finite energy
upper bound `-ln(λ_j / λ_top) ≤ ln(2 C_h / Δ_cube(2h)) / h`. -/
theorem exists_excited_normEig_ge {h : ℕ} (hh : 1 ≤ h)
    (hpos : 0 < B.Delta_cube (2 * h))
    (S₁ S₂ S₃ : TraceClassSpectrum)
    (hS₁ : ∀ a : ℕ, 1 ≤ a → B.Z a (2 * h) (2 * h) = S₁.Z (a : ℝ))
    (hS₂ : ∀ a : ℕ, 1 ≤ a → B.Z a (2 * h) (4 * h) = S₂.Z (a : ℝ))
    (hS₃ : ∀ a : ℕ, 1 ≤ a → B.Z a (4 * h) (4 * h) = S₃.Z (a : ℝ)) :
    let Bval : ℝ := B.Delta_cube (2 * h) / (2 * B.nonTrivConst h)
    0 < Bval ∧ Bval < 1 ∧
    ((∃ j : ℕ, j ≠ S₁.topIdx ∧ Bval ≤ S₁.normEig j ^ h ∧
        -Real.log (S₁.normEig j) ≤ Real.log (2 * B.nonTrivConst h / B.Delta_cube (2 * h)) / (h : ℝ)) ∨
     (∃ j : ℕ, j ≠ S₂.topIdx ∧ Bval ≤ S₂.normEig j ^ h ∧
        -Real.log (S₂.normEig j) ≤ Real.log (2 * B.nonTrivConst h / B.Delta_cube (2 * h)) / (h : ℝ)) ∨
     (∃ j : ℕ, j ≠ S₃.topIdx ∧ Bval ≤ S₃.normEig j ^ h ∧
        -Real.log (S₃.normEig j) ≤ Real.log (2 * B.nonTrivConst h / B.Delta_cube (2 * h)) / (h : ℝ))) := by
  have hC_gt : B.Delta_cube (2 * h) < 2 * B.nonTrivConst h :=
    B.Delta_cube_lt_two_mul_nonTrivConst hh hpos
  have h2C_pos : 0 < 2 * B.nonTrivConst h := by linarith
  set Bval : ℝ := B.Delta_cube (2 * h) / (2 * B.nonTrivConst h)
  have hBval_pos : 0 < Bval := div_pos hpos h2C_pos
  have hBval_lt1 : Bval < 1 := (div_lt_one h2C_pos).mpr hC_gt
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have h_energy : ∀ (x : ℝ), 0 ≤ x → Bval ≤ x ^ h →
      -Real.log x ≤ Real.log (2 * B.nonTrivConst h / B.Delta_cube (2 * h)) / (h : ℝ) := by
    intro x hx0 hxh
    have hx_pos : 0 < x := by
      rcases eq_or_lt_of_le hx0 with rfl | hp
      · exfalso
        rw [zero_pow (by omega)] at hxh
        linarith
      · exact hp
    have hlog_le : Real.log Bval ≤ (h : ℝ) * Real.log x := by
      have := Real.log_le_log hBval_pos hxh
      rwa [Real.log_pow] at this
    have hinv : Real.log (2 * B.nonTrivConst h / B.Delta_cube (2 * h)) = -Real.log Bval := by
      dsimp only [Bval]
      rw [← Real.log_inv, inv_div]
    rw [hinv, le_div_iff₀ hh_pos]
    linarith
  refine ⟨hBval_pos, hBval_lt1, ?_⟩
  have hex : (∃ j : ℕ, j ≠ S₁.topIdx ∧ Bval ≤ S₁.normEig j ^ h) ∨
      (∃ j : ℕ, j ≠ S₂.topIdx ∧ Bval ≤ S₂.normEig j ^ h) ∨
      (∃ j : ℕ, j ≠ S₃.topIdx ∧ Bval ≤ S₃.normEig j ^ h) := by
    by_contra hnone
    push Not at hnone
    obtain ⟨h1, h2, h3⟩ := hnone
    set ρ₀ : ℝ := Bval ^ (1 / (h : ℝ))
    have hρ0_pos : 0 < ρ₀ := Real.rpow_pos_of_pos hBval_pos _
    have hρ0_pow : ρ₀ ^ h = Bval := by
      dsimp only [ρ₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hBval_pos.le,
        one_div_mul_cancel hh_pos.ne', Real.rpow_one]
    have hlt_of_pow : ∀ {x : ℝ}, x ^ h < Bval → x < ρ₀ := by
      intro x hx
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ hρ0_pos.le hge h
      linarith
    obtain ⟨ρ₁, hρ1_nn, hρ1_lt, hρ1_le⟩ :=
      S₁.exists_lt_of_excited_lt hρ0_pos (fun j hj => hlt_of_pow (h1 j hj))
    obtain ⟨ρ₂, _, hρ2_lt, hρ2_le⟩ :=
      S₂.exists_lt_of_excited_lt hρ0_pos (fun j hj => hlt_of_pow (h2 j hj))
    obtain ⟨ρ₃, _, hρ3_lt, hρ3_le⟩ :=
      S₃.exists_lt_of_excited_lt hρ0_pos (fun j hj => hlt_of_pow (h3 j hj))
    set ρ : ℝ := max ρ₁ (max ρ₂ ρ₃)
    have hρ_nn : 0 ≤ ρ := le_trans hρ1_nn (le_max_left _ _)
    have hρ_lt : ρ < ρ₀ := max_lt hρ1_lt (max_lt hρ2_lt hρ3_lt)
    have hbound := (B.delta_cube_two_mul_le_of_excited_le hh hρ_nn S₁ S₂ S₃ hS₁ hS₂ hS₃
      (fun j hj => le_trans (hρ1_le j hj) (le_max_left _ _))
      (fun j hj => le_trans (hρ2_le j hj) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (fun j hj => le_trans (hρ3_le j hj) (le_trans (le_max_right _ _) (le_max_right _ _)))).1
    have hρ_pow_lt : ρ ^ h < Bval := by
      rw [← hρ0_pow]
      exact pow_lt_pow_left₀ hρ_lt hρ_nn (by omega)
    have hmul_lt : 2 * B.nonTrivConst h * ρ ^ h < B.Delta_cube (2 * h) := by
      have hlt := mul_lt_mul_of_pos_left hρ_pow_lt h2C_pos
      have hcancel : 2 * B.nonTrivConst h * Bval = B.Delta_cube (2 * h) := by
        dsimp only [Bval]
        exact mul_div_cancel₀ _ h2C_pos.ne'
      linarith
    linarith
  rcases hex with ⟨j, hj, hge⟩ | ⟨j, hj, hge⟩ | ⟨j, hj, hge⟩
  · exact Or.inl ⟨j, hj, hge, h_energy _ (S₁.normEig_nonneg j) hge⟩
  · exact Or.inr (Or.inl ⟨j, hj, hge, h_energy _ (S₂.normEig_nonneg j) hge⟩)
  · exact Or.inr (Or.inr ⟨j, hj, hge, h_energy _ (S₃.normEig_nonneg j) hge⟩)

end BoxSystem3D

private lemma init_three_1_ok : checkInitRat (305 / 10000) (16 / 1000) = true := by decide +kernel
private lemma init_three_2_ok : checkInitRat (61 / 1000) (32 / 1000) = true := by decide +kernel
private lemma init_three_3_ok : checkInitRat (122 / 1000) (66 / 1000) = true := by decide +kernel

/-- **Theorem 2C (§14 Weak Point (a) — Simultaneous Strict Gap on All Three Cross-Sections
`{L×L, L×2L, 2L×2L}`):**
For ANY `L ≥ 1`, `Δ_cube(L) ≤ 122/1000` implies via `cube_telescoping_identity` and
`spectral_gap_of_defect_le_phi` that ALL THREE cross-sections `L×L`, `L×2L`, `2L×2L`
simultaneously satisfy strict defect bounds (`305/10000`, `61/1000`, `122/1000`), strict
excited-eigenvalue bounds (`(λ_j / λ_top)^L` ≤ `16/1000`, `32/1000`, `66/1000`), and strict
excited-sum bounds. -/
theorem three_cross_section_gap_of_delta_cube_le (B : BoxSystem3D) {L : ℕ} (hL : 1 ≤ L)
    (hCube : B.Delta_cube L ≤ (122 / 1000 : ℝ)) :
    (B.D_1 L L L ≤ (305 / 10000 : ℝ) ∧
      ∀ S₁ : TraceClassSpectrum,
        (∀ a : ℕ, 1 ≤ a → B.Z a L L = S₁.Z (a : ℝ)) →
        (∀ j : ℕ, j ≠ S₁.topIdx → S₁.normEig j ^ L ≤ (16 / 1000 : ℝ)) ∧
        S₁.excitedSum (L : ℝ) ≤ (16 / 1000 : ℝ)) ∧
    (B.D_1 L L (2 * L) ≤ (61 / 1000 : ℝ) ∧
      ∀ S₂ : TraceClassSpectrum,
        (∀ a : ℕ, 1 ≤ a → B.Z a L (2 * L) = S₂.Z (a : ℝ)) →
        (∀ j : ℕ, j ≠ S₂.topIdx → S₂.normEig j ^ L ≤ (32 / 1000 : ℝ)) ∧
        S₂.excitedSum (L : ℝ) ≤ (32 / 1000 : ℝ)) ∧
    (B.D_1 L (2 * L) (2 * L) ≤ (122 / 1000 : ℝ) ∧
      ∀ S₃ : TraceClassSpectrum,
        (∀ a : ℕ, 1 ≤ a → B.Z a (2 * L) (2 * L) = S₃.Z (a : ℝ)) →
        (∀ j : ℕ, j ≠ S₃.topIdx → S₃.normEig j ^ L ≤ (66 / 1000 : ℝ)) ∧
        S₃.excitedSum (L : ℝ) ≤ (66 / 1000 : ℝ)) := by
  have htele := B.cube_telescoping_D_1 L hL
  have hnn1 : 0 ≤ B.D_1 L L L := B.D_1_nonneg hL hL hL
  have hnn2 : 0 ≤ B.D_1 L L (2 * L) := B.D_1_nonneg hL hL (by omega)
  have hnn3 : 0 ≤ B.D_1 L (2 * L) (2 * L) := B.D_1_nonneg hL (by omega) (by omega)
  have hD1 : B.D_1 L L L ≤ (305 / 10000 : ℝ) := by linarith
  have hD2 : B.D_1 L L (2 * L) ≤ (61 / 1000 : ℝ) := by linarith
  have hD3 : B.D_1 L (2 * L) (2 * L) ≤ (122 / 1000 : ℝ) := by linarith
  have hphi1 : (305 / 10000 : ℝ) ≤ phi (16 / 1000 : ℝ) := by
    have := (checkInitRat_sound init_three_1_ok).2.2
    push_cast at this; exact this
  have hphi2 : (61 / 1000 : ℝ) ≤ phi (32 / 1000 : ℝ) := by
    have := (checkInitRat_sound init_three_2_ok).2.2
    push_cast at this; exact this
  have hphi3 : (122 / 1000 : ℝ) ≤ phi (66 / 1000 : ℝ) := by
    have := (checkInitRat_sound init_three_3_ok).2.2
    push_cast at this; exact this
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hcast : ((2 * L : ℕ) : ℝ) = 2 * (L : ℝ) := by push_cast; ring
  refine ⟨⟨hD1, fun S₁ hS₁ => ?_⟩, ⟨hD2, fun S₂ hS₂ => ?_⟩, ⟨hD3, fun S₃ hS₃ => ?_⟩⟩
  · have hSD : S₁.defect (L : ℝ) ≤ phi (16 / 1000 : ℝ) := by
      unfold TraceClassSpectrum.defect
      rw [← hS₁ L hL, ← hcast, ← hS₁ (2 * L) (by omega)]
      exact le_trans hD1 hphi1
    exact ⟨fun j hj => S₁.normEig_pow_le_of_defect_le_phi hL (by norm_num) (by norm_num) hSD j hj,
      S₁.excitedSum_le_of_defect_le_phi hL_ge1 (by norm_num) (by norm_num) hSD⟩
  · have hSD : S₂.defect (L : ℝ) ≤ phi (32 / 1000 : ℝ) := by
      unfold TraceClassSpectrum.defect
      rw [← hS₂ L hL, ← hcast, ← hS₂ (2 * L) (by omega)]
      exact le_trans hD2 hphi2
    exact ⟨fun j hj => S₂.normEig_pow_le_of_defect_le_phi hL (by norm_num) (by norm_num) hSD j hj,
      S₂.excitedSum_le_of_defect_le_phi hL_ge1 (by norm_num) (by norm_num) hSD⟩
  · have hSD : S₃.defect (L : ℝ) ≤ phi (66 / 1000 : ℝ) := by
      unfold TraceClassSpectrum.defect
      rw [← hS₃ L hL, ← hcast, ← hS₃ (2 * L) (by omega)]
      exact le_trans hD3 hphi3
    exact ⟨fun j hj => S₃.normEig_pow_le_of_defect_le_phi hL (by norm_num) (by norm_num) hSD j hj,
      S₃.excitedSum_le_of_defect_le_phi hL_ge1 (by norm_num) (by norm_num) hSD⟩

/-- **Combined Non-Triviality + Strict-Gap Sandwich on `{(2h)², (2h)×(4h), (4h)²}`:**
If `h ≥ 1` and `0 < Δ_cube(2h) ≤ 122/1000`, then at least one of the three cross-sections
`(2h)×(2h)`, `(2h)×(4h)`, `(4h)×(4h)` has a strictly gapped, finite-energy excited state
`j ≠ topIdx` satisfying BOTH
`(Δ_cube(2h) / (2 C_h))^2 ≤ (λ_j / λ_top)^(2h) ≤ 66/1000` (and hence
`-ln(66/1000)/(2h) ≤ -ln(λ_j / λ_top) ≤ ln(2 C_h / Δ_cube(2h))/h`). -/
theorem exists_gapped_finite_energy_excited_state (B : BoxSystem3D) {h : ℕ} (hh : 1 ≤ h)
    (hpos : 0 < B.Delta_cube (2 * h)) (hle : B.Delta_cube (2 * h) ≤ (122 / 1000 : ℝ))
    (S₁ S₂ S₃ : TraceClassSpectrum)
    (hS₁ : ∀ a : ℕ, 1 ≤ a → B.Z a (2 * h) (2 * h) = S₁.Z (a : ℝ))
    (hS₂ : ∀ a : ℕ, 1 ≤ a → B.Z a (2 * h) (4 * h) = S₂.Z (a : ℝ))
    (hS₃ : ∀ a : ℕ, 1 ≤ a → B.Z a (4 * h) (4 * h) = S₃.Z (a : ℝ)) :
    let Bval : ℝ := B.Delta_cube (2 * h) / (2 * B.nonTrivConst h)
    0 < Bval ∧ Bval < 1 ∧
    ((∃ j : ℕ, j ≠ S₁.topIdx ∧ Bval ≤ S₁.normEig j ^ h ∧ S₁.normEig j ^ (2 * h) ≤ (16 / 1000 : ℝ)) ∨
     (∃ j : ℕ, j ≠ S₂.topIdx ∧ Bval ≤ S₂.normEig j ^ h ∧ S₂.normEig j ^ (2 * h) ≤ (32 / 1000 : ℝ)) ∨
     (∃ j : ℕ, j ≠ S₃.topIdx ∧ Bval ≤ S₃.normEig j ^ h ∧ S₃.normEig j ^ (2 * h) ≤ (66 / 1000 : ℝ))) := by
  have hnt := B.exists_excited_normEig_ge hh hpos S₁ S₂ S₃ hS₁ hS₂ hS₃
  have hgap := three_cross_section_gap_of_delta_cube_le B (L := 2 * h) (by omega) hle
  have h4 : 2 * (2 * h) = 4 * h := by omega
  refine ⟨hnt.1, hnt.2.1, ?_⟩
  rcases hnt.2.2 with ⟨j, hj, hge, _⟩ | ⟨j, hj, hge, _⟩ | ⟨j, hj, hge, _⟩
  · exact Or.inl ⟨j, hj, hge, (hgap.1.2 S₁ hS₁).1 j hj⟩
  · refine Or.inr (Or.inl ⟨j, hj, hge, ?_⟩)
    exact (hgap.2.1.2 S₂ (by simpa [h4] using hS₂)).1 j hj
  · refine Or.inr (Or.inr ⟨j, hj, hge, ?_⟩)
    exact (hgap.2.2.2 S₃ (by simpa [h4] using hS₃)).1 j hj

end YM3DOneBoxT
