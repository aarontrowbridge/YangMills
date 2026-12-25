import YM3DOneBoxT

/-
A version of the one-box test that keeps centre-flux sectors apart, and the gain from half shifts. See `../sector_tests.pdf`.
That the Wilson theory satisfies `TwistedBoxSystem3D` is not formalised. The version with tilted tori is not formalised.
File names of internal notes in the comments refer to an unpublished workspace.
-/

/-!
# Flux-Aware 3D Box Test `T2` & Half-Shift Sector Projection (`T3`)

Lean 4 formalization of Claude's flux-aware box test `T2` (`work/claude/threed/flux/T2.md`,
`rec2.py`, `recursion.py`) and half-shift sector projection `T3` (`T2.md`, `t3.py`, `t4.py`),
built directly on top of the verified countable trace-class framework in `YM3DOneBoxT.lean`.

1. **Section 1 — The Four Trace-Class Facts of `T2.md`:**
   Directly on any countable `S : TraceClassSpectrum` with `N(t) = S.Z t = ∑' j, λ_j^t` (`t ≥ 1`, `v ≥ 1`):
   - `t2_fact1_submult`: `N(v t) ≤ N(t)^v`
   - `t2_log_convex_general` & `t2_fact2_log_convex`: `N(2 t) * (N(2 t) / N(t))^(2 (v - 1)) ≤ N(2 t v)`
   - `t2_fact3_half_lower`: `√(N(2 t)) ≤ N(t)`
   - `t2_fact4_gap_lower`: if `P = N(2 t) / N(t)² > 1/2`, then `(N(2 t) / (1 + r²))^v ≤ N(2 t v)`
     for ALL `r = S.effRatio t ∈ [0, 1)` (no `r ≤ 1/4` restriction needed!).
   - Soundness of Claude's exact interval lower-bound formula `lowBound` (`t2_lowBound_sound`)
     and log-convex interpolation upper bound `t2_interp_upper`.

2. **Section 2 — Twisted 3D Box System (`TwistedBoxSystem3D`) & Exact Fourier Inversion:**
   - 8 positive twisted partition functions `Z : Fin 2 → Fin 2 → Fin 2 → ℕ → ℕ → ℕ → ℝ`,
     Property 1 (sector transfer-matrix trace representation in all 3 directions `sector_transfer_dir`),
     Property 2 (full 3-axis permutation symmetry `ZVec_perm`).
   - Exact involutive 2D Fourier transform (`fourier_Z_from_N`, `fourier_N_from_Z`).
   - Exact forgetful projection `toBoxSystem3D : TwistedBoxSystem3D → BoxSystem3D`.

3. **Section 3 — Soundness of `T2` Step, LP Farkas Tightening & Master Mass-Gap Reduction:**
   - Interval enclosures `BoxIntervals` for all 8 `Z[k]` and 24 `N^i_{m;e}`.
   - Soundness of arbitrary nonnegative Farkas dual-certificate LP tightening (`lp_tightening_sound`)
     and direct interval propagation (`cheapTighten_valid`).
   - Soundness of one complete `T2` step (`t2_step_sound`: `(s, 2s, 2s), (2s, 2s, 2s) ↦ (v s, 2 v s, 2 v s), (2 v s, 2 v s, 2 v s)`),
     multi-step iteration (`t2_steps_sound`), and arbitrary interleaved step+LP derivations (`T2Reachable.valid`).
   - Master `T2` mass-gap reduction (`t2_master_mass_gap_of_cert`, `t2_master_mass_gap_lyapunov`,
     and direct corollaries for all certified `YM3DOneBoxT` thresholds `L2`, `L4`, `L8_126`,
     `L8_1268`, `L16`, `L64`, `L256`).

4. **Section 4 — Half-Shift Sector Projection (`T3`) & Concrete Infinite-Dimensional Witness:**
   - 1-axis (`half_shift_sector_trace_class`) and 2-axis (`half_shift_2d_sector_trace_class`)
     half-shift transfer-matrix sector projections via `TraceClassSpectrum.restrict`.
   - 4-sector excited-weight quadratic gain (`half_shift_excited_gain`).
   - Exact torus periodicity duality (`half_shift_torus_duality`):
     `ℤ · (t, h) + ℤ · (0, 2 h) = ℤ · (t, h) + ℤ · (2 t, 0)` in `ℤ × ℤ`.
   - Concrete infinite-dimensional `TwistedBoxSystem3D` witness `twistedGeomBoxSystem3D` with
     all 8 twisted partition functions strictly positive and non-trivial, certified end-to-end
     both directly at `L = 2` and via an actual `T2` step from `s₀ = 1` to `s' = 2`.
-/

set_option autoImplicit false

namespace YM3DT2Flux

open scoped BigOperators
open Finset Set Real YM3DOneBoxT

/-! ## Section 1: The Four Trace-Class Facts of `T2.md` -/

/-- Weighted 2-term AM-GM inequality `x^p * y^q ≤ p * x + q * y` for `x, y ≥ 0`, `p, q > 0`, `p + q = 1`. -/
lemma weighted_am_gm_two {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    x ^ p * y ^ q ≤ p * x + q * y := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [Real.zero_rpow hp.ne', zero_mul]
    nlinarith
  · rcases eq_or_lt_of_le hy with rfl | hypos
    · rw [Real.zero_rpow hq.ne', mul_zero]
      nlinarith
    · set M := p * x + q * y
      have hM : 0 < M := by positivity
      have h1 : Real.log (x / M) ≤ x / M - 1 := Real.log_le_sub_one_of_pos (div_pos hxpos hM)
      have h2 : Real.log (y / M) ≤ y / M - 1 := Real.log_le_sub_one_of_pos (div_pos hypos hM)
      have hsum : p * Real.log (x / M) + q * Real.log (y / M) ≤ 0 := by
        have hlin : p * (x / M - 1) + q * (y / M - 1) = 0 := by
          dsimp only [M]
          field_simp [hM.ne']
          linear_combination -M * hpq
        nlinarith
      have hprod_pos : 0 < (x / M) ^ p * (y / M) ^ q :=
        mul_pos (Real.rpow_pos_of_pos (div_pos hxpos hM) p)
          (Real.rpow_pos_of_pos (div_pos hypos hM) q)
      have hlog : Real.log ((x / M) ^ p * (y / M) ^ q) ≤ 0 := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos hxpos hM) p).ne'
              (Real.rpow_pos_of_pos (div_pos hypos hM) q).ne',
            Real.log_rpow (div_pos hxpos hM), Real.log_rpow (div_pos hypos hM)]
        exact hsum
      have hle1 : (x / M) ^ p * (y / M) ^ q ≤ 1 := by
        have := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_log hprod_pos, Real.exp_zero] at this
      have hrewrite : (x / M) ^ p * (y / M) ^ q = (x ^ p * y ^ q) / M := by
        rw [Real.div_rpow hxpos.le hM.le, Real.div_rpow hypos.le hM.le, div_mul_div_comm,
            ← Real.rpow_add hM, hpq, Real.rpow_one]
      rw [hrewrite, div_le_one hM] at hle1
      exact hle1

/-- Weighted finite-sum Hölder inequality:
`∑ i ∈ s, a_i^p * b_i^q ≤ (∑ i ∈ s, a_i)^p * (∑ i ∈ s, b_i)^q` for `p, q > 0`, `p + q = 1`. -/
lemma finset_holder_weighted {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    ∑ i ∈ s, a i ^ p * b i ^ q ≤ (∑ i ∈ s, a i) ^ p * (∑ i ∈ s, b i) ^ q := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hB : 0 ≤ B := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm i hi
    have hlhs : ∑ i ∈ s, a i ^ p * b i ^ q = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, Real.zero_rpow hp.ne', zero_mul]
    rw [hlhs, ← hA0, Real.zero_rpow hp.ne', zero_mul]
  · rcases eq_or_lt_of_le hB with hB0 | hBpos
    · have hb0 : ∀ i ∈ s, b i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0.symm i hi
      have hlhs : ∑ i ∈ s, a i ^ p * b i ^ q = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hb0 i hi, Real.zero_rpow hq.ne', mul_zero]
      rw [hlhs, ← hB0, Real.zero_rpow hq.ne', mul_zero]
    · have hpt : ∀ i ∈ s, (a i / A) ^ p * (b i / B) ^ q ≤ p * (a i / A) + q * (b i / B) :=
        fun i hi => weighted_am_gm_two (div_nonneg (ha i hi) hApos.le)
          (div_nonneg (hb i hi) hBpos.le) hp hq hpq
      have hsum := Finset.sum_le_sum hpt
      have hrhs : ∑ i ∈ s, (p * (a i / A) + q * (b i / B)) = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_div]
        change p * (A / A) + q * (B / B) = 1
        rw [div_self hApos.ne', div_self hBpos.ne', mul_one, mul_one, hpq]
      have hlhs : ∑ i ∈ s, (a i / A) ^ p * (b i / B) ^ q =
          (∑ i ∈ s, a i ^ p * b i ^ q) / (A ^ p * B ^ q) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Real.div_rpow (ha i hi) hApos.le, Real.div_rpow (hb i hi) hBpos.le, div_mul_div_comm]
      rw [hlhs, hrhs, div_le_one (mul_pos (Real.rpow_pos_of_pos hApos p)
        (Real.rpow_pos_of_pos hBpos q))] at hsum
      exact hsum

/-- **Fact 1 of `T2.md` (submultiplicativity / Hölder):**
For any countable trace-class spectrum `S`, `t ≥ 1`, and `v ≥ 1`, `S.Z (v * t) ≤ S.Z t ^ v`. -/
theorem t2_fact1_submult (S : TraceClassSpectrum) {t v : ℝ} (ht : 1 ≤ t) (hv : 1 ≤ v) :
    S.Z (v * t) ≤ S.Z t ^ v := by
  have hlog := S.log_Z_rpow_le ht hv
  have hvt : 1 ≤ v * t := by nlinarith
  have h1 : Real.log (S.Z (v * t)) ≤ Real.log (S.Z t ^ v) := by
    rwa [Real.log_rpow (S.Z_pos ht)]
  have hexp := Real.exp_le_exp.mpr h1
  rwa [Real.exp_log (S.Z_pos hvt), Real.exp_log (Real.rpow_pos_of_pos (S.Z_pos ht) v)] at hexp

/-- **General log-convexity of `t ↦ ln S.Z t` on `[1, ∞)`:**
For any `1 ≤ t₁`, `1 ≤ t₂`, and `θ ∈ [0, 1]`,
`S.Z ((1 - θ) * t₁ + θ * t₂) ≤ S.Z t₁ ^ (1 - θ) * S.Z t₂ ^ θ`. -/
theorem t2_log_convex_general (S : TraceClassSpectrum) {t₁ t₂ θ : ℝ}
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    S.Z ((1 - θ) * t₁ + θ * t₂) ≤ S.Z t₁ ^ (1 - θ) * S.Z t₂ ^ θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp
  · rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
    · simp
    · have hp : 0 < 1 - θ := by linarith
      have ht_comb : 1 ≤ (1 - θ) * t₁ + θ * t₂ := by nlinarith
      have hfin : ∀ n : ℕ,
          (S.truncShift n).Z ((1 - θ) * t₁ + θ * t₂) ≤
            (S.truncShift n).Z t₁ ^ (1 - θ) * (S.truncShift n).Z t₂ ^ θ := by
        intro n
        unfold PosSpectrum.Z
        have hpt : ∀ i ∈ (Finset.univ : Finset (Fin (n + (S.topIdx + 1)))),
            (S.truncShift n).eig i ^ ((1 - θ) * t₁ + θ * t₂) =
            ((S.truncShift n).eig i ^ t₁) ^ (1 - θ) * ((S.truncShift n).eig i ^ t₂) ^ θ := by
          intro i _
          have hnn : 0 ≤ (S.truncShift n).eig i := (S.truncShift n).nonneg i
          rcases eq_or_lt_of_le hnn with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
                Real.zero_rpow hp.ne', zero_mul]
          · rw [← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
            congr 1; ring
        rw [Finset.sum_congr rfl hpt]
        exact finset_holder_weighted Finset.univ
          (fun i => (S.truncShift n).eig i ^ t₁)
          (fun i => (S.truncShift n).eig i ^ t₂)
          (fun i _ => Real.rpow_nonneg ((S.truncShift n).nonneg i) t₁)
          (fun i _ => Real.rpow_nonneg ((S.truncShift n).nonneg i) t₂)
          hp hθ_pos (by ring)
      have hlhs := S.tendsto_truncShift_Z ht_comb
      have hrhs : Filter.Tendsto
          (fun n : ℕ => (S.truncShift n).Z t₁ ^ (1 - θ) * (S.truncShift n).Z t₂ ^ θ)
          Filter.atTop (nhds (S.Z t₁ ^ (1 - θ) * S.Z t₂ ^ θ)) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (S.truncShift n).Z t₁ ^ (1 - θ))
            Filter.atTop (nhds (S.Z t₁ ^ (1 - θ))) :=
          (ContinuousAt.rpow continuousAt_id continuousAt_const
            (Or.inl (S.Z_pos ht₁).ne')).tendsto.comp (S.tendsto_truncShift_Z ht₁)
        have h2 : Filter.Tendsto (fun n : ℕ => (S.truncShift n).Z t₂ ^ θ)
            Filter.atTop (nhds (S.Z t₂ ^ θ)) :=
          (ContinuousAt.rpow continuousAt_id continuousAt_const
            (Or.inl (S.Z_pos ht₂).ne')).tendsto.comp (S.tendsto_truncShift_Z ht₂)
        exact h1.mul h2
      exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hfin)

/-- **Log-convex interpolation upper bound** (used in `rec2.py` for `1 ≤ v ≤ 2`):
`S.Z (v * t) ≤ S.Z t ^ (2 - v) * S.Z (2 * t) ^ (v - 1)`. -/
theorem t2_interp_upper (S : TraceClassSpectrum) {t v : ℝ} (ht : 1 ≤ t) (hv1 : 1 ≤ v) (hv2 : v ≤ 2) :
    S.Z (v * t) ≤ S.Z t ^ (2 - v) * S.Z (2 * t) ^ (v - 1) := by
  have h := t2_log_convex_general S ht (by linarith : 1 ≤ 2 * t) (by linarith : 0 ≤ v - 1)
    (by linarith : v - 1 ≤ 1)
  have h1 : (1 - (v - 1)) * t + (v - 1) * (2 * t) = v * t := by ring
  have h2 : 1 - (v - 1) = 2 - v := by ring
  rwa [h1, h2] at h

/-- **Fact 2 of `T2.md` (log-convexity lower bound):**
For any countable trace-class spectrum `S`, `t ≥ 1`, and `v ≥ 1`:
`S.Z (2 * t) * (S.Z (2 * t) / S.Z t) ^ (2 * (v - 1)) ≤ S.Z (2 * t * v)`. -/
theorem t2_fact2_log_convex (S : TraceClassSpectrum) {t v : ℝ} (ht : 1 ≤ t) (hv : 1 ≤ v) :
    S.Z (2 * t) * (S.Z (2 * t) / S.Z t) ^ (2 * (v - 1)) ≤ S.Z (2 * t * v) := by
  have hden : 0 < 2 * v - 1 := by linarith
  have h2t : 1 ≤ 2 * t := by linarith
  have h2tv : 1 ≤ 2 * t * v := by nlinarith
  set θ := (1 : ℝ) / (2 * v - 1)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one hden]
    linarith
  have hcomb : (1 - θ) * t + θ * (2 * t * v) = 2 * t := by
    dsimp only [θ]
    field_simp [hden.ne']
    ring
  have hconv := t2_log_convex_general S ht h2tv hθ0 hθ1
  rw [hcomb] at hconv
  have hpow := Real.rpow_le_rpow (S.Z_pos h2t).le hconv hden.le
  rw [Real.mul_rpow (Real.rpow_nonneg (S.Z_pos ht).le _) (Real.rpow_nonneg (S.Z_pos h2tv).le _),
      ← Real.rpow_mul (S.Z_pos ht).le, ← Real.rpow_mul (S.Z_pos h2tv).le] at hpow
  have hexp1 : (1 - θ) * (2 * v - 1) = 2 * (v - 1) := by
    dsimp only [θ]
    field_simp [hden.ne']
    ring
  have hexp2 : θ * (2 * v - 1) = 1 := by
    dsimp only [θ]
    field_simp [hden.ne']
  rw [hexp1, hexp2, Real.rpow_one] at hpow
  have hZt_pow : 0 < S.Z t ^ (2 * (v - 1)) := Real.rpow_pos_of_pos (S.Z_pos ht) _
  have hdiv : S.Z (2 * t) ^ (2 * v - 1) / S.Z t ^ (2 * (v - 1)) ≤ S.Z (2 * t * v) := by
    rw [div_le_iff₀ hZt_pow]
    linarith
  have hlhs_eq : S.Z (2 * t) * (S.Z (2 * t) / S.Z t) ^ (2 * (v - 1)) =
      S.Z (2 * t) ^ (2 * v - 1) / S.Z t ^ (2 * (v - 1)) := by
    rw [Real.div_rpow (S.Z_pos h2t).le (S.Z_pos ht).le, mul_div_assoc']
    congr 1
    rw [← Real.rpow_one_add' (S.Z_pos h2t).le (by linarith : 1 + 2 * (v - 1) ≠ 0)]
    congr 1; ring
  rwa [hlhs_eq]

/-- **Fact 3 of `T2.md` (half-time lower bound):**
For any countable trace-class spectrum `S` and `t ≥ 1`, `√(S.Z (2 * t)) ≤ S.Z t`. -/
theorem t2_fact3_half_lower (S : TraceClassSpectrum) {t : ℝ} (ht : 1 ≤ t) :
    Real.sqrt (S.Z (2 * t)) ≤ S.Z t := by
  have hD := S.defect_nonneg ht
  unfold TraceClassSpectrum.defect at hD
  have h2t : 1 ≤ 2 * t := by linarith
  have hlog : Real.log (S.Z (2 * t)) ≤ Real.log (S.Z t ^ 2) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hsq : S.Z (2 * t) ≤ S.Z t ^ 2 := by
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (S.Z_pos h2t), Real.exp_log (sq_pos_of_pos (S.Z_pos ht))] at hexp
  calc Real.sqrt (S.Z (2 * t)) ≤ Real.sqrt (S.Z t ^ 2) := Real.sqrt_le_sqrt hsq
    _ = S.Z t := Real.sqrt_sq (S.Z_pos ht).le

/-- Power-1/2 form of Fact 3: `S.Z (2 * t) ^ (1 / 2) ≤ S.Z t`. -/
theorem t2_fact3_rpow_half (S : TraceClassSpectrum) {t : ℝ} (ht : 1 ≤ t) :
    S.Z (2 * t) ^ (1 / 2 : ℝ) ≤ S.Z t := by
  rw [← Real.sqrt_eq_rpow]
  exact t2_fact3_half_lower S ht

/-- Purity-defect equivalence `1/2 < S.purity t ↔ S.defect t < ln 2` on `TraceClassSpectrum`. -/
lemma traceClass_purity_gt_half_iff (S : TraceClassSpectrum) {t : ℝ} (ht : 1 ≤ t) :
    1 / 2 < S.purity t ↔ S.defect t < Real.log 2 := by
  rw [S.defect_eq_neg_log_purity ht]
  constructor
  · intro h
    have hlog := Real.log_lt_log (by norm_num) h
    rw [one_div, Real.log_inv] at hlog
    linarith
  · intro h
    have hlog : Real.log (1 / 2) < Real.log (S.purity t) := by
      rw [one_div, Real.log_inv]
      linarith
    exact (Real.log_lt_log_iff (by norm_num) (S.purity_pos ht)).mp hlog

/-- Purity `P(t) ≤ 1` for every countable trace-class spectrum (`t ≥ 1`). -/
lemma traceClass_purity_le_one (S : TraceClassSpectrum) {t : ℝ} (ht : 1 ≤ t) :
    S.purity t ≤ 1 := by
  unfold TraceClassSpectrum.purity
  rw [div_le_one (sq_pos_of_pos (S.Z_pos ht))]
  have h := t2_fact3_half_lower S ht
  have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (S.Z (2 * t)), S.Z_pos ht]) h
  rwa [Real.sq_sqrt (S.Z_pos (by linarith)).le] at hsq

/-- Exact purity relation `P(t) = (1 + r²) / (1 + r)²` for `r = S.effRatio t`. -/
lemma traceClass_purity_eq_effRatio (S : TraceClassSpectrum) {t : ℝ} (ht : 1 ≤ t)
    (hD : S.defect t < Real.log 2) :
    S.purity t = (1 + S.effRatio t ^ 2) / (1 + S.effRatio t) ^ 2 := by
  have hr : 0 ≤ S.effRatio t ∧ S.effRatio t < 1 := phiInv_mem_Ico (S.defect_nonneg ht) hD
  have hphi : phi (S.effRatio t) = S.defect t := phi_phiInv (S.defect_nonneg ht) hD
  have hexp := congrArg (fun x => Real.exp (-x)) hphi
  rw [exp_neg_phi (by linarith [hr.1]), S.defect_eq_neg_log_purity ht, neg_neg,
      Real.exp_log (S.purity_pos ht)] at hexp
  exact hexp.symm

/-- Quadratic excited-weight bound on `TraceClassSpectrum`:
`S.Z (2 * t) ≤ λ_top^(2 t) * (1 + S.excitedSum t ^ 2)`. -/
lemma traceClass_Z_two_le_top_mul_one_add_sq_excitedSum (S : TraceClassSpectrum) {t : ℝ} (ht : 1 ≤ t) :
    S.Z (2 * t) ≤ S.lam S.topIdx ^ (2 * t) * (1 + S.excitedSum t ^ 2) := by
  have h2t : 1 ≤ 2 * t := by linarith
  have hfin : ∀ n : ℕ,
      (S.truncShift n).Z (2 * t) ≤
        S.lam S.topIdx ^ (2 * t) * (1 + (S.truncShift n).excitedSum t ^ 2) := by
    intro n
    have hz := (S.truncShift n).Z_two_eq_top_mul t
    have hsq := (S.truncShift n).excitedSqSum_le_sq_excitedSum t
    change (S.truncShift n).Z (2 * t) =
      S.lam S.topIdx ^ (2 * t) * (1 + (S.truncShift n).excitedSqSum t) at hz
    rw [hz]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg S.top_pos.le _)
  have hlhs := S.tendsto_truncShift_Z h2t
  have hrhs : Filter.Tendsto
      (fun n : ℕ => S.lam S.topIdx ^ (2 * t) * (1 + (S.truncShift n).excitedSum t ^ 2))
      Filter.atTop (nhds (S.lam S.topIdx ^ (2 * t) * (1 + S.excitedSum t ^ 2))) := by
    have h1 := ((S.tendsto_truncShift_excitedSum ht).pow 2).const_add 1
    exact h1.const_mul (S.lam S.topIdx ^ (2 * t))
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hfin)

/-- **Fact 4 of `T2.md` (gap lower bound — valid for ALL `r ∈ [0, 1)`, no `r ≤ 1/4` restriction!):**
If `t ≥ 1`, `v ≥ 1`, and `1/2 < S.purity t`, then for `r = S.effRatio t`:
`(S.Z (2 * t) / (1 + r²))^v ≤ S.Z (2 * t * v)`. -/
theorem t2_fact4_gap_lower (S : TraceClassSpectrum) {t v : ℝ} (ht : 1 ≤ t) (hv : 1 ≤ v)
    (hP : 1 / 2 < S.purity t) :
    (S.Z (2 * t) / (1 + S.effRatio t ^ 2)) ^ v ≤ S.Z (2 * t * v) := by
  have hD : S.defect t < Real.log 2 := (traceClass_purity_gt_half_iff S ht).mp hP
  have hA := (S.excitedSum_le_effRatio ht hD).1
  have hA_nn := S.excitedSum_nonneg t
  have hsq_le : S.excitedSum t ^ 2 ≤ S.effRatio t ^ 2 :=
    sq_le_sq' (by linarith [hA_nn, hA]) hA
  have hZ2_le : S.Z (2 * t) ≤ S.lam S.topIdx ^ (2 * t) * (1 + S.effRatio t ^ 2) :=
    le_trans (traceClass_Z_two_le_top_mul_one_add_sq_excitedSum S ht)
      (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg S.top_pos.le _))
  have hden : 0 < 1 + S.effRatio t ^ 2 := by nlinarith [sq_nonneg (S.effRatio t)]
  have htop_ge : S.Z (2 * t) / (1 + S.effRatio t ^ 2) ≤ S.lam S.topIdx ^ (2 * t) :=
    (div_le_iff₀ hden).mpr hZ2_le
  have hpow := Real.rpow_le_rpow (div_nonneg (S.Z_pos (by linarith)).le hden.le) htop_ge (by linarith : 0 ≤ v)
  rw [← Real.rpow_mul S.top_pos.le] at hpow
  have hZ2tv : S.lam S.topIdx ^ (2 * t * v) ≤ S.Z (2 * t * v) := by
    rw [S.Z_eq_top_mul (by nlinarith : 1 ≤ 2 * t * v)]
    have hnn := S.excitedSum_nonneg (2 * t * v)
    have hpos := Real.rpow_pos_of_pos S.top_pos (2 * t * v)
    nlinarith
  exact le_trans hpow hZ2tv

/-- Claude's purity-to-ratio inverse `r(P) = φ⁻¹(-ln P)` on `(1/2, 1]`. -/
noncomputable def rP (P : ℝ) : ℝ :=
  phiInv (-Real.log P)

lemma rP_one : rP 1 = 0 := by
  simp [rP, phiInv_zero]

/-- Exact algebraic agreement between `rP P` and Claude's formula `(P - √(2 P - 1)) / (1 - P)`
in `recursion.py` / `rec2.py` for `1/2 < P < 1`. -/
lemma rP_eq_claude {P : ℝ} (hP0 : 1 / 2 < P) (hP1 : P < 1) :
    rP P = (P - Real.sqrt (2 * P - 1)) / (1 - P) := by
  unfold rP phiInv
  rw [neg_neg, Real.exp_log (by linarith)]
  set s := Real.sqrt (2 * P - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 2 * P - 1 := Real.sq_sqrt (by linarith)
  have h1s : 1 + s ≠ 0 := by linarith
  have h1P : 1 - P ≠ 0 := by linarith
  field_simp [h1s, h1P]
  nlinarith [hs_sq]

/-- Claude's exact interval lower-bound function `low(l2, h1, v)` from `rec2.py` (Facts 2 & 4):
bounds `N(2 t v)` from below given `l2 ≤ N(2 t)` and `N(t) ≤ h1`. -/
noncomputable def lowBound (l2 h1 v : ℝ) : ℝ :=
  if l2 ≤ 0 then 0
  else
    let c := l2 * (l2 / h1) ^ (2 * (v - 1))
    if 1 / 2 < l2 / h1 ^ 2 then
      max c ((l2 / (1 + rP (min (l2 / h1 ^ 2) 1) ^ 2)) ^ v)
    else c

lemma lowBound_nonneg (l2 h1 v : ℝ) (hh1 : 0 ≤ h1) : 0 ≤ lowBound l2 h1 v := by
  unfold lowBound
  split_ifs with h0 hP
  · exact le_rfl
  · exact le_trans (mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg (by linarith) hh1) _))
      (le_max_left _ _)
  · exact mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg (by linarith) hh1) _)

/-- **Soundness of Claude's `lowBound` (combining Facts 2 & 4):**
For any countable trace-class spectrum `S`, `t ≥ 1`, `v ≥ 1`, if `l2 ≤ S.Z (2 * t)` and
`S.Z t ≤ h1`, then `lowBound l2 h1 v ≤ S.Z (2 * t * v)`. -/
theorem t2_lowBound_sound (S : TraceClassSpectrum) {t v l2 h1 : ℝ}
    (ht : 1 ≤ t) (hv : 1 ≤ v) (hl2 : l2 ≤ S.Z (2 * t)) (hh1 : S.Z t ≤ h1) :
    lowBound l2 h1 v ≤ S.Z (2 * t * v) := by
  have h2tv : 1 ≤ 2 * t * v := by nlinarith
  have hZt_pos : 0 < S.Z t := S.Z_pos ht
  have hh1_pos : 0 < h1 := lt_of_lt_of_le hZt_pos hh1
  unfold lowBound
  split_ifs with h0 hP
  · exact (S.Z_pos h2tv).le
  · have hl2_pos : 0 < l2 := by linarith
    have hc_le : l2 * (l2 / h1) ^ (2 * (v - 1)) ≤ S.Z (2 * t * v) := by
      have hratio : l2 / h1 ≤ S.Z (2 * t) / S.Z t :=
        div_le_div₀ (S.Z_pos (by linarith)).le hl2 hZt_pos hh1
      have hpow := Real.rpow_le_rpow (div_nonneg hl2_pos.le hh1_pos.le) hratio (by linarith : 0 ≤ 2 * (v - 1))
      calc l2 * (l2 / h1) ^ (2 * (v - 1))
          ≤ S.Z (2 * t) * (S.Z (2 * t) / S.Z t) ^ (2 * (v - 1)) :=
            mul_le_mul hl2 hpow (Real.rpow_nonneg (div_nonneg hl2_pos.le hh1_pos.le) _)
              (S.Z_pos (by linarith)).le
        _ ≤ S.Z (2 * t * v) := t2_fact2_log_convex S ht hv
    refine max_le hc_le ?_
    have hP_le_pur : l2 / h1 ^ 2 ≤ S.purity t := by
      unfold TraceClassSpectrum.purity
      exact div_le_div₀ (S.Z_pos (by linarith)).le hl2 (sq_pos_of_pos hZt_pos)
        (sq_le_sq' (by linarith) hh1)
    have hP_le_one : l2 / h1 ^ 2 ≤ 1 := le_trans hP_le_pur (traceClass_purity_le_one S ht)
    rw [min_eq_left hP_le_one]
    have hpur_gt : 1 / 2 < S.purity t := lt_of_lt_of_le hP hP_le_pur
    have hD_lt : S.defect t < Real.log 2 := (traceClass_purity_gt_half_iff S ht).mp hpur_gt
    have hneg_log_le : S.defect t ≤ -Real.log (l2 / h1 ^ 2) := by
      rw [S.defect_eq_neg_log_purity ht, neg_le_neg_iff]
      exact Real.log_le_log (by linarith) hP_le_pur
    have hneg_log_lt : -Real.log (l2 / h1 ^ 2) < Real.log 2 := by
      have h1 : Real.log (1 / 2) < Real.log (l2 / h1 ^ 2) := Real.log_lt_log (by norm_num) hP
      rw [one_div, Real.log_inv] at h1
      linarith
    have hr_le : S.effRatio t ≤ rP (l2 / h1 ^ 2) := by
      unfold TraceClassSpectrum.effRatio rP
      exact strictMonoOn_phiInv.monotoneOn
        ⟨S.defect_nonneg ht, hD_lt⟩
        ⟨le_trans (S.defect_nonneg ht) hneg_log_le, hneg_log_lt⟩
        hneg_log_le
    have hr_nn : 0 ≤ S.effRatio t := (phiInv_mem_Ico (S.defect_nonneg ht) hD_lt).1
    have hsq_le : S.effRatio t ^ 2 ≤ rP (l2 / h1 ^ 2) ^ 2 :=
      sq_le_sq' (by linarith) hr_le
    have hbase : l2 / (1 + rP (l2 / h1 ^ 2) ^ 2) ≤ S.Z (2 * t) / (1 + S.effRatio t ^ 2) :=
      div_le_div₀ (S.Z_pos (by linarith)).le hl2 (by nlinarith [sq_nonneg (S.effRatio t)]) (by linarith)
    calc (l2 / (1 + rP (l2 / h1 ^ 2) ^ 2)) ^ v
        ≤ (S.Z (2 * t) / (1 + S.effRatio t ^ 2)) ^ v :=
          Real.rpow_le_rpow (div_nonneg hl2_pos.le (by nlinarith [sq_nonneg (rP (l2 / h1 ^ 2))])) hbase (by linarith)
      _ ≤ S.Z (2 * t * v) := t2_fact4_gap_lower S ht hv hpur_gt
  · have hl2_pos : 0 < l2 := by linarith
    have hratio : l2 / h1 ≤ S.Z (2 * t) / S.Z t :=
      div_le_div₀ (S.Z_pos (by linarith)).le hl2 hZt_pos hh1
    have hpow := Real.rpow_le_rpow (div_nonneg hl2_pos.le hh1_pos.le) hratio (by linarith : 0 ≤ 2 * (v - 1))
    calc l2 * (l2 / h1) ^ (2 * (v - 1))
        ≤ S.Z (2 * t) * (S.Z (2 * t) / S.Z t) ^ (2 * (v - 1)) :=
          mul_le_mul hl2 hpow (Real.rpow_nonneg (div_nonneg hl2_pos.le hh1_pos.le) _)
            (S.Z_pos (by linarith)).le
      _ ≤ S.Z (2 * t * v) := t2_fact2_log_convex S ht hv

/-! ## Section 2: Twisted 3D Box System (`TwistedBoxSystem3D`) & Exact Fourier Sector Inversion -/

/-- The 2D `ℤ₂ × ℤ₂` twisted Fourier projection matching `T2.md` Property 1 and `recursion.py`:
`N_{e₁, e₂} = ¼ ∑_{k₁, k₂} (-1)^{e₁ k₂ + e₂ k₁} Z[k₁, k₂]`. -/
noncomputable def fourier2 (f : Fin 2 → Fin 2 → ℝ) (e₁ e₂ : Fin 2) : ℝ :=
  (1 / 4 : ℝ) * ∑ k₁ : Fin 2, ∑ k₂ : Fin 2,
    (-1 : ℝ) ^ (e₁.val * k₂.val + e₂.val * k₁.val) * f k₁ k₂

/-- Exact inverse of `fourier2`:
`Z[k₁, k₂] = ∑_{e₁, e₂} (-1)^{e₁ k₂ + e₂ k₁} N_{e₁, e₂}`. -/
def invFourier2 (g : Fin 2 → Fin 2 → ℝ) (k₁ k₂ : Fin 2) : ℝ :=
  ∑ e₁ : Fin 2, ∑ e₂ : Fin 2,
    (-1 : ℝ) ^ (e₁.val * k₂.val + e₂.val * k₁.val) * g e₁ e₂

lemma invFourier2_fourier2 (f : Fin 2 → Fin 2 → ℝ) (k₁ k₂ : Fin 2) :
    invFourier2 (fourier2 f) k₁ k₂ = f k₁ k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp [invFourier2, fourier2, Fin.sum_univ_two] <;> ring

lemma fourier2_invFourier2 (g : Fin 2 → Fin 2 → ℝ) (e₁ e₂ : Fin 2) :
    fourier2 (invFourier2 g) e₁ e₂ = g e₁ e₂ := by
  fin_cases e₁ <;> fin_cases e₂ <;>
    simp [invFourier2, fourier2, Fin.sum_univ_two] <;> ring

/-- Twist vector `k ∈ {0, 1}³`. -/
abbrev Twist := Fin 3 → Fin 2

/-- Untwisted sector `k = (0, 0, 0)`. -/
def untwisted : Twist := fun _ => 0

/-- Sector index `(m, e₁, e₂) ∈ {0, 1}³` for a fixed time direction. -/
abbrev SectorIdx := Fin 2 × Fin 2 × Fin 2

/-- The two spatial axes `(j, l)` complementary to time direction `i : Fin 3`, matching `recursion.py`. -/
def otherAxes : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

/-- Insert twist components `(m, k₁, k₂)` along time direction `i` and spatial directions `otherAxes i`. -/
def insertAxis : Fin 3 → Fin 2 → Fin 2 → Fin 2 → Twist
  | 0, m, k₁, k₂ => ![m, k₁, k₂]
  | 1, m, k₁, k₂ => ![k₁, m, k₂]
  | 2, m, k₁, k₂ => ![k₁, k₂, m]

/-- Insert side lengths `(t, b, c)` along time direction `i` and spatial directions `otherAxes i`. -/
def insertLen : Fin 3 → ℕ → ℕ → ℕ → (Fin 3 → ℕ)
  | 0, t, b, c => ![t, b, c]
  | 1, t, b, c => ![b, t, c]
  | 2, t, b, c => ![b, c, t]

/-- A 3D reflection-positive symmetric twisted box system (`T2.md`, Properties 1 & 2):
8 positive twisted partition functions `Z[k₀, k₁, k₂](a₀, a₁, a₂)`, symmetric under permuting
the 3 directions together with their twists, such that every electric/magnetic flux sector
projection `N^i_{m; e₁, e₂}` is the trace of `T^{a_i}` for a countable trace-class `T ≥ 0`. -/
structure TwistedBoxSystem3D where
  Z : Fin 2 → Fin 2 → Fin 2 → ℕ → ℕ → ℕ → ℝ
  Z_pos : ∀ k₀ k₁ k₂ a₀ a₁ a₂, 1 ≤ a₀ → 1 ≤ a₁ → 1 ≤ a₂ → 0 < Z k₀ k₁ k₂ a₀ a₁ a₂
  symm12 : ∀ k₀ k₁ k₂ a₀ a₁ a₂, 1 ≤ a₀ → 1 ≤ a₁ → 1 ≤ a₂ →
    Z k₀ k₁ k₂ a₀ a₁ a₂ = Z k₁ k₀ k₂ a₁ a₀ a₂
  symm13 : ∀ k₀ k₁ k₂ a₀ a₁ a₂, 1 ≤ a₀ → 1 ≤ a₁ → 1 ≤ a₂ →
    Z k₀ k₁ k₂ a₀ a₁ a₂ = Z k₂ k₁ k₀ a₂ a₁ a₀
  sector_transfer : ∀ m e₁ e₂ : Fin 2, ∀ b c : ℕ, 1 ≤ b → 1 ≤ c →
    ∃ S : TraceClassSpectrum,
      ∀ a : ℕ, 1 ≤ a →
        fourier2 (fun k₁ k₂ => Z m k₁ k₂ a b c) e₁ e₂ = S.Z (a : ℝ)

namespace TwistedBoxSystem3D

variable (B : TwistedBoxSystem3D)

/-- Vectorized access to `B.Z` indexed by `k : Twist` and `a : Fin 3 → ℕ`. -/
def ZVec (k : Twist) (a : Fin 3 → ℕ) : ℝ :=
  B.Z (k 0) (k 1) (k 2) (a 0) (a 1) (a 2)

/-- Sector trace `N^i_{m; e₁, e₂}(a)` in direction `i : Fin 3` (`T2.md`, Property 1). -/
noncomputable def sectorN (i : Fin 3) (s : SectorIdx) (a : Fin 3 → ℕ) : ℝ :=
  fourier2 (fun k₁ k₂ => B.ZVec (insertAxis i s.1 k₁ k₂) a) s.2.1 s.2.2

lemma ZVec_pos (k : Twist) {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d) : 0 < B.ZVec k a :=
  B.Z_pos (k 0) (k 1) (k 2) (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2)

lemma symm23 (k₀ k₁ k₂ : Fin 2) {a₀ a₁ a₂ : ℕ} (h₀ : 1 ≤ a₀) (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) :
    B.Z k₀ k₁ k₂ a₀ a₁ a₂ = B.Z k₀ k₂ k₁ a₀ a₂ a₁ := by
  calc B.Z k₀ k₁ k₂ a₀ a₁ a₂
      = B.Z k₁ k₀ k₂ a₁ a₀ a₂ := B.symm12 k₀ k₁ k₂ a₀ a₁ a₂ h₀ h₁ h₂
    _ = B.Z k₂ k₀ k₁ a₂ a₀ a₁ := B.symm13 k₁ k₀ k₂ a₁ a₀ a₂ h₁ h₀ h₂
    _ = B.Z k₀ k₂ k₁ a₀ a₂ a₁ := B.symm12 k₂ k₀ k₁ a₂ a₀ a₁ h₂ h₀ h₁

/-- **Property 2 (full 3-axis permutation symmetry):**
Permuting the 3 directions by ANY `σ : Equiv.Perm (Fin 3)` permutes `k` and `a` together. -/
theorem ZVec_perm (σ : Equiv.Perm (Fin 3)) (k : Twist) {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d) :
    B.ZVec (k ∘ σ) (a ∘ σ) = B.ZVec k a := by
  unfold ZVec
  dsimp only [Function.comp_apply]
  have h0 : 1 ≤ a 0 := ha 0
  have h1 : 1 ≤ a 1 := ha 1
  have h2 : 1 ≤ a 2 := ha 2
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; omega
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; omega
  generalize hs0 : σ 0 = i0 at h01 h02 ⊢
  generalize hs1 : σ 1 = i1 at h01 h12 ⊢
  generalize hs2 : σ 2 = i2 at h02 h12 ⊢
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> dsimp only at h01 h02 h12 ⊢
  all_goals first
    | contradiction
    | rfl
    | exact (B.symm12 _ _ _ _ _ _ h0 h1 h2).symm
    | exact (B.symm13 _ _ _ _ _ _ h0 h1 h2).symm
    | exact (B.symm23 _ _ _ h0 h1 h2).symm
    | exact (B.symm12 _ _ _ _ _ _ h1 h2 h0).trans (B.symm13 _ _ _ _ _ _ h0 h1 h2).symm
    | exact (B.symm12 _ _ _ _ _ _ h2 h0 h1).trans (B.symm23 _ _ _ h0 h1 h2).symm

/-- **Exact Fourier inversion (`Z` from `N`):**
In every direction `i : Fin 3`, `Z[k]` is the exact inverse Fourier sum of `N^i`. -/
theorem fourier_Z_from_N (i : Fin 3) (k : Twist) (a : Fin 3 → ℕ) :
    B.ZVec k a =
      invFourier2 (fun e₁ e₂ => B.sectorN i (k i, e₁, e₂) a)
        (k (otherAxes i).1) (k (otherAxes i).2) := by
  unfold sectorN
  have hinv := invFourier2_fourier2 (fun k₁ k₂ => B.ZVec (insertAxis i (k i) k₁ k₂) a)
    (k (otherAxes i).1) (k (otherAxes i).2)
  rw [hinv]
  congr 1
  funext d
  fin_cases i <;> fin_cases d <;> rfl

/-- **Exact Fourier forward relation (`N` from `Z`):** -/
theorem fourier_N_from_Z (i : Fin 3) (m e₁ e₂ : Fin 2) (a : Fin 3 → ℕ) :
    B.sectorN i (m, e₁, e₂) a =
      fourier2 (fun k₁ k₂ => B.ZVec (insertAxis i m k₁ k₂) a) e₁ e₂ :=
  rfl

/-- **Property 1 in ALL 3 directions (`i : Fin 3`):**
Derived automatically from `sector_transfer` (axis 0) and 3-axis permutation symmetry. -/
theorem sector_transfer_dir (i : Fin 3) (s : SectorIdx) {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∃ S : TraceClassSpectrum,
      ∀ t : ℕ, 1 ≤ t → B.sectorN i s (insertLen i t b c) = S.Z (t : ℝ) := by
  rcases s with ⟨m, e₁, e₂⟩
  fin_cases i
  · obtain ⟨S, hS⟩ := B.sector_transfer m e₁ e₂ b c hb hc
    refine ⟨S, fun t ht => ?_⟩
    simpa [sectorN, ZVec, insertAxis, insertLen] using hS t ht
  · obtain ⟨S, hS⟩ := B.sector_transfer m e₁ e₂ b c hb hc
    refine ⟨S, fun t ht => ?_⟩
    have hsymm : fourier2 (fun k₁ k₂ => B.ZVec (insertAxis 1 m k₁ k₂) (insertLen 1 t b c)) e₁ e₂ =
        fourier2 (fun k₁ k₂ => B.Z m k₁ k₂ t b c) e₁ e₂ := by
      unfold fourier2
      congr 1
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      congr 1
      simpa [ZVec, insertAxis, insertLen] using B.symm12 k₁ m k₂ b t c hb ht hc
    simpa [sectorN] using hsymm.trans (hS t ht)
  · obtain ⟨S, hS⟩ := B.sector_transfer m e₂ e₁ c b hc hb
    refine ⟨S, fun t ht => ?_⟩
    have hsymm : fourier2 (fun k₁ k₂ => B.ZVec (insertAxis 2 m k₁ k₂) (insertLen 2 t b c)) e₁ e₂ =
        fourier2 (fun k₁ k₂ => B.Z m k₁ k₂ t c b) e₂ e₁ := by
      unfold fourier2
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₁ _ => ?_
      have hpow : e₁.val * k₂.val + e₂.val * k₁.val = e₂.val * k₁.val + e₁.val * k₂.val := by ring
      rw [hpow]
      congr 1
      simpa [ZVec, insertAxis, insertLen] using B.symm13 k₁ k₂ m b c t hb hc ht
    simpa [sectorN] using hsymm.trans (hS t ht)

lemma sectorN_pos (i : Fin 3) (s : SectorIdx) {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d) :
    0 < B.sectorN i s a := by
  have hlen : a = insertLen i (a i) (a (otherAxes i).1) (a (otherAxes i).2) := by
    funext d
    fin_cases i <;> fin_cases d <;> rfl
  rw [hlen]
  obtain ⟨S, hS⟩ := B.sector_transfer_dir i s (ha (otherAxes i).1) (ha (otherAxes i).2)
  rw [hS (a i) (ha i)]
  exact S.Z_pos (by exact_mod_cast ha i)

/-- **Forgetful projection to `YM3DOneBoxT.BoxSystem3D`:**
Forgetting the twists (`k = 0`) recovers an exact countable trace-class `BoxSystem3D`
whose transfer spectrum is the direct sum of the 4 electric-flux sectors `(m = 0, e₁, e₂)`. -/
noncomputable def toBoxSystem3D : BoxSystem3D where
  Z a b c := B.Z 0 0 0 a b c
  symm12 a b c ha hb hc := B.symm12 0 0 0 a b c ha hb hc
  symm13 a b c ha hb hc := B.symm13 0 0 0 a b c ha hb hc
  transfer b c hb hc := by
    let S : Fin 2 → Fin 2 → TraceClassSpectrum := fun e₁ e₂ =>
      Classical.choose (B.sector_transfer 0 e₁ e₂ b c hb hc)
    have hS : ∀ e₁ e₂ : Fin 2, ∀ a : ℕ, 1 ≤ a →
        fourier2 (fun k₁ k₂ => B.Z 0 k₁ k₂ a b c) e₁ e₂ = (S e₁ e₂).Z (a : ℝ) :=
      fun e₁ e₂ => Classical.choose_spec (B.sector_transfer 0 e₁ e₂ b c hb hc)
    let eig : (Fin 2 × Fin 2) × ℕ → ℝ := fun p => (S p.1.1 p.1.2).lam p.2
    have hnn : ∀ p, 0 ≤ eig p := fun p => (S p.1.1 p.1.2).nonneg p.2
    have hsum_prod : ∀ {t : ℝ}, 1 ≤ t → Summable (fun p : (Fin 2 × Fin 2) × ℕ => eig p ^ t) := by
      intro t ht
      rw [summable_prod_of_nonneg (fun p => Real.rpow_nonneg (hnn p) t)]
      refine ⟨fun e => (S e.1 e.2).summable_rpow ht, ?_⟩
      exact (hasSum_fintype _).summable
    have hsum1 : Summable eig := by
      simpa using hsum_prod (t := 1) le_rfl
    have hpos : ∃ p, 0 < eig p := by
      obtain ⟨j, hj⟩ := (S 0 0).exists_pos
      exact ⟨((0, 0), j), hj⟩
    refine ⟨TraceClassSpectrum.ofCountable eig hnn hsum1 hpos, fun a ha => ?_⟩
    have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    rw [TraceClassSpectrum.ofCountable_Z eig hnn hsum1 hpos (by linarith : (0 : ℝ) < (a : ℝ))]
    rw [(hsum_prod ha_ge1).tsum_prod' (fun e => (S e.1 e.2).summable_rpow ha_ge1)]
    rw [tsum_fintype, Fintype.sum_prod_type]
    have hZ0 : B.Z 0 0 0 a b c =
        ∑ e₁ : Fin 2, ∑ e₂ : Fin 2, fourier2 (fun k₁ k₂ => B.Z 0 k₁ k₂ a b c) e₁ e₂ := by
      have h := invFourier2_fourier2 (fun k₁ k₂ => B.Z 0 k₁ k₂ a b c) 0 0
      simpa [invFourier2] using h.symm
    rw [hZ0]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    exact hS e₁ e₂ a ha

end TwistedBoxSystem3D

/-! ## Section 3: Interval Enclosures, LP Farkas Tightening, One `T2` Step & Master Reduction -/

/-- Interval enclosures for all 8 twisted partition functions `Z[k]` and all 24 sector traces
`N^i_{m; e₁, e₂}` at a single 3D box. -/
structure BoxIntervals where
  zLo : Twist → ℝ
  zHi : Twist → ℝ
  nLo : Fin 3 → SectorIdx → ℝ
  nHi : Fin 3 → SectorIdx → ℝ

/-- Validity of `I : BoxIntervals` for a `TwistedBoxSystem3D` at box lengths `a : Fin 3 → ℕ`. -/
def BoxIntervals.Valid (B : TwistedBoxSystem3D) (a : Fin 3 → ℕ) (I : BoxIntervals) : Prop :=
  (∀ k : Twist, I.zLo k ≤ B.ZVec k a ∧ B.ZVec k a ≤ I.zHi k) ∧
  (∀ i : Fin 3, ∀ s : SectorIdx, I.nLo i s ≤ B.sectorN i s a ∧ B.sectorN i s a ≤ I.nHi i s)

/-- All 32 linear observables of a box: 24 sector traces `N^i_s` and 8 twisted `Z[k]`. -/
abbrev BoxVar := (Fin 3 × SectorIdx) ⊕ Twist

/-- Exact `32 × 8` linear matrix expressing all 24 `N` and 8 `Z` in terms of `Z[k]`. -/
noncomputable def boxMatrix : BoxVar → Twist → ℝ
  | Sum.inl (i, (m, e₁, e₂)), k =>
      if k i = m then
        (1 / 4 : ℝ) * (-1 : ℝ) ^ (e₁.val * (k (otherAxes i).2).val + e₂.val * (k (otherAxes i).1).val)
      else 0
  | Sum.inr k₀, k => if k = k₀ then 1 else 0

/-- Linear evaluation `v ↦ (boxMatrix * z)_v`. -/
noncomputable def boxVal (z : Twist → ℝ) (v : BoxVar) : ℝ :=
  ∑ k : Twist, boxMatrix v k * z k

lemma boxVal_inr (z : Twist → ℝ) (k₀ : Twist) :
    boxVal z (Sum.inr k₀) = z k₀ := by
  unfold boxVal boxMatrix
  simp

lemma boxVal_inl (z : Twist → ℝ) (i : Fin 3) (s : SectorIdx) :
    boxVal z (Sum.inl (i, s)) =
      fourier2 (fun k₁ k₂ => z (insertAxis i s.1 k₁ k₂)) s.2.1 s.2.2 := by
  rcases s with ⟨m, e₁, e₂⟩
  unfold boxVal boxMatrix fourier2
  rw [Finset.mul_sum]
  have hsum3 : ∀ f : Twist → ℝ,
      ∑ k : Twist, f k =
        ∑ k₀ : Fin 2, ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, f ![k₀, k₁, k₂] := by
    intro f
    let e : Twist ≃ Fin 2 × Fin 2 × Fin 2 :=
      { toFun := fun k => (k 0, k 1, k 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun k => by funext d; fin_cases d <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp e.symm]
    simp [e, Fintype.sum_prod_type]
  rw [hsum3]
  fin_cases i <;> fin_cases m <;>
    simp [otherAxes, insertAxis, Fin.sum_univ_two] <;> ring

lemma boxVal_ZVec_inl (B : TwistedBoxSystem3D) (a : Fin 3 → ℕ) (i : Fin 3) (s : SectorIdx) :
    boxVal (fun k => B.ZVec k a) (Sum.inl (i, s)) = B.sectorN i s a := by
  rw [boxVal_inl]
  rfl

lemma boxVal_ZVec_inr (B : TwistedBoxSystem3D) (a : Fin 3 → ℕ) (k : Twist) :
    boxVal (fun k => B.ZVec k a) (Sum.inr k) = B.ZVec k a :=
  boxVal_inr _ k

/-- Unified lower bound vector over all 32 box variables. -/
def BoxIntervals.lo (I : BoxIntervals) : BoxVar → ℝ
  | Sum.inl (i, s) => I.nLo i s
  | Sum.inr k => I.zLo k

/-- Unified upper bound vector over all 32 box variables. -/
def BoxIntervals.hi (I : BoxIntervals) : BoxVar → ℝ
  | Sum.inl (i, s) => I.nHi i s
  | Sum.inr k => I.zHi k

lemma BoxIntervals.valid_iff_boxVal (B : TwistedBoxSystem3D) (a : Fin 3 → ℕ) (I : BoxIntervals) :
    I.Valid B a ↔
      ∀ v : BoxVar, I.lo v ≤ boxVal (fun k => B.ZVec k a) v ∧
        boxVal (fun k => B.ZVec k a) v ≤ I.hi v := by
  constructor
  · rintro ⟨hZ, hN⟩ v
    rcases v with ⟨i, s⟩ | k
    · rw [boxVal_ZVec_inl]; exact hN i s
    · rw [boxVal_ZVec_inr]; exact hZ k
  · intro h
    refine ⟨fun k => ?_, fun i s => ?_⟩
    · simpa [BoxIntervals.lo, BoxIntervals.hi, boxVal_ZVec_inr] using h (Sum.inr k)
    · simpa [BoxIntervals.lo, BoxIntervals.hi, boxVal_ZVec_inl] using h (Sum.inl (i, s))

/-- A nonnegative Farkas dual certificate `(u, l)` for LP interval tightening of a box row. -/
structure DualCert where
  u : BoxVar → ℝ
  l : BoxVar → ℝ
  u_nonneg : ∀ v, 0 ≤ u v
  l_nonneg : ∀ v, 0 ≤ l v

/-- Upper-bound dual feasibility: `∑_v (u_v - l_v) A_{v, k} = A_{r, k}` for all `k`. -/
def DualCert.IsUpperFor (c : DualCert) (r : BoxVar) : Prop :=
  ∀ k : Twist, ∑ v : BoxVar, (c.u v - c.l v) * boxMatrix v k = boxMatrix r k

/-- Lower-bound dual feasibility: `∑_v (l_v - u_v) A_{v, k} = A_{r, k}` for all `k`. -/
def DualCert.IsLowerFor (c : DualCert) (r : BoxVar) : Prop :=
  ∀ k : Twist, ∑ v : BoxVar, (c.l v - c.u v) * boxMatrix v k = boxMatrix r k

/-- Value of an upper dual certificate against `I : BoxIntervals`. -/
def DualCert.upperVal (c : DualCert) (I : BoxIntervals) : ℝ :=
  ∑ v : BoxVar, (c.u v * I.hi v - c.l v * I.lo v)

/-- Value of a lower dual certificate against `I : BoxIntervals`. -/
def DualCert.lowerVal (c : DualCert) (I : BoxIntervals) : ℝ :=
  ∑ v : BoxVar, (c.l v * I.lo v - c.u v * I.hi v)

/-- **Farkas upper-bound soundness:** any dual-feasible certificate yields a valid upper bound. -/
theorem lp_upper_tightening_sound (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ} {I : BoxIntervals}
    (hI : I.Valid B a) {r : BoxVar} (c : DualCert) (hc : c.IsUpperFor r) :
    boxVal (fun k => B.ZVec k a) r ≤ c.upperVal I := by
  set z : Twist → ℝ := fun k => B.ZVec k a
  have hval := (I.valid_iff_boxVal B a).mp hI
  have hid : boxVal z r = ∑ v : BoxVar, (c.u v - c.l v) * boxVal z v := by
    unfold boxVal
    calc ∑ k : Twist, boxMatrix r k * z k
        = ∑ k : Twist, (∑ v : BoxVar, (c.u v - c.l v) * boxMatrix v k) * z k := by
          refine Finset.sum_congr rfl fun k _ => by rw [hc k]
      _ = ∑ k : Twist, ∑ v : BoxVar, (c.u v - c.l v) * (boxMatrix v k * z k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v : BoxVar, ∑ k : Twist, (c.u v - c.l v) * (boxMatrix v k * z k) := Finset.sum_comm
      _ = ∑ v : BoxVar, (c.u v - c.l v) * ∑ k : Twist, boxMatrix v k * z k := by
          refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  rw [hid]
  unfold DualCert.upperVal
  refine Finset.sum_le_sum fun v _ => ?_
  have hv := hval v
  have h1 : c.u v * boxVal z v ≤ c.u v * I.hi v := mul_le_mul_of_nonneg_left hv.2 (c.u_nonneg v)
  have h2 : c.l v * I.lo v ≤ c.l v * boxVal z v := mul_le_mul_of_nonneg_left hv.1 (c.l_nonneg v)
  linarith

/-- **Farkas lower-bound soundness:** any dual-feasible certificate yields a valid lower bound. -/
theorem lp_lower_tightening_sound (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ} {I : BoxIntervals}
    (hI : I.Valid B a) {r : BoxVar} (c : DualCert) (hc : c.IsLowerFor r) :
    c.lowerVal I ≤ boxVal (fun k => B.ZVec k a) r := by
  set z : Twist → ℝ := fun k => B.ZVec k a
  have hval := (I.valid_iff_boxVal B a).mp hI
  have hid : boxVal z r = ∑ v : BoxVar, (c.l v - c.u v) * boxVal z v := by
    unfold boxVal
    calc ∑ k : Twist, boxMatrix r k * z k
        = ∑ k : Twist, (∑ v : BoxVar, (c.l v - c.u v) * boxMatrix v k) * z k := by
          refine Finset.sum_congr rfl fun k _ => by rw [hc k]
      _ = ∑ k : Twist, ∑ v : BoxVar, (c.l v - c.u v) * (boxMatrix v k * z k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v : BoxVar, ∑ k : Twist, (c.l v - c.u v) * (boxMatrix v k * z k) := Finset.sum_comm
      _ = ∑ v : BoxVar, (c.l v - c.u v) * ∑ k : Twist, boxMatrix v k * z k := by
          refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  rw [hid]
  unfold DualCert.lowerVal
  refine Finset.sum_le_sum fun v _ => ?_
  have hv := hval v
  have h1 : c.u v * boxVal z v ≤ c.u v * I.hi v := mul_le_mul_of_nonneg_left hv.2 (c.u_nonneg v)
  have h2 : c.l v * I.lo v ≤ c.l v * boxVal z v := mul_le_mul_of_nonneg_left hv.1 (c.l_nonneg v)
  linarith

/-- A full box LP tightening certificate: optional lower & upper Farkas certificates for each of
the 32 variables, tightening `I` by intersection (and clamping `N ≥ 0`). -/
structure BoxLPCert where
  loCert : BoxVar → Option DualCert
  hiCert : BoxVar → Option DualCert
  lo_valid : ∀ r c, loCert r = some c → c.IsLowerFor r
  hi_valid : ∀ r c, hiCert r = some c → c.IsUpperFor r

/-- Apply a `BoxLPCert` to tighten `I : BoxIntervals`. -/
def BoxLPCert.apply (C : BoxLPCert) (I : BoxIntervals) : BoxIntervals where
  zLo k := match C.loCert (Sum.inr k) with
    | none => I.zLo k
    | some c => max (I.zLo k) (c.lowerVal I)
  zHi k := match C.hiCert (Sum.inr k) with
    | none => I.zHi k
    | some c => min (I.zHi k) (c.upperVal I)
  nLo i s := match C.loCert (Sum.inl (i, s)) with
    | none => max (I.nLo i s) 0
    | some c => max (max (I.nLo i s) 0) (c.lowerVal I)
  nHi i s := match C.hiCert (Sum.inl (i, s)) with
    | none => I.nHi i s
    | some c => min (I.nHi i s) (c.upperVal I)

/-- **Soundness of LP interval tightening (`lp_tightening_sound`):**
Any dual-certified LP tightening preserves validity of `BoxIntervals`. -/
theorem lp_tightening_sound (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d)
    {I : BoxIntervals} (hI : I.Valid B a) (C : BoxLPCert) :
    (C.apply I).Valid B a := by
  refine ⟨fun k => ⟨?_, ?_⟩, fun i s => ⟨?_, ?_⟩⟩
  · dsimp only [BoxLPCert.apply]
    cases h : C.loCert (Sum.inr k) with
    | none => exact (hI.1 k).1
    | some c =>
        have hb := lp_lower_tightening_sound B hI c (C.lo_valid _ _ h)
        rw [boxVal_ZVec_inr] at hb
        exact max_le (hI.1 k).1 hb
  · dsimp only [BoxLPCert.apply]
    cases h : C.hiCert (Sum.inr k) with
    | none => exact (hI.1 k).2
    | some c =>
        have hb := lp_upper_tightening_sound B hI c (C.hi_valid _ _ h)
        rw [boxVal_ZVec_inr] at hb
        exact le_min (hI.1 k).2 hb
  · dsimp only [BoxLPCert.apply]
    have hnn : 0 ≤ B.sectorN i s a := (B.sectorN_pos i s ha).le
    cases h : C.loCert (Sum.inl (i, s)) with
    | none => exact max_le (hI.2 i s).1 hnn
    | some c =>
        have hb := lp_lower_tightening_sound B hI c (C.lo_valid _ _ h)
        rw [boxVal_ZVec_inl] at hb
        exact max_le (max_le (hI.2 i s).1 hnn) hb
  · dsimp only [BoxLPCert.apply]
    cases h : C.hiCert (Sum.inl (i, s)) with
    | none => exact (hI.2 i s).2
    | some c =>
        have hb := lp_upper_tightening_sound B hI c (C.hi_valid _ _ h)
        rw [boxVal_ZVec_inl] at hb
        exact le_min (hI.2 i s).2 hb

/-- Soundness of signed interval linear combinations (matching `lin(A, lo, hi)` in `recursion.py`). -/
lemma interval_lin_sound {ι : Type*} (s : Finset ι) (A x lo hi : ι → ℝ)
    (hx : ∀ i ∈ s, lo i ≤ x i ∧ x i ≤ hi i) :
    (∑ i ∈ s, (max (A i) 0 * lo i + min (A i) 0 * hi i)) ≤ ∑ i ∈ s, A i * x i ∧
    ∑ i ∈ s, A i * x i ≤ ∑ i ∈ s, (max (A i) 0 * hi i + min (A i) 0 * lo i) := by
  constructor
  · refine Finset.sum_le_sum fun i hi_mem => ?_
    have ⟨hlo, hhi⟩ := hx i hi_mem
    by_cases hA : 0 ≤ A i
    · rw [max_eq_left hA, min_eq_right hA, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left hlo hA
    · push Not at hA
      rw [max_eq_right hA.le, min_eq_left hA.le, zero_mul, zero_add]
      exact mul_le_mul_of_nonpos_left hhi hA.le
  · refine Finset.sum_le_sum fun i hi_mem => ?_
    have ⟨hlo, hhi⟩ := hx i hi_mem
    by_cases hA : 0 ≤ A i
    · rw [max_eq_left hA, min_eq_right hA, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left hhi hA
    · push Not at hA
      rw [max_eq_right hA.le, min_eq_left hA.le, zero_mul, zero_add]
      exact mul_le_mul_of_nonpos_left hlo hA.le

/-- Interval lower bound for `N^i_s` computed directly from `Z` intervals via `boxMatrix`. -/
noncomputable def nLoFromZ (zLo zHi : Twist → ℝ) (i : Fin 3) (s : SectorIdx) : ℝ :=
  max 0 (∑ k : Twist,
    (max (boxMatrix (Sum.inl (i, s)) k) 0 * zLo k +
     min (boxMatrix (Sum.inl (i, s)) k) 0 * zHi k))

/-- Interval upper bound for `N^i_s` computed directly from `Z` intervals via `boxMatrix`. -/
noncomputable def nHiFromZ (zLo zHi : Twist → ℝ) (i : Fin 3) (s : SectorIdx) : ℝ :=
  ∑ k : Twist,
    (max (boxMatrix (Sum.inl (i, s)) k) 0 * zHi k +
     min (boxMatrix (Sum.inl (i, s)) k) 0 * zLo k)

/-- Inverse Fourier sign weight `(-1)^{e₁ k_l + e₂ k_j}` for recovering `Z[k]` from `N^i`. -/
def invSign (i : Fin 3) (k : Twist) (e : Fin 2 × Fin 2) : ℝ :=
  (-1 : ℝ) ^ (e.1.val * (k (otherAxes i).2).val + e.2.val * (k (otherAxes i).1).val)

/-- Interval lower bound for `Z[k]` computed from `N^i` intervals via inverse Fourier transform. -/
def zLoFromN (i : Fin 3) (nLo nHi : SectorIdx → ℝ) (k : Twist) : ℝ :=
  ∑ e : Fin 2 × Fin 2,
    (max (invSign i k e) 0 * nLo (k i, e.1, e.2) +
     min (invSign i k e) 0 * nHi (k i, e.1, e.2))

/-- Interval upper bound for `Z[k]` computed from `N^i` intervals via inverse Fourier transform. -/
def zHiFromN (i : Fin 3) (nLo nHi : SectorIdx → ℝ) (k : Twist) : ℝ :=
  ∑ e : Fin 2 × Fin 2,
    (max (invSign i k e) 0 * nHi (k i, e.1, e.2) +
     min (invSign i k e) 0 * nLo (k i, e.1, e.2))

lemma nBoundsFromZ_valid (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d)
    {zLo zHi : Twist → ℝ} (hz : ∀ k, zLo k ≤ B.ZVec k a ∧ B.ZVec k a ≤ zHi k)
    (i : Fin 3) (s : SectorIdx) :
    nLoFromZ zLo zHi i s ≤ B.sectorN i s a ∧ B.sectorN i s a ≤ nHiFromZ zLo zHi i s := by
  have hlin := interval_lin_sound Finset.univ
    (fun k => boxMatrix (Sum.inl (i, s)) k) (fun k => B.ZVec k a) zLo zHi (fun k _ => hz k)
  have heq : ∑ k : Twist, boxMatrix (Sum.inl (i, s)) k * B.ZVec k a = B.sectorN i s a :=
    boxVal_ZVec_inl B a i s
  rw [heq] at hlin
  exact ⟨max_le (B.sectorN_pos i s ha).le hlin.1, hlin.2⟩

lemma zBoundsFromN_valid (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ} (i : Fin 3)
    {nLo nHi : SectorIdx → ℝ} (hn : ∀ s, nLo s ≤ B.sectorN i s a ∧ B.sectorN i s a ≤ nHi s)
    (k : Twist) :
    zLoFromN i nLo nHi k ≤ B.ZVec k a ∧ B.ZVec k a ≤ zHiFromN i nLo nHi k := by
  have hlin := interval_lin_sound Finset.univ
    (fun e : Fin 2 × Fin 2 => invSign i k e)
    (fun e : Fin 2 × Fin 2 => B.sectorN i (k i, e.1, e.2) a)
    (fun e => nLo (k i, e.1, e.2))
    (fun e => nHi (k i, e.1, e.2))
    (fun e _ => hn (k i, e.1, e.2))
  have heq : ∑ e : Fin 2 × Fin 2, invSign i k e * B.sectorN i (k i, e.1, e.2) a = B.ZVec k a := by
    rw [B.fourier_Z_from_N i k a, invFourier2, Fintype.sum_prod_type]
    rfl
  rw [heq] at hlin
  exact hlin

/-- Construct a complete `BoxIntervals` from valid `Z` intervals alone. -/
noncomputable def BoxIntervals.ofZ (zLo zHi : Twist → ℝ) : BoxIntervals where
  zLo := zLo
  zHi := zHi
  nLo := nLoFromZ zLo zHi
  nHi := nHiFromZ zLo zHi

lemma BoxIntervals.ofZ_valid (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d)
    {zLo zHi : Twist → ℝ} (hz : ∀ k, zLo k ≤ B.ZVec k a ∧ B.ZVec k a ≤ zHi k) :
    (BoxIntervals.ofZ zLo zHi).Valid B a :=
  ⟨hz, fun i s => nBoundsFromZ_valid B ha hz i s⟩

/-- Construct a complete `BoxIntervals` from valid `N^i` intervals in a single direction `i`. -/
noncomputable def BoxIntervals.ofDirN (i : Fin 3) (lo hi : SectorIdx → ℝ) : BoxIntervals :=
  let zLo := zLoFromN i lo hi
  let zHi := zHiFromN i lo hi
  { zLo := zLo
    zHi := zHi
    nLo := fun d s => if d = i then max (lo s) (nLoFromZ zLo zHi d s) else nLoFromZ zLo zHi d s
    nHi := fun d s => if d = i then min (hi s) (nHiFromZ zLo zHi d s) else nHiFromZ zLo zHi d s }

lemma BoxIntervals.ofDirN_valid (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d)
    (i : Fin 3) {lo hi : SectorIdx → ℝ}
    (hn : ∀ s, lo s ≤ B.sectorN i s a ∧ B.sectorN i s a ≤ hi s) :
    (BoxIntervals.ofDirN i lo hi).Valid B a := by
  have hz : ∀ k, zLoFromN i lo hi k ≤ B.ZVec k a ∧ B.ZVec k a ≤ zHiFromN i lo hi k :=
    zBoundsFromN_valid B i hn
  refine ⟨hz, fun d s => ?_⟩
  have hnb := nBoundsFromZ_valid B ha hz d s
  dsimp only [BoxIntervals.ofDirN]
  split_ifs with hd
  · subst hd
    exact ⟨max_le (hn s).1 hnb.1, le_min (hn s).2 hnb.2⟩
  · exact hnb

/-- Intersect a `BoxIntervals` with fresh bounds on direction `i` and re-propagate to `Z` and all `N`. -/
noncomputable def BoxIntervals.putDir (I : BoxIntervals) (i : Fin 3) (lo hi : SectorIdx → ℝ) : BoxIntervals :=
  let nLo' : SectorIdx → ℝ := fun s => max (I.nLo i s) (lo s)
  let nHi' : SectorIdx → ℝ := fun s => min (I.nHi i s) (hi s)
  let zLo' : Twist → ℝ := fun k => max (I.zLo k) (zLoFromN i nLo' nHi' k)
  let zHi' : Twist → ℝ := fun k => min (I.zHi k) (zHiFromN i nLo' nHi' k)
  { zLo := zLo'
    zHi := zHi'
    nLo := fun d s => max (if d = i then nLo' s else I.nLo d s) (nLoFromZ zLo' zHi' d s)
    nHi := fun d s => min (if d = i then nHi' s else I.nHi d s) (nHiFromZ zLo' zHi' d s) }

lemma BoxIntervals.putDir_valid (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d)
    {I : BoxIntervals} (hI : I.Valid B a) (i : Fin 3) {lo hi : SectorIdx → ℝ}
    (hn : ∀ s, lo s ≤ B.sectorN i s a ∧ B.sectorN i s a ≤ hi s) :
    (I.putDir i lo hi).Valid B a := by
  have hn' : ∀ s, max (I.nLo i s) (lo s) ≤ B.sectorN i s a ∧
      B.sectorN i s a ≤ min (I.nHi i s) (hi s) :=
    fun s => ⟨max_le (hI.2 i s).1 (hn s).1, le_min (hI.2 i s).2 (hn s).2⟩
  have hzFrom := zBoundsFromN_valid B i hn'
  have hz' : ∀ k, max (I.zLo k) (zLoFromN i (fun s => max (I.nLo i s) (lo s))
      (fun s => min (I.nHi i s) (hi s)) k) ≤ B.ZVec k a ∧
      B.ZVec k a ≤ min (I.zHi k) (zHiFromN i (fun s => max (I.nLo i s) (lo s))
        (fun s => min (I.nHi i s) (hi s)) k) :=
    fun k => ⟨max_le (hI.1 k).1 (hzFrom k).1, le_min (hI.1 k).2 (hzFrom k).2⟩
  refine ⟨hz', fun d s => ?_⟩
  have hnb := nBoundsFromZ_valid B ha hz' d s
  dsimp only [BoxIntervals.putDir]
  split_ifs with hd
  · subst hd
    exact ⟨max_le (hn' s).1 hnb.1, le_min (hn' s).2 hnb.2⟩
  · exact ⟨max_le (hI.2 d s).1 hnb.1, le_min (hI.2 d s).2 hnb.2⟩

/-- Pointwise intersection of two `BoxIntervals` at the same box. -/
def BoxIntervals.inter (I₁ I₂ : BoxIntervals) : BoxIntervals where
  zLo k := max (I₁.zLo k) (I₂.zLo k)
  zHi k := min (I₁.zHi k) (I₂.zHi k)
  nLo i s := max (I₁.nLo i s) (I₂.nLo i s)
  nHi i s := min (I₁.nHi i s) (I₂.nHi i s)

lemma BoxIntervals.inter_valid (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ}
    {I₁ I₂ : BoxIntervals} (h₁ : I₁.Valid B a) (h₂ : I₂.Valid B a) :
    (I₁.inter I₂).Valid B a :=
  ⟨fun k => ⟨max_le (h₁.1 k).1 (h₂.1 k).1, le_min (h₁.1 k).2 (h₂.1 k).2⟩,
   fun i s => ⟨max_le (h₁.2 i s).1 (h₂.2 i s).1, le_min (h₁.2 i s).2 (h₂.2 i s).2⟩⟩

/-- One sweep of `cheap` interval propagation across all 3 directions (matching `rec2.py`'s `cheap`). -/
noncomputable def BoxIntervals.cheapPass (I : BoxIntervals) : BoxIntervals :=
  let I0 := I.putDir 0 (I.nLo 0) (I.nHi 0)
  let I1 := I0.putDir 1 (I0.nLo 1) (I0.nHi 1)
  I1.putDir 2 (I1.nLo 2) (I1.nHi 2)

lemma BoxIntervals.cheapPass_valid (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d)
    {I : BoxIntervals} (hI : I.Valid B a) :
    I.cheapPass.Valid B a := by
  have h0 := I.putDir_valid B ha hI 0 (hI.2 0)
  have h1 := (I.putDir 0 (I.nLo 0) (I.nHi 0)).putDir_valid B ha h0 1 (h0.2 1)
  exact ((I.putDir 0 (I.nLo 0) (I.nHi 0)).putDir 1 _ _).putDir_valid B ha h1 2 (h1.2 2)

/-- Permute a `BoxIntervals` by an axis permutation `σ : Equiv.Perm (Fin 3)` (matching `symcopy`
in `rec2.py`). If `I` is valid at `a`, then `I.perm σ` is valid at `a ∘ σ`. -/
noncomputable def BoxIntervals.perm (σ : Equiv.Perm (Fin 3)) (I : BoxIntervals) : BoxIntervals :=
  BoxIntervals.ofZ (fun k => I.zLo (k ∘ σ.symm)) (fun k => I.zHi (k ∘ σ.symm))

lemma BoxIntervals.perm_valid (B : TwistedBoxSystem3D) (σ : Equiv.Perm (Fin 3))
    {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d) {I : BoxIntervals} (hI : I.Valid B a) :
    (I.perm σ).Valid B (a ∘ σ) := by
  have ha' : ∀ d, 1 ≤ (a ∘ σ) d := fun d => ha (σ d)
  refine BoxIntervals.ofZ_valid B ha' fun k => ?_
  have heq : B.ZVec k (a ∘ σ) = B.ZVec (k ∘ σ.symm) a := by
    have h := B.ZVec_perm σ (k ∘ σ.symm) ha
    have hk : (k ∘ σ.symm) ∘ σ = k := by
      funext d; simp
    rwa [hk] at h
  rw [heq]
  exact hI.1 (k ∘ σ.symm)

/-- Helper: axis swaps `(0 1)`, `(0 2)`, `(1 2)` as `Equiv.Perm (Fin 3)`. -/
def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def swap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Stretch sector bounds along direction `i` from times `(t, 2 t)` to `2 t v` using Facts 1, 2, 4. -/
noncomputable def growDirBox (i : Fin 3) (v : ℕ) (I_t I_2t : BoxIntervals) : BoxIntervals :=
  BoxIntervals.ofDirN i
    (fun s => lowBound (I_2t.nLo i s) (I_t.nHi i s) (v : ℝ))
    (fun s => (I_2t.nHi i s) ^ (v : ℝ))

lemma growDirBox_valid (B : TwistedBoxSystem3D) (i : Fin 3) {t b c v : ℕ}
    (ht : 1 ≤ t) (hb : 1 ≤ b) (hc : 1 ≤ c) (hv : 1 ≤ v)
    {I_t I_2t : BoxIntervals}
    (h1 : I_t.Valid B (insertLen i t b c))
    (h2 : I_2t.Valid B (insertLen i (2 * t) b c)) :
    (growDirBox i v I_t I_2t).Valid B (insertLen i (2 * v * t) b c) := by
  have h2vt : 1 ≤ 2 * v * t := Nat.mul_pos (by omega : 0 < 2 * v) ht
  have hlen_ge1 : ∀ d, 1 ≤ insertLen i (2 * v * t) b c d := by
    intro d
    fin_cases i <;> fin_cases d <;> assumption
  refine BoxIntervals.ofDirN_valid B hlen_ge1 i fun s => ?_
  obtain ⟨S, hS⟩ := B.sector_transfer_dir i s hb hc
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hv_r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hSt : B.sectorN i s (insertLen i t b c) = S.Z (t : ℝ) := hS t ht
  have hS2t : B.sectorN i s (insertLen i (2 * t) b c) = S.Z (2 * (t : ℝ)) := by
    rw [hS (2 * t) (by omega)]
    congr 1; push_cast; ring
  have hS2vt : B.sectorN i s (insertLen i (2 * v * t) b c) = S.Z (2 * (t : ℝ) * (v : ℝ)) := by
    rw [hS (2 * v * t) h2vt]
    congr 1; push_cast; ring
  rw [hS2vt]
  constructor
  · exact t2_lowBound_sound S ht_r hv_r
      (by rw [← hS2t]; exact (h2.2 i s).1)
      (by rw [← hSt]; exact (h1.2 i s).2)
  · have hmul : 2 * (t : ℝ) * (v : ℝ) = (v : ℝ) * (2 * (t : ℝ)) := by ring
    rw [hmul]
    have hZ2t_pos : 0 < S.Z (2 * (t : ℝ)) := S.Z_pos (by linarith)
    calc S.Z ((v : ℝ) * (2 * (t : ℝ)))
        ≤ S.Z (2 * (t : ℝ)) ^ (v : ℝ) := t2_fact1_submult S (by linarith) hv_r
      _ ≤ (I_2t.nHi i s) ^ (v : ℝ) :=
          Real.rpow_le_rpow hZ2t_pos.le (by rw [← hS2t]; exact (h2.2 i s).2) (by linarith)

/-- Construct a box with one short side `(t, 2 v t, c)` from `(t, 2 t, c)` (Fact 1 in direction `i`)
and `(2 t, 2 v t, c)` (Fact 3 in direction `0`), matching `rec2.py` lines 61 and 64. -/
noncomputable def shortSideBox (i : Fin 3) (v : ℕ) (I_base I_double : BoxIntervals) : BoxIntervals :=
  let init := BoxIntervals.ofDirN i (fun _ => 0) (fun s => (I_base.nHi i s) ^ (v : ℝ))
  let init2 := init.putDir 0 (fun s => Real.sqrt (max (I_double.nLo 0 s) 0)) (init.nHi 0)
  init2.cheapPass

lemma shortSideBox_valid (B : TwistedBoxSystem3D) {i : Fin 3} (hi : i ≠ 0) {s v t2 : ℕ}
    (hs : 1 ≤ s) (hv : 1 ≤ v) (ht2 : 1 ≤ t2)
    {I_base I_double : BoxIntervals}
    (a_base a_target a_double : Fin 3 → ℕ)
    (ha_target : ∀ d, 1 ≤ a_target d)
    (h_base_eq : a_base = insertLen i (2 * s) s t2)
    (h_target_i : a_target = insertLen i (2 * v * s) s t2)
    (h_target_0 : a_target = insertLen 0 s (a_target 1) (a_target 2))
    (h_double_0 : a_double = insertLen 0 (2 * s) (a_target 1) (a_target 2))
    (hBase : I_base.Valid B a_base)
    (hDouble : I_double.Valid B a_double) :
    (shortSideBox i v I_base I_double).Valid B a_target := by
  have _ := hi
  have h2s : 1 ≤ 2 * s := by omega
  have h2vs : 1 ≤ 2 * v * s := Nat.mul_pos (by omega : 0 < 2 * v) hs
  have hinit : (BoxIntervals.ofDirN i (fun _ => 0) (fun sec => (I_base.nHi i sec) ^ (v : ℝ))).Valid B a_target := by
    refine BoxIntervals.ofDirN_valid B ha_target i fun sec => ?_
    constructor
    · exact (B.sectorN_pos i sec ha_target).le
    · obtain ⟨S, hS⟩ := B.sector_transfer_dir i sec hs ht2
      have h1 : B.sectorN i sec a_base = S.Z ((2 * s : ℕ) : ℝ) := by
        rw [h_base_eq]; exact hS (2 * s) h2s
      have h2 : B.sectorN i sec a_target = S.Z ((v : ℝ) * ((2 * s : ℕ) : ℝ)) := by
        rw [h_target_i, hS (2 * v * s) h2vs]
        congr 1; push_cast; ring
      rw [h2]
      have h2s_r : (1 : ℝ) ≤ ((2 * s : ℕ) : ℝ) := by exact_mod_cast h2s
      have hv_r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      calc S.Z ((v : ℝ) * ((2 * s : ℕ) : ℝ))
          ≤ S.Z ((2 * s : ℕ) : ℝ) ^ (v : ℝ) := t2_fact1_submult S h2s_r hv_r
        _ ≤ (I_base.nHi i sec) ^ (v : ℝ) :=
            Real.rpow_le_rpow (S.Z_pos h2s_r).le (by rw [← h1]; exact (hBase.2 i sec).2) (by linarith)
  have hinit2 := BoxIntervals.putDir_valid B ha_target hinit 0 (lo := fun sec => Real.sqrt (max (I_double.nLo 0 sec) 0))
    (hi := (BoxIntervals.ofDirN i (fun _ => 0) (fun sec => (I_base.nHi i sec) ^ (v : ℝ))).nHi 0) (fun sec => by
      refine ⟨?_, (hinit.2 0 sec).2⟩
      obtain ⟨S, hS⟩ := B.sector_transfer_dir 0 sec (ha_target 1) (ha_target 2)
      have h1 : B.sectorN 0 sec a_target = S.Z (s : ℝ) := by
        rw [h_target_0]; exact hS s hs
      have h2 : B.sectorN 0 sec a_double = S.Z (2 * (s : ℝ)) := by
        rw [h_double_0, hS (2 * s) h2s]
        congr 1; push_cast; ring
      rw [h1]
      have hlo : max (I_double.nLo 0 sec) 0 ≤ S.Z (2 * (s : ℝ)) :=
        max_le (by rw [← h2]; exact (hDouble.2 0 sec).1) (S.Z_pos (by exact_mod_cast h2s)).le
      exact le_trans (Real.sqrt_le_sqrt hlo) (t2_fact3_half_lower S (by exact_mod_cast hs)))
  exact BoxIntervals.cheapPass_valid B ha_target hinit2

/-- Stage 1 of `t2Step`: `(2, w, 2)` from `(2, 1, 2)` and `(2, 2, 2)` along direction 1. -/
noncomputable def t2Stage2w2 (v : ℕ) (I_slab I_cube : BoxIntervals) : BoxIntervals :=
  (growDirBox 1 v (I_slab.perm swap01) I_cube).cheapPass

/-- Stage 2 of `t2Step`: `(1, w, 2)` from `(1, 2, 2)` (Fact 1, dir 1) and `(2, w, 2)` (Fact 3, dir 0). -/
noncomputable def t2Stage1w2 (v : ℕ) (I_slab I_2w2 : BoxIntervals) : BoxIntervals :=
  shortSideBox 1 v I_slab I_2w2

/-- Stage 3 of `t2Step`: `(2, w, w)` along directions 2 and 1. -/
noncomputable def t2Stage2ww (v : ℕ) (I_1w2 I_2w2 : BoxIntervals) : BoxIntervals :=
  let I_2w1 := I_1w2.perm swap02
  let I_22w := I_2w2.perm swap12
  let I_21w := I_2w1.perm swap12
  ((growDirBox 2 v I_2w1 I_2w2).inter (growDirBox 1 v I_21w I_22w)).cheapPass

/-- Stage 4 of `t2Step`: `(1, w, w)` from `(1, w, 2)`, `(1, 2, w)`, and `(2, w, w)`. -/
noncomputable def t2Stage1ww (v : ℕ) (I_1w2 I_2ww : BoxIntervals) : BoxIntervals :=
  let I_12w := I_1w2.perm swap12
  ((shortSideBox 2 v I_1w2 I_2ww).inter (shortSideBox 1 v I_12w I_2ww)).cheapPass

/-- Stage 5 of `t2Step`: cube `(w, w, w)` along direction 0 from `(1, w, w)` and `(2, w, w)`. -/
noncomputable def t2StageCube (v : ℕ) (I_1ww I_2ww : BoxIntervals) : BoxIntervals :=
  (growDirBox 0 v I_1ww I_2ww).cheapPass

/-- Stage 6 of `t2Step`: slab `(v, w, w)` along direction 0 from `(w, w, w)` (Fact 3),
`(1, w, w)` (Fact 1), and directly `(2, w, w)` when `v = 2`. -/
noncomputable def t2StageSlab (v : ℕ) (I_1ww I_2ww I_cube' : BoxIntervals) : BoxIntervals :=
  let lo_slab' : SectorIdx → ℝ := fun sec => Real.sqrt (max (I_cube'.nLo 0 sec) 0)
  let hi_slab' : SectorIdx → ℝ := fun sec => (I_1ww.nHi 0 sec) ^ (v : ℝ)
  let I_slab_raw := (BoxIntervals.ofDirN 0 lo_slab' hi_slab').cheapPass
  if v = 2 then (I_slab_raw.inter I_2ww).cheapPass else I_slab_raw

/-- **One complete `T2` step** (matching `T2.md` "One step" and `rec2.py` `step`):
Given valid intervals at `(s, 2s, 2s)` and `(2s, 2s, 2s)` and any integer stretch factor `v ≥ 1`
(`w = 2 v`), produces valid intervals at `(v s, 2 v s, 2 v s)` and `(2 v s, 2 v s, 2 v s)` via:
`(2, w, 2) → (1, w, 2) → (2, w, w) → (1, w, w) → (w, w, w) → (v, w, w)`. -/
noncomputable def t2Step (v : ℕ) (I_slab I_cube : BoxIntervals) : BoxIntervals × BoxIntervals :=
  let I_2w2 := t2Stage2w2 v I_slab I_cube
  let I_1w2 := t2Stage1w2 v I_slab I_2w2
  let I_2ww := t2Stage2ww v I_1w2 I_2w2
  let I_1ww := t2Stage1ww v I_1w2 I_2ww
  let I_cube' := t2StageCube v I_1ww I_2ww
  let I_slab' := t2StageSlab v I_1ww I_2ww I_cube'
  (I_slab', I_cube')

private lemma t2Stage2w2_valid (B : TwistedBoxSystem3D) {s v : ℕ} (hs : 1 ≤ s) (hv : 1 ≤ v)
    {I_slab I_cube : BoxIntervals}
    (hSlab : I_slab.Valid B ![s, 2 * s, 2 * s])
    (hCube : I_cube.Valid B ![2 * s, 2 * s, 2 * s]) :
    (t2Stage2w2 v I_slab I_cube).Valid B ![2 * s, 2 * v * s, 2 * s] := by
  have h2s : 1 ≤ 2 * s := by omega
  have h2vs : 1 ≤ 2 * v * s := Nat.mul_pos (by omega : 0 < 2 * v) hs
  have ha_slab : ∀ d, 1 ≤ (![s, 2 * s, 2 * s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [hs, h2s]
  have ha_2w2 : ∀ d, 1 ≤ (![2 * s, 2 * v * s, 2 * s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [h2s, h2vs]
  have h212_eq : (![s, 2 * s, 2 * s] : Fin 3 → ℕ) ∘ swap01 = ![2 * s, s, 2 * s] := by
    funext d; fin_cases d <;> rfl
  have h212 : (I_slab.perm swap01).Valid B ![2 * s, s, 2 * s] := by
    rw [← h212_eq]; exact BoxIntervals.perm_valid B swap01 ha_slab hSlab
  exact BoxIntervals.cheapPass_valid B ha_2w2
    (growDirBox_valid B 1 hs h2s h2s hv
      (show (I_slab.perm swap01).Valid B (insertLen 1 s (2 * s) (2 * s)) from h212)
      (show I_cube.Valid B (insertLen 1 (2 * s) (2 * s) (2 * s)) from hCube))

private lemma t2Stage1w2_valid (B : TwistedBoxSystem3D) {s v : ℕ} (hs : 1 ≤ s) (hv : 1 ≤ v)
    {I_slab I_2w2 : BoxIntervals}
    (hSlab : I_slab.Valid B ![s, 2 * s, 2 * s])
    (h2w2 : I_2w2.Valid B ![2 * s, 2 * v * s, 2 * s]) :
    (t2Stage1w2 v I_slab I_2w2).Valid B ![s, 2 * v * s, 2 * s] := by
  have h2s : 1 ≤ 2 * s := by omega
  have h2vs : 1 ≤ 2 * v * s := Nat.mul_pos (by omega : 0 < 2 * v) hs
  have ha_1w2 : ∀ d, 1 ≤ (![s, 2 * v * s, 2 * s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [hs, h2s, h2vs]
  exact shortSideBox_valid B (i := 1) (by decide) hs hv h2s
    ![s, 2 * s, 2 * s] ![s, 2 * v * s, 2 * s] ![2 * s, 2 * v * s, 2 * s]
    ha_1w2 rfl rfl rfl rfl hSlab h2w2

private lemma t2Stage2ww_valid (B : TwistedBoxSystem3D) {s v : ℕ} (hs : 1 ≤ s) (hv : 1 ≤ v)
    {I_1w2 I_2w2 : BoxIntervals}
    (h1w2 : I_1w2.Valid B ![s, 2 * v * s, 2 * s])
    (h2w2 : I_2w2.Valid B ![2 * s, 2 * v * s, 2 * s]) :
    (t2Stage2ww v I_1w2 I_2w2).Valid B ![2 * s, 2 * v * s, 2 * v * s] := by
  have h2s : 1 ≤ 2 * s := by omega
  have h2vs : 1 ≤ 2 * v * s := Nat.mul_pos (by omega : 0 < 2 * v) hs
  have ha_2w2 : ∀ d, 1 ≤ (![2 * s, 2 * v * s, 2 * s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [h2s, h2vs]
  have ha_1w2 : ∀ d, 1 ≤ (![s, 2 * v * s, 2 * s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [hs, h2s, h2vs]
  have ha_2w1 : ∀ d, 1 ≤ (![2 * s, 2 * v * s, s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [hs, h2s, h2vs]
  have ha_2ww : ∀ d, 1 ≤ (![2 * s, 2 * v * s, 2 * v * s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [h2s, h2vs]
  have h2w1_eq : (![s, 2 * v * s, 2 * s] : Fin 3 → ℕ) ∘ swap02 = ![2 * s, 2 * v * s, s] := by
    funext d; fin_cases d <;> rfl
  have h2w1 : (I_1w2.perm swap02).Valid B ![2 * s, 2 * v * s, s] := by
    rw [← h2w1_eq]; exact BoxIntervals.perm_valid B swap02 ha_1w2 h1w2
  have h22w_eq : (![2 * s, 2 * v * s, 2 * s] : Fin 3 → ℕ) ∘ swap12 = ![2 * s, 2 * s, 2 * v * s] := by
    funext d; fin_cases d <;> rfl
  have h22w : (I_2w2.perm swap12).Valid B ![2 * s, 2 * s, 2 * v * s] := by
    rw [← h22w_eq]; exact BoxIntervals.perm_valid B swap12 ha_2w2 h2w2
  have h21w_eq : (![2 * s, 2 * v * s, s] : Fin 3 → ℕ) ∘ swap12 = ![2 * s, s, 2 * v * s] := by
    funext d; fin_cases d <;> rfl
  have h21w : ((I_1w2.perm swap02).perm swap12).Valid B ![2 * s, s, 2 * v * s] := by
    rw [← h21w_eq]; exact BoxIntervals.perm_valid B swap12 ha_2w1 h2w1
  have h2ww_a := growDirBox_valid B 2 hs h2s h2vs hv h2w1 h2w2
  have h2ww_b := growDirBox_valid B 1 hs h2s h2vs hv h21w h22w
  exact BoxIntervals.cheapPass_valid B ha_2ww (BoxIntervals.inter_valid B h2ww_a h2ww_b)

private lemma t2Stage1ww_valid (B : TwistedBoxSystem3D) {s v : ℕ} (hs : 1 ≤ s) (hv : 1 ≤ v)
    {I_1w2 I_2ww : BoxIntervals}
    (h1w2 : I_1w2.Valid B ![s, 2 * v * s, 2 * s])
    (h2ww : I_2ww.Valid B ![2 * s, 2 * v * s, 2 * v * s]) :
    (t2Stage1ww v I_1w2 I_2ww).Valid B ![s, 2 * v * s, 2 * v * s] := by
  have h2s : 1 ≤ 2 * s := by omega
  have h2vs : 1 ≤ 2 * v * s := Nat.mul_pos (by omega : 0 < 2 * v) hs
  have ha_1w2 : ∀ d, 1 ≤ (![s, 2 * v * s, 2 * s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [hs, h2s, h2vs]
  have ha_1ww : ∀ d, 1 ≤ (![s, 2 * v * s, 2 * v * s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [hs, h2vs]
  have h12w_eq : (![s, 2 * v * s, 2 * s] : Fin 3 → ℕ) ∘ swap12 = ![s, 2 * s, 2 * v * s] := by
    funext d; fin_cases d <;> rfl
  have h12w : (I_1w2.perm swap12).Valid B ![s, 2 * s, 2 * v * s] := by
    rw [← h12w_eq]; exact BoxIntervals.perm_valid B swap12 ha_1w2 h1w2
  have h1ww_a := shortSideBox_valid B (i := 2) (by decide) hs hv h2vs
    ![s, 2 * v * s, 2 * s] ![s, 2 * v * s, 2 * v * s] ![2 * s, 2 * v * s, 2 * v * s]
    ha_1ww rfl rfl rfl rfl h1w2 h2ww
  have h1ww_b := shortSideBox_valid B (i := 1) (by decide) hs hv h2vs
    ![s, 2 * s, 2 * v * s] ![s, 2 * v * s, 2 * v * s] ![2 * s, 2 * v * s, 2 * v * s]
    ha_1ww rfl rfl rfl rfl h12w h2ww
  exact BoxIntervals.cheapPass_valid B ha_1ww (BoxIntervals.inter_valid B h1ww_a h1ww_b)

private lemma t2StageCube_valid (B : TwistedBoxSystem3D) {s v : ℕ} (hs : 1 ≤ s) (hv : 1 ≤ v)
    {I_1ww I_2ww : BoxIntervals}
    (h1ww : I_1ww.Valid B ![s, 2 * v * s, 2 * v * s])
    (h2ww : I_2ww.Valid B ![2 * s, 2 * v * s, 2 * v * s]) :
    (t2StageCube v I_1ww I_2ww).Valid B ![2 * v * s, 2 * v * s, 2 * v * s] := by
  have h2vs : 1 ≤ 2 * v * s := Nat.mul_pos (by omega : 0 < 2 * v) hs
  have ha_www : ∀ d, 1 ≤ (![2 * v * s, 2 * v * s, 2 * v * s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [h2vs]
  exact BoxIntervals.cheapPass_valid B ha_www (growDirBox_valid B 0 hs h2vs h2vs hv h1ww h2ww)

private lemma t2StageSlab_valid (B : TwistedBoxSystem3D) {s v : ℕ} (hs : 1 ≤ s) (hv : 1 ≤ v)
    {I_1ww I_2ww I_cube' : BoxIntervals}
    (h1ww : I_1ww.Valid B ![s, 2 * v * s, 2 * v * s])
    (h2ww : I_2ww.Valid B ![2 * s, 2 * v * s, 2 * v * s])
    (hCube' : I_cube'.Valid B ![2 * v * s, 2 * v * s, 2 * v * s]) :
    (t2StageSlab v I_1ww I_2ww I_cube').Valid B ![v * s, 2 * v * s, 2 * v * s] := by
  have hvs : 1 ≤ v * s := Nat.mul_pos hv hs
  have h2vs : 1 ≤ 2 * v * s := Nat.mul_pos (by omega : 0 < 2 * v) hs
  have ha_vww : ∀ d, 1 ≤ (![v * s, 2 * v * s, 2 * v * s] : Fin 3 → ℕ) d := by
    intro d; fin_cases d <;> simp [hvs, h2vs]
  set lo_slab' : SectorIdx → ℝ := fun sec => Real.sqrt (max (I_cube'.nLo 0 sec) 0)
  set hi_slab' : SectorIdx → ℝ := fun sec => (I_1ww.nHi 0 sec) ^ (v : ℝ)
  set I_slab_raw := (BoxIntervals.ofDirN 0 lo_slab' hi_slab').cheapPass
  have hSlab_raw : I_slab_raw.Valid B ![v * s, 2 * v * s, 2 * v * s] := by
    have hof : (BoxIntervals.ofDirN 0 lo_slab' hi_slab').Valid B ![v * s, 2 * v * s, 2 * v * s] := by
      refine BoxIntervals.ofDirN_valid B ha_vww 0 fun sec => ?_
      obtain ⟨S, hS⟩ := B.sector_transfer_dir 0 sec h2vs h2vs
      have hS_s : B.sectorN 0 sec ![s, 2 * v * s, 2 * v * s] = S.Z (s : ℝ) := hS s hs
      have hS_vs : B.sectorN 0 sec ![v * s, 2 * v * s, 2 * v * s] = S.Z ((v * s : ℕ) : ℝ) := hS (v * s) hvs
      have hS_2vs : B.sectorN 0 sec ![2 * v * s, 2 * v * s, 2 * v * s] = S.Z (2 * ((v * s : ℕ) : ℝ)) := by
        have h := hS (2 * v * s) h2vs
        change B.sectorN 0 sec ![2 * v * s, 2 * v * s, 2 * v * s] = S.Z ((2 * v * s : ℕ) : ℝ) at h
        rw [h]
        congr 1; push_cast; ring
      rw [hS_vs]
      constructor
      · dsimp only [lo_slab']
        have h2vs_r : (1 : ℝ) ≤ 2 * ((v * s : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((v * s : ℕ) : ℝ) := by exact_mod_cast hvs
          linarith
        have hlo : max (I_cube'.nLo 0 sec) 0 ≤ S.Z (2 * ((v * s : ℕ) : ℝ)) :=
          max_le (by rw [← hS_2vs]; exact (hCube'.2 0 sec).1) (S.Z_pos h2vs_r).le
        exact le_trans (Real.sqrt_le_sqrt hlo) (t2_fact3_half_lower S (by exact_mod_cast hvs))
      · dsimp only [hi_slab']
        have hcast : ((v * s : ℕ) : ℝ) = (v : ℝ) * (s : ℝ) := by push_cast; ring
        rw [hcast]
        have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have hv_r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
        calc S.Z ((v : ℝ) * (s : ℝ))
            ≤ S.Z (s : ℝ) ^ (v : ℝ) := t2_fact1_submult S hs_r hv_r
          _ ≤ (I_1ww.nHi 0 sec) ^ (v : ℝ) :=
              Real.rpow_le_rpow (S.Z_pos hs_r).le (by rw [← hS_s]; exact (h1ww.2 0 sec).2) (by linarith)
    exact BoxIntervals.cheapPass_valid B ha_vww hof
  unfold t2StageSlab
  dsimp only
  split_ifs with hv2
  · subst hv2
    exact BoxIntervals.cheapPass_valid B ha_vww (BoxIntervals.inter_valid B hSlab_raw h2ww)
  · exact hSlab_raw

/-- **Soundness of One `T2` Step (`t2_step_sound`):**
For ANY `TwistedBoxSystem3D`, any base scale `s ≥ 1`, and any integer stretch factor `v ≥ 1`,
valid enclosures at `(s, 2s, 2s)` and `(2s, 2s, 2s)` map to provably valid enclosures at
`(v s, 2 v s, 2 v s)` and `(2 v s, 2 v s, 2 v s)`. -/
theorem t2_step_sound (B : TwistedBoxSystem3D) {s v : ℕ} (hs : 1 ≤ s) (hv : 1 ≤ v)
    {I_slab I_cube : BoxIntervals}
    (hSlab : I_slab.Valid B ![s, 2 * s, 2 * s])
    (hCube : I_cube.Valid B ![2 * s, 2 * s, 2 * s]) :
    (t2Step v I_slab I_cube).1.Valid B ![v * s, 2 * (v * s), 2 * (v * s)] ∧
    (t2Step v I_slab I_cube).2.Valid B ![2 * (v * s), 2 * (v * s), 2 * (v * s)] := by
  have hw_eq : 2 * (v * s) = 2 * v * s := by ring
  rw [hw_eq]
  have h2w2 := t2Stage2w2_valid B hs hv hSlab hCube
  have h1w2 := t2Stage1w2_valid B hs hv hSlab h2w2
  have h2ww := t2Stage2ww_valid B hs hv h1w2 h2w2
  have h1ww := t2Stage1ww_valid B hs hv h1w2 h2ww
  have hCube' := t2StageCube_valid B hs hv h1ww h2ww
  have hSlab' := t2StageSlab_valid B hs hv h1ww h2ww hCube'
  exact ⟨hSlab', hCube'⟩

/-- Iterate `t2Step` over a finite list of stretch factors `vs : List ℕ`. -/
noncomputable def t2Steps : List ℕ → ℕ → BoxIntervals × BoxIntervals → ℕ × BoxIntervals × BoxIntervals
  | [], s, p => (s, p)
  | v :: vs, s, (I_slab, I_cube) => t2Steps vs (v * s) (t2Step v I_slab I_cube)

/-- **Soundness of finitely many `T2` steps (`t2_steps_sound`).** -/
theorem t2_steps_sound (B : TwistedBoxSystem3D) :
    ∀ (vs : List ℕ) {s : ℕ} (_hs : 1 ≤ s) (_hvs : ∀ v ∈ vs, 1 ≤ v)
      {I_slab I_cube : BoxIntervals},
      I_slab.Valid B ![s, 2 * s, 2 * s] →
      I_cube.Valid B ![2 * s, 2 * s, 2 * s] →
      let res := t2Steps vs s (I_slab, I_cube)
      1 ≤ res.1 ∧
      res.2.1.Valid B ![res.1, 2 * res.1, 2 * res.1] ∧
      res.2.2.Valid B ![2 * res.1, 2 * res.1, 2 * res.1]
  | [], s, hs, _, I_slab, I_cube, hSlab, hCube => ⟨hs, hSlab, hCube⟩
  | v :: vs, s, hs, hvs, I_slab, I_cube, hSlab, hCube => by
      have hv : 1 ≤ v := hvs v (List.mem_cons_self ..)
      have hstep := t2_step_sound B hs hv hSlab hCube
      exact t2_steps_sound B vs (Nat.mul_pos hv hs)
        (fun w hw => hvs w (List.mem_cons_of_mem v hw)) hstep.1 hstep.2

/-- General finite `T2` derivation combining arbitrary `t2Step v` steps (`v ≥ 1`) AND arbitrary
dual-certified LP interval tightenings (`BoxLPCert`) at any stage. -/
inductive T2Reachable :
    ℕ → BoxIntervals → BoxIntervals → ℕ → BoxIntervals → BoxIntervals → Prop
  | refl (s : ℕ) (I_slab I_cube : BoxIntervals) :
      T2Reachable s I_slab I_cube s I_slab I_cube
  | step {s₀ s v : ℕ} {I_slab₀ I_cube₀ I_slab I_cube : BoxIntervals}
      (hv : 1 ≤ v)
      (h : T2Reachable s₀ I_slab₀ I_cube₀ s I_slab I_cube) :
      T2Reachable s₀ I_slab₀ I_cube₀ (v * s)
        (t2Step v I_slab I_cube).1 (t2Step v I_slab I_cube).2
  | lp {s₀ s : ℕ} {I_slab₀ I_cube₀ I_slab I_cube : BoxIntervals}
      (C_slab C_cube : BoxLPCert)
      (h : T2Reachable s₀ I_slab₀ I_cube₀ s I_slab I_cube) :
      T2Reachable s₀ I_slab₀ I_cube₀ s (C_slab.apply I_slab) (C_cube.apply I_cube)

/-- **Soundness of arbitrary finite `T2` + LP-tightening derivations (`T2Reachable.valid`).** -/
theorem T2Reachable.valid (B : TwistedBoxSystem3D)
    {s₀ s' : ℕ} {I_slab₀ I_cube₀ I_slab' I_cube' : BoxIntervals}
    (hReach : T2Reachable s₀ I_slab₀ I_cube₀ s' I_slab' I_cube')
    (hs₀ : 1 ≤ s₀)
    (hSlab₀ : I_slab₀.Valid B ![s₀, 2 * s₀, 2 * s₀])
    (hCube₀ : I_cube₀.Valid B ![2 * s₀, 2 * s₀, 2 * s₀]) :
    1 ≤ s' ∧
    I_slab'.Valid B ![s', 2 * s', 2 * s'] ∧
    I_cube'.Valid B ![2 * s', 2 * s', 2 * s'] := by
  induction hReach with
  | refl _ _ => exact ⟨hs₀, hSlab₀, hCube₀⟩
  | step hv _ ih =>
      obtain ⟨hs, hSlab, hCube⟩ := ih hSlab₀ hCube₀
      have hst := t2_step_sound B hs hv hSlab hCube
      exact ⟨Nat.mul_pos hv hs, hst.1, hst.2⟩
  | lp C_slab C_cube _ ih =>
      obtain ⟨hs, hSlab, hCube⟩ := ih hSlab₀ hCube₀
      exact ⟨hs,
        lp_tightening_sound B (fun d => by fin_cases d <;> simp <;> omega) hSlab C_slab,
        lp_tightening_sound B (fun d => by fin_cases d <;> simp <;> omega) hCube C_cube⟩

/-- Rigorous interval upper bound on the untwisted slab defect
`D(s') = 2 ln Z[0](s', 2s', 2s') - ln Z[0]((2s')³)`. -/
noncomputable def defectUpperBound (I_slab I_cube : BoxIntervals) : ℝ :=
  2 * Real.log (I_slab.zHi untwisted) - Real.log (I_cube.zLo untwisted)

/-- Soundness of `defectUpperBound` for the untwisted `BoxSystem3D`. -/
lemma defect_le_defectUpperBound (B : TwistedBoxSystem3D) {s' : ℕ} (hs' : 1 ≤ s')
    {I_slab I_cube : BoxIntervals}
    (hSlab : I_slab.Valid B ![s', 2 * s', 2 * s'])
    (hCube : I_cube.Valid B ![2 * s', 2 * s', 2 * s'])
    (hLoPos : 0 < I_cube.zLo untwisted) :
    B.toBoxSystem3D.D_slab s' ≤ defectUpperBound I_slab I_cube := by
  unfold BoxSystem3D.D_slab defectUpperBound TwistedBoxSystem3D.toBoxSystem3D
  dsimp only
  have h2s' : 1 ≤ 2 * s' := by omega
  have hZslab_pos : 0 < B.Z 0 0 0 s' (2 * s') (2 * s') := B.Z_pos 0 0 0 s' (2 * s') (2 * s') hs' h2s' h2s'
  have hZslab_le : B.Z 0 0 0 s' (2 * s') (2 * s') ≤ I_slab.zHi untwisted := by
    simpa [TwistedBoxSystem3D.ZVec, untwisted] using (hSlab.1 untwisted).2
  have hZcube_ge : I_cube.zLo untwisted ≤ B.Z 0 0 0 (2 * s') (2 * s') (2 * s') := by
    simpa [TwistedBoxSystem3D.ZVec, untwisted] using (hCube.1 untwisted).1
  have hlog1 : Real.log (B.Z 0 0 0 s' (2 * s') (2 * s')) ≤ Real.log (I_slab.zHi untwisted) :=
    Real.log_le_log hZslab_pos hZslab_le
  have hlog2 : Real.log (I_cube.zLo untwisted) ≤ Real.log (B.Z 0 0 0 (2 * s') (2 * s') (2 * s')) :=
    Real.log_le_log hLoPos hZcube_ge
  linarith

/-- **Master `T2` Mass-Gap Reduction Theorem (general certified threshold version):**
If after finitely many valid `T2` steps (and arbitrary LP dual-certificate tightenings) starting
from `(s₀, 2s₀, 2s₀)` and `(2s₀, 2s₀, 2s₀)`, the resulting interval upper bound on `D(s')` passes
ANY certified `YM3DOneBoxT.checkFullCert` threshold, then `B.toBoxSystem3D` has a uniform positive
spectral gap `≥ bar.μ > 0` in ALL larger volumes `s ≥ s'`. -/
theorem t2_master_mass_gap_of_cert (B : TwistedBoxSystem3D)
    {s₀ s' : ℕ} {I_slab₀ I_cube₀ I_slab' I_cube' : BoxIntervals}
    (hs₀ : 1 ≤ s₀)
    (hSlab₀ : I_slab₀.Valid B ![s₀, 2 * s₀, 2 * s₀])
    (hCube₀ : I_cube₀.Valid B ![2 * s₀, 2 * s₀, 2 * s₀])
    (hReach : T2Reachable s₀ I_slab₀ I_cube₀ s' I_slab' I_cube')
    (hLoPos : 0 < I_cube'.zLo untwisted)
    {D₀ r₀ : ℚ} {steps : List CertStep} {bar : CertBarrier}
    (hCert : checkFullCert s' D₀ r₀ steps bar = true)
    (hD : defectUpperBound I_slab' I_cube' ≤ (D₀ : ℝ)) :
    B.toBoxSystem3D.HasUniformMassGap s' (bar.mu : ℝ) := by
  obtain ⟨hs', hSlab', hCube'⟩ := hReach.valid B hs₀ hSlab₀ hCube₀
  have hD_slab : B.toBoxSystem3D.D_slab s' ≤ (D₀ : ℝ) :=
    le_trans (defect_le_defectUpperBound B hs' hSlab' hCube' hLoPos) hD
  exact checkFullCert_sound B.toBoxSystem3D hCert hD_slab

/-- **Master `T2` Mass-Gap Reduction Theorem (general analytic Lyapunov barrier version):** -/
theorem t2_master_mass_gap_lyapunov (B : TwistedBoxSystem3D)
    {s₀ s' : ℕ} {I_slab₀ I_cube₀ I_slab' I_cube' : BoxIntervals}
    (hs₀ : 1 ≤ s₀)
    (hSlab₀ : I_slab₀.Valid B ![s₀, 2 * s₀, 2 * s₀])
    (hCube₀ : I_cube₀.Valid B ![2 * s₀, 2 * s₀, 2 * s₀])
    (hReach : T2Reachable s₀ I_slab₀ I_cube₀ s' I_slab' I_cube')
    (hLoPos : 0 < I_cube'.zLo untwisted)
    {R b μ : ℝ} (hR0 : 0 < R) (hR4 : R ≤ 1 / 4) (hb4 : b ≤ 1 / 4) (hμ : 0 < μ)
    (hy1 : stretchY (((s' + 1 : ℕ) : ℝ) / (s' : ℝ)) R < Real.log 2)
    (hy2 : stretchY (((s' + 1 : ℕ) : ℝ) / (s' : ℝ))
      (U_step (((s' + 1 : ℕ) : ℝ) / (s' : ℝ)) R) < Real.log 2)
    (hU2 : U_step (((s' + 1 : ℕ) : ℝ) / (s' : ℝ))
      (U_step (((s' + 1 : ℕ) : ℝ) / (s' : ℝ)) R) ≤ b)
    (hbar : μ * (s' : ℝ) + 2 * barrierC b * (((s' + 1 : ℕ) : ℝ) / (s' : ℝ)) ≤ -Real.log R)
    (hD : defectUpperBound I_slab' I_cube' ≤ phi R) :
    B.toBoxSystem3D.HasUniformMassGap s' μ := by
  obtain ⟨hs', hSlab', hCube'⟩ := hReach.valid B hs₀ hSlab₀ hCube₀
  have hD_slab : B.toBoxSystem3D.D_slab s' ≤ phi R :=
    le_trans (defect_le_defectUpperBound B hs' hSlab' hCube' hLoPos) hD
  exact B.toBoxSystem3D.lyapunov_barrier_induction_3d hs' hR0 hR4 hb4 hμ hy1 hy2 hU2 hbar hD_slab

/-- **Master `T2` Theorem terminating at `L = 2` (`D ≤ 111/1000`).** -/
theorem t2_master_mass_gap_L2 (B : TwistedBoxSystem3D)
    {s₀ : ℕ} {I_slab₀ I_cube₀ I_slab' I_cube' : BoxIntervals}
    (hs₀ : 1 ≤ s₀)
    (hSlab₀ : I_slab₀.Valid B ![s₀, 2 * s₀, 2 * s₀])
    (hCube₀ : I_cube₀.Valid B ![2 * s₀, 2 * s₀, 2 * s₀])
    (hReach : T2Reachable s₀ I_slab₀ I_cube₀ 2 I_slab' I_cube')
    (hLoPos : 0 < I_cube'.zLo untwisted)
    (hD : defectUpperBound I_slab' I_cube' ≤ (111 / 1000 : ℝ)) :
    B.toBoxSystem3D.HasUniformMassGap 2 (11 / 200000 : ℝ) := by
  obtain ⟨hs', hSlab', hCube'⟩ := hReach.valid B hs₀ hSlab₀ hCube₀
  exact one_box_3d_L2 B.toBoxSystem3D
    (le_trans (defect_le_defectUpperBound B hs' hSlab' hCube' hLoPos) hD)

/-- **Master `T2` Theorem terminating at `L = 4` (`D ≤ 122/1000`).** -/
theorem t2_master_mass_gap_L4 (B : TwistedBoxSystem3D)
    {s₀ : ℕ} {I_slab₀ I_cube₀ I_slab' I_cube' : BoxIntervals}
    (hs₀ : 1 ≤ s₀)
    (hSlab₀ : I_slab₀.Valid B ![s₀, 2 * s₀, 2 * s₀])
    (hCube₀ : I_cube₀.Valid B ![2 * s₀, 2 * s₀, 2 * s₀])
    (hReach : T2Reachable s₀ I_slab₀ I_cube₀ 4 I_slab' I_cube')
    (hLoPos : 0 < I_cube'.zLo untwisted)
    (hD : defectUpperBound I_slab' I_cube' ≤ (122 / 1000 : ℝ)) :
    B.toBoxSystem3D.HasUniformMassGap 4 (9 / 100000 : ℝ) := by
  obtain ⟨hs', hSlab', hCube'⟩ := hReach.valid B hs₀ hSlab₀ hCube₀
  exact one_box_3d_L4 B.toBoxSystem3D
    (le_trans (defect_le_defectUpperBound B hs' hSlab' hCube' hLoPos) hD)

/-- **Master `T2` Theorem terminating at `L = 8` (`D ≤ 126/1000`).** -/
theorem t2_master_mass_gap_L8_126 (B : TwistedBoxSystem3D)
    {s₀ : ℕ} {I_slab₀ I_cube₀ I_slab' I_cube' : BoxIntervals}
    (hs₀ : 1 ≤ s₀)
    (hSlab₀ : I_slab₀.Valid B ![s₀, 2 * s₀, 2 * s₀])
    (hCube₀ : I_cube₀.Valid B ![2 * s₀, 2 * s₀, 2 * s₀])
    (hReach : T2Reachable s₀ I_slab₀ I_cube₀ 8 I_slab' I_cube')
    (hLoPos : 0 < I_cube'.zLo untwisted)
    (hD : defectUpperBound I_slab' I_cube' ≤ (126 / 1000 : ℝ)) :
    B.toBoxSystem3D.HasUniformMassGap 8 (1 / 15625 : ℝ) := by
  obtain ⟨hs', hSlab', hCube'⟩ := hReach.valid B hs₀ hSlab₀ hCube₀
  exact one_box_3d_L8_126 B.toBoxSystem3D
    (le_trans (defect_le_defectUpperBound B hs' hSlab' hCube' hLoPos) hD)

/-- **Master `T2` Theorem terminating at `L = 8` (`D ≤ 1268/10000`).** -/
theorem t2_master_mass_gap_L8_1268 (B : TwistedBoxSystem3D)
    {s₀ : ℕ} {I_slab₀ I_cube₀ I_slab' I_cube' : BoxIntervals}
    (hs₀ : 1 ≤ s₀)
    (hSlab₀ : I_slab₀.Valid B ![s₀, 2 * s₀, 2 * s₀])
    (hCube₀ : I_cube₀.Valid B ![2 * s₀, 2 * s₀, 2 * s₀])
    (hReach : T2Reachable s₀ I_slab₀ I_cube₀ 8 I_slab' I_cube')
    (hLoPos : 0 < I_cube'.zLo untwisted)
    (hD : defectUpperBound I_slab' I_cube' ≤ (1268 / 10000 : ℝ)) :
    B.toBoxSystem3D.HasUniformMassGap 8 (1 / 200000 : ℝ) := by
  obtain ⟨hs', hSlab', hCube'⟩ := hReach.valid B hs₀ hSlab₀ hCube₀
  exact one_box_3d_L8_1268 B.toBoxSystem3D
    (le_trans (defect_le_defectUpperBound B hs' hSlab' hCube' hLoPos) hD)

/-- **Master `T2` Theorem terminating at `L = 16` (`D ≤ 128/1000`).** -/
theorem t2_master_mass_gap_L16 (B : TwistedBoxSystem3D)
    {s₀ : ℕ} {I_slab₀ I_cube₀ I_slab' I_cube' : BoxIntervals}
    (hs₀ : 1 ≤ s₀)
    (hSlab₀ : I_slab₀.Valid B ![s₀, 2 * s₀, 2 * s₀])
    (hCube₀ : I_cube₀.Valid B ![2 * s₀, 2 * s₀, 2 * s₀])
    (hReach : T2Reachable s₀ I_slab₀ I_cube₀ 16 I_slab' I_cube')
    (hLoPos : 0 < I_cube'.zLo untwisted)
    (hD : defectUpperBound I_slab' I_cube' ≤ (128 / 1000 : ℝ)) :
    B.toBoxSystem3D.HasUniformMassGap 16 (1 / 1000000 : ℝ) := by
  obtain ⟨hs', hSlab', hCube'⟩ := hReach.valid B hs₀ hSlab₀ hCube₀
  exact one_box_3d_L16 B.toBoxSystem3D
    (le_trans (defect_le_defectUpperBound B hs' hSlab' hCube' hLoPos) hD)

/-- **Master `T2` Theorem terminating at `L = 64` (`D ≤ 125/1000`).** -/
theorem t2_master_mass_gap_L64 (B : TwistedBoxSystem3D)
    {s₀ : ℕ} {I_slab₀ I_cube₀ I_slab' I_cube' : BoxIntervals}
    (hs₀ : 1 ≤ s₀)
    (hSlab₀ : I_slab₀.Valid B ![s₀, 2 * s₀, 2 * s₀])
    (hCube₀ : I_cube₀.Valid B ![2 * s₀, 2 * s₀, 2 * s₀])
    (hReach : T2Reachable s₀ I_slab₀ I_cube₀ 64 I_slab' I_cube')
    (hLoPos : 0 < I_cube'.zLo untwisted)
    (hD : defectUpperBound I_slab' I_cube' ≤ (125 / 1000 : ℝ)) :
    B.toBoxSystem3D.HasUniformMassGap 64 (21 / 500000 : ℝ) := by
  obtain ⟨hs', hSlab', hCube'⟩ := hReach.valid B hs₀ hSlab₀ hCube₀
  exact one_box_3d_L64 B.toBoxSystem3D
    (le_trans (defect_le_defectUpperBound B hs' hSlab' hCube' hLoPos) hD)

/-- **Master `T2` Theorem terminating at `L = 256` (`D ≤ 1288/10000`).** -/
theorem t2_master_mass_gap_L256 (B : TwistedBoxSystem3D)
    {s₀ : ℕ} {I_slab₀ I_cube₀ I_slab' I_cube' : BoxIntervals}
    (hs₀ : 1 ≤ s₀)
    (hSlab₀ : I_slab₀.Valid B ![s₀, 2 * s₀, 2 * s₀])
    (hCube₀ : I_cube₀.Valid B ![2 * s₀, 2 * s₀, 2 * s₀])
    (hReach : T2Reachable s₀ I_slab₀ I_cube₀ 256 I_slab' I_cube')
    (hLoPos : 0 < I_cube'.zLo untwisted)
    (hD : defectUpperBound I_slab' I_cube' ≤ (1288 / 10000 : ℝ)) :
    B.toBoxSystem3D.HasUniformMassGap 256 (3 / 1000000 : ℝ) := by
  obtain ⟨hs', hSlab', hCube'⟩ := hReach.valid B hs₀ hSlab₀ hCube₀
  exact one_box_3d_L256 B.toBoxSystem3D
    (le_trans (defect_le_defectUpperBound B hs' hSlab' hCube' hLoPos) hD)

/-! ## Section 4: Half-Shift Sector Projection (`T3`) & Concrete Infinite-Dimensional Witness -/

/-- Shifted trace `Tr(U T^t) = ∑' j, (-1)^{u j} λ_j^t` for an involution `U` (`U² = I`)
commuting with `T ≥ 0` (simultaneous eigenvalues `u : ℕ → Fin 2` with `(-1)^{u j} ∈ {+1, -1}`). -/
noncomputable def halfShiftTrace (S : TraceClassSpectrum) (u : ℕ → Fin 2) (t : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ (u j).val * S.lam j ^ t

lemma summable_halfShift (S : TraceClassSpectrum) (u : ℕ → Fin 2) {t : ℝ} (ht : 1 ≤ t) :
    Summable (fun j : ℕ => (-1 : ℝ) ^ (u j).val * S.lam j ^ t) := by
  refine Summable.of_norm_bounded (S.summable_rpow ht) fun j => ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (S.nonneg j) t)]

/-- **Half-Shift Transfer-Matrix Sector Lemma (`half_shift_sector_trace_class`, 1-axis):**
If `U` is a unitary half-side spatial translation (`U² = I`, commuting with `T ≥ 0`), then
`½ (Z_unshifted(t) + Z_half_shifted(t))` and `½ (Z_unshifted(t) - Z_half_shifted(t))` equal
the traces `(S.restrict (fun j => u j = 0) _).Z t` and `(S.restrict (fun j => u j = 1) _).Z t`
of the `U = +1` and `U = -1` sectors! Hence ALL FOUR FACTS of `T2` apply verbatim to both sectors. -/
theorem half_shift_sector_trace_class (S : TraceClassSpectrum) (u : ℕ → Fin 2)
    (hpos0 : ∃ j, u j = 0 ∧ 0 < S.lam j) (hpos1 : ∃ j, u j = 1 ∧ 0 < S.lam j)
    {t : ℝ} (ht : 1 ≤ t) :
    (1 / 2 : ℝ) * (S.Z t + halfShiftTrace S u t) = (S.restrict (fun j => u j = 0) hpos0).Z t ∧
    (1 / 2 : ℝ) * (S.Z t - halfShiftTrace S u t) = (S.restrict (fun j => u j = 1) hpos1).Z t := by
  have ht_pos : 0 < t := by linarith
  have hsum0 := S.summable_rpow ht
  have hsum1 := summable_halfShift S u ht
  constructor
  · rw [TraceClassSpectrum.restrict_Z S (fun j => u j = 0) hpos0 ht_pos]
    unfold TraceClassSpectrum.Z halfShiftTrace
    rw [← hsum0.tsum_add hsum1, ← tsum_mul_left]
    congr 1
    funext j
    rcases Fin.exists_fin_two.mp ⟨u j, rfl⟩ with hj | hj
    · simp [hj]; ring
    · simp [hj]
  · rw [TraceClassSpectrum.restrict_Z S (fun j => u j = 1) hpos1 ht_pos]
    unfold TraceClassSpectrum.Z halfShiftTrace
    rw [← hsum0.tsum_sub hsum1, ← tsum_mul_left]
    congr 1
    funext j
    rcases Fin.exists_fin_two.mp ⟨u j, rfl⟩ with hj | hj
    · simp [hj]
    · simp [hj]; ring

/-- 2-axis half-shifted trace `Tr(U₁^{h₁} U₂^{h₂} T^t)` matching `t3.py` & `t4.py`. -/
noncomputable def halfShiftTrace2D (S : TraceClassSpectrum) (u₁ u₂ : ℕ → Fin 2)
    (h₁ h₂ : Fin 2) (t : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ (h₁.val * (u₁ j).val + h₂.val * (u₂ j).val) * S.lam j ^ t

lemma summable_halfShift2D (S : TraceClassSpectrum) (u₁ u₂ : ℕ → Fin 2)
    (h₁ h₂ : Fin 2) {t : ℝ} (ht : 1 ≤ t) :
    Summable (fun j : ℕ => (-1 : ℝ) ^ (h₁.val * (u₁ j).val + h₂.val * (u₂ j).val) * S.lam j ^ t) := by
  refine Summable.of_norm_bounded (S.summable_rpow ht) fun j => ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (S.nonneg j) t)]

/-- **2-Axis Half-Shift Sector Projection (`half_shift_2d_sector_trace_class`, `t3.py`/`t4.py`):**
For two commuting half-side translations `U₁, U₂` (`U₁² = U₂² = I`, commuting with `T ≥ 0`),
the 4-term Fourier projection
`N_{p₁, p₂}(t) = ¼ ∑_{h₁, h₂} (-1)^{p₁ h₁ + p₂ h₂} Tr(U₁^{h₁} U₂^{h₂} T^t)`
equals the trace of `S.restrict (fun j => u₁ j = p₁ ∧ u₂ j = p₂)`. -/
theorem half_shift_2d_sector_trace_class (S : TraceClassSpectrum) (u₁ u₂ : ℕ → Fin 2)
    (p₁ p₂ : Fin 2) (hpos : ∃ j, (u₁ j = p₁ ∧ u₂ j = p₂) ∧ 0 < S.lam j)
    {t : ℝ} (ht : 1 ≤ t) :
    (1 / 4 : ℝ) * ∑ h₁ : Fin 2, ∑ h₂ : Fin 2,
        (-1 : ℝ) ^ (p₁.val * h₁.val + p₂.val * h₂.val) * halfShiftTrace2D S u₁ u₂ h₁ h₂ t =
      (S.restrict (fun j => u₁ j = p₁ ∧ u₂ j = p₂) hpos).Z t := by
  have ht_pos : 0 < t := by linarith
  rw [TraceClassSpectrum.restrict_Z S (fun j => u₁ j = p₁ ∧ u₂ j = p₂) hpos ht_pos]
  unfold halfShiftTrace2D
  simp only [Fin.sum_univ_two]
  have hs00 := summable_halfShift2D S u₁ u₂ 0 0 ht
  have hs01 := summable_halfShift2D S u₁ u₂ 0 1 ht
  have hs10 := summable_halfShift2D S u₁ u₂ 1 0 ht
  have hs11 := summable_halfShift2D S u₁ u₂ 1 1 ht
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  rw [← (hs00.mul_left _).tsum_add (hs01.mul_left _),
      ← (hs10.mul_left _).tsum_add (hs11.mul_left _),
      ← ((hs00.mul_left _).add (hs01.mul_left _)).tsum_add ((hs10.mul_left _).add (hs11.mul_left _)),
      ← tsum_mul_left]
  congr 1
  funext j
  generalize hu1 : u₁ j = a
  generalize hu2 : u₂ j = b
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases a <;> fin_cases b <;> simp <;> ring

/-- **4-Sector Half-Shift Quadratic Gain (`half_shift_excited_gain`, `T2.md` line 45):**
When the full spectrum splits into 4 half-shift sectors `(p₁, p₂) ∈ Fin 2 × Fin 2` with the
vacuum in `(0, 0)` (excited weight `≤ x` in `(0, 0)` and total weight `≤ x * λ_top^t` in each
of the 3 nonzero momentum sectors), the full trace at time `2 t` satisfies
`S.Z (2 t) ≤ λ_top^(2 t) * (1 + 4 x²)` — strictly beating `(1 + (4 x)²)` by a factor of `4`! -/
theorem half_shift_excited_gain {lamTop x : ℝ} (hlam : 0 < lamTop) (hx : 0 ≤ x)
    {n0_2t : ℝ} {n1_2t n2_2t n3_2t : ℝ}
    (h0 : n0_2t ≤ lamTop ^ 2 * (1 + x ^ 2))
    (h1 : n1_2t ≤ (x * lamTop) ^ 2)
    (h2 : n2_2t ≤ (x * lamTop) ^ 2)
    (h3 : n3_2t ≤ (x * lamTop) ^ 2) :
    n0_2t + n1_2t + n2_2t + n3_2t ≤ lamTop ^ 2 * (1 + 4 * x ^ 2) := by
  have _ := hlam
  have _ := hx
  nlinarith

/-- **Exact Half-Shift Torus Periodicity Duality (`half_shift_torus_duality`, `[T]` in `T2.md` line 47):**
In `ℤ × ℤ`, the sublattice generated by `(t, h)` and `(0, 2 h)` (time `t` with half-shift `h = w/2`
along a periodic side of length `w = 2 h`) is IDENTICAL to the sublattice generated by `(t, h)` and
`(2 t, 0)` (after swapping axes: time `h = w/2` with half-shift `t` along a periodic side of length `2 t`). -/
theorem half_shift_torus_duality (t h : ℤ) :
    AddSubgroup.closure ({((t, h) : ℤ × ℤ), (0, 2 * h)} : Set (ℤ × ℤ)) =
    AddSubgroup.closure ({((t, h) : ℤ × ℤ), (2 * t, 0)} : Set (ℤ × ℤ)) := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro p hp
    rcases hp with rfl | rfl
    · exact AddSubgroup.subset_closure (by simp)
    · have hmem1 : ((t, h) : ℤ × ℤ) ∈ AddSubgroup.closure ({((t, h) : ℤ × ℤ), (2 * t, 0)} : Set (ℤ × ℤ)) :=
        AddSubgroup.subset_closure (by simp)
      have hmem2 : ((2 * t, 0) : ℤ × ℤ) ∈ AddSubgroup.closure ({((t, h) : ℤ × ℤ), (2 * t, 0)} : Set (ℤ × ℤ)) :=
        AddSubgroup.subset_closure (by simp)
      have hsub : ((t, h) : ℤ × ℤ) + (t, h) - (2 * t, 0) = (0, 2 * h) := by
        ext <;> simp <;> ring
      rw [← hsub]
      exact sub_mem (add_mem hmem1 hmem1) hmem2
  · rw [AddSubgroup.closure_le]
    intro p hp
    rcases hp with rfl | rfl
    · exact AddSubgroup.subset_closure (by simp)
    · have hmem1 : ((t, h) : ℤ × ℤ) ∈ AddSubgroup.closure ({((t, h) : ℤ × ℤ), (0, 2 * h)} : Set (ℤ × ℤ)) :=
        AddSubgroup.subset_closure (by simp)
      have hmem2 : ((0, 2 * h) : ℤ × ℤ) ∈ AddSubgroup.closure ({((t, h) : ℤ × ℤ), (0, 2 * h)} : Set (ℤ × ℤ)) :=
        AddSubgroup.subset_closure (by simp)
      have hsub : ((t, h) : ℤ × ℤ) + (t, h) - (0, 2 * h) = (2 * t, 0) := by
        ext <;> simp <;> ring
      rw [← hsub]
      exact sub_mem (add_mem hmem1 hmem1) hmem2

/-! ### Section 4B: Concrete Infinite-Dimensional `TwistedBoxSystem3D` Witness -/

/-- Face twist factor `ψ(k, x) = 1 + x` for `k = 0`, `1 - x` for `k = 1`. -/
def twistFactor (k : Fin 2) (x : ℝ) : ℝ :=
  if k = 0 then 1 + x else 1 - x

lemma twistFactor_pos (k : Fin 2) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < twistFactor k x := by
  fin_cases k <;> simp [twistFactor] <;> linarith

/-- Helper: 1D Fourier projection of `twistFactor` yields `1` (`e = 0`) or `x` (`e = 1`). -/
lemma fourier_twistFactor (e : Fin 2) (x : ℝ) :
    (1 / 2 : ℝ) * ∑ k : Fin 2, (-1 : ℝ) ^ (e.val * k.val) * twistFactor k x = x ^ e.val := by
  fin_cases e <;> simp [twistFactor, Fin.sum_univ_two] <;> ring

/-- **Concrete Infinite-Dimensional `TwistedBoxSystem3D` Witness (`twistedGeomBoxSystem3D`):**
For any `p ∈ (0, 1)`, with box volume `v = a₀ * a₁ * a₂` and `x = p ^ v ∈ (0, 1)`:
`Z[k₀, k₁, k₂](a₀, a₁, a₂) = (1 - p^v)⁻² * ψ(k₀, p^v) * ψ(k₁, p^v) * ψ(k₂, p^v)`.
Every one of the 8 twisted partition functions is strictly positive, the 4 Hamming-weight orbits
are strictly distinct, and EVERY one of the 8 flux sectors `(m, e₁, e₂)` has an explicit
infinite-dimensional countable trace-class spectrum of strictly positive eigenvalues! -/
noncomputable def twistedGeomBoxSystem3D (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    TwistedBoxSystem3D where
  Z k₀ k₁ k₂ a₀ a₁ a₂ :=
    let x := p ^ (a₀ * a₁ * a₂)
    (1 - x)⁻¹ ^ 2 * twistFactor k₀ x * twistFactor k₁ x * twistFactor k₂ x
  Z_pos k₀ k₁ k₂ a₀ a₁ a₂ ha₀ ha₁ ha₂ := by
    dsimp only
    have hv : 0 < a₀ * a₁ * a₂ := Nat.mul_pos (Nat.mul_pos ha₀ ha₁) ha₂
    have hx0 : 0 < p ^ (a₀ * a₁ * a₂) := pow_pos hp0 _
    have hx1 : p ^ (a₀ * a₁ * a₂) < 1 := pow_lt_one₀ hp0.le hp1 hv.ne'
    have hinv : 0 < (1 - p ^ (a₀ * a₁ * a₂))⁻¹ := inv_pos.mpr (by linarith)
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hinv) (twistFactor_pos k₀ hx0 hx1))
      (twistFactor_pos k₁ hx0 hx1)) (twistFactor_pos k₂ hx0 hx1)
  symm12 k₀ k₁ k₂ a₀ a₁ a₂ _ _ _ := by
    dsimp only
    have hv : a₀ * a₁ * a₂ = a₁ * a₀ * a₂ := by ring
    rw [hv]; ring
  symm13 k₀ k₁ k₂ a₀ a₁ a₂ _ _ _ := by
    dsimp only
    have hv : a₀ * a₁ * a₂ = a₂ * a₁ * a₀ := by ring
    rw [hv]; ring
  sector_transfer m e₁ e₂ b c hb hc := by
    set r : ℝ := p ^ (b * c)
    have hbc : 0 < b * c := Nat.mul_pos hb hc
    have hr0 : 0 < r := pow_pos hp0 _
    have hr1 : r < 1 := pow_lt_one₀ hp0.le hp1 hbc.ne'
    have hfactor : ∀ a : ℕ, 1 ≤ a →
        fourier2 (fun k₁ k₂ =>
          (1 - p ^ (a * b * c))⁻¹ ^ 2 * twistFactor m (p ^ (a * b * c)) *
            twistFactor k₁ (p ^ (a * b * c)) * twistFactor k₂ (p ^ (a * b * c))) e₁ e₂ =
        (1 - r ^ a)⁻¹ ^ 2 * twistFactor m (r ^ a) * (r ^ a) ^ e₂.val * (r ^ a) ^ e₁.val := by
      intro a _
      have hpow : p ^ (a * b * c) = r ^ a := by
        dsimp only [r]
        rw [← pow_mul]
        congr 1; ring
      rw [hpow]
      unfold fourier2
      fin_cases m <;> fin_cases e₁ <;> fin_cases e₂ <;>
        simp [twistFactor, Fin.sum_univ_two] <;> ring
    fin_cases m
    · -- m = 0: N = (1 + r^a) / (1 - r^a)^2 * r^((e₁ + e₂) a)
      -- Realized over Fin 2 × ℕ × ℕ with eigenvalues r^(b + n + l + e₁ + e₂)
      let eig : (Fin 2 × ℕ × ℕ) → ℝ :=
        fun q => r ^ (q.1.val + q.2.1 + q.2.2 + e₁.val + e₂.val)
      have hnn : ∀ q, 0 ≤ eig q := fun q => pow_nonneg hr0.le _
      have hsum_t : ∀ {t : ℝ}, 1 ≤ t → Summable (fun q : Fin 2 × ℕ × ℕ => eig q ^ t) := by
        intro t ht
        have hrt0 : 0 ≤ r ^ t := Real.rpow_nonneg hr0.le t
        have hrt1 : r ^ t < 1 := by
          calc r ^ t ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le ht
            _ = r := Real.rpow_one r
            _ < 1 := hr1
        have hgeom : Summable (fun n : ℕ => (r ^ t) ^ n) :=
          summable_geometric_of_lt_one hrt0 hrt1
        rw [summable_prod_of_nonneg (fun q => Real.rpow_nonneg (hnn q) t)]
        refine ⟨fun b_idx => ?_, (hasSum_fintype _).summable⟩
        rw [summable_prod_of_nonneg (fun p => Real.rpow_nonneg (hnn (b_idx, p)) t)]
        refine ⟨fun n => ?_, ?_⟩
        · have heq : (fun l : ℕ => eig (b_idx, n, l) ^ t) =
              fun l : ℕ => (r ^ t) ^ (b_idx.val + n + e₁.val + e₂.val) * (r ^ t) ^ l := by
            funext l
            dsimp only [eig]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, mul_comm,
                Real.rpow_mul hr0.le, Real.rpow_natCast, ← pow_add]
            congr 1; omega
          rw [heq]
          exact hgeom.mul_left _
        · have heq : (fun n : ℕ => ∑' l : ℕ, eig (b_idx, n, l) ^ t) =
              fun n : ℕ => ((r ^ t) ^ (b_idx.val + e₁.val + e₂.val) * (1 - r ^ t)⁻¹) * (r ^ t) ^ n := by
            funext n
            have h1 : (fun l : ℕ => eig (b_idx, n, l) ^ t) =
                fun l : ℕ => (r ^ t) ^ (b_idx.val + n + e₁.val + e₂.val) * (r ^ t) ^ l := by
              funext l
              dsimp only [eig]
              rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, mul_comm,
                  Real.rpow_mul hr0.le, Real.rpow_natCast, ← pow_add]
              congr 1; omega
            rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hrt0 hrt1, pow_add, pow_add, pow_add]
            ring
          rw [heq]
          exact hgeom.mul_left _
      have hsum1 : Summable eig := by simpa using hsum_t (t := 1) le_rfl
      have hpos : ∃ q, 0 < eig q := ⟨(0, 0, 0), pow_pos hr0 _⟩
      refine ⟨TraceClassSpectrum.ofCountable eig hnn hsum1 hpos, fun a ha => ?_⟩
      rw [hfactor a ha]
      have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
      rw [TraceClassSpectrum.ofCountable_Z eig hnn hsum1 hpos ha_pos]
      have hra0 : 0 ≤ r ^ a := pow_nonneg hr0.le a
      have hra1 : r ^ a < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
      have hgeom_a : Summable (fun n : ℕ => (r ^ a) ^ n) :=
        summable_geometric_of_lt_one hra0 hra1
      have hpt_a : (fun q : Fin 2 × ℕ × ℕ => eig q ^ (a : ℝ)) =
          fun q => (r ^ a) ^ q.1.val * (r ^ a) ^ q.2.1 * (r ^ a) ^ q.2.2 *
            (r ^ a) ^ e₁.val * (r ^ a) ^ e₂.val := by
        funext ⟨b_idx, n, l⟩
        dsimp only [eig]
        rw [Real.rpow_natCast]
        have hpow_split : ∀ x : ℝ,
            (x ^ (b_idx.val + n + l + e₁.val + e₂.val)) ^ a =
            (x ^ a) ^ b_idx.val * (x ^ a) ^ n * (x ^ a) ^ l *
              (x ^ a) ^ e₁.val * (x ^ a) ^ e₂.val := by
          intro x
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
              ← pow_add, ← pow_add, ← pow_add, ← pow_add]
          congr 1; ring
        exact hpow_split r
      rw [hpt_a]
      have hsum_inner : ∀ b_idx : Fin 2, Summable (fun p : ℕ × ℕ =>
          (r ^ a) ^ b_idx.val * (r ^ a) ^ p.1 * (r ^ a) ^ p.2 *
            (r ^ a) ^ e₁.val * (r ^ a) ^ e₂.val) := by
        intro b_idx
        have h := hsum_t ha_ge1
        rw [summable_prod_of_nonneg (fun q => Real.rpow_nonneg (hnn q) (a : ℝ))] at h
        refine (h.1 b_idx).congr fun p => ?_
        exact congrFun hpt_a (b_idx, p)
      have hsum_all : Summable (fun q : Fin 2 × ℕ × ℕ =>
          (r ^ a) ^ q.1.val * (r ^ a) ^ q.2.1 * (r ^ a) ^ q.2.2 *
            (r ^ a) ^ e₁.val * (r ^ a) ^ e₂.val) :=
        (hsum_t ha_ge1).congr fun q => congrFun hpt_a q
      rw [hsum_all.tsum_prod' hsum_inner, tsum_fintype]
      have hinner_val : ∀ b_idx : Fin 2,
          (∑' p : ℕ × ℕ, (r ^ a) ^ b_idx.val * (r ^ a) ^ p.1 * (r ^ a) ^ p.2 *
            (r ^ a) ^ e₁.val * (r ^ a) ^ e₂.val) =
          (r ^ a) ^ b_idx.val * (1 - r ^ a)⁻¹ ^ 2 * (r ^ a) ^ e₁.val * (r ^ a) ^ e₂.val := by
        intro b_idx
        have hrow : ∀ n : ℕ, Summable (fun l : ℕ =>
            (r ^ a) ^ b_idx.val * (r ^ a) ^ n * (r ^ a) ^ l *
              (r ^ a) ^ e₁.val * (r ^ a) ^ e₂.val) := by
          intro n
          have h := hsum_inner b_idx
          rw [summable_prod_of_nonneg (fun p => by positivity)] at h
          exact h.1 n
        rw [(hsum_inner b_idx).tsum_prod' hrow]
        have hstep1 : ∀ n : ℕ,
            (∑' l : ℕ, (r ^ a) ^ b_idx.val * (r ^ a) ^ n * (r ^ a) ^ l *
              (r ^ a) ^ e₁.val * (r ^ a) ^ e₂.val) =
            ((r ^ a) ^ b_idx.val * (1 - r ^ a)⁻¹ * (r ^ a) ^ e₁.val * (r ^ a) ^ e₂.val) * (r ^ a) ^ n := by
          intro n
          have hrw : (fun l : ℕ => (r ^ a) ^ b_idx.val * (r ^ a) ^ n * (r ^ a) ^ l *
              (r ^ a) ^ e₁.val * (r ^ a) ^ e₂.val) =
              fun l => ((r ^ a) ^ b_idx.val * (r ^ a) ^ n * (r ^ a) ^ e₁.val * (r ^ a) ^ e₂.val) * (r ^ a) ^ l := by
            funext l; ring
          rw [hrw, tsum_mul_left, tsum_geometric_of_lt_one hra0 hra1]
          ring
        simp_rw [hstep1]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hra0 hra1]
        ring
      have htf0 : twistFactor ((fun i => i) ⟨0, by omega⟩) (r ^ a) = 1 + r ^ a := by
        simp [twistFactor]
      rw [htf0]
      simp_rw [hinner_val, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      ring
    · -- m = 1: N = (1 - r^a) / (1 - r^a)^2 * r^((e₁ + e₂) a) = (1 - r^a)⁻¹ * r^((e₁ + e₂) a)
      let S : TraceClassSpectrum :=
        { lam := fun n => r ^ (n + e₁.val + e₂.val)
          nonneg := fun n => pow_nonneg hr0.le _
          summable_one := by
            have heq : (fun n : ℕ => r ^ (n + e₁.val + e₂.val)) =
                fun n => r ^ (e₁.val + e₂.val) * r ^ n := by
              funext n; rw [← pow_add]; congr 1; omega
            rw [heq]
            exact (summable_geometric_of_lt_one hr0.le hr1).mul_left _
          exists_pos := ⟨0, pow_pos hr0 _⟩ }
      refine ⟨S, fun a ha => ?_⟩
      rw [hfactor a ha]
      have hra0 : 0 ≤ r ^ a := pow_nonneg hr0.le a
      have hra1 : r ^ a < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
      have h1mr : 1 - r ^ a ≠ 0 := by linarith
      unfold TraceClassSpectrum.Z
      dsimp only [S]
      have heq : (fun n : ℕ => (r ^ (n + e₁.val + e₂.val)) ^ (a : ℝ)) =
          fun n => ((r ^ a) ^ e₂.val * (r ^ a) ^ e₁.val) * (r ^ a) ^ n := by
        funext n
        rw [Real.rpow_natCast]
        have hpow_split : ∀ x : ℝ,
            (x ^ (n + e₁.val + e₂.val)) ^ a = ((x ^ a) ^ e₂.val * (x ^ a) ^ e₁.val) * (x ^ a) ^ n := by
          intro x
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          congr 1; ring
        exact hpow_split r
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hra0 hra1]
      have htf : twistFactor ((fun i => i) ⟨1, by omega⟩) (r ^ a) = 1 - r ^ a := by
        simp [twistFactor]
      rw [htf]
      field_simp [h1mr]

/-- Non-triviality of the witness: all 4 twist Hamming-weight classes have strictly distinct
partition functions. -/
theorem witness_twisted_geom_distinct {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {a₀ a₁ a₂ : ℕ} (ha₀ : 1 ≤ a₀) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    let B := twistedGeomBoxSystem3D p hp0 hp1
    B.Z 1 1 1 a₀ a₁ a₂ < B.Z 1 1 0 a₀ a₁ a₂ ∧
    B.Z 1 1 0 a₀ a₁ a₂ < B.Z 1 0 0 a₀ a₁ a₂ ∧
    B.Z 1 0 0 a₀ a₁ a₂ < B.Z 0 0 0 a₀ a₁ a₂ := by
  dsimp only [twistedGeomBoxSystem3D, twistFactor]
  set x := p ^ (a₀ * a₁ * a₂)
  have hv : 0 < a₀ * a₁ * a₂ := Nat.mul_pos (Nat.mul_pos ha₀ ha₁) ha₂
  have hx0 : 0 < x := pow_pos hp0 _
  have hx1 : x < 1 := pow_lt_one₀ hp0.le hp1 hv.ne'
  have h1mx : 0 < 1 - x := by linarith
  have hinv : 0 < (1 - x)⁻¹ := inv_pos.mpr h1mx
  have hsimp : (1 - x)⁻¹ ^ 2 * (1 - x) * (1 - x) = 1 := by
    field_simp [h1mx.ne']
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h1ne0, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (1 - x)⁻¹ ^ 2 * (1 - x) * (1 - x) * (1 - x) = 1 - x := by
      rw [hsimp, one_mul]
    have h2 : (1 - x)⁻¹ ^ 2 * (1 - x) * (1 - x) * (1 + x) = 1 + x := by
      rw [hsimp, one_mul]
    linarith
  · have h2 : (1 - x)⁻¹ ^ 2 * (1 - x) * (1 - x) * (1 + x) = 1 + x := by
      rw [hsimp, one_mul]
    have h3 : (1 - x)⁻¹ ^ 2 * (1 - x) * (1 + x) * (1 + x) = (1 + x) ^ 2 / (1 - x) := by
      field_simp [h1mx.ne']
    rw [h2, h3, lt_div_iff₀ h1mx]
    nlinarith
  · have h3 : (1 - x)⁻¹ ^ 2 * (1 - x) * (1 + x) * (1 + x) = (1 + x) ^ 2 / (1 - x) := by
      field_simp [h1mx.ne']
    have h4 : (1 - x)⁻¹ ^ 2 * (1 + x) * (1 + x) * (1 + x) = (1 + x) ^ 3 / (1 - x) ^ 2 := by
      field_simp [h1mx.ne']
    rw [h3, h4, div_lt_div_iff₀ h1mx (sq_pos_of_pos h1mx)]
    have hpos : 0 < (1 + x) ^ 2 * (1 - x) := by positivity
    have hlt : 1 - x < 1 + x := by linarith
    nlinarith [mul_lt_mul_of_pos_left hlt hpos]

/-- Exact point-interval enclosure of a `TwistedBoxSystem3D` at box `a`. -/
noncomputable def exactBoxIntervals (B : TwistedBoxSystem3D) (a : Fin 3 → ℕ) : BoxIntervals :=
  BoxIntervals.ofZ (fun k => B.ZVec k a) (fun k => B.ZVec k a)

lemma exactBoxIntervals_valid (B : TwistedBoxSystem3D) {a : Fin 3 → ℕ} (ha : ∀ d, 1 ≤ a d) :
    (exactBoxIntervals B a).Valid B a :=
  BoxIntervals.ofZ_valid B ha (fun _ => ⟨le_rfl, le_rfl⟩)

lemma twistedGeomBoxSystem3D_Z_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (k₀ k₁ k₂ : Fin 2) (a₀ a₁ a₂ : ℕ) :
    (twistedGeomBoxSystem3D p hp0 hp1).Z k₀ k₁ k₂ a₀ a₁ a₂ =
      (1 - p ^ (a₀ * a₁ * a₂))⁻¹ ^ 2 * twistFactor k₀ (p ^ (a₀ * a₁ * a₂)) *
        twistFactor k₁ (p ^ (a₀ * a₁ * a₂)) * twistFactor k₂ (p ^ (a₀ * a₁ * a₂)) :=
  rfl

lemma exactBoxIntervals_zLo (B : TwistedBoxSystem3D) (a : Fin 3 → ℕ) (k : Twist) :
    (exactBoxIntervals B a).zLo k = B.ZVec k a :=
  rfl

lemma exactBoxIntervals_zHi (B : TwistedBoxSystem3D) (a : Fin 3 → ℕ) (k : Twist) :
    (exactBoxIntervals B a).zHi k = B.ZVec k a :=
  rfl

private lemma twisted_geom_defect_aux {x1 x2 : ℝ}
    (hx1_pos : 0 < x1) (hx1_le : x1 ≤ 1 / 1000) (hx2_pos : 0 < x2) (hx2_lt1 : x2 < 1) :
    2 * Real.log ((1 - x1)⁻¹ ^ 2 * (1 + x1) * (1 + x1) * (1 + x1)) -
      Real.log ((1 - x2)⁻¹ ^ 2 * (1 + x2) * (1 + x2) * (1 + x2)) ≤ (111 / 1000 : ℝ) := by
  have h1mx1 : 0 < 1 - x1 := by linarith
  have hslab_le : (1 - x1)⁻¹ ^ 2 * (1 + x1) * (1 + x1) * (1 + x1) ≤ 101 / 100 := by
    have hinv_le : (1 - x1)⁻¹ ≤ 1000 / 999 := by
      rw [inv_le_comm₀ h1mx1 (by norm_num)]
      linarith
    have hsq_le : (1 - x1)⁻¹ ^ 2 ≤ (1000 / 999 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr h1mx1.le) hinv_le 2
    have hcub_le : (1 + x1) * (1 + x1) * (1 + x1) ≤ (1001 / 1000 : ℝ) ^ 3 := by
      have h1 : 1 + x1 ≤ 1001 / 1000 := by linarith
      have h2 : (1 + x1) * (1 + x1) ≤ (1001 / 1000) * (1001 / 1000) :=
        mul_le_mul h1 h1 (by linarith) (by norm_num)
      calc (1 + x1) * (1 + x1) * (1 + x1)
          ≤ (1001 / 1000 * (1001 / 1000)) * (1001 / 1000) :=
            mul_le_mul h2 h1 (by linarith) (by positivity)
        _ = (1001 / 1000 : ℝ) ^ 3 := by ring
    calc (1 - x1)⁻¹ ^ 2 * (1 + x1) * (1 + x1) * (1 + x1)
        = (1 - x1)⁻¹ ^ 2 * ((1 + x1) * (1 + x1) * (1 + x1)) := by ring
      _ ≤ (1000 / 999 : ℝ) ^ 2 * (1001 / 1000 : ℝ) ^ 3 :=
          mul_le_mul hsq_le hcub_le (by positivity) (by positivity)
      _ ≤ 101 / 100 := by norm_num
  have hcube_ge1 : (1 : ℝ) ≤ (1 - x2)⁻¹ ^ 2 * (1 + x2) * (1 + x2) * (1 + x2) := by
    have h1mx2 : 0 < 1 - x2 := by linarith
    have hinv_ge1 : 1 ≤ (1 - x2)⁻¹ := (one_le_inv₀ h1mx2).mpr (by linarith)
    have hsq_ge1 : 1 ≤ (1 - x2)⁻¹ ^ 2 := by nlinarith
    have h1px2 : 1 ≤ 1 + x2 := by linarith
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hsq_ge1 h1px2) h1px2) h1px2
  have hslab_pos : 0 < (1 - x1)⁻¹ ^ 2 * (1 + x1) * (1 + x1) * (1 + x1) := by positivity
  have hlog1 : Real.log ((1 - x1)⁻¹ ^ 2 * (1 + x1) * (1 + x1) * (1 + x1)) ≤ 1 / 100 := by
    calc Real.log ((1 - x1)⁻¹ ^ 2 * (1 + x1) * (1 + x1) * (1 + x1))
        ≤ Real.log (101 / 100 : ℝ) := Real.log_le_log hslab_pos hslab_le
      _ ≤ 101 / 100 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 1 / 100 := by norm_num
  have hlog2 : 0 ≤ Real.log ((1 - x2)⁻¹ ^ 2 * (1 + x2) * (1 + x2) * (1 + x2)) :=
    Real.log_nonneg hcube_ge1
  linarith

/-- Any `TwistedBoxSystem3D` whose exact `L = 2` intervals satisfy `defectUpperBound ≤ 111/1000`
has a uniform positive spectral gap `≥ 11/200000` in every box `s ≥ 2`. -/
lemma exactBoxIntervals_mass_gap_L2 (B : TwistedBoxSystem3D)
    (hD : defectUpperBound (exactBoxIntervals B ![2, 4, 4]) (exactBoxIntervals B ![4, 4, 4]) ≤
      (111 / 1000 : ℝ)) :
    B.toBoxSystem3D.HasUniformMassGap 2 (11 / 200000 : ℝ) := by
  have ha1 : ∀ d : Fin 3, 1 ≤ (![2, 4, 4] : Fin 3 → ℕ) d := fun d => by fin_cases d <;> simp
  have ha2 : ∀ d : Fin 3, 1 ≤ (![4, 4, 4] : Fin 3 → ℕ) d := fun d => by fin_cases d <;> simp
  have hSlab : (exactBoxIntervals B ![2, 4, 4]).Valid B ![2, 2 * 2, 2 * 2] :=
    exactBoxIntervals_valid B ha1
  have hCube : (exactBoxIntervals B ![4, 4, 4]).Valid B ![2 * 2, 2 * 2, 2 * 2] :=
    exactBoxIntervals_valid B ha2
  have hLoPos : 0 < (exactBoxIntervals B ![4, 4, 4]).zLo untwisted := by
    rw [exactBoxIntervals_zLo]
    exact B.ZVec_pos untwisted ha2
  exact t2_master_mass_gap_L2 B (by omega) hSlab hCube
    (T2Reachable.refl 2 (exactBoxIntervals B ![2, 4, 4]) (exactBoxIntervals B ![4, 4, 4]))
    hLoPos hD

/-- Auxiliary bound: for any `p ∈ (0, 1/2]` (`hp1 : p < 1`), the exact `L = 2` slab defect upper bound
of `twistedGeomBoxSystem3D p hp0 hp1` is at most `111/1000`. -/
lemma twistedGeomBoxSystem3D_defect_L2_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≤ 1 / 2) :
    defectUpperBound
      (exactBoxIntervals (twistedGeomBoxSystem3D p hp0 hp1) ![2, 4, 4])
      (exactBoxIntervals (twistedGeomBoxSystem3D p hp0 hp1) ![4, 4, 4]) ≤ (111 / 1000 : ℝ) := by
  unfold defectUpperBound
  rw [exactBoxIntervals_zHi, exactBoxIntervals_zLo]
  change 2 * Real.log ((twistedGeomBoxSystem3D p hp0 hp1).Z 0 0 0 2 4 4) -
      Real.log ((twistedGeomBoxSystem3D p hp0 hp1).Z 0 0 0 4 4 4) ≤ (111 / 1000 : ℝ)
  rw [twistedGeomBoxSystem3D_Z_eq, twistedGeomBoxSystem3D_Z_eq]
  simp only [twistFactor, ↓reduceIte]
  generalize hm : (2 * 4 * 4 : ℕ) = m
  generalize hn : (4 * 4 * 4 : ℕ) = n
  have hm10 : 10 ≤ m := by omega
  have hn0 : n ≠ 0 := by omega
  have hx1_le : p ^ m ≤ 1 / 1000 := by
    calc p ^ m
        ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ hp0.le hp m
      _ ≤ (1 / 2 : ℝ) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm10
      _ ≤ 1 / 1000 := by norm_num
  exact twisted_geom_defect_aux
    (pow_pos hp0 m) hx1_le
    (pow_pos hp0 n) (pow_lt_one₀ hp0.le hp1 hn0)

/-- Concrete end-to-end instantiation of `t2_master_mass_gap_L2` on `twistedGeomBoxSystem3D p`
for ANY `p ∈ (0, 1/2]`: yields a uniform positive spectral gap `≥ 11/200000` in every box `s ≥ 2`. -/
theorem witness_twisted_geom_mass_gap_L2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≤ 1 / 2) :
    (twistedGeomBoxSystem3D p hp0 hp1).toBoxSystem3D.HasUniformMassGap
      2 (11 / 200000 : ℝ) :=
  exactBoxIntervals_mass_gap_L2 (twistedGeomBoxSystem3D p hp0 hp1)
    (twistedGeomBoxSystem3D_defect_L2_le hp0 hp1 hp)

/-- Concrete end-to-end witness of `t2_step_sound` (scale-doubling step `s₀ = 1 → s' = 2`, `v = 2`)
on the infinite-dimensional `twistedGeomBoxSystem3D p` (`0 < p ≤ 1/2`), producing provably valid
enclosures at `(2, 4, 4)` and `(4, 4, 4)` together with a uniform positive mass gap `≥ 11/200000`
in every box `s ≥ 2`. -/
theorem witness_twisted_geom_t2_step_L1_to_L2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≤ 1 / 2) :
    (t2Step 2
      (exactBoxIntervals (twistedGeomBoxSystem3D p hp0 hp1) ![1, 2, 2])
      (exactBoxIntervals (twistedGeomBoxSystem3D p hp0 hp1) ![2, 2, 2])).1.Valid
      (twistedGeomBoxSystem3D p hp0 hp1) ![2, 4, 4] ∧
    (t2Step 2
      (exactBoxIntervals (twistedGeomBoxSystem3D p hp0 hp1) ![1, 2, 2])
      (exactBoxIntervals (twistedGeomBoxSystem3D p hp0 hp1) ![2, 2, 2])).2.Valid
      (twistedGeomBoxSystem3D p hp0 hp1) ![4, 4, 4] ∧
    (twistedGeomBoxSystem3D p hp0 hp1).toBoxSystem3D.HasUniformMassGap
      2 (11 / 200000 : ℝ) := by
  let B := twistedGeomBoxSystem3D p hp0 hp1
  have hSlab₀ : (exactBoxIntervals B ![1, 2, 2]).Valid B ![1, 2 * 1, 2 * 1] :=
    exactBoxIntervals_valid B (fun d => by fin_cases d <;> simp)
  have hCube₀ : (exactBoxIntervals B ![2, 2, 2]).Valid B ![2 * 1, 2 * 1, 2 * 1] :=
    exactBoxIntervals_valid B (fun d => by fin_cases d <;> simp)
  have hReach := T2Reachable.step (by omega : 1 ≤ 2)
    (T2Reachable.refl 1 (exactBoxIntervals B ![1, 2, 2]) (exactBoxIntervals B ![2, 2, 2]))
  have hValid2 := hReach.valid B (by omega) hSlab₀ hCube₀
  exact ⟨hValid2.2.1, hValid2.2.2, witness_twisted_geom_mass_gap_L2 hp0 hp1 hp⟩

end YM3DT2Flux
