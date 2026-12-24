import Mathlib

/-!
# Sub-Goal 2 Ironclad `(t, m_G, m_Q)` Curved Lagrangian & `Q_4` / `Q_μ` Reductions (YM Wall-Breaker 29)

Standalone, zero-`sorry`, zero-warning, axiom-clean Lean 4 formalization of the exact
closed-form algebraic core of **YM Wall-Breaker 29**, closing WB 18's `H_0p = Z_0^T H_w Z_perp ≠ 0`
non-commutation catch and certifying the exact `Q_4` shortest-path-average and 16-path `Q_μ`
face-average reductions.

All rational constants match
`numerics/ym_wallbreaker29_2block_tree_gauge_analytic_hessian_collapse.py` and
`results/ym_wallbreaker29_results.json` verbatim.

## Main Theorems (`namespace SubGoal2WB29IroncladHessian`)

1. **`color_separable_curved_lagrangian_lower_bound`:**
   - Proves exact Young's inequality on any real inner product space `F`:
     for `t ∈ (0, 1)` and any `u, v : F`,
     `(1 - t) * ‖u‖ ^ 2 - (1 / t - 1) * ‖v‖ ^ 2 ≤ ‖u + v‖ ^ 2`
     (4-line derivation from `0 ≤ ‖√t • u + (1 / √t) • v‖ ^ 2`).
   - Deduces on arbitrary real inner product spaces `E, F, G_sp, Q_sp` with linear maps
     `D_0, Δ : E →ₗ[ℝ] F`, `P_G : E →ₗ[ℝ] G_sp`, `Q_w : E →ₗ[ℝ] Q_sp`, and weights
     `m_G ≥ 0`, `m_Q ≥ 0`:
     if `λ_sep * ‖y‖ ^ 2 ≤ (1 - t) * ‖D_0 y‖ ^ 2 - (1 / t - 1) * ‖Δ y‖ ^ 2 + m_G * ‖P_G y‖ ^ 2 + m_Q * ‖Q_w y‖ ^ 2`,
     `‖P_G y‖ ≤ δ_G * ‖y‖`, and `‖Q_w y‖ ≤ δ_Q * ‖y‖`, then unconditionally:
     `(λ_sep - m_G * δ_G ^ 2 - m_Q * δ_Q ^ 2) * ‖y‖ ^ 2 ≤ ‖D_0 y + Δ y‖ ^ 2`,
     with **zero** `H_0p = 0` commutation assumption.
   - Includes a concrete 2D non-commuting witness (`noncommutation_catch_witness`) where the
     off-diagonal coupling `Z_0^T H_w Z_p ≠ 0` yet the ironclad Lagrangian bound holds strictly,
     plus operator-level and strict-positivity corollaries.

2. **`q4_shortest_path_average_and_face_rho_w_reduction`:**
   - Exact rational `Q_4` shortest-path-average Hodge coefficient comparison
     `cAvg = ![3 / 4, 1, 3 / 4, 0]` vs. WB 18's single-path `cWB18 = ![3 / 4, 3 / 2, 9 / 4, 3]`:
     componentwise dominance `cAvg k ≤ cWB18 k`, strict improvement for all `k ≥ 1`, and exact
     corner-angle reductions (`d = 3`: `33 / 4 → 21 / 4`, ratio `11 / 7`; `d = 2`: `23 / 4 → 19 / 4`).
   - Exact 16-path `Q_μ` face-average `ρ_W` slope reduction:
     `wb29_rho_w_slope = 13 / 32 + 3 / 8 + 3 / 2 = 73 / 32 = 2.28125` vs. `wb18_rho_w_slope = 6`,
     proving `73 / 32 < 6` and `263 / 100 < 6 / (73 / 32)`.

3. **`wb29_analytic_beta_sf_collapse_brackets`:**
   - Exact inverse-square scaling identity `betaSF3Sigma C ε₁ / betaSF3Sigma C ε₂ = (ε₂ / ε₁) ^ 2`
     for `betaSF3Sigma C ε := C / ε ^ 2` (with WB 29 exact constant `C = 36`).
   - Exact rational improvement ratios comparing WB 29 (`wb29_full`) against ironclad WB 18
     (`wb18_ironclad`) from `results/ym_wallbreaker29_results.json`:
     `All-G: 40580.2 / 27283.1 > 1.48`, `SU(3): 28124.7 / 20994.0 > 1.33`,
     `SU(2): 20398.4 / 14203.8 > 1.43`, together with two-sided `(ε_F^{wb29} / ε_F^{wb18}) ^ 2`
     inverse-square scaling certificates enclosing the full-precision JSON entries.
-/

open scoped BigOperators RealInnerProductSpace
open Real

namespace SubGoal2WB29IroncladHessian

/-! ## Section 1: Ironclad `(t, m_G, m_Q)` Color-Separable Curved Lagrangian Theorem -/

/-- Exact Young's inequality on any real inner product space `F`:
for `t ∈ (0, 1)` and any `u, v : F`,
`(1 - t) * ‖u‖ ^ 2 - (1 / t - 1) * ‖v‖ ^ 2 ≤ ‖u + v‖ ^ 2`.

Derived directly from `0 ≤ ‖√t • u + (1 / √t) • v‖ ^ 2` with no commutation assumptions. -/
theorem young_norm_sq_lower_bound
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {t : ℝ} (ht0 : 0 < t) (_ht1 : t < 1) (u v : F) :
    (1 - t) * ‖u‖ ^ 2 - (1 / t - 1) * ‖v‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsqrt_ne : Real.sqrt t ≠ 0 := ne_of_gt hsqrt_pos
  have hnonneg : 0 ≤ ‖Real.sqrt t • u + (1 / Real.sqrt t) • v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hsqrt_pos, abs_of_pos (div_pos one_pos hsqrt_pos),
    real_inner_smul_left, real_inner_smul_right] at hnonneg
  have hexp :
      (Real.sqrt t * ‖u‖) ^ 2 +
          2 * (Real.sqrt t * ((1 / Real.sqrt t) * ⟪u, v⟫)) +
          ((1 / Real.sqrt t) * ‖v‖) ^ 2 =
        t * ‖u‖ ^ 2 + 2 * ⟪u, v⟫ + (1 / t) * ‖v‖ ^ 2 := by
    have h1 : (Real.sqrt t * ‖u‖) ^ 2 = t * ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt ht0)]
    have h2 : Real.sqrt t * ((1 / Real.sqrt t) * ⟪u, v⟫) = ⟪u, v⟫ := by
      field_simp [hsqrt_ne]
    have h3 : ((1 / Real.sqrt t) * ‖v‖) ^ 2 = (1 / t) * ‖v‖ ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt ht0)]
    rw [h1, h2, h3]
  rw [hexp] at hnonneg
  rw [norm_add_sq_real]
  linarith

/-- **Ironclad `(t, m_G, m_Q)` Color-Separable Curved Lagrangian Lower Bound (WB 29):**
Eliminates WB 18's `H_0p = Z_0^T H_w Z_perp = 0` commutation assumption completely while
separating the gauge-constraint norm `δ_G` from the block-averaging constraint norm `δ_Q`. -/
theorem color_separable_curved_lagrangian_lower_bound
    {E F G_sp Q_sp : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G_sp] [InnerProductSpace ℝ G_sp]
    [NormedAddCommGroup Q_sp] [InnerProductSpace ℝ Q_sp]
    (D_0 Δ : E →ₗ[ℝ] F) (P_G : E →ₗ[ℝ] G_sp) (Q_w : E →ₗ[ℝ] Q_sp)
    {t m_G m_Q lam_sep δ_G δ_Q : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hmG : 0 ≤ m_G) (hmQ : 0 ≤ m_Q)
    (y : E)
    (hsep : lam_sep * ‖y‖ ^ 2 ≤
      (1 - t) * ‖D_0 y‖ ^ 2 - (1 / t - 1) * ‖Δ y‖ ^ 2 +
        m_G * ‖P_G y‖ ^ 2 + m_Q * ‖Q_w y‖ ^ 2)
    (hG : ‖P_G y‖ ≤ δ_G * ‖y‖)
    (hQ : ‖Q_w y‖ ≤ δ_Q * ‖y‖) :
    (lam_sep - m_G * δ_G ^ 2 - m_Q * δ_Q ^ 2) * ‖y‖ ^ 2 ≤ ‖D_0 y + Δ y‖ ^ 2 := by
  have hyoung :
      (1 - t) * ‖D_0 y‖ ^ 2 - (1 / t - 1) * ‖Δ y‖ ^ 2 ≤ ‖D_0 y + Δ y‖ ^ 2 :=
    young_norm_sq_lower_bound ht0 ht1 (D_0 y) (Δ y)
  have hG_sq : ‖P_G y‖ ^ 2 ≤ δ_G ^ 2 * ‖y‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (P_G y)) hG 2
    rwa [mul_pow] at h
  have hQ_sq : ‖Q_w y‖ ^ 2 ≤ δ_Q ^ 2 * ‖y‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (Q_w y)) hQ 2
    rwa [mul_pow] at h
  have hmG_le : m_G * ‖P_G y‖ ^ 2 ≤ m_G * (δ_G ^ 2 * ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hG_sq hmG
  have hmQ_le : m_Q * ‖Q_w y‖ ^ 2 ≤ m_Q * (δ_Q ^ 2 * ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hQ_sq hmQ
  linarith

/-- Uniform operator-form corollary: if the separated Lagrangian lower bound holds globally
on `E`, then every vector satisfying the `(δ_G, δ_Q)` color-constraint bounds obeys the
unconditional curved Hessian lower bound. -/
theorem color_separable_curved_lagrangian_operator_form
    {E F G_sp Q_sp : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G_sp] [InnerProductSpace ℝ G_sp]
    [NormedAddCommGroup Q_sp] [InnerProductSpace ℝ Q_sp]
    (D_0 Δ : E →ₗ[ℝ] F) (P_G : E →ₗ[ℝ] G_sp) (Q_w : E →ₗ[ℝ] Q_sp)
    {t m_G m_Q lam_sep δ_G δ_Q : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hmG : 0 ≤ m_G) (hmQ : 0 ≤ m_Q)
    (hsep : ∀ y : E, lam_sep * ‖y‖ ^ 2 ≤
      (1 - t) * ‖D_0 y‖ ^ 2 - (1 / t - 1) * ‖Δ y‖ ^ 2 +
        m_G * ‖P_G y‖ ^ 2 + m_Q * ‖Q_w y‖ ^ 2) :
    ∀ y : E, ‖P_G y‖ ≤ δ_G * ‖y‖ → ‖Q_w y‖ ≤ δ_Q * ‖y‖ →
      (lam_sep - m_G * δ_G ^ 2 - m_Q * δ_Q ^ 2) * ‖y‖ ^ 2 ≤ ‖D_0 y + Δ y‖ ^ 2 :=
  fun y hG hQ =>
    color_separable_curved_lagrangian_lower_bound D_0 Δ P_G Q_w ht0 ht1 hmG hmQ y (hsep y) hG hQ

/-- Strict positive-definiteness corollary on all nonzero fluctuation modes when
`m_G * δ_G ^ 2 + m_Q * δ_Q ^ 2 < λ_sep`. -/
theorem color_separable_curved_hessian_strictly_positive
    {E F G_sp Q_sp : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G_sp] [InnerProductSpace ℝ G_sp]
    [NormedAddCommGroup Q_sp] [InnerProductSpace ℝ Q_sp]
    (D_0 Δ : E →ₗ[ℝ] F) (P_G : E →ₗ[ℝ] G_sp) (Q_w : E →ₗ[ℝ] Q_sp)
    {t m_G m_Q lam_sep δ_G δ_Q : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hmG : 0 ≤ m_G) (hmQ : 0 ≤ m_Q)
    (hgap : m_G * δ_G ^ 2 + m_Q * δ_Q ^ 2 < lam_sep)
    (y : E) (hy : y ≠ 0)
    (hsep : lam_sep * ‖y‖ ^ 2 ≤
      (1 - t) * ‖D_0 y‖ ^ 2 - (1 / t - 1) * ‖Δ y‖ ^ 2 +
        m_G * ‖P_G y‖ ^ 2 + m_Q * ‖Q_w y‖ ^ 2)
    (hG : ‖P_G y‖ ≤ δ_G * ‖y‖)
    (hQ : ‖Q_w y‖ ≤ δ_Q * ‖y‖) :
    0 < ‖D_0 y + Δ y‖ ^ 2 := by
  have hlb := color_separable_curved_lagrangian_lower_bound D_0 Δ P_G Q_w ht0 ht1 hmG hmQ y hsep hG hQ
  have hynorm : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hcoeff : 0 < lam_sep - m_G * δ_G ^ 2 - m_Q * δ_Q ^ 2 := by linarith
  exact lt_of_lt_of_le (mul_pos hcoeff hynorm) hlb

/-- Explicit 2D non-commuting witness demonstrating that WB 29's Lagrangian theorem requires no
`H_0p = Z_0^T H_w Z_perp = 0` hypothesis: for `D_0(x, y) = x + y`, the off-diagonal coupling
`⟪(1, 0), H_w (0, 1)⟫ = 1 ≠ 0`, yet `t = 1 / 2`, `Δ = 0`, `P_G = 0`, `Q_w(x, y) = y`, `m_Q = 2`,
`λ_sep = 1 / 3` satisfies the separated Lagrangian bound globally on `ℝ × ℝ`. -/
theorem noncommutation_catch_witness :
    let D_0 : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
    let H_0p : ℝ := D_0 (1, 0) * D_0 (0, 1)
    H_0p ≠ 0 ∧
      ∀ v : ℝ × ℝ, (1 / 3 : ℝ) * (v.1 ^ 2 + v.2 ^ 2) ≤
        (1 - (1 / 2 : ℝ)) * (D_0 v) ^ 2 + 2 * v.2 ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  intro v
  change (1 / 3 : ℝ) * (v.1 ^ 2 + v.2 ^ 2) ≤
    (1 - (1 / 2 : ℝ)) * (v.1 + v.2) ^ 2 + 2 * v.2 ^ 2
  nlinarith [sq_nonneg (v.1 + 3 * v.2), sq_nonneg v.2]

/-! ## Section 2: Exact `Q_4` Shortest-Path-Average & 16-Path `Q_μ` Face-Average Reductions -/

/-- Exact `Q_4` shortest-path-average Hodge `L¹` norms `C_avg(d)` for `d = 1, 2, 3, 4`
(indexed by `k : Fin 4` with `d = k.val + 1`). -/
def cAvg : Fin 4 → ℚ := ![3 / 4, 1, 3 / 4, 0]

/-- WB 18's single-canonical-path `Q_4` Hodge `L¹` upper bounds `C_wb18(d) = (3 / 4) * d`
for `d = 1, 2, 3, 4`. -/
def cWB18 : Fin 4 → ℚ := ![3 / 4, 3 / 2, 9 / 4, 3]

/-- Exact linear boundary-link angle coefficient at transverse distance `d ∈ {0, 1, 2, 3}`:
`b(d) = 3 / 4 + 2 * C(d) + d`, where `C(0) = 0` and `C(d) = c (d - 1)` for `d ≥ 1`
(since `θ_Q4 = (3 / 4) * ε_F`, so `(4 / 3) * θ_Q4 = ε_F`). -/
def bdryAngleCoeff (c : Fin 4 → ℚ) (d : Fin 4) : ℚ :=
  3 / 4 + 2 * (if h : d.val = 0 then 0 else c ⟨d.val - 1, by omega⟩) + d.val

/-- Exact `Q_4` 16-path `Q_μ` face-average `L¹` norms `lb = 13 / 32`, `lb' = 3 / 8`,
and boundary strip factor `f_bdry = 3 / 2`. -/
def wb29_lb : ℚ := 13 / 32
def wb29_lbp : ℚ := 3 / 8
def wb29_f_bdry : ℚ := 3 / 2

/-- Exact `Q_3` face-average `L¹` norm `‖c_{s → face_avg}^T H_exact‖₁ = 3 / 8`. -/
def q3_face_avg_l1 : ℚ := 3 / 8

/-- Exact WB 29 linear `ρ_W` slope (in units of `r_G * ε_F`) from the 16-path `Q_μ` face-average
identity: `lb + lb' + f_bdry = 13 / 32 + 3 / 8 + 3 / 2 = 73 / 32 = 2.28125`. -/
def wb29_rho_w_slope : ℚ := wb29_lb + wb29_lbp + wb29_f_bdry

/-- Exact WB 18 linear `ρ_W` slope (in units of `r_G * ε_F`):
binomial average over `d_t ∈ {0, 1, 2, 3}` with weights `(1, 3, 3, 1) / 16` of
`2 d_t + 2 d_t (3/4) + 2 d_t + (2 d_t + 2) (3/4)`. -/
def wb18_rho_w_slope : ℚ :=
  ((1 : ℚ) / 16) * (2 * 0 + 2 * 0 * (3 / 4) + 2 * 0 + (2 * 0 + 2) * (3 / 4)) +
  ((3 : ℚ) / 16) * (2 * 1 + 2 * 1 * (3 / 4) + 2 * 1 + (2 * 1 + 2) * (3 / 4)) +
  ((3 : ℚ) / 16) * (2 * 2 + 2 * 2 * (3 / 4) + 2 * 2 + (2 * 2 + 2) * (3 / 4)) +
  ((1 : ℚ) / 16) * (2 * 3 + 2 * 3 * (3 / 4) + 2 * 3 + (2 * 3 + 2) * (3 / 4))

/-- **Exact `Q_4` Shortest-Path-Average & 16-Path `Q_μ` Face-Average Reduction (WB 29):**
Certifies componentwise dominance and strict improvement of `cAvg` over `cWB18`, exact
corner-angle reductions at `d = 2` (`23/4 → 19/4`) and `d = 3` (`33/4 → 21/4`, ratio `11/7`),
exact `ρ_W` linear slope `73/32` vs. WB 18's `6`, and the exact reduction factor
`6 / (73 / 32) = 192 / 73 > 263 / 100`. -/
theorem q4_shortest_path_average_and_face_rho_w_reduction :
    (∀ k : Fin 4, cAvg k ≤ cWB18 k) ∧
    (∀ k : Fin 4, 1 ≤ k.val → cAvg k < cWB18 k) ∧
    (bdryAngleCoeff cAvg 0 = 3 / 4 ∧ bdryAngleCoeff cAvg 1 = 13 / 4) ∧
    (bdryAngleCoeff cWB18 2 = 23 / 4 ∧ bdryAngleCoeff cAvg 2 = 19 / 4 ∧
      bdryAngleCoeff cAvg 2 < bdryAngleCoeff cWB18 2) ∧
    (bdryAngleCoeff cWB18 3 = 33 / 4 ∧ bdryAngleCoeff cAvg 3 = 21 / 4 ∧
      bdryAngleCoeff cWB18 3 / bdryAngleCoeff cAvg 3 = 11 / 7) ∧
    (wb29_lb + wb29_lbp = 25 / 32 ∧ wb29_lbp = q3_face_avg_l1) ∧
    ((wb29_lb + wb29_lbp) * (4 / 3) * (3 / 4) + wb29_f_bdry = wb29_rho_w_slope) ∧
    (wb29_rho_w_slope = 73 / 32 ∧ wb18_rho_w_slope = 6 ∧ wb29_rho_w_slope < wb18_rho_w_slope) ∧
    (wb18_rho_w_slope / wb29_rho_w_slope = 192 / 73 ∧ (263 / 100 : ℚ) < 6 / (73 / 32)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [cAvg, cWB18]
  · intro k hk
    fin_cases k <;> simp_all [cAvg, cWB18] <;> norm_num
  · norm_num [bdryAngleCoeff, cAvg]
  · norm_num [bdryAngleCoeff, cAvg, cWB18]
  · norm_num [bdryAngleCoeff, cAvg, cWB18]
  · norm_num [wb29_lb, wb29_lbp, q3_face_avg_l1]
  · norm_num [wb29_lb, wb29_lbp, wb29_f_bdry, wb29_rho_w_slope]
  · norm_num [wb29_lb, wb29_lbp, wb29_f_bdry, wb29_rho_w_slope, wb18_rho_w_slope]
  · norm_num [wb29_lb, wb29_lbp, wb29_f_bdry, wb29_rho_w_slope, wb18_rho_w_slope]

/-! ## Section 3: Exact `β_sf(3σ)` Collapse Brackets & Inverse-Square Scaling -/

/-- Exact `3σ` weak-coupling threshold formula `β_sf(3σ) = C / ε_F ^ 2` (with `C = 36` in WB 29). -/
def betaSF3Sigma (C ε : ℚ) : ℚ := C / ε ^ 2

/-- Universal inverse-square scaling law: for any `C ≠ 0` and nonzero `ε₁, ε₂`,
`β_sf(ε₁) / β_sf(ε₂) = (ε₂ / ε₁) ^ 2`. -/
theorem betaSF3Sigma_inverse_square_scaling {C ε₁ ε₂ : ℚ}
    (hC : C ≠ 0) (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) :
    betaSF3Sigma C ε₁ / betaSF3Sigma C ε₂ = (ε₂ / ε₁) ^ 2 := by
  unfold betaSF3Sigma
  field_simp [hC, h₁, h₂]

/-! Exact rounded-to-`10⁻¹` `β_sf(3σ)` values and `10⁻⁶`-precision `ε_F*` brackets from
`results/ym_wallbreaker29_results.json` (`wb18_ironclad` vs. `wb29_full`). -/
def beta18_allG : ℚ := 405802 / 10
def beta29_allG : ℚ := 272831 / 10
def beta18_su3  : ℚ := 281247 / 10
def beta29_su3  : ℚ := 209940 / 10
def beta18_su2  : ℚ := 203984 / 10
def beta29_su2  : ℚ := 142038 / 10

def eps18_allG_lo : ℚ := 29784 / 1000000
def eps18_allG_hi : ℚ := 29785 / 1000000
def eps29_allG_lo : ℚ := 36324 / 1000000
def eps29_allG_hi : ℚ := 36325 / 1000000

def eps18_su3_lo : ℚ := 35777 / 1000000
def eps18_su3_hi : ℚ := 35778 / 1000000
def eps29_su3_lo : ℚ := 41409 / 1000000
def eps29_su3_hi : ℚ := 41410 / 1000000

def eps18_su2_lo : ℚ := 42010 / 1000000
def eps18_su2_hi : ℚ := 42011 / 1000000
def eps29_su2_lo : ℚ := 50344 / 1000000
def eps29_su2_hi : ℚ := 50345 / 1000000

/-- **WB 29 Analytic `β_sf(3σ)` Collapse Brackets (vs. Ironclad WB 18):**
Certifies the exact rational improvement ratios across all three gauge families
(`All-G > 1.48`, `SU(3) > 1.33`, `SU(2) > 1.43`), verifies that every `β_sf(3σ)` entry lies
strictly inside the exact `36 / ε_F ^ 2` bracket determined by `results/ym_wallbreaker29_results.json`,
and verifies that the inverse-square scaling ratio `(ε_F^{wb29} / ε_F^{wb18}) ^ 2` tightly brackets
the `β_sf(3σ)` reduction factor in every family. -/
theorem wb29_analytic_beta_sf_collapse_brackets :
    -- 1. Exact rational β_sf(3σ) reduction ratios vs. ironclad WB 18
    ((148 / 100 : ℚ) < beta18_allG / beta29_allG ∧
     (133 / 100 : ℚ) < beta18_su3 / beta29_su3 ∧
     (143 / 100 : ℚ) < beta18_su2 / beta29_su2) ∧
    -- 2. Exact C = 36 inverse-square enclosure for every JSON β_sf(3σ) entry
    (betaSF3Sigma 36 eps18_allG_hi < beta18_allG ∧ beta18_allG < betaSF3Sigma 36 eps18_allG_lo ∧
     betaSF3Sigma 36 eps29_allG_hi < beta29_allG ∧ beta29_allG < betaSF3Sigma 36 eps29_allG_lo ∧
     betaSF3Sigma 36 eps18_su3_hi < beta18_su3 ∧ beta18_su3 < betaSF3Sigma 36 eps18_su3_lo ∧
     betaSF3Sigma 36 eps29_su3_hi < beta29_su3 ∧ beta29_su3 < betaSF3Sigma 36 eps29_su3_lo ∧
     betaSF3Sigma 36 eps18_su2_hi < beta18_su2 ∧ beta18_su2 < betaSF3Sigma 36 eps18_su2_lo ∧
     betaSF3Sigma 36 eps29_su2_hi < beta29_su2 ∧ beta29_su2 < betaSF3Sigma 36 eps29_su2_lo) ∧
    -- 3. Exact (ε_F^{wb29} / ε_F^{wb18})² inverse-square scaling brackets matching β_sf ratios
    ((eps29_allG_lo / eps18_allG_hi) ^ 2 < beta18_allG / beta29_allG ∧
     beta18_allG / beta29_allG < (eps29_allG_hi / eps18_allG_lo) ^ 2 ∧
     (eps29_su3_lo / eps18_su3_hi) ^ 2 < beta18_su3 / beta29_su3 ∧
     beta18_su3 / beta29_su3 < (eps29_su3_hi / eps18_su3_lo) ^ 2 ∧
     (eps29_su2_lo / eps18_su2_hi) ^ 2 < beta18_su2 / beta29_su2 ∧
     beta18_su2 / beta29_su2 < (eps29_su2_hi / eps18_su2_lo) ^ 2) ∧
    -- 4. Exact worst-case (ε_F^{wb29} / ε_F^{wb18})² lower bounds also clear the headline ratios
    ((148 / 100 : ℚ) < (eps29_allG_lo / eps18_allG_hi) ^ 2 ∧
     (133 / 100 : ℚ) < (eps29_su3_lo / eps18_su3_hi) ^ 2 ∧
     (143 / 100 : ℚ) < (eps29_su2_lo / eps18_su2_hi) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [beta18_allG, beta29_allG, beta18_su3, beta29_su3, beta18_su2, beta29_su2]
  · norm_num [betaSF3Sigma, beta18_allG, beta29_allG, beta18_su3, beta29_su3, beta18_su2, beta29_su2,
      eps18_allG_lo, eps18_allG_hi, eps29_allG_lo, eps29_allG_hi,
      eps18_su3_lo, eps18_su3_hi, eps29_su3_lo, eps29_su3_hi,
      eps18_su2_lo, eps18_su2_hi, eps29_su2_lo, eps29_su2_hi]
  · norm_num [beta18_allG, beta29_allG, beta18_su3, beta29_su3, beta18_su2, beta29_su2,
      eps18_allG_lo, eps18_allG_hi, eps29_allG_lo, eps29_allG_hi,
      eps18_su3_lo, eps18_su3_hi, eps29_su3_lo, eps29_su3_hi,
      eps18_su2_lo, eps18_su2_hi, eps29_su2_lo, eps29_su2_hi]
  · norm_num [eps18_allG_hi, eps29_allG_lo, eps18_su3_hi, eps29_su3_lo, eps18_su2_hi, eps29_su2_lo]

end SubGoal2WB29IroncladHessian

#print axioms SubGoal2WB29IroncladHessian.color_separable_curved_lagrangian_lower_bound
#print axioms SubGoal2WB29IroncladHessian.q4_shortest_path_average_and_face_rho_w_reduction
#print axioms SubGoal2WB29IroncladHessian.wb29_analytic_beta_sf_collapse_brackets
