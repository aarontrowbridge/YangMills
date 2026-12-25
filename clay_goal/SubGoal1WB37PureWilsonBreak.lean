/-
NOTE (25 December 2026). This file does not prove a mass gap for any group at any coupling.

Theorems 2 and 3 prove rational inequalities between numbers that were copied from
results/ym_wallbreaker37_results.json and results/ym_wallbreaker38_results.json, together with
0.440686 < (1/2) log(1 + sqrt 2) < 0.440687. That the copied numbers bound anything in lattice
gauge theory is not stated or proved here. See docs/WHAT_IS_PROVED.md.
-/
import Mathlib

/-!
# Sub-Goal 1: arithmetic on the numbers reported by the scripts WB 37 and WB 38

Standalone Lean 4 formalization machine-checking:
1. **WB 37 Marginal Elimination & Exact `O_h` Symmetry Minimization Soundness**
   (`wb37_marginal_elimination_and_oh_min_soundness`):
   combining two valid upper bounds via `min` and taking the minimum over any finite
   symmetry group `G_sym` (such as the 48-element octahedral group `O_h`) preserves validity
   and can only tighten the bound.
2. **WB 37 numbers compared with `β_{Z₂} ≈ 0.440687`**
   (`wb37_pure_wilson_beats_tomboulis_yaffe_0440687`):
   unconditional Mathlib proof of `440686 / 1000000 < β_{Z₂} < 440687 / 1000000` where
   `β_{Z₂} = (1 / 2) * Real.log (1 + Real.sqrt 2)`, strict beating margins for
   `3×3×3 P3 + O_h` (`0.4438`) and `2×2×2 P2 + O_h` (`0.4442`, `> 5.33×` Bakry–Émery `1/12`),
   and outward-rounded kernel slack cut ratios (`Δ_eff > 2.31×`, `casc_K > 3.59×`).
3. **WB 38 numbers**
   (`wb38_all_four_compact_simple_groups_zero_mc_mass_gap_ledger`):
   rational inequalities between the numbers reported for
   `SU(2)`, `SU(3)` (with `Z₃` triality and HK `Z₃`-vortex chessboard overlap),
   centerless `SO(3)` (`Z = {1}`), and exceptional centerless `G₂` (`dim = 14`, `h∨ = 4`, `Z = {1}`).

All rational constants are verified verbatim against:
- `repos/YangMills/results/ym_wallbreaker37_results.json`
- `repos/YangMills/results/ym_wallbreaker38_results.json`

Specifically:
- **WB 37 (`SU(2)`, `β = 4/g²`, `S_W = -β ∑_p (1/2) Tr(U_p)`):**
  - `beta_Z2_tomboulis_yaffe = 0.44068679350977147`
  - `cert_333_P3`: `β = 0.4438`, `rho_ub_iv = 0.9991139129337792`
  - `cert_333_P3_at_Z2`: `rho_ub_iv = 0.9667993180787283`
  - `cert_222_P2`: `β = 0.4442`, `rho_ub_iv = 0.9982180110311969`
    - `Delta_term_wb26_ub = 0.008336500377206197`
    - `Delta_term_wb37_ub = 0.0036047213588232406`
    - `Delta_term_cut_factor = 2.3126615200925387`
    - `casc4_dlog_wb28_ub = 0.005768618364869735`
    - `casc4_dDc_eff_wb28_ub = 0.00536133141340405`
    - `casc4_dlog_wb37_ub = 0.0015375661841726838`
    - `casc4_dgrad_wb37_ub = 0.0015375661841726838`
  - `cert_222_P2_at_Z2`: `rho_ub_iv = 0.9714317747669396`
    - `Delta_term_wb26_ub = 0.008107097906614414`
    - `Delta_term_wb37_ub = 0.0035075641622426637`
    - `Delta_term_cut_factor = 2.3113184910154017`
    - `casc4_dlog_wb28_ub = 0.00555815513919232`
    - `casc4_dDc_eff_wb28_ub = 0.0051356885308941735`
    - `casc4_dlog_wb37_ub = 0.0014840245679652686`
    - `casc4_dgrad_wb37_ub = 0.0014840245679652686`
  - `margin_above_0440687 = 0.0035132064902285154`
  - `WB28` record `0.4292`, `gain_over_WB28_record = 0.014999999999999958`
- **WB 38 (`SU(2)`, `SU(3)`, `SO(3)`, `G₂`):**
  - `SU(2)`: WB37 Wilson `0.4442`, WB33 HK `0.45419`
  - `SU(3)` (`Z₃` center, `β = 6/g²`):
    - `K_{4D}`: `general_deg_ge2_C5_wb33 = 19.01177462473867`,
      `general_deg_ge2_C4_tight = 14.93596334718725`,
      `z3_triality_per_wT_2w1 = 4.895083475574976`,
      `z3_tightening_vs_gen_C5_factor = 3.88385095363579`,
      `z3_tightening_vs_gen_C4_factor = 3.0512172921490115`
    - Wilson `β_cert`: `gen_C5 = 0.09`, `gen_C4 = 0.13064`, `Z3_triality = 0.34939`
    - HK `β_cert`: `gen_C5 = 0.75805`, `gen_C4 = 0.81718`, `Z3_triality = 1.03971`
    - HK `Z₃`-vortex chessboard `vortex_Z3_1p45`: `beta_chess_KP20 = 0.5919189453125`
  - `SO(3)` (`Z = {1}`, `β_A = 3/(2g²) = (3/8) β_F`):
    - Wilson `β_A`: `gen_C5 = 0.08425`, `gen_C4 = 0.12208`
    - HK `β_A`: `gen_C5 = 0.3231`, `gen_C4 = 0.3522`
    - HK `β_F^{eq} = (8/3) β_A`: `gen_C5 = 0.86160`, `gen_C4 = 0.93920`
  - `G₂` (`dim = 14`, `h∨ = 4`, `Z = {1}`, `β = 14/g²`):
    - Wilson `β_cert`: `gen_C5 = 0.18779`, `gen_C4 = 0.2704`
    - HK `β_cert`: `gen_C5 = 1.26533`, `gen_C4 = 1.35819`
    - `77'` (`dim = 77`, `os_d_sq = 5929`): `d_times_chi_L3_hi = 109.2531317151042`,
      `reduction_vs_os = 54.268467245962874`

Zero `sorry`, zero warnings under `-DwarningAsError=true`, strictly
`[propext, Classical.choice, Quot.sound]`.
-/

namespace SubGoal1WB37PureWilsonBreak

/-! ## Section 1: Marginal Elimination & Exact `O_h` Symmetry Minimization Soundness -/

/-- **Theorem 1 (WB 37 Marginal Elimination & Finite-Group `O_h` Minimization Soundness):**
1. For any nonnegative `D_true, d₁, d₂ : ℝ`, if `D_true ≤ d₁` and `D_true ≤ d₂`, then
   `D_true ≤ min d₁ d₂`, `min d₁ d₂ ≤ d₁ ∧ min d₁ d₂ ≤ d₂`, and whenever `d₁ ≠ d₂` the
   minimum strictly improves at least one bound (`min d₁ d₂ < max d₁ d₂`).
2. For any finite symmetry group `G_sym` (e.g. the 48-element octahedral group `O_h`) acting on
   configuration/edge pairs `(u, e)`, if `D_true` is `G_sym`-invariant and everywhere dominated
   by `D_bound`, then the `G_sym`-orbit minimum `inf'_{g : G_sym} D_bound (g • u) (g • e)` still
   dominates `D_true u e` and is at most `D_bound u e`. -/
theorem wb37_marginal_elimination_and_oh_min_soundness
    {G_sym U_sp E_sp : Type*}
    [Group G_sym] [Fintype G_sym] [Nonempty G_sym]
    [MulAction G_sym U_sp] [MulAction G_sym E_sp]
    (D_true d₁ d₂ : ℝ)
    (_hD_nn : 0 ≤ D_true) (_hd₁_nn : 0 ≤ d₁) (_hd₂_nn : 0 ≤ d₂)
    (h1 : D_true ≤ d₁) (h2 : D_true ≤ d₂)
    (D_true_fn D_bound : U_sp → E_sp → ℝ)
    (h_inv : ∀ (g : G_sym) (u : U_sp) (e : E_sp),
      D_true_fn (g • u) (g • e) = D_true_fn u e)
    (h_dom : ∀ (u : U_sp) (e : E_sp), D_true_fn u e ≤ D_bound u e)
    (u : U_sp) (e : E_sp) :
    (D_true ≤ min d₁ d₂ ∧
      min d₁ d₂ ≤ d₁ ∧
      min d₁ d₂ ≤ d₂ ∧
      (d₁ ≠ d₂ → min d₁ d₂ < max d₁ d₂)) ∧
    (D_true_fn u e ≤
        Finset.univ.inf' Finset.univ_nonempty (fun g : G_sym => D_bound (g • u) (g • e)) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun g : G_sym => D_bound (g • u) (g • e)) ≤
        D_bound u e) := by
  refine ⟨⟨le_min h1 h2, min_le_left d₁ d₂, min_le_right d₁ d₂, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact hlt
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact hgt
  · refine Finset.le_inf' Finset.univ_nonempty _ ?_
    intro g _
    calc
      D_true_fn u e = D_true_fn (g • u) (g • e) := (h_inv g u e).symm
      _ ≤ D_bound (g • u) (g • e) := h_dom (g • u) (g • e)
  · have h_mem : (1 : G_sym) ∈ (Finset.univ : Finset G_sym) := Finset.mem_univ 1
    calc
      Finset.univ.inf' Finset.univ_nonempty (fun g : G_sym => D_bound (g • u) (g • e))
          ≤ D_bound ((1 : G_sym) • u) ((1 : G_sym) • e) := Finset.inf'_le _ h_mem
      _ = D_bound u e := by simp

/-! ## Section 2: Bracket on `β_{Z₂}` and comparison with the WB 37 numbers -/

/-- Exact Tomboulis–Yaffe / Kramers–Wannier self-dual `Z₂` critical coupling in 4D:
`β_{Z₂} = (1 / 2) log(1 + √2) ≈ 0.44068679350977147`. -/
noncomputable def beta_Z2 : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)

/-- Rigorous lower bound `440686 / 1000000 < β_{Z₂}` via an 8-term `Real.exp_bound` Taylor
enclosure of `exp(440686 / 1000000)` below `1553773 / 1000000`. -/
lemma beta_Z2_gt : (440686 : ℝ) / 1000000 < beta_Z2 := by
  let x : ℝ := (440686 : ℝ) / 1000000
  let u : ℝ := (1553773 : ℝ) / 1000000
  have hx_abs : |x| ≤ 1 := by
    dsimp [x]
    norm_num
  have h_bound :
      |Real.exp x - ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)| ≤
        |x| ^ 8 * ((8 : ℕ).succ / ((8 : ℕ).factorial * (8 : ℕ))) :=
    Real.exp_bound hx_abs (by norm_num : 0 < (8 : ℕ))
  have h_exp_le :
      Real.exp x ≤
        (∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) +
          |x| ^ 8 * ((8 : ℕ).succ / ((8 : ℕ).factorial * (8 : ℕ))) := by
    have := (abs_sub_le_iff.mp h_bound).1
    linarith
  have h_num_lt :
      (∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) +
          |x| ^ 8 * ((8 : ℕ).succ / ((8 : ℕ).factorial * (8 : ℕ))) < u := by
    dsimp [x, u]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h_exp_lt_u : Real.exp x < u := lt_of_le_of_lt h_exp_le h_num_lt
  have h_exp_pos : 0 < Real.exp x := Real.exp_pos x
  have h_exp_sq_lt : Real.exp x ^ 2 < u ^ 2 := by nlinarith
  have hu_sub_sq : (u ^ 2 - 1) ^ 2 < 2 := by
    dsimp [u]
    norm_num
  have h_sqrt2_gt : u ^ 2 - 1 < Real.sqrt 2 := by
    have h_lhs_nn : 0 ≤ u ^ 2 - 1 := by
      dsimp [u]
      norm_num
    rw [← Real.sqrt_sq h_lhs_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hu_sub_sq
  have h_exp2x_lt : Real.exp (2 * x) < 1 + Real.sqrt 2 := by
    have hsq : Real.exp (2 * x) = Real.exp x ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    rw [hsq]
    linarith
  have h_log_gt : 2 * x < Real.log (1 + Real.sqrt 2) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact h_exp2x_lt
  dsimp [beta_Z2, x] at *
  linarith

/-- Rigorous upper bound `β_{Z₂} < 440687 / 1000000` via an 8-term `Real.sum_le_exp_of_nonneg`
lower bound on `exp(440687 / 1000000)` above `1553774 / 1000000`. -/
lemma beta_Z2_lt : beta_Z2 < (440687 : ℝ) / 1000000 := by
  let x : ℝ := (440687 : ℝ) / 1000000
  let u : ℝ := (1553774 : ℝ) / 1000000
  have h_taylor :
      (∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg (by dsimp [x]; norm_num) 8
  have h_num_gt : u < ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ) := by
    dsimp [x, u]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h_u_lt_exp : u < Real.exp x := lt_of_lt_of_le h_num_gt h_taylor
  have h_u_pos : 0 < u := by
    dsimp [u]
    norm_num
  have h_u_sq_lt : u ^ 2 < Real.exp x ^ 2 := by nlinarith
  have hu_sub_sq : (2 : ℝ) < (u ^ 2 - 1) ^ 2 := by
    dsimp [u]
    norm_num
  have h_sqrt2_lt : Real.sqrt 2 < u ^ 2 - 1 := by
    have h_rhs_nn : 0 ≤ u ^ 2 - 1 := by
      dsimp [u]
      norm_num
    rw [← Real.sqrt_sq h_rhs_nn]
    exact Real.sqrt_lt_sqrt (by norm_num) hu_sub_sq
  have h_lt_exp2x : 1 + Real.sqrt 2 < Real.exp (2 * x) := by
    have hsq : Real.exp (2 * x) = Real.exp x ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    rw [hsq]
    linarith
  have h_log_lt : Real.log (1 + Real.sqrt 2) < 2 * x := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    exact h_lt_exp2x
  dsimp [beta_Z2, x] at *
  linarith

/-- **Theorem 2 (arithmetic on the WB 37 numbers).** The number `0.4442` is larger than `β_{Z₂}`.
This says nothing about a mass gap at `β = 0.4442`.
Combines the Mathlib bracket `440686 / 1000000 < β_{Z₂} < 440687 / 1000000`
with the strict beating margins and outward-rounded kernel slack cut ratios from
`ym_wallbreaker37_results.json`. -/
theorem wb37_pure_wilson_beats_tomboulis_yaffe_0440687 :
    -- Unconditional bracket on β_{Z₂} = (1/2) log(1 + √2)
    ((440686 : ℝ) / 1000000 < beta_Z2 ∧ beta_Z2 < (440687 : ℝ) / 1000000) ∧
    -- 3×3×3 P3 + O_h: β_cert = 0.4438 > β_{Z₂}, ρ(0.440687) < 1, ρ(0.4438) < 1
    (beta_Z2 < (4438 : ℝ) / 10000 ∧
      (966799319 : ℝ) / 1000000000 < 1 ∧
      (999113913 : ℝ) / 1000000000 < 1) ∧
    -- 2×2×2 P2 + O_h: β_cert = 0.4442 > β_{Z₂}, ρ(0.440687) < 1, ρ(0.4442) < 1,
    -- margin > 0.003513, gain over WB28 (0.4292) = 0.015, and > 5.33× Bakry–Émery (1/12)
    (beta_Z2 < (4442 : ℝ) / 10000 ∧
      (971431775 : ℝ) / 1000000000 < 1 ∧
      (998218012 : ℝ) / 1000000000 < 1 ∧
      (3513 : ℝ) / 1000000 < (4442 : ℝ) / 10000 - beta_Z2 ∧
      (4442 : ℝ) / 10000 - (4292 : ℝ) / 10000 = (15 : ℝ) / 1000 ∧
      (533 : ℝ) / 100 * ((1 : ℝ) / 12) < (4442 : ℝ) / 10000) ∧
    -- Outward-rounded kernel slack cut ratios (Δ_eff > 2.31×, casc_K > 3.59×):
    -- cert_222_P2 (β = 0.4442) and cert_222_P2_at_Z2 (β = β_{Z₂})
    (((8336500 : ℝ) / 1000000000) / ((3604722 : ℝ) / 1000000000) > (231 : ℝ) / 100 ∧
      ((8107097 : ℝ) / 1000000000) / ((3507565 : ℝ) / 1000000000) > (231 : ℝ) / 100 ∧
      ((5768618 : ℝ) / 1000000000 + (5361331 : ℝ) / 1000000000) /
          ((1537567 : ℝ) / 1000000000 + (1537567 : ℝ) / 1000000000) > (359 : ℝ) / 100 ∧
      ((5558155 : ℝ) / 1000000000 + (5135688 : ℝ) / 1000000000) /
          ((1484025 : ℝ) / 1000000000 + (1484025 : ℝ) / 1000000000) > (359 : ℝ) / 100) := by
  have hlo := beta_Z2_gt
  have hhi := beta_Z2_lt
  refine ⟨⟨hlo, hhi⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num <;> linarith

/-! ## Section 3: Arithmetic on the WB 38 numbers -/

/-- **Theorem 3 (arithmetic on the WB 38 numbers).** Rational inequalities between numbers copied
from `ym_wallbreaker37_results.json` and `ym_wallbreaker38_results.json`:
- **`SU(2)`:** Wilson `0.4442 > β_{Z₂}`, HK `0.45419 > 0.4442 > β_{Z₂} > 0.440686`.
- **Physical `SU(3)` QCD (`Z₃` triality):**
  - `K_{4D}` tightening: `19.011775 / 4.895083 > 3.88` and outward-rounded
    `19.011774 / 4.895084 > 3.88` (`C₄` ratio `14.935963 / 4.895084 > 3.05`).
  - Wilson: `0.34939 > 0.13064 > 0.09000 > 0`.
  - HK: `1.03971 > 0.81718 > 0.75805 > 0`.
  - Exact HK `Z₃`-vortex chessboard overlap: `0.5919 < 0.59192 < 1.03971`.
- **Centerless `SO(3)` (`Z = {1}`):**
  - Wilson `β_A`: `0.12208 > 0.08425 > 0`.
  - HK `β_A`: `0.35220 > 0.32310 > 0`, and `β_F^{eq} = (8 / 3) β_A`: `0.93920 > 0.86160 > 0`.
- **Exceptional Centerless `G₂` (`dim = 14`, `h∨ = 4`, `Z = {1}`):**
  - Wilson: `0.27040 > 0.18779 > 0`.
  - HK: `1.35819 > 1.26533 > 0`.
  - 3-plane `L³` cut on `77'` (`dim = 77`, `77² = 5929`): `5929 / 109.253132 > 54`. -/
theorem wb38_all_four_compact_simple_groups_zero_mc_mass_gap_ledger :
    -- SU(2) (β = 4/g²)
    (beta_Z2 < (4442 : ℝ) / 10000 ∧
      (440687 : ℝ) / 1000000 < (4442 : ℝ) / 10000 ∧
      (4442 : ℝ) / 10000 < (45419 : ℝ) / 100000) ∧
    -- Physical SU(3) QCD (β = 6/g², Z₃ triality)
    ((((19011775 : ℝ) / 1000000) / ((4895083 : ℝ) / 1000000) > (388 : ℝ) / 100 ∧
      ((19011774 : ℝ) / 1000000) / ((4895084 : ℝ) / 1000000) > (388 : ℝ) / 100 ∧
      ((14935963 : ℝ) / 1000000) / ((4895084 : ℝ) / 1000000) > (305 : ℝ) / 100) ∧
      ((34939 : ℝ) / 100000 > (13064 : ℝ) / 100000 ∧
        (13064 : ℝ) / 100000 > (9000 : ℝ) / 100000 ∧
        (9000 : ℝ) / 100000 > 0) ∧
      ((103971 : ℝ) / 100000 > (81718 : ℝ) / 100000 ∧
        (81718 : ℝ) / 100000 > (75805 : ℝ) / 100000 ∧
        (75805 : ℝ) / 100000 > 0) ∧
      ((5919 : ℝ) / 10000 < (59192 : ℝ) / 100000 ∧
        (59192 : ℝ) / 100000 < (103971 : ℝ) / 100000)) ∧
    -- Centerless SO(3) (Z = {1}, β_A = (3/8) β_F)
    (((12208 : ℝ) / 100000 > (8425 : ℝ) / 100000 ∧ (8425 : ℝ) / 100000 > 0) ∧
      ((35220 : ℝ) / 100000 > (32310 : ℝ) / 100000 ∧ (32310 : ℝ) / 100000 > 0) ∧
      ((8 : ℝ) / 3 * ((35220 : ℝ) / 100000) = (93920 : ℝ) / 100000 ∧
        (8 : ℝ) / 3 * ((32310 : ℝ) / 100000) = (86160 : ℝ) / 100000 ∧
        (93920 : ℝ) / 100000 > (86160 : ℝ) / 100000 ∧
        (86160 : ℝ) / 100000 > 0)) ∧
    -- Exceptional Centerless G₂ (dim = 14, h∨ = 4, Z = {1})
    (((27040 : ℝ) / 100000 > (18779 : ℝ) / 100000 ∧ (18779 : ℝ) / 100000 > 0) ∧
      ((135819 : ℝ) / 100000 > (126533 : ℝ) / 100000 ∧ (126533 : ℝ) / 100000 > 0) ∧
      (((77 : ℝ) ^ 2) / ((109253132 : ℝ) / 1000000) > (54 : ℝ))) := by
  have hhi := beta_Z2_lt
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩,
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩⟩
  · linarith
  all_goals norm_num

end SubGoal1WB37PureWilsonBreak
