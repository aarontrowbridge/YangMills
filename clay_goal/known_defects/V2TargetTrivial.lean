import ClayMillenniumTargetHardened
open YMMassGapClosures ClayMillenniumTarget ClayMillenniumTargetHardened
open MeasureTheory Filter
open scoped Topology BigOperators ContDiff
namespace V2Trivial

noncomputable def bump : SchwartzMap (Fin 4 → ℝ) ℝ :=
  let b : ContDiffBump (0 : Fin 4 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  b.hasCompactSupport.toSchwartzMap b.contDiff

lemma bump_zero : bump 0 = 1 := by
  let b : ContDiffBump (0 : Fin 4 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  change b 0 = 1
  exact b.one_of_mem_closedBall (by simp [b])

/-- "Schwinger functions": evaluate every test function at the origin. No gauge theory. -/
noncomputable def S0 (n : ℕ) (f : Fin n → SchwartzMap (Fin 4 → ℝ) ℝ) : ℝ := ∏ i, f i 0

noncomputable def form : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.1 * y.1 + x.2 * y.2)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

noncomputable def semi (n : ℕ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  LinearMap.prodMap LinearMap.id ((Real.exp (-(n : ℝ))) • LinearMap.id)

lemma form_apply (x y : ℝ × ℝ) : form x y = x.1 * y.1 + x.2 * y.2 := rfl
lemma semi_apply (n : ℕ) (x : ℝ × ℝ) : semi n x = (x.1, Real.exp (-(n : ℝ)) * x.2) := rfl

lemma wilson_const {G : CompactSimpleGroup} (R : CompactSimpleLieRealization G) (L : ℕ) [NeZero L]
    (β c : ℝ) : wilsonExpectation R L β (fun _ => c) = c := by
  unfold wilsonExpectation
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c (wilsonPartitionFn_pos R L β).ne'

noncomputable def Gr (G : CompactSimpleGroup) (r : ℝ) : ℝ :=
  1 * r ^ (-2 * (0 : ℝ)) * (Real.log (1 / (r * 1))) ^ (-(1 / b0YM G))

/-- The hardened v2 "OS axioms" hold for these data, for any faithful realization. -/
theorem hardened_axioms_trivial (G : CompactSimpleGroup)
    (R : FaithfulCompactSimpleLieRealization G) : Nonempty (HardenedOSAxioms4D G) := by
  refine ⟨{
    S_cont := S0
    σ0 := 1, C0 := 1, α_OS := 0, k_OS := 0, m_OS := 0
    hσ0 := one_pos, hC0 := one_pos, hα_OS := le_rfl
    hE0_prime := ?_
    hSO4_inv := ?_
    V := ℝ × ℝ
    B := form
    hB_symm := fun f g => by simp only [form_apply]; ring
    hB_pos := fun f => by simp only [form_apply]; nlinarith [mul_self_nonneg f.1, mul_self_nonneg f.2]
    S := semi
    hS_zero := by ext <;> simp [semi]
    hS_add := fun m n => by
      apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, semi_apply, Nat.cast_add, neg_add, Real.exp_add, mul_assoc]
    hS_symm := fun n f g => by simp only [form_apply, semi_apply]; ring
    Ω_vec := (1, 0)
    hΩ_pos := by simp [form_apply]
    hSΩ := by simp [semi_apply]
    Δ_phys := 1, a_step := 1, hΔ_phys := one_pos, ha_step := one_pos
    hCluster := ?_
    G_rad := Gr G
    Λ_YM := 1, d0 := 0, γ0 := 1, c1 := 1, c2 := 1
    hΛ_YM := one_pos, hγ0 := one_pos, hc1 := one_pos, hc12 := le_rfl
    hAF_env := fun r _ => ⟨le_rfl, le_rfl⟩
    R := R
    L_k := fun k => k + 1
    hL_k_pos := fun k => ⟨Nat.succ_ne_zero k⟩
    hL_k_tendsto := tendsto_add_atTop_nat 1
    β_k := fun k => (k : ℝ)
    hβ_k_tendsto := tendsto_natCast_atTop_atTop
    obs := fun _ n f _ => S0 n f
    h_obs_continuous := fun _ _ _ => continuous_const
    h_obs_gauge_inv := fun _ _ _ _ _ => rfl
    h_wilson_limit := ?_
    pair_test := fun r => ![Gr G r • bump, bump]
    hG_rad_eq_S2 := ?_
    h_dim_ge_2 := ⟨(0, 1), by simp [form_apply], by simp [form_apply]⟩
    h_interacting_S4_conn := ⟨fun _ => bump, ?_⟩ }⟩
  · intro n f
    simp only [S0, one_pow, Real.rpow_zero, one_mul]
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)
    refine le_trans (SchwartzMap.norm_le_seminorm ℝ (f i) 0) ?_
    have h : schwartzSeminormFamily ℝ (Fin 4 → ℝ) ℝ (0, 0) ≤
        (Finset.Iic ((0 : ℕ), (0 : ℕ))).sup (schwartzSeminormFamily ℝ (Fin 4 → ℝ) ℝ) :=
      Finset.le_sup (f := schwartzSeminormFamily ℝ (Fin 4 → ℝ) ℝ) (by simp)
    exact h (f i)
  · intro n O f
    refine Finset.prod_congr rfl (fun i _ => ?_)
    change f i (so4CLE O 0) = f i 0
    rw [map_zero]
  · intro f hf
    have h1 : f.1 = 0 := by simpa [form_apply] using hf
    refine ⟨f.2 * f.2 + 1, by nlinarith [mul_self_nonneg f.2], fun m => ?_⟩
    simp only [form_apply, semi_apply, h1]
    have he : Real.exp (-1 * (m : ℝ) * 1) = Real.exp (-(m : ℝ)) := by ring_nf
    rw [he]
    nlinarith [Real.exp_pos (-(m : ℝ))]
  · intro n f
    have : ∀ k : ℕ, @wilsonExpectation G R.toCompactSimpleLieRealization (k + 1)
        ⟨Nat.succ_ne_zero k⟩ (k : ℝ) (fun _ => S0 n f) = S0 n f := fun k =>
      @wilson_const G _ (k + 1) ⟨Nat.succ_ne_zero k⟩ _ _
    simp only [this]
    exact tendsto_const_nhds
  · intro r _
    simp [S0, Fin.prod_univ_two, bump_zero]
  · simp [S0, Fin.prod_univ_succ, bump_zero]

/-- Hence the hardened v2 "Clay solution" exists, with no Yang–Mills input. -/
theorem hardened_solution_trivial (G : CompactSimpleGroup)
    (R : FaithfulCompactSimpleLieRealization G) : Nonempty (HardenedClayYangMillsSolution G) :=
  (hardened_axioms_trivial G R).elim (hardened_subgoal_3_os_to_clay_hilbert_reconstruction G)
end V2Trivial
#print axioms V2Trivial.hardened_solution_trivial
