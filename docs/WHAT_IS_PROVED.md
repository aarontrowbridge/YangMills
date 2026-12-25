# What is proved

**The Yang–Mills mass gap problem is not solved in this repository, and nothing here is peer reviewed.**

This page says in plain words what the Lean theorems state. It was written on 25 December 2026 by Claude, an AI system, after reading each statement and its hypotheses. "Proved" means that Lean accepts the proof of the statement as written. It does not mean that the statement says what its name suggests.

## Classes

| Class | Meaning |
|---|---|
| **A** | A real statement about the finite lattice Wilson measure, or about SU(N), SO(N) or a similar concrete object |
| **B** | A true general lemma. Its link to Yang–Mills theory is only in the name, or is assumed as a hypothesis |
| **C** | Arithmetic, or true by definition |
| **D** | A conditional reduction. The open hypotheses are named |
| open | Uses `sorry`, or rests on a statement that does |

Each theorem has one class. Where a theorem has several parts, the class is that of the part that carries its name.

| | A | B | C | D | open |
|---|---|---|---|---|---|
| The 30 theorems in `lean/` | 0 | 24 | 3 | 3 | 0 |
| 89 main statements in `clay_goal/` | 29 | 31 | 13 | 10 | 6 |

`clay_goal/` has many more lemmas. Only the main statement or statements of each file are listed. The two files in `clay_goal/known_defects/` are not counted.

**No class A theorem gives a mass gap, an area law, or decay of correlations of the Wilson measure, at any coupling.** The nearest is the strong-coupling estimate in `SubGoal1LiteralStrongCouplingDobrushin.lean`, which stops before that step.

## The 30 theorems in `lean/YangMills/YMMassGapClosures.lean`

None of them mentions the lattice Wilson measure, a Haar measure on a Lie group, or a matrix group. `CompactSimpleGroup` is a list of labels with numbers attached. In that list the "centre order" 4 for the label SO(2n) is that of Spin(2n); SO(2n) itself has a centre of order 2.

| # | Line | Theorem | Class | What the statement says | What the name or docstring adds, and what is assumed |
|---|---|---|---|---|---|
| 1 | 451 | `egz_l1_dobrushin_volume_independent_contraction` | B | If finitely many nonnegative functions satisfy linear differential inequalities whose damping exceeds the coupling, their sum decays exponentially. | No gauge field, stochastic process or lattice appears. The differential inequality is the hypothesis `hsys`. |
| 2 | 638 | `tomboulis_so3_z2_exact_factorization_and_thooft_cocycle` | B | Signs ±1 on the twelve edges of a cube cancel in the product over its six faces, because each edge lies in two faces. | No SU(2), SO(3) or Haar measure. "Links" are real numbers, and the "SU(2) plaquette" is defined as sign times number, so the factorization holds by definition. |
| 3 | 719 | `herglotz_u2_zero_dim2_sign_flip_and_conformal_window_boundary` | C | The derivative of an explicit three-term function, and arithmetic with the two-loop beta-function coefficients at N_f = 12 and at (123 − √7101)/4. | No dispersion relation and no gauge theory. "Conformal window boundary" is the root of a rational function. |
| 4 | 906 | `rg_dobrushin_handoff_implies_continuum_mass_gap` | D | If functions C_n already decay exponentially, uniformly in n, then every pointwise limit decays too. | **Open hypothesis:** `hcorr` with `hDob_unif`, the uniform decay. That is the mass gap itself. The C_n are free functions, not lattice correlations. |
| 5 | 1039 | `infinite_operator_polymer_tail_egz_dobrushin_contraction` | B | Theorem 1 with an extra summable term, using ∑(n+1)rⁿ = 1/(1−r)². | "Untruncated action" and "polymer tail" are names for a real series. |
| 6 | 1148 | `tomboulis_su2_heat_kernel_convolution_ivt_and_polchinski_lsi_riccati` | B | Three separate facts: the normalized SU(2) heat-kernel weights satisfy c(t₁)c(t₂) = c(t₁+t₂); the intermediate value theorem; a Gronwall bound for y′ + 2λy ≤ ċ. | `Z_exact` is an arbitrary real number whose bracketing is assumed. No partition function and no log-Sobolev inequality appears. |
| 7 | 1327 | `osterwalder_seiler_transfer_gap_and_tomboulis_yaffe_area_law` | B | A symmetric operator with a spectral gap has exponentially decaying matrix elements. Also algebra for σ = −log(1 − e^{−F})/L². | The gap and the bound on the Wilson loop are hypotheses. |
| 8 | 1663 | `su_n_general_center_factorization_and_finite_lattice_sde_egz_bridge` | B | Theorem 2 with N-th roots of unity in place of signs, and Theorem 1 with at most 18 neighbours. | "Links" are complex numbers. The stochastic equation enters only as an assumed inequality, `hsys_sde`. |
| 9 | 2000 | `su2_s3_ricci_curvature_mk_unconditional_flow_and_strong_coupling_gap` | B | sin θ < θ e^{−θ²/6} on (0, π) and consequences. A sequence that drops by at least Δ per step reaches zero. (c₀β)^d = e^{−md}. | Only the first part is unconditional. The recursion and the cluster bound are hypotheses inside the statement, and no gauge theory is shown to satisfy them. |
| 10 | 2301 | `rp_checkerboard_holder_enclosure_and_interval_box_crossover_certificate` | B | Hölder’s inequality for finite weighted sums. A map of the line that lies below the identity by a fixed amount leaves an interval in finitely many steps. | No reflection positivity and no gauge theory. All enclosures of the "certificate" are hypotheses. |
| 11 | 2814 | `universal_compact_simple_ricci_egz_and_os_gns_continuum_hamiltonian_gap` | B | A real result on positive semidefinite forms: a symmetric semigroup descends to the quotient by the null space, and a decay bound with any prefactor improves to prefactor 1. Also a table of dual Coxeter numbers, all at least 2. | `CompactSimpleGroup` is a list of labels, not a type of groups, and "Ricci curvature" is defined as h/2. Convergence to a rotation-invariant limit is assumed. |
| 12 | 3514 | `dobrushin_shlosman_finite_block_uniqueness_zero_truncation_mass_gap` | B | If W(L, k+1) ≤ α W(L, k) with α < 1 then W decays geometrically. A closed form for ∑(k+1)³rᵏ. | The contraction is the hypothesis `hW_step`. No Dobrushin–Shlosman condition, measure or mass gap appears. |
| 13 | 3980 | `asymptotic_freedom_uv_nontriviality_and_infinite_volume_uv_ir_synthesis` | D | A function squeezed between two multiples of r^{−2d}(log 1/r)^{−γ} is not a pure power. The rest combines Theorems 11 and 12. | **Open hypotheses:** contraction (`hW_step`), clustering (`hIR_cluster`), O(a²) convergence (`hSymanzik`), the short-distance envelope (`hAF_env`). They concern separate free variables, so together they do not describe one theory. |
| 14 | 4410 | `maximal_tree_exact_haar_jacobian_and_4d_kotecky_preiss_cluster_mass_gap` | B | For a **finite** gauge group on a finite graph, sums of gauge-invariant functions reduce to sums with the tree links set to 1. This part is a real statement about finite gauge groups. The second part is the geometric series ∑(Keρ)ᵏ. | No Lie group and no Haar measure. The "cluster mass gap" is defined as −log(Keρ); the decay it should describe is assumed. |
| 15 | 4910 | `balaban_multiscale_uv_inductive_contraction_and_symanzik_so4_irrelevance` | B | Bounds for real sequences that satisfy two given recursions, and e^{−c(log β)²}βᵐ → 0. | The recursions are assumed. No renormalization group step is derived. |
| 16 | 5488 | `concrete_su2_bessel_character_bound_temporal_gauge_degree_and_zero_mc_thresholds` | B | I₂(β)/I₁(β) < β/4 for all β > 0, from the Bessel series. This ratio is the first SU(2) character coefficient of the Wilson weight. Also the counts 18 and 14, and arithmetic on thresholds. | The "unconditional 4D mass gap" is −log(K·e·u) for an arbitrary constant K. No theorem connects it to correlations. |
| 17 | 6123 | `balaban_single_step_curved_hessian_gap_combes_thomas_and_bch_small_field_convexity` | B | For finite matrices: a small perturbation keeps a positive lower bound; the inverse of a finite-range positive matrix decays exponentially (Combes–Thomas); small cubic and quartic terms can be absorbed. | The matrices are arbitrary. Nothing says that the Hessian of the Wilson action satisfies the hypotheses. |
| 18 | 6767 | `hypercube_q4_block_landau_fp_exact_spectrum_gribov_free_ball_and_parity_bch_cancellation` | B | The graph Laplacian of the four-dimensional cube has spectral gap 2 and non-zero eigenvalues 2, 4, 6, 8. cosh t ≤ e^{t²/2}. | The "curved Faddeev–Popov operator" is an arbitrary perturbation with an assumed bound. |
| 19 | 7007 | `universal_thooft_scaling_and_strict_s3_haar_dilution_bound` | B | An algebraic identity for β/(2h²), and 0 < ½ log(I₊/I₋) < β for two explicit one-dimensional integrals. | The "RG step" is a definition. The effective coupling is a name for the ratio of the two integrals. |
| 20 | 7255 | `all_group_q4_analytic_gribov_free_dexp_ball_and_polymer_banach_contraction` | B | Theorem 18’s gap minus an assumed perturbation stays positive for r < 2/5. A real sequence with a given recursion stays bounded. | The "infinite-dimensional polymer norm" is a sequence of real numbers. The group enters only as a label. |
| 21 | 7637 | `diagonal_subsequence_continuum_schwinger_existence_and_full_os_axiom_inheritance` | B | A sequence of bounded real sequences has a subsequence that converges at every index, and closed inequalities pass to the limit. | No Schwinger functions are constructed. The input is an arbitrary doubly indexed array of numbers. |
| 22 | 7911 | `exact_sharp_q4_gribov_horizon_pi_div_3_and_universal_chord_metric_dobrushin` | B | An edge inequality on the four-dimensional cube with constant √3. θ(cot(θ/2) − √3) is positive for 0 < θ < π/3. 2 sin(r/2) is subadditive. | The lower bound on the "Faddeev–Popov form" is assumed. The "Dobrushin thresholds" are equivalences such as 8·β/4 < 1 ⟺ β < 1/2. They do not show that anything holds for β < 1/2. |
| 23 | 8154 | `exact_block_landau_algebraic_gap_and_universal_operator_norm_thooft_uniformity` | C | (7 − √17)/2 is a root of x² − 7x + 8. 10/11 + 1/11 = 1. Values and a bound for an explicit function of N. | No gauge fixing, determinant or loop integral appears. |
| 24 | 8361 | `newton_kantorovich_background_minimizer_uniqueness_and_exponential_locality` | B | The contraction mapping theorem on a closed ball in a Banach space, and Theorem 17’s decay for a localized source. | No background gauge field appears. |
| 25 | 8953 | `brydges_kennedy_all_order_cluster_convergence_and_osterwalder_seiler_bare_wilson_rp` | B | nⁿ/n! ≤ eⁿ with a geometric series, and: the kernel exp(β∑φ(u)φ(v)) on a **finite set** is positive semidefinite. | Not "literal", and not "for every compact Lie group": the configuration space is an arbitrary finite set. The real statement for the lattice measure is in `SubGoal2LiteralHaarOSRP.lean`. No cluster expansion appears. |
| 26 | 9213 | `perforated_domain_cauchy_interlacing_peierls_collar_and_contractive_haar_jacobian` | B | Restricting a positive quadratic form to a subset keeps its lower bound. A product of factors (sin x/x)² is at most a Gaussian. | The product formula is not shown to be the Jacobian of a Haar measure, and the root-sum identity is assumed. |
| 27 | 9508 | `os_linear_growth_e0_unique_vacuum_from_clustering_and_universal_2loop_identification` | B | If a symmetric positive form contracts on the complement of a fixed vector, that vector is the only fixed one up to scaling. Theorem 21 again. b₁/b₀² = 102/121. | b₀ and b₁ are defined as 11h/3 and 34h²/3, so the ratio is arithmetic. No beta function is derived. |
| 28 | 9806 | `relativistic_poincare_hyperboloid_full_cauchy_uniqueness_and_canonical_adjoint_bch` | B | √(p²+Δ²)² − p² = Δ². A sequence with summable steps converges. 0 ≤ x²/2 − (1 − cos x) ≤ x⁴/24. | E(p) is defined by the formula. Convergence of lattice energies to it is assumed, so Lorentz invariance is not shown. |
| 29 | 10171 | `exact_4d_polymer_reblocking_compression_and_fischer_boundary_subadditivity` | C | Elementary inequalities for real numbers, for example L⁴e^{−κ(L−1)} ≤ 1/4 for large κ. | No polymers and no determinants. Fischer’s inequality is a hypothesis. |
| 30 | 10320 | `master_unified_4d_yang_mills_clay_reduction_all_compact_simple_groups` | D | Collects earlier theorems into one conjunction. | **Open hypotheses:** contraction (`hW_step`), Cauchy and growth bounds (`hCauchy_step`, `hE0_lat`), the short-distance envelope (`hAF_lat`), and clustering `hclust`, which is the mass gap. They concern unrelated free variables that are not tied to the Wilson measure. |

## Main statements in `clay_goal/`

"For every G" in these files means "for every realization that is supplied". Realizations exist here for SU(N), and for SO(N) with N = 3, 5 or N ≥ 7. There are none for Sp(n) or the exceptional groups.

| File | Line | Theorem | Class | What the statement says | Limits, and what is assumed |
|---|---|---|---|---|---|
| `ClayMillenniumTarget` | 198 | `wilsonAction4D_gauge_invariant` | A | The Wilson action on the periodic four-dimensional lattice is gauge invariant. |  |
|  | 270 | `wilsonPartitionFn_pos` | A | The partition function is positive for every β. |  |
|  | 753 | `subgoal_3_os_to_clay_hilbert_reconstruction` | D | From data with a semigroup that already has a gap, builds a complete Hilbert space with a transfer operator, a unique vacuum and the same gap. The construction is correct. | The gap is an input (`hCluster`), and **the conclusion is trivially satisfiable**. |
|  | 982 | `subgoal_1_irreducible_crossover_bridge` | open | Uses `sorry`. | Asks for decay at some β > 0 only. Known strong-coupling theorems, not proved here, cover that. |
|  | 993 | `subgoal_2_irreducible_balaban_continuum_construction` | open | Uses `sorry`. | Ends in a structure that is trivially satisfiable. |
|  | 1008 | `clay_yang_mills_existence_and_mass_gap` | open | Rests on the two statements above. | Not a proof. The docstring’s "zero hidden hypotheses" does not make it one. |
| `ClayMillenniumTargetHardened` | 244 | `hardened_subgoal_3_os_to_clay_hilbert_reconstruction` | D | The same construction for target v2. | The gap is an input, and **the conclusion is trivially satisfiable** (proved in `known_defects/`). |
|  | 495 | `hardened_subgoal_1_crossover_bridge` | open | Uses `sorry`. | Asks for β ≥ 3, which is strong coupling for SU(N) with N ≥ 13. |
|  | 504 | `hardened_subgoal_2_balaban_continuum_limit` | open | Uses `sorry`. | Ends in a structure that is trivially satisfiable for SU(N). |
|  | 515 | `hardened_clay_yang_mills_existence_and_mass_gap` | open | Rests on the two statements above. | Not a proof. |
| `SubGoal1Bridge` | 135 | `wilsonAction4D_twisted_gauge_invariant_and_partition_pos` | A | The action with ±1 twists is gauge invariant and its partition function is positive. |  |
|  | 280 | `mk_alpha1_ratio_bound_and_tomboulis_yaffe_implies_mass_gap` | D | Assumes a bound on the vortex free energy in one box and derives a positive number σ. | **Open:** `hMK_ratio`, `hRP_twist`. The bound on the Wilson loop is also assumed, so neither a mass gap nor an area law follows. The bond-moving step that suggested `hMK_ratio` fails in a Z₂ model (next file). |
|  | 759 | `subgoal_1_three_route_reduction` | D | Any one of three packages implies decay of plaquette correlations. | **Open:** each package has a field that already states the decay (`hDS_to_wilson`, `hTY_to_wilson`, `hSC_to_wilson`). |
| `SubGoal1NoGoAndPivot` | 312 | `z2_q3_atomic_bond_moving_nogo` | B | An exact counterexample: moving bonds on one cube lowers the vortex free energy of Z₂ gauge theory to zero. | A correct negative result, for a Z₂ model on one cube. |
|  | 367 | `mk2_z2_4x4_entropy_deficit_and_su2_1loop_rg_gap` | C | Bounds on log 2 and on 11 log 2/(3π²). |  |
|  | 534 | `abelian_transverse_freezing_monotone_bound_and_mk_l2_coincidence` | B | The Z₂ vortex free energy on one cube increases with each coupling. |  |
| `SubGoal1DSRecord` | 246 | `sharp_holley_stroock_cov_perturbation_bound_c4` | B | A covariance changes by at most 4 times the total variation distance, with a witness that 4 is optimal. |  |
|  | 496 | `collatz_wielandt_weighted_dobrushin_contraction` | B | A nonnegative matrix with a weighted row-sum bound below 1 contracts. |  |
|  | 647 | `wb23_p2_orbit_matrix_certified_contraction` | C | A given 3 × 3 matrix satisfies that bound. | The matrix entries are copied from a script. That they bound gauge-theory influences is not stated. |
|  | 743 | `d_ext_3d_spatial_block_scaling_monotone_to_two` | C | 2 + 12/(L+1) decreases to 2. |  |
| `SubGoal1WB26AndPolchinski` | 690 | `tilted_cov_bound_min_eps_and_sharp_witness` | B | A covariance changes by at most min(ε, 4 tanh(ε/2)) under an exponential tilt of size ε. |  |
|  | 891 | `centered_prod_var_le_one_and_wb26_04035_contraction` | B | A variance bound, and the matrix check for another copied 3 × 3 matrix. | As above, the link of the matrix to β = 0.4035 is not stated. |
|  | 936 | `s3_vs_s1_ricci_lsi_gap` | C | Values of n − 1, n and their ratio at n = 3 and 1, and ∫e^{−2γt} = 1/(2γ). | Curvature and first eigenvalue are definitions. No log-Sobolev inequality. |
| `SubGoal1WB33HeatKernelBreak` | 282 | `su2_hk_character_ratio_and_3plane_holder_domination` | B | e^{−3/(2β)} < tanh β, and Hölder’s inequality for three functions on a finite set. |  |
|  | 323 | `wb33_k4d_entropy_slash_and_hk_beats_ty_0440687` | C | Inequalities between rational numbers copied from a result file. | The name says that a threshold is beaten. The theorem says that 0.45419 is larger than 0.440687. |
|  | 366 | `exact_q3_and_double_cube_haargluing_exponent_identity` | C | Inequalities between powers, for example d² < dⁿ. | No Haar integral appears. |
| `SubGoal1WB37PureWilsonBreak` | 96 | `wb37_marginal_elimination_and_oh_min_soundness` | B | A minimum of valid upper bounds is a valid upper bound. |  |
|  | 228 | `wb37_pure_wilson_beats_tomboulis_yaffe_0440687` | C | 0.440686 < ½ log(1+√2) < 0.440687 < 0.4442, and other numerical inequalities between copied numbers. | **No mass gap at β = 0.4442 is stated or proved.** |
|  | 273 | `wb38_all_four_compact_simple_groups_zero_mc_mass_gap_ledger` | C | Inequalities between copied numbers. | No mass gap is stated or proved for any group. |
| `SubGoal1FaithfulSUNAndLiteralDobrushin` | 1122 | `faithfulSUNRealization` | A | SU(N), N ≥ 2, is a compact connected non-abelian group whose normalized trace has the required positivity. |  |
|  | 1409 | `dobrushin_neumann_exp_decay` | B | Powers of a finite-range matrix with row sums below 1 decay with distance. |  |
|  | 1516 | `dobrushin_matrix_to_hardened_crossover` | D | Repackages a covariance bound as the v2 crossover condition. | **Open:** `hDobrushinCov` at a coupling β₀ ≥ 3. It already is the decay. |
| `SubGoal1FaithfulClassicalGroups` | 990 | `mkFaithfulSORealization` | A | The same construction for SO(m), m ≥ 3, if the dimension of SO(m) matches the number attached to the label. | Used for SO(3), SO(2n+1) with n ≥ 2 and SO(2n) with n ≥ 4. |
|  | 889 | `so3_center_trivial` | A | The centre of SO(3) is trivial. |  |
|  | 1038 | `so_dobrushin_cluster_to_hardened_crossover` | D | Repackages an assumed decay. There are three specializations. | **Open:** `hDobrushin`, which is the conclusion. |
| `SubGoal1AutSOFunctorAndExceptionalF4` | 501 | `octNormSq_octMul` | A | The octonion norm is multiplicative. |  |
|  | 993 | `isClosed_F4Subgroup` | A | The automorphisms of the traceless Albert product form a closed subgroup of SO(26). It is non-abelian (`f4_nonAbelian`). | **Not proved:** that it is F₄, is connected, or has dimension 52. No realization for F₄ is built. The file’s own note says so about connectedness. |
|  | 1418 | `f4_lieDim` | C | The number attached to the label F₄ is 52. Likewise `f4_h_vee` and `f4_centerOrder`. | Holds by definition. Says nothing about the subgroup. |
| `SubGoal1LiteralStrongCouplingDobrushin` | 362 | `wilsonExpectation_single_link_cond` | A | The lattice expectation equals the average of its single-link conditional expectations. |  |
|  | 1189 | `single_link_dobrushin_tv_bound` | A | Changing one link changes the conditional law of another by at most 1 − e^{−4βk}, where k is the number of shared plaquettes. |  |
|  | 1888 | `literal_wilson_single_site_gibbs_contraction` | A | For 0 < β < ¼ log(18/17) ≈ 0.0143 and L ≥ 3, the influence matrix has row sums below 1, uniformly in the volume, and its powers decay with distance. | **It stops before decay of correlations of the lattice measure.** The docstring’s "mass gap m_lat" is the decay rate of matrix powers. |
| `SubGoal2LiteralHaarOSRP` | 524 | `half_lattice_time_reflection_and_three_way_action_split` | A | The Wilson action splits into two mirror-image parts and a crossing part. |  |
|  | 1869 | `literal_wilson_crossing_schur_kernel_os_rp` | A | **Reflection positivity of the lattice Wilson measure** for every β ≥ 0, every even time extent, and every bounded measurable positive-time observable, if the plaquette trace is positive definite. | A formalization of a known result (Osterwalder–Seiler 1978). |
|  | 2198 | `unitaryGroup_normalized_trace_is_pos_def` | A | The normalized trace of U(N) is positive definite in the required sense. |  |
| `SubGoal2LiteralTreeGaugeAndStrongCoupling` | 155 | `wilsonExpectation_lattice_translation_invariant` | A | The lattice expectation is translation invariant. |  |
|  | 549 | `wilsonExpectation_gauge_invariant_and_tree_link_reduction` | A | It is gauge invariant, and one chosen link can be set to 1. | One link, not a whole tree. There is no strong-coupling result here despite the file name. |
|  | 732 | `wilsonExpectation_boltzmann_bounds_and_cauchy_schwarz` | A | Basic bounds and the Cauchy–Schwarz inequality. |  |
| `SubGoal2LiteralSingleStepRGAndPeierls` | 494 | `hasDerivAt_wilsonExpectation` | A | The β-derivative of an expectation is a covariance with the plaquette sum. |  |
|  | 769 | `wilsonExpectation_coarse_eq_balaban` | A | Integrating out a subset of links gives an exact effective action for the others. It is gauge invariant (`balabanEffAction_gauge_invariant`). | It is exact integration over links, not Bałaban’s block averaging, and it comes with no estimates. |
|  | 1115 | `wilson_peierls_exponential_suppression` | A | Configurations with a large total action are exponentially unlikely. | In finite volume. The constant depends on the volume. |
| `SubGoal2LiteralBlockSpinAndContinuumBridge` | 545 | `coarseBlockSpin2_iterated_rg_tower_covariant` | A | A block-spin map that multiplies links along a line is gauge covariant, and coarse plaquettes are fine Wilson loops. | "Continuum bridge" is a₀/2ᵏ → 0. No measure is transported. |
| `SubGoal2LiteralBCHAndSymanzik` | 965 | `literal_plaqHolonomy_bch_remainder_bound` | A | For SU(2) links exp(a) with \|a\| ≤ r ≤ 1/4, the plaquette action differs from its quadratic part by at most 16r³. |  |
|  | 1822 | `plaqHolonomy_symanzik_a_sq_error` | A | For one SU(2) plaquette with an assumed expansion of its links, the rescaled action has an O(a²) error. | A classical statement about one plaquette, not about expectations. |
| `SubGoal2GeneralMatrixLieExpAndBCH` | 159 | `matrix_exp_skewHerm_traceless_mem_SU` | A | exp maps traceless skew-Hermitian matrices into SU(n). There is an SO(n) version. |  |
|  | 446 | `normed_algebra_exp_taylor_and_commutator_bch` | B | Taylor bounds for exponentials and commutators in a Banach algebra. |  |
| `SubGoal2LiteralS3LieChartAndGaussianLaplace` | 370 | `expSU2_plaqTrace_wilson_taylor_bound` | A | The normalized trace of exp(v) in SU(2) is 1 − \|v\|²/2 up to \|v\|⁴/24. |  |
|  | 439 | `su2_haar_jacobian_contraction` | B | (sin r/r)² < e^{−r²/3} on (0, π). | Not shown to be the Haar density in this chart. |
|  | 923 | `su2_3d_wilson_gaussian_saddle_instantiation` | B | On a small ball, replacing the SU(2) action by its quadratic part changes averages by a controlled factor. | One group element, not a lattice. |
| `SubGoal2LiteralMultiscaleInductiveTower` | 437 | `balaban_two_step_and_k_step_effective_action_semigroup` | A | Integrating out links in several steps equals one step. | Exact, with no estimates. |
|  | 524 | `balaban_all_scale_polymer_induction` | B | Bounds for real sequences that satisfy a given recursion. | The recursion is assumed. |
|  | 938 | `single_step_balaban_inductive_implies_hardened_clay` | D | A package of assumptions implies target v2. | **Proves nothing about Yang–Mills:** the conclusion is trivially satisfiable, and the package contains the gap (`hCluster`). |
| `SubGoal2LiteralBalabanMasterReduction` | 452 | `wilson_literal_os_rp_of_faithful` | A | Reflection positivity, specialized to the realizations above. |  |
|  | 664 | `wilson_literal_variance_pos_implies_orth` | A | The centred reflected two-point function is nonnegative. |  |
|  | 867 | `minimal_balaban_continuum_implies_hardened_clay_solution` | D | A package of assumptions implies target v2. | **Proves nothing about Yang–Mills:** the conclusion is trivially satisfiable, and the package contains the gap (`hCluster`). |
| `SubGoal2Bridge` | 255 | `wilsonAction4D_time_reflection_invariant_and_os_rp` | A | The Wilson action is invariant under time reflection. | The reflection positivity in the same statement is for a finite set, as in Theorem 25. |
|  | 496 | `subgoal_2_balaban_atomic_reduction` | D | A package of assumptions implies the v1 continuum data. | **Open:** all continuum estimates, including the gap (`hCluster_lat`). The functionals `S_lat` are not tied to the Wilson measure. The conclusion is trivially satisfiable. |
|  | 749 | `subgoal_2_chain_to_clay_solution` | D | The same, ending in target v1. | The conclusion is trivially satisfiable. |
| `SubGoal2CurvedHessian` | 159 | `sun_adjoint_max_eigenvalue_ratio_and_cosine_bound` | B | A bound on the eigenvalues of a traceless matrix in terms of their spread. |  |
|  | 410 | `sqrt_perturbation_and_single_plaquette_schur_lower_bound` | B | Elementary perturbation bounds, and a bound for an explicit 3 × 3 matrix. |  |
|  | 1428 | `curved_block_landau_all_g_positive_gap_certificate` | C | An explicit formula, `phiLowerBound`, is positive on a small interval. | **No theorem says that the formula bounds the Hessian.** The later script WB 29 reports an error in its derivation (a non-zero off-diagonal term). |
| `SubGoal2WB29IroncladHessian` | 93 | `color_separable_curved_lagrangian_lower_bound` | B | Young’s inequality with penalty terms on inner product spaces. | The needed operator bound is the hypothesis `hsep`. |
|  | 230 | `q4_shortest_path_average_and_face_rho_w_reduction` | C | Arithmetic with explicit fractions. |  |
|  | 298 | `wb29_analytic_beta_sf_collapse_brackets` | C | Arithmetic with numbers copied from a result file. |  |
| `SubGoal2WickBKAndBirkhoff` | 62 | `heat_kernel_strictly_dominates_wilson_defect_suppression` | B | 1 − cos θ < θ²/2 and consequences. |  |
|  | 123 | `birkhoff_hopf_projective_contraction_and_iterated_gap_monotone` | B | Properties of tanh(Δ/4). | The Birkhoff–Hopf theorem itself is not stated. |
|  | 228 | `thooft_sun_bk_scaling_invariance` | C | An algebraic identity. |  |
| `SubGoal2LiteralBlockLandauAndFaddeevPopov` | 449 | `q4_faddeev_popov_exact_spectral_bracket` | B | The Laplacian of the four-dimensional cube lies between 2 and 8 on mean-zero functions. |  |
|  | 872 | `q4_fp15_log_det_envelope` | B | Bounds on the determinant of a perturbed 15 × 15 matrix. | The perturbation is arbitrary. Its link to a gauge background is not shown. |
| `SubGoal2LiteralGaussianBlockIntegrationAndWick` | 191 | `multivariate_gaussian_schur_and_logdet` | B | A Gaussian integral with a linear source, for diagonal covariance. |  |
|  | 942 | `multivariate_gaussian_wick_2_and_4` | B | Second and fourth moments of such a Gaussian. |  |
|  | 1194 | `multivariate_gaussian_large_field_tail` | B | A tail bound for such a Gaussian. |  |
| `SubGoal2LiteralPolymerClusterExpansion` | 642 | `kotecky_preiss_classic_inductive_pinning` | B | Under the Kotecký–Preiss condition the polymer partition function is positive, with ratio bounds. A useful general result. | For real activities in an abstract finite polymer model. The condition is not checked for a gauge theory. |
|  | 739 | `polymer_logZ_extensive_bound_kp` | B | Under the same condition \|log Z\| ≤ ∑ a(X). |  |
| `SubGoal2CoupledBackgroundAndJacobian` | 232 | `newton_kantorovich_background_unique_and_local` | B | A contraction has one fixed point in a ball. | Decay of the Green’s function is assumed. |
|  | 541 | `diffeo_change_of_variables_and_block_log_jacobian` | B | The change of variables formula, and bounds on the logarithm of a product. |  |
| `SubGoal2CoupledBKDecouplingAndPerforatedDomain` | 135 | `finite_graph_mayer_connected_polymer_expansion` | B | ∏(1+f) expanded over subsets. |  |
|  | 497 | `perforated_submatrix_combes_thomas_exponential_decay` | B | Combes–Thomas decay for principal submatrices. | The bound on the tilted matrix is assumed. |
| `SubGoal2CoupledOneLoopAFAndContinuumS4` | 267 | `one_loop_gluon_ghost_det_running_and_af_envelope` | B | Arithmetic with b₀ and b₁, and bounds for a sequence with a given recursion. | No determinant is computed. The recursion is assumed. |
|  | 474 | `asymptotic_freedom_preserves_nonzero_continuum_s4_conn` | B | If numbers are close to −c·g² with a small error, then their limit is not zero. | The closeness is assumed. No four-point function is computed. |
| `known_defects/V2TargetTrivial` | 111 | `hardened_solution_trivial` | A | Target v2 is satisfiable for every label that has a realization, using constant observables. | A statement about the target, not about Yang–Mills. |
| `known_defects/V2TargetTrivialSUN` | 5 | `v2_target_SUN_is_trivial` | A | Hence it is satisfiable for every SU(N), N ≥ 2. | As above. |

## Hypotheses and targets known to fail

- **Target v2 is trivially satisfiable** for every SU(N). This is proved in [`clay_goal/known_defects/`](../clay_goal/known_defects/). Target v1 is weaker and has the same defect.
- **A uniform bound on exponentials of the smeared plaquette field cannot hold for SU(2).** A later draft of the reductions, not part of this repository, assumed one for all lattice spacings and all test functions. An argument on paper shows that it is false, because the square of a dimension-four field diverges at coinciding points. Any corrected target has to avoid this.
- **Decay at every coupling between 0 and 3 is expected to fail for SO(3).** The same draft asked for it. Simulations on an 8⁴ lattice show a jump near β = 2.5 for the action used here, consistent with the known first-order bulk transition. This is numerical evidence, not a proof. The v2 condition in this repository asks for decay at one coupling β₀ ≥ 3 only.

## How this was checked

- Every statement in the tables was read together with its hypotheses and the definitions it uses. No person has reviewed the tables or the proofs. Lean checks the proofs.
- All files were compiled with Lean 4.37.1 and `autoImplicit=false`. Only the two target files use `sorry`, twice each. The 30 theorems in `lean/` use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- Some docstrings and theorem names still claim more than the statement. Where they differ, this page is meant to be the correct description. Names were kept so that references still work.
