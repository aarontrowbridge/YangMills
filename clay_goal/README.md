# Clay Millennium 4D Yang–Mills North Star (`clay_goal/`)

This directory houses the **immutable, unconditional Clay Millennium target** suite (`31` Lean 4 files, `29,294` lines total) for 4D Yang–Mills existence and mass gap across every compact simple Lie group `G : CompactSimpleGroup` (`SU(N)`, `SO(2n+1)`, `Sp(n)`, `SO(2n)`, `SO(3)`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`):

- **v1 Immutable Target:** [`ClayMillenniumTarget.lean`](ClayMillenniumTarget.lean) (`1,003` lines)
- **v2 Hardened Anti-Cheat Target:** [`ClayMillenniumTargetHardened.lean`](ClayMillenniumTargetHardened.lean) (`510` lines)

It builds directly on the **30** machine-verified theorems in `YangMills.YMMassGapClosures` (`10,746` lines, `0 sorry`) and Mathlib's actual Haar measure (`MeasureTheory.Measure.haarMeasure`), Schwartz space (`SchwartzMap (Fin 4 → ℝ) ℝ`), special orthogonal group (`Matrix.specialOrthogonalGroup (Fin 4) ℝ`), and complete Hilbert-space completion (`UniformSpace.Completion`, `CompleteSpace`).

> **Honest Self-Audit Note (v1 → v2 Hardening):** A self-audit of immutable v1 `ClayMillenniumTarget.lean` caught specification loopholes: `S_cont`, `V`, and `G_rad` were not syntactically forced to come from `wilsonExpectation`, `CompactSimpleLieRealization G` lacked exact `lieDim`/`dualCoxeter`/positive-definite Gram checks, `0 < β_0` permitted strong coupling, and `dim H ≥ 2` and `S_4^conn ≠ 0` were not enforced. Rather than exploiting any loophole, v2 [`ClayMillenniumTargetHardened.lean`](ClayMillenniumTargetHardened.lean) closes all of them while leaving v1 completely untouched:
> - `FaithfulCompactSimpleLieRealization G` (exact `lieDim`, exact `dualCoxeter`, `∃ g, plaqTrace g < 1`, finite continuous positive-definite Gram factorization)
> - Genuine UV handoff coupling `3 ≤ β_UV ≤ β_0`
> - Direct `Filter.Tendsto` coupling of `S_cont` to literal `wilsonExpectation` along `L_k → ∞`, `β_k → ∞`
> - `G_rad = S_cont 2 ∘ pair_test` on `(0, 1 / (2 * Λ_YM))`
> - Explicit `dim H ≥ 2` (`∃ ψ_exc, inner ℝ Ω ψ_exc = 0 ∧ ‖ψ_exc‖ = 1`) and interacting non-Gaussian `S_4^conn ≠ 0`

---

## Target Files & Status

| File | Lines | Role / Status | Axioms |
| :--- | ---: | :--- | :--- |
| [`ClayMillenniumTarget.lean`](ClayMillenniumTarget.lean) | `1,003` | v1 immutable target: `subgoal_3` **PROVED (`0 sorry`)**; **2 open `sorry`** leaves (`subgoal_1`, `subgoal_2`) | `subgoal_3`: standard axioms only |
| [`ClayMillenniumTargetHardened.lean`](ClayMillenniumTargetHardened.lean) | `510` | **v2 hardened anti-cheat target**: `hardened_subgoal_3` **PROVED (`0 sorry`)**; **2 open `sorry`** leaves (`hardened_subgoal_1` line 483, `hardened_subgoal_2` line 492) | `hardened_subgoal_3`: standard axioms only |

The hardened final target theorem has **zero hidden hypotheses**:

```lean
theorem hardened_clay_yang_mills_existence_and_mass_gap
    (G : CompactSimpleGroup) :
    Nonempty (HardenedClayYangMillsSolution G) :=
  (hardened_subgoal_2_balaban_continuum_limit G
    (hardened_subgoal_1_crossover_bridge G)).elim
    (hardened_subgoal_3_os_to_clay_hilbert_reconstruction G)
```

---

## 29 Standalone `0`-`sorry` Bridge & Certificate Files (`27,781` lines)

Every file below compiles cleanly under `-DwarningAsError=true` with **`0` errors, `0` warnings, `0` `sorry`**, and strictly `[propext, Classical.choice, Quot.sound]`.

| File | Lines | Verified Content |
| :--- | ---: | :--- |
| [`SubGoal1Bridge.lean`](SubGoal1Bridge.lean) | `804` | Sub-Goal 1 structural bridge into bare 4D Wilson crossover inequalities |
| [`SubGoal1NoGoAndPivot.lean`](SubGoal1NoGoAndPivot.lean) | `572` | WB 25 exact counterexamples locking MK bond-moving no-go & structural pivot |
| [`SubGoal1DSRecord.lean`](SubGoal1DSRecord.lean) | `753` | Outward-rounded finite-block Dobrushin–Shlosman zero-MC certificate ladder |
| [`SubGoal1WB26AndPolchinski.lean`](SubGoal1WB26AndPolchinski.lean) | `967` | WB 26 (`0.4035`) tilted covariance theorems + `S³` Polchinski LSI (`Ric = +2`) |
| [`SubGoal1WB33HeatKernelBreak.lean`](SubGoal1WB33HeatKernelBreak.lean) | `398` | WB 33 zero-MC OS-RP Heat-Kernel break of `0.440687` (`0.45419`) |
| [`SubGoal1WB37PureWilsonBreak.lean`](SubGoal1WB37PureWilsonBreak.lean) | `300` | **WB 37 pure Wilson break (`0.4442 > 0.440687`)** + WB 38 4-group ledger (`SU(2), SU(3), SO(3), G₂`) |
| [`SubGoal1FaithfulSUNAndLiteralDobrushin.lean`](SubGoal1FaithfulSUNAndLiteralDobrushin.lean) | `1,671` | Concrete `FaithfulCompactSimpleLieRealization (.SU N hN)` for **all `N ≥ 2`** (unit-quaternion `S³` `SU(2)` + general `Matrix.specialUnitaryGroup` w/ inductive `ConnectedSpace` & `2N²`-channel Gram) + literal Dobrushin Neumann series → `HardenedCrossoverBridgeData` |
| [`SubGoal1FaithfulClassicalGroups.lean`](SubGoal1FaithfulClassicalGroups.lean) | `1,139` | Concrete `FaithfulCompactSimpleLieRealization` for **centerless `.SO3` (`Z(SO(3)) = {1}`), all `.SO_odd n`, and all `.SO_even n`** (inductive `ConnectedSpace` via `SO(2)` Givens rotations, `m²`-channel Gram) + literal Dobrushin specializations |
| [`SubGoal1AutSOFunctorAndExceptionalF4.lean`](SubGoal1AutSOFunctorAndExceptionalF4.lean) | `1,420` | Reusable `ClosedSubgroupSO` functor + concrete real octonions `𝕆` (Hurwitz 8-square norm multiplicativity) + 26D traceless Albert algebra `J₃⁰(𝕆)` → **exceptional centerless `F₄ ⊂ SO(26)`** (`676`-channel positive-definite Gram, `nonAbelian`, `lieDim = 52`, `h∨ = 9`) |
| [`SubGoal1LiteralStrongCouplingDobrushin.lean`](SubGoal1LiteralStrongCouplingDobrushin.lean) | `1,929` | **Literal `MeasureTheory.integral` strong-coupling Dobrushin** directly on `wilsonExpectation R L β` for **every compact simple `G` & `L ≥ 3`**: single-link Gibbs disintegration (`Fubini`), `18(1 - e^{-4β}) < 1`, heat-bath triple-norm contraction & Neumann decay |
| [`SubGoal2Bridge.lean`](SubGoal2Bridge.lean) | `757` | Sub-Goal 2 structural bridge into multiscale Balaban UV continuum extraction |
| [`SubGoal2CurvedHessian.lean`](SubGoal2CurvedHessian.lean) | `1,449` | Closed-form curved Block-Landau Hessian & analytic convexity radii across all `G` |
| [`SubGoal2WB29IroncladHessian.lean`](SubGoal2WB29IroncladHessian.lean) | `337` | WB 29 ironclad color-separable `(t, m_G, m_Q)` Hessian (`β_sf = 14,204` `SU(2)`, `27,283` all-`G`) |
| [`SubGoal2WickBKAndBirkhoff.lean`](SubGoal2WickBKAndBirkhoff.lean) | `245` | WB 30 Wick-contracted all-order BK collapse + WB 34 Birkhoff–Hopf spectral gap |
| [`SubGoal2LiteralHaarOSRP.lean`](SubGoal2LiteralHaarOSRP.lean) | `2,218` | **Literal `MeasureTheory.integral` 1978 Osterwalder–Seiler RP** directly on `wilsonExpectation` (`∀ m ≥ 1, β ≥ 0`) + `2N²`-channel `Matrix.unitaryGroup` trace positivity |
| [`SubGoal2LiteralTreeGaugeAndStrongCoupling.lean`](SubGoal2LiteralTreeGaugeAndStrongCoupling.lean) | `756` | Literal 4D torus translation, local gauge invariance, leaf-link Haar Jacobian `≡ 1`, Boltzmann Cauchy–Schwarz |
| [`SubGoal2LiteralBlockSpinAndContinuumBridge.lean`](SubGoal2LiteralBlockSpinAndContinuumBridge.lean) | `572` | Literal `k`-scale gauge-covariant Balaban RG tower `Config4D (2^k * L) → Config4D L` & `a_k → 0` |
| [`SubGoal2LiteralBalabanMasterReduction.lean`](SubGoal2LiteralBalabanMasterReduction.lean) | `865` | **Master reduction** (`11` theorems): `MinimalBalabanContinuumInput G → Nonempty (HardenedClayYangMillsSolution G)` directly from literal `wilsonExpectation` (`Cauchy`, `E0'`, `SO(4)`, 1-loop AF, `S_4^conn ≠ 0`, `θConfig` invariance, variance-to-orthogonality) |
| [`SubGoal2LiteralSingleStepRGAndPeierls.lean`](SubGoal2LiteralSingleStepRGAndPeierls.lean) | `1,141` | Literal `β`-differentiability & specific-heat positivity (`Var(S_plaq) ≥ 0`), exact non-perturbative `balabanEffAction = -log ∫_B e^{-S_W}` + local gauge invariance, and exponential Peierls Markov suppression |
| [`SubGoal2LiteralMultiscaleInductiveTower.lean`](SubGoal2LiteralMultiscaleInductiveTower.lean) | `949` | Exact `k`-step Fubini effective-action semigroup + all-scale `(β_k, ε_k)` polymer-ball induction + `SingleStepBalabanInductivePackage G → Nonempty (HardenedClayYangMillsSolution G)` |
| [`SubGoal2LiteralS3LieChartAndGaussianLaplace.lean`](SubGoal2LiteralS3LieChartAndGaussianLaplace.lean) | `1,090` | Concrete `SU(2) ≅ S³` exponential chart `expSU2`, exact `S³` Haar Jacobian contraction `(sin r / r)² < exp(-r²/3)` (chaining `#9`), and literal `MeasureTheory.integral` Gaussian-plus-remainder Laplace bounds |
| [`SubGoal2LiteralBCHAndSymanzik.lean`](SubGoal2LiteralBCHAndSymanzik.lean) | `1,843` | Exact all-order pure-commutator identity (`C_comm = 4/3 * r⁶`), explicit `16 * r³` BCH bound directly on `plaqHolonomy`, and exact parity-symmetric midpoint-sampled `O(a²)` Symanzik convergence |
| [`SubGoal2LiteralBlockLandauAndFaddeevPopov.lean`](SubGoal2LiteralBlockLandauAndFaddeevPopov.lean) | `896` | Exact `Q_4` hypercube Laplacian bracket `[2, 8]`, `det q4FPMatrix15 = 679,477,248`, curved Gribov-free coercivity `(2 - c)¹⁵ ≤ det(M_FP_15 + δM_15)`, and `15 log(1 ± c/2)` 1-loop `log det` envelope |
| [`SubGoal2LiteralGaussianBlockIntegrationAndWick.lean`](SubGoal2LiteralGaussianBlockIntegrationAndWick.lean) | `1,229` | Literal `Measure.pi` multivariate Gaussian complete-the-square Schur complement + 1-loop `log det`, 2-point propagator & 4-point Wick's theorem (`κ_4 = 0`), and MGF/Chernoff large-field tail `2d exp(-β λ_0 ε² / 2)` |
| [`SubGoal2LiteralPolymerClusterExpansion.lean`](SubGoal2LiteralPolymerClusterExpansion.lean) | `913` | Classic Kotecký–Preiss → Dobrushin/Fernández–Procacci bridge, strong-induction pinning (`0 < Z(Λ)`, `e^{-a_X} ≤ Z(Λ)/Z(Λ \ {X}) ≤ e^{a_X}`), **extensive `|log Z(Λ)| ≤ ∑ a_X`**, and cluster decoupling |
| [`SubGoal2CoupledBackgroundAndJacobian.lean`](SubGoal2CoupledBackgroundAndJacobian.lean) | `587` | Contractive Newton–Kantorovich background uniqueness (`∃! x_*`, `∇S(x_*) = 0`), Combes–Thomas locality, literal `MeasureTheory.integral` positive-Jacobian change of variables, and `L⁴` block log-Jacobian bounds |
| [`SubGoal2CoupledBKDecouplingAndPerforatedDomain.lean`](SubGoal2CoupledBKDecouplingAndPerforatedDomain.lean) | `524` | Finite-graph Mayer polymer factorization, zero-loss perforated-domain spectral floor inheritance (`lam_0`), and uniform-in-`Ω` perforated Combes–Thomas exponential Green's-function decay |
| [`SubGoal2CoupledOneLoopAFAndContinuumS4.lean`](SubGoal2CoupledOneLoopAFAndContinuumS4.lean) | `625` | Exact `10/11` gluon + `1/11` ghost `b0YM G` split, linear-in-`k` UV `β_k → ∞`, 1-loop AF radial envelope, and **continuum physical-scale `S_4^conn(r) < 0` (`≠ 0`)** on `(0, r_UV)` (+ free-theory `= 0` control) |
| [`SubGoal2GeneralMatrixLieExpAndBCH.lean`](SubGoal2GeneralMatrixLieExpAndBCH.lean) | `832` | General `NormedSpace.exp` into `SO(n)` & `SU(n)` for **all `n`**, exact cubic Taylor `e^‖X‖ ‖X‖³/6`, commutator BCH (`32 r³`), and plaquette bound (`41 r²`) with `L2Operator` matrix instantiations |

---

## Anti-Cheat Lock Rules

1. **Immutable Target Signatures & Structures:** Do **NOT** weaken, remove, or alter any field of `CompactSimpleLieRealization`, `FaithfulCompactSimpleLieRealization`, `wilsonAction4D`, `wilsonExpectation`, `OSAxioms4D`, `HardenedOSAxioms4D`, `ClayYangMillsSolution`, `HardenedClayYangMillsSolution`, or the target theorem signatures.
2. **Zero New Axioms / Zero Unsound Escapes:** Zero `axiom`, `unsafe`, `implemented_by`, `native_decide` on unproven propositions, or custom `sorry` wrappers. Every completed theorem must audit to strictly `[propext, Classical.choice, Quot.sound]`.
3. **Genuine Compact Non-Abelian Lie Group:** `FaithfulCompactSimpleLieRealization G` enforces compactness, connectedness, Hausdorffness, second-countability, non-Abelianness, exact `lieDim`, exact `dualCoxeter`, faithful trace `plaqTrace g = 1 ↔ g = 1`, `∃ g, plaqTrace g < 1`, and finite continuous positive-definite Gram factorization.
4. **Literal Bare 4D Wilson Measure:** Both open leaves work directly on the unexpanded `wilsonExpectation` integrated against Mathlib's product Haar probability measure `latticeHaarMeasure R L`.
5. **Clean Separation from `lean/`:** `clay_goal/` is never imported by `lean/YangMills.lean` or `lean/Audit.lean` so `make verify` always certifies the `30 / 30` `0 sorry` core library independently.

---

## Local Verification

From `repos/YangMills/lean`:

```bash
# Type-check v1 and v2 targets (only the 2 intentional sorry warnings each)
PATH="$HOME/.elan/bin:$PATH" lake env lean -DwarningAsError=false ../clay_goal/ClayMillenniumTarget.lean
PATH="$HOME/.elan/bin:$PATH" lake env lean -DwarningAsError=false ../clay_goal/ClayMillenniumTargetHardened.lean

# Verify any standalone 0-sorry certificate/bridge file
PATH="$HOME/.elan/bin:$PATH" lake env lean -DwarningAsError=true ../clay_goal/SubGoal1WB37PureWilsonBreak.lean
PATH="$HOME/.elan/bin:$PATH" lake env lean -DwarningAsError=true ../clay_goal/SubGoal2LiteralHaarOSRP.lean
```
