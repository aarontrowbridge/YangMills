# `clay_goal/`: target statements and supporting Lean files

**The Yang–Mills mass gap problem is not solved here, and the target statements in this folder do not capture it.** Read the next section before using anything that ends in one of the targets.

## Known defects of the targets

There are two target files. Each defines a structure that was meant to express "a four-dimensional Yang–Mills theory with a mass gap exists". Both are too weak.

| Target | Defect | Status |
|---|---|---|
| `HardenedClayYangMillsSolution` (v2) | Satisfiable with constant observables and a two-dimensional space, without any Yang–Mills input | proved in Lean for every SU(N), N ≥ 2: [`known_defects/`](known_defects/) |
| `ClayYangMillsSolution` (v1) | Contains no link to the lattice measure at all. v2 extends it, so it has the same defect | follows from the v2 result for SU(N) |
| Both | The structure that should fix the gauge group does not: the dimension and dual Coxeter number are free numbers, not computed from the group | read from the definitions |
| Crossover condition of v1 | Asks for decay at some β > 0 only. Known strong-coupling theorems, not proved here, cover that | read from the definition |
| Crossover condition of v2 | Asks for β ≥ 3, which is still strong coupling for SU(N) with N ≥ 13 | read from the definition, with the range from arXiv:2204.12737 |

Consequences:

- **Every reduction of the form "input implies `HardenedClayYangMillsSolution`" proves nothing about Yang–Mills theory.** This covers the "master reduction" and the "single-step package" below. In addition, their inputs contain the mass gap itself as a hypothesis (field `hCluster`).
- `subgoal_1`, `subgoal_2` and their v2 versions are open (`sorry`). Closing them for the current targets would not solve the problem.

The statements in the target files have been left unchanged, with a warning at the top, so that references still work.

## Files

What each main theorem states, with its class and line number, is in [`../docs/WHAT_IS_PROVED.md`](../docs/WHAT_IS_PROVED.md). The short version:

**Definitions and targets**

| File | Content |
|---|---|
| `ClayMillenniumTarget.lean` | The periodic lattice, the Wilson action, the product Haar measure and `wilsonExpectation`. Gauge invariance and positivity of the partition function are proved. Target v1. Two `sorry` |
| `ClayMillenniumTargetHardened.lean` | Target v2. Two `sorry` |
| `known_defects/` | Proof that target v2 is trivially satisfiable |

**Real statements about the finite lattice measure or about SU(N) and SO(N)**

| File | Content |
|---|---|
| `SubGoal2LiteralHaarOSRP.lean` | Reflection positivity of the lattice Wilson measure for every β ≥ 0 (Osterwalder–Seiler) |
| `SubGoal1LiteralStrongCouplingDobrushin.lean` | Single-link Dobrushin estimate for 0 < β < ¼ log(18/17) ≈ 0.0143, uniform in the volume. **It stops before decay of correlations** |
| `SubGoal2LiteralTreeGaugeAndStrongCoupling.lean` | Translation and gauge invariance, removal of one link by gauge fixing, basic bounds |
| `SubGoal2LiteralSingleStepRGAndPeierls.lean` | β-derivatives as covariances, exact integration over a subset of links, a finite-volume bound on configurations with large action |
| `SubGoal2LiteralMultiscaleInductiveTower.lean`, first part | Integrating out links in several steps equals one step. The later reduction is affected by the defects above |
| `SubGoal2LiteralBlockSpinAndContinuumBridge.lean` | A block-spin map and its gauge covariance |
| `SubGoal2LiteralBCHAndSymanzik.lean` | Explicit small-field expansion of the SU(2) plaquette |
| `SubGoal2GeneralMatrixLieExpAndBCH.lean` | exp maps skew matrices into SO(n) and SU(n), with Taylor bounds |
| `SubGoal1FaithfulSUNAndLiteralDobrushin.lean`, first part | SU(N) is a compact connected group with the required trace properties. The second part assumes the decay it concludes |
| `SubGoal1FaithfulClassicalGroups.lean`, first part | The same for SO(m), m ≥ 3. The second part assumes the decay it concludes |
| `SubGoal1AutSOFunctorAndExceptionalF4.lean` | Octonions and a closed automorphism group in SO(26). **That it is F₄, or connected, is not proved**, so there is no realization for F₄ |

There is no realization for Sp(n), G₂, F₄, E₆, E₇ or E₈. Statements "for every G" in these files mean "for every realization that someone supplies".

**True lemmas whose link to Yang–Mills is only in the name**

`SubGoal1DSRecord`, `SubGoal1NoGoAndPivot`, `SubGoal1WB26AndPolchinski`, `SubGoal2CoupledBackgroundAndJacobian`, `SubGoal2CoupledBKDecouplingAndPerforatedDomain`, `SubGoal2CoupledOneLoopAFAndContinuumS4`, `SubGoal2LiteralBlockLandauAndFaddeevPopov`, `SubGoal2LiteralGaussianBlockIntegrationAndWick`, `SubGoal2LiteralPolymerClusterExpansion`, `SubGoal2LiteralS3LieChartAndGaussianLaplace`, `SubGoal2WickBKAndBirkhoff`, `SubGoal2WB29IroncladHessian`

**Arithmetic on numbers copied from result files**

`SubGoal1WB33HeatKernelBreak`, `SubGoal1WB37PureWilsonBreak`, and the last part of `SubGoal2CurvedHessian`

**Reductions that assume what they conclude, or end in a defective target**

`SubGoal1Bridge`, `SubGoal2Bridge`, `SubGoal2LiteralBalabanMasterReduction`, and the last part of `SubGoal2LiteralMultiscaleInductiveTower`

## How to check

From the repository root:

```bash
make lean    # the library in lean/
make clay    # everything in this folder, in dependency order (slow)
```

`make clay` fails if any file other than the two targets uses `sorry`. The continuous-integration workflow does not run it.

## Conventions

1. Do not change the statements in the two target files. A corrected target should be a new file.
2. No `axiom`, no `native_decide`, no `sorry` outside the two target files.
3. Nothing in `lean/` imports this folder.
4. Before proving a hypothesis, try to refute it. Before proving that something implies a target, check that the target is not already true for trivial reasons.
