# Known defects of the target statements

The two files here show that the target in `../ClayMillenniumTargetHardened.lean` (v2, "hardened") can be satisfied without any Yang–Mills theory. They come from an audit made on 25 December 2026.

| File | What it proves |
|---|---|
| `V2TargetTrivial.lean` | `V2Trivial.hardened_solution_trivial`: for every label `G` that has a `FaithfulCompactSimpleLieRealization`, the type `HardenedClayYangMillsSolution G` is inhabited. |
| `V2TargetTrivialSUN.lean` | `v2_target_SUN_is_trivial`: hence it is inhabited for every SU(N) with N ≥ 2. |

Both compile without `sorry` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## How the construction works

- **The observables are free.** The field `obs k n f` may be any continuous gauge-invariant function on the lattice. The files take the constant `f₁(0)·…·f_n(0)`. The expectation of a constant is that constant, so the "limit of lattice expectations" holds for any measure.
- **The Hilbert space is not tied to the correlation functions.** The fields `(V, B, S, Ω_vec)` have no relation to `S_cont`. The files take a two-dimensional space on which the time step acts as 1 and e^{-1}. That gives a "mass gap" of 1.
- **The test functions of the short-distance condition are free.** `pair_test` is chosen so that the two-point function takes any wanted value.

## What this means

- A theorem of the form "X implies `HardenedClayYangMillsSolution G`" says nothing about Yang–Mills theory. This applies to `minimal_balaban_continuum_implies_hardened_clay_solution` and `single_step_balaban_inductive_implies_hardened_clay`.
- The older target v1 (`../ClayMillenniumTarget.lean`) is weaker still. v2 extends it, so the same data satisfy it.

## Further defects, found by reading the definitions

These were not turned into Lean files.

- **The group is not pinned.** In `FaithfulCompactSimpleLieRealization G`, `lieDim` and `dualCoxeter` are numbers required to equal the numbers attached to the label `G`. Nothing connects them to `Carrier`. A realization of the label E₈ could use SU(2) as its group.
- **The "UV" coupling is not weak for large N.** The v2 crossover condition asks for β ≥ 3, where the plaquette trace is normalized to 1 at the identity. For SU(N) the range β < N²/48 in four dimensions is already strong coupling (Shen–Zhu–Zhu, arXiv:2204.12737). It contains β = 3 for N ≥ 13.
- **The v1 crossover condition asks only for some β > 0**, so strong coupling is enough.

## How to check

From the repository root, `make clay` compiles the two targets, the other files in `clay_goal/` and the two files here, in the right order.
