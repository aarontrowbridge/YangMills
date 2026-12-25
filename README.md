# YangMills

An exploratory project around the Yang–Mills mass gap: Lean 4 files and Python scripts on lattice Yang–Mills theory in four and three dimensions.

**The mass gap problem is not solved here, and nothing in this repository is peer reviewed.** The project tries out ideas, records what each of them gives, and says where it stops.

Author: Aaron Trowbridge (independent researcher, Brooklyn, NY). Much of the content was produced with AI systems; see the [AI note](#ai-note).

## What is proved

"Proved" means that Lean accepts the proof of the statement as written. [`docs/WHAT_IS_PROVED.md`](docs/WHAT_IS_PROVED.md) says in plain words what each main theorem states, what it assumes, and where its name claims more.

About the Wilson measure on a finite periodic four-dimensional lattice:

- **Reflection positivity** for every β ≥ 0 and every even time extent, for SU(N) and for SO(N) with N = 3, 5 or N ≥ 7. This formalizes a known result (Osterwalder–Seiler 1978).
- **A single-link Dobrushin estimate at very strong coupling**, 0 < β < ¼ log(18/17) ≈ 0.0143, uniform in the volume. The file stops before decay of correlations.
- Gauge and translation invariance, exact integration over a subset of links, β-derivatives as covariances, and a gauge-covariant block-spin map.
- An explicit small-field expansion of the SU(2) plaquette.

General lemmas that may be useful elsewhere:

- a Kotecký–Preiss bound for finite polymer models
- Combes–Thomas decay for finite matrices
- transfer of a spectral gap to the Osterwalder–Schrader quotient space

**No theorem here gives a mass gap, an area law or decay of correlations of the Wilson measure, at any coupling.** The 30 theorems in `lean/` do not mention that measure. They are 24 general lemmas, 3 pieces of arithmetic and 3 conditional reductions whose open hypotheses include the mass gap itself.

## What is computed

The scripts in `numerics/` are called "wall-breakers" (WB) and numbered. The main numbers are values of β up to which a computed quantity stays below a threshold. For SU(2), β = 4/g².

| Quantity | Value of β | Script |
|---|---|---|
| SU(2), Wilson action, block contraction factor below 1 | 0.4442 | WB 37 |
| SU(2), heat-kernel action, same method | 0.5884 (0.5475 with a four-dimensional block) | WB 39, 41 |
| SU(2), heat-kernel action, polymer expansion | 0.4542, then 0.5010 | WB 33, 35 |
| SU(3), polymer expansion, Wilson / heat-kernel (β = 6/g²) | 0.3494 / 1.0397 | WB 38 |
| SO(3), same (β = 3/(2g²)) | 0.1221 / 0.3522 | WB 38 |
| G₂, same (β = 14/g²) | 0.2704 / 1.3582 | WB 38 |

**Status of all of them: computed, not independently verified.** In detail:

- The arithmetic is double precision with outward rounding. The rounding assumes that the library functions exp, log and tanh are accurate to two units in the last place.
- Each number depends on inequalities that are sketched in the docstring of its script. This repository has no written proof and no Lean proof of them. Some were tested on random samples, which is a test and not a proof.
- The step from "the computed factor is below 1" to a mass gap is not written out.
- The Lean files that quote these numbers only prove inequalities between copied decimals, such as 0.440687 < 0.4442.
- The margin is small. In WB 37 the factor at β = 0.4442 is 0.9982. With the coarser grid that the same script uses for its plot, it is 1.0034 at β = 0.444.

Other scripts are Monte Carlo studies on small lattices or test calculations. They are exploratory.

A few text fields in `results/`, some docstrings, and the titles of four figures (WB 28, 37, 38, 39) were reworded on 25 December 2026. No number was changed and no script was rerun. File names, some field names and many figures still use the old vocabulary ("smash", "certified", "rigorous").

## Three-dimensional results

The folder [`threed/`](threed/) is about SU(2) in three dimensions. **No mass gap is proved there either.**

- **Known, by others:** if one combination of partition functions on one box is small enough, there is a gap in all larger volumes. For three-dimensional SU(2) this is due to [Sussman and Alpöge](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment), who also draw conclusions for the continuum. [Francescato](https://hexagonmath.org/abs/2612.00919) verified the condition by computer for 0 ≤ β ≤ 1.80, and [Rémondière](https://doi.org/10.5281/zenodo.24287758) has a related criterion. All of this is recent and unrefereed. We found the same reduction later and independently.
- **Ours:** Lean proofs of the criterion for countable spectra ([`YM3DOneBoxT.lean`](threed/lean/YM3DOneBoxT.lean)), and a test that separates the states by centre flux and by half shifts, so that a smaller box can be enough ([draft, 5 pages](threed/sector_tests.pdf)). On exact data for the Z₂ gauge theory it works at a defect of 0.53, where the direct test needs 0.111. For SU(2) it was tried on one coarse lattice with simulated input. We did not find such a test elsewhere, but the search was short.
- **Open for everybody:** that the box number is small in the continuum. This is where confinement enters.

## Limits, and what did not work out

1. **The target statements are too weak.** `clay_goal/` contains two structures meant to express "a Yang–Mills theory with a mass gap exists". The second can be satisfied for every SU(N) with constant observables and a two-dimensional space. The proof is in [`clay_goal/known_defects/`](clay_goal/known_defects/).
2. **The "master reductions" prove nothing about Yang–Mills theory.** They end in one of these targets, and their inputs contain the mass gap as a hypothesis.
3. **The value 0.4442 is not a barrier broken.** It is a computed number, not a theorem. The number ½ log(1+√2) is the self-dual point of Z₂ gauge theory and not a known obstacle for SU(2). The computed value exceeds it by 0.8 percent. Others report larger ranges for SU(2), up to about 0.81. The scaling region starts near β = 2.2.
4. **The numbers for SU(2), SU(3), SO(3) and G₂ are not proofs of mass gaps.** They are the computed numbers above.
5. **The "pincer" does not work.** The idea was to close the gap in β from both sides. Its upper end, 2.29 or 2.08, comes from a chessboard estimate. That estimate says that large plaquette defects are rare. It does not imply a mass gap: by the scripts' own numbers, U(1) satisfies it for β above about 2.3, where the theory has no gap. Closing the pincer would therefore not have proved a gap, and the "overlap" for SU(3) does not either. The value 2.29 also uses a counting constant of 20 that is not derived. With the constant that the scripts justify for any connected set, 50.3, it is 2.91.
6. **Not every compact simple group is covered.** The Lean files construct the required group data only for SU(N) and for SO(N) with N = 3, 5 or N ≥ 7. For F₄ they construct a closed subgroup of SO(26), without proving that it is connected or that it is F₄.
7. **One bound is known to have a faulty derivation.** WB 29 reports an error in the Hessian bound of WB 18. `SubGoal2CurvedHessian.lean` still uses the WB 18 formula.

## Relation to work by others

This summary comes from a literature check on 25 December 2026. Statements were read, proofs were not checked. Most items from autumn 2026 are unrefereed.

**Strong coupling.** A mass gap at small β for every compact group has been known since Osterwalder and Seiler (Ann. Phys. 110, 440, 1978).

- Explicit ranges that are uniform in N: Shen, Zhu and Zhu, [arXiv:2204.12737](https://arxiv.org/abs/2204.12737).
- Area law: Cao, Nissim and Sheffield, [arXiv:2505.16585](https://arxiv.org/abs/2505.16585) and [arXiv:2509.04688](https://arxiv.org/abs/2509.04688).
- Mass gap for U(N): Nissim, [arXiv:2510.22788](https://arxiv.org/abs/2510.22788).
- Largest explicit ranges found, all unrefereed: β = 0.81379 for SU(2) ([Zenodo 25434121](https://zenodo.org/records/25434121)); for SU(3), 0.77 ([Zenodo 23895262](https://zenodo.org/records/23895262)) and 0.90 ([lucabrbi/mass-gap-experiment](https://github.com/lucabrbi/mass-gap-experiment)).

The values computed here for the Wilson action are smaller.

**Lean.** [rn9801/strong-coupling-lattice-yang-mills](https://github.com/rn9801/strong-coupling-lattice-yang-mills) (August 2026) covers every compact second-countable group: decay of correlations in infinite volume, area law and reflection positivity. [mrdouglasny/lgt](https://github.com/mrdouglasny/lgt) and [latticedefect/ym_gap](https://github.com/latticedefect/ym_gap) prove strong-coupling decay for classes of matrix groups. The strong-coupling files here prove less.

**The continuum.** An expert panel judged in November 2026 that a Lean development by OpenAI proves the existence of a four-dimensional theory as a scaling limit of the lattice theory, for every simple compact group. The panel also said that the construction gives no evidence for or against a mass gap ([assessment and code](https://github.com/yang-mills-group/YM)). The literature check found no accepted proof of the four-dimensional mass gap.

**Migdal–Kadanoff arguments.** Some files here use ideas from Tomboulis, [arXiv:0707.2179](https://arxiv.org/abs/0707.2179). That proof is not accepted; Ito and Seiler, [arXiv:0711.4930](https://arxiv.org/abs/0711.4930), point out an unproved inequality.

## How to build and check

You need [elan](https://github.com/leanprover/elan) for Lean, and Python 3 for the file checks.

```bash
cd lean && lake exe cache get && cd ..   # fetch compiled Mathlib
make verify                              # file checks, Lean library, axioms
make clay                                # compile clay_goal/, after 'make verify'
```

- `make verify` checks that scripts and result files parse and that `lean/` compiles with the standard axioms only. The CI workflow runs the same checks.
- `make clay` compiles the files in `clay_goal/`. Only the two target files use `sorry`. CI does not run it.
- **Neither command tests whether a numerical result is right.**
- To rerun a script, use for example `python3 numerics/ym_probe1_reflection_coupling_gauge_orbits.py`. It needs NumPy and Matplotlib, and it overwrites its files in `results/` and `figures/`.

## Layout

| Path | Content |
|---|---|
| `docs/WHAT_IS_PROVED.md` | Plain description of the Lean theorems |
| `lean/` | 30 theorems, no `sorry` |
| `clay_goal/` | Lattice definitions, target statements, supporting files |
| `clay_goal/known_defects/` | Proof that the second target is trivially satisfiable |
| `threed/` | Three-dimensional SU(2): draft, Lean files, code |
| `numerics/`, `results/`, `figures/` | Scripts, their JSON output and their plots |

Related repositories by the same author: [CausalSpectralClosures](https://github.com/aarontrowbridge/CausalSpectralClosures), [ImpurityComplexity](https://github.com/aarontrowbridge/ImpurityComplexity), [QuantumGravity](https://github.com/aarontrowbridge/QuantumGravity).

## AI note

Most derivations, Lean files, scripts and drafts were produced with Gemini 4 Neon in Antigravity. Claude carried out the audit of 25 December 2026, and wrote this page and `docs/WHAT_IS_PROVED.md`. Lean checks the proofs, but it does not check that a statement means what its name says. Where a result is described as checked, one AI system usually checked another. No outside expert has reviewed this work.

## Citation and licence

See [`CITATION.cff`](CITATION.cff). The licence is PolyForm Noncommercial 1.0.0 ([`LICENSE`](LICENSE)): free for academic, educational and other noncommercial use. Commercial use needs a separate licence.
