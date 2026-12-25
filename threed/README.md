# Three-dimensional SU(2): box tests

**No mass gap is proved here.** The main criterion is due to others; see the credits in [`sector_tests.pdf`](sector_tests.pdf).

| Path | Content |
|---|---|
| `sector_tests.pdf`, `.tex` | 5-page draft: a box test that separates states by centre flux and by half shifts, so that a smaller box can be enough |
| `lean/YM3DOneBoxT.lean` | the known criterion for squares, cubes and rectangles, for countable spectra. Thresholds 0.111, 0.122, 0.1268 and 0.128 for box sides 2, 4, 8 and 16 |
| `lean/YM3DT2Flux.lean` | the test with flux sectors on rectangular boxes; the gain from half shifts. Imports the first file |
| `lean/YMOneColumnM.lean` | a monotonicity statement for one column of squares, in ladder form |
| `code/` | the test with tilted boxes, exact input for the Z2 gauge theory, simulation of SU(2) |

## Check

Lean (inside `lean/` of this repository, after `lake build`):

```bash
mkdir -p ../build3d
lake env lean -DautoImplicit=false -o ../build3d/YM3DOneBoxT.olean ../threed/lean/YM3DOneBoxT.lean
LEAN_PATH=$(lake env printenv LEAN_PATH):../build3d lean -DautoImplicit=false ../threed/lean/YM3DT2Flux.lean
lake env lean -DautoImplicit=false ../threed/lean/YMOneColumnM.lean
```

Code (Python with numpy, scipy and highspy):

```bash
cd threed/code
gcc -O3 -march=native -ffast-math tilt.c -o tilt -lm    # needed by chk.py
gcc -O3 -march=native -ffast-math tilt2.c -o tilt2 -lm  # SU(2) simulation
python chk.py                          # twists on tilted boxes against exact duality
python testz2.py 0.338659 gauge        # Z2 gauge theory at beta = 0.56: passes
python testz2.py 0.324407 gauge        # at beta = 0.58: fails
BMIN=2.2 python su2.py 2 t2.txt        # SU(2) with the stored simulation data (takes minutes)
```

The first number of `testz2.py` is the coupling of the dual Ising model. The test uses floating-point arithmetic and, for SU(2), statistical input. Both are stated in the draft.
