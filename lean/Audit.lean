import YangMills

/-!
Axiom audit for `YangMills`: run `lake env lean Audit.lean`.
Expected output for all 4 theorems: strictly standard Lean/Mathlib axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx`.
-/

open YMMassGapClosures

#print axioms egz_l1_dobrushin_volume_independent_contraction
#print axioms tomboulis_so3_z2_exact_factorization_and_thooft_cocycle
#print axioms herglotz_u2_zero_dim2_sign_flip_and_conformal_window_boundary
#print axioms rg_dobrushin_handoff_implies_continuum_mass_gap
