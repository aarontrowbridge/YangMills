import V2TargetTrivial
import SubGoal1FaithfulSUNAndLiteralDobrushin
open YMMassGapClosures ClayMillenniumTargetHardened
/-- The hardened v2 target holds for every SU(N), with no `sorry` and no Yang–Mills input. -/
theorem v2_target_SUN_is_trivial (N : ℕ) (hN : 2 ≤ N) :
    Nonempty (HardenedClayYangMillsSolution (.SU N hN)) :=
  V2Trivial.hardened_solution_trivial _
    (SubGoal1FaithfulSUNAndLiteralDobrushin.faithfulSUNRealization N hN)
#print axioms v2_target_SUN_is_trivial
