import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_17_NormalFaceExactBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_08A1_Sub24TwoWallClear4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The independently proved two-wall geometry matches the actual-sweep preclear specification. -/
theorem cdx24_twoWallPreclear_uncond : Cdx24TwoWallPreclear := by
  exact s32c_sub24_clear_twoWalls_bAbB_free

/-- Complete clearing, inner hits, and E/F packaging on the strengthened-input,
NoPar-output interface. This is not the literal frozen V3 leaf. -/
theorem cdx24_sub24_v3_closedLoc_noPar_uncond :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar :=
  cdx24_closedLoc_noPar_of_wallPreclear cdx24_twoWallPreclear_uncond

/-- The frozen V3 endpoint now has only the two remaining explicit repair premises. -/
theorem cdx24_sub24_v3_of_normalFaces_and_restore
    (hFace : Cdx24Stage1NormalFaceForce)
    (hRestore : Cdx24RestoreSeparatedCaps) :
    V0Sub2_4_Round1CapSeparation_V3 :=
  cdx24_sub24_v3_of_noPar_and_repairs cdx24_sub24_v3_closedLoc_noPar_uncond
    (cdx24_closedLocForce_iff_normalFaceForce.mpr hFace) hRestore

#print axioms cdx24_twoWallPreclear_uncond
#print axioms cdx24_sub24_v3_closedLoc_noPar_uncond
#print axioms cdx24_sub24_v3_of_normalFaces_and_restore
end Poincare4DModern.Core
