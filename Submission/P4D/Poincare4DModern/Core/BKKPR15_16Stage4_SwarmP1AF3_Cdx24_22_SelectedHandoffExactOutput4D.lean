import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_20_AdmissibleStepCBase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_21_TwoWallClosedLocSeal4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Once the exact-output repair has been established, the already closed NoPar driver
returns the original separated-cap bundle for every strengthened Stage-1 input. -/
theorem cdx24_sub24_v3_closedLoc_of_restore
    (hRestore : Cdx24RestoreSeparatedCaps) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z, hZcl, hZw, hZc, hBuild⟩ :=
    cdx24_sub24_v3_closedLoc_noPar_uncond η_fill Qv hLift hFull oc probe
  refine ⟨Z, hZcl, hZw, hZc, ?_⟩
  intro ε hε hεA S1 hClear F pair Z_slab hZscl hZsdisj hZsdisc
  obtain ⟨sep⟩ := hBuild hε hεA S1 hClear pair Z_slab hZscl hZsdisj hZsdisc
  exact hRestore η_fill Qv hLift hFull oc S1 sep

/-- Alternate untouched Pillar-1A endpoint through the originally supplied strengthened Stage-1
existence theorem. It does not assume universal closed-local-fill force. Both remaining
premises are explicit; in particular Sub2.5 continues to have its exact frozen V3 type. -/
theorem cdx24_hP1A_v3_of_restore_and_sub25
    (hRestore : Cdx24RestoreSeparatedCaps)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (cdx24_sub24_v3_closedLoc_of_restore hRestore) h25

#print axioms cdx24_sub24_v3_closedLoc_of_restore
#print axioms cdx24_hP1A_v3_of_restore_and_sub25
end Poincare4DModern.Core
