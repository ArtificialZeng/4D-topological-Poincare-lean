import Submission.P4D.Port436
import Submission.P4D.OriginalShellAdjoining

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Recover the actual restriction equations from the full original
representative agreement, so that finite adjoining really composes. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
namespace LashofFiniteOriginalShellAssembly
variable {E M Q : Type} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] {D K : Set M}

theorem restriction_germs_of_wholeOldRepresentativeAgreement
    (hDK : D ⊆ K)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q D)
    (hOld : FormalRepresentative (E := E) unitInterval M Q D)
    (f : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q K)
    (H : FormalRepresentative (E := E) unitInterval M Q K)
    (h : WholeOldRepresentativeAgreement fOld hOld f H) :
    LashofLocalGermRestriction.restrict hDK (LashofRegularGerms.germ f) =
      LashofRegularGerms.germ fOld ∧
    restrict hDK (germ H) = germ hOld := by
  obtain ⟨W,hDW,hWf,hWfOld,hWH,hWhOld,S,hS,hsection,heval,hmap⟩ := h
  constructor
  · apply (LashofRegularGerms.germ_eq_iff _ _).mpr
    exact ⟨W,hDW,hWf,hWfOld,heval⟩
  · apply (germ_eq_iff _ _).mpr
    exact ⟨W,hDW,hWH,hWhOld,S,hS,hsection,hmap⟩

#print axioms restriction_germs_of_wholeOldRepresentativeAgreement
end LashofFiniteOriginalShellAssembly
