import Submission.P4D.Port436
import Submission.P4D.OriginalSelectedShellAssembly

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
namespace LashofActualPerforatedCompactExtension
variable {E M Q : Type} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] {D A B : Set M}

/-- Actual uniform representative retention composes, including the entire
original interval-parametrized physical zero section. -/
theorem wholeOldRepresentativeAgreement_trans
    (hDA : D ⊆ A) (hAB : A ⊆ B)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q D)
    (hOld : FormalRepresentative (E := E) unitInterval M Q D)
    (fMid : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q A)
    (hMid : FormalRepresentative (E := E) unitInterval M Q A)
    (f : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q B)
    (H : FormalRepresentative (E := E) unitInterval M Q B)
    (h₁ : WholeOldRepresentativeAgreement fOld hOld fMid hMid)
    (h₂ : WholeOldRepresentativeAgreement fMid hMid f H) :
    WholeOldRepresentativeAgreement fOld hOld f H := by
  obtain ⟨hf₁,hH₁⟩ :=
    LashofFiniteOriginalShellAssembly.restriction_germs_of_wholeOldRepresentativeAgreement
      hDA fOld hOld fMid hMid h₁
  obtain ⟨hf₂,hH₂⟩ :=
    LashofFiniteOriginalShellAssembly.restriction_germs_of_wholeOldRepresentativeAgreement
      hAB fMid hMid f H h₂
  exact wholeOldRepresentativeAgreement_of_germ_eq (hDA.trans hAB) fOld hOld f H
    ((congrArg (LashofLocalGermRestriction.restrict hDA) hf₂).trans hf₁)
    ((congrArg (LashofFormalSpatialGerms.restrict hDA) hH₂).trans hH₁)

#print axioms wholeOldRepresentativeAgreement_trans
end LashofActualPerforatedCompactExtension
