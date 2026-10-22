import SelectedTriangularCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedTriangularNormalization
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

/-- Neither global source change nor successful triangular normalization is an
original input. The same selected J is used once in each proved stage. -/
theorem selectedTriangularNormalizationTarget_holds : selectedTriangularNormalizationTarget := by
  intro X _ _ _ _ d hd S hS O u Tn P δ ρ hδ hρ hρT hsrc J
  obtain ⟨a,b,η,ha,haδ,hb,hbρ,hη,N,Z,_hηN,hdisj,_hparam,_hcore,hl,hr⟩ :=
    selectedSameJGermGlobalTarget_holds X d hd S hS O u Tn P δ ρ hδ hρ hρT hsrc J
  have hfirst : ∀ k p,p∈branchCore η →
      Tn.H (Z.K 1 (shift (branchCenter k) p))=
        branchMap P k ((selectedChange Tn P J k).Lambda p) := by
    rintro ⟨i,b⟩ p hp
    cases b
    · exact hl i p hp
    · exact hr i p hp
  obtain ⟨s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,hpath,hleft,hright,hchart,hcollision⟩ :=
    second_stage_for_given_endpoint Tn P hρ hρT J a b η ha haδ hb hbρ hη Z.K hfirst hdisj
  exact ⟨a,b,η,ha,haδ,hb,hbρ,hη,N,Z,s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,
    hpath,hleft,hright,hchart,hcollision⟩

end Poincare4D.ActualSelectedTriangularNormalization
#print axioms Poincare4D.ActualSelectedTriangularNormalization.selectedTriangularNormalizationTarget_holds
