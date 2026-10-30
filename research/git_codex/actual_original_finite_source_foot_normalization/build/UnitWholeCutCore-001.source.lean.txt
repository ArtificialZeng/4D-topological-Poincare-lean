import UnitWholeCutTarget
import CommonReflectedRadialCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualPlumbingCutPresentation
open ActualWholeFiniteCutComparison ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification

/-- Discharge the common radial and all component comparison inputs internally.
The sole still-explicit producer is the actual source-foot theorem. -/
theorem unitWholeCut_of_sourceFoot (hFoot : actualSourceFootNormalizationTarget) :
    unitWholeCutTarget := by
  intro X _ _ _ _ cap P G n κ a r ha hr hra sign hSwap R
  obtain ⟨N⟩ := hFoot X cap P G a ha n κ
  obtain ⟨χ,hzero,hA,hB,hconj,houter,hinner⟩ := commonReflectedRadialTarget_holds r a hr hra
  have hc : ∀ z, χ (Complex.conjCLE z)=Complex.conjCLE (χ z) := by
    intro z
    exact hconj z
  obtain ⟨O,T,L,hO,hT,hComparison⟩ := transportedWholeFiniteCutTarget_holds X cap disk P G n κ
    a r ha hr hra N.h N.outside N.outside_eq χ hzero hA hB hc houter N.closed_foot sign hSwap R
  obtain ⟨C⟩ := hComparison
  exact ⟨{
    sourceNormalization := N
    χ := χ
    zero := hzero
    cut_radius := hA
    normal_radius := hB
    conjugation := hconj
    outer_sphere := houter
    inner_normal := hinner
    outside := O
    trace := T
    localPieces := L
    outside_formula := hO
    trace_formula := hT
    comparison := C
  }⟩

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCut_of_sourceFoot
