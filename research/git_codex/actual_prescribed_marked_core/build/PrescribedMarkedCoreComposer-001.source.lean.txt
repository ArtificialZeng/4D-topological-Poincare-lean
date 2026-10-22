import PrescribedMarkedCoreMain
import WholeFiniteCutConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualPrescribedMarkedCore
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

open ActualSelectedTriangularNormalization ActualSelectedPrescribedSigns
open ActualSourceNormalTransport ActualFrameFromThickening

open ActualNormalizedPrescribedCompatibleData ActualMarkedOriginalCoreAssembly
open ActualPlumbingCutPresentation ActualLocalSignedQuotient ActualRealizedPlumbingCut
open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion
open ActualWholeFiniteCutComparison ActualOriginalOuterMark
open ActualOriginalLensRoundRooms ActualOriginalLensCutBridge

variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedMarkedCoreSpec
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-- Composer for callers who already chose the two actual finite source changes.
The same intermediate adds the marked core without running normalization again. -/
theorem markedCoreOutput_of_second_stage
    (hd:ContMDiff IPlane JFour ∞ d)
    (hi:∀z∈complexLens,JFour.IsInteriorPoint (d z))
    (hu:ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩:TangentBundle JFour X)) O)
    (Tn:PrescribedThickening d complexLens O u) (P:IsolatedDoublePointPacket d complexLens)
    {ι κ:Type*} {F:ι→ℝ→Diff} {G:κ→ℝ→Diff}
    {R Q:ι→Set (ℂ × ℂ)} {R' Q':κ→Set (ℂ × ℂ)}
    (Z:FiniteAssembly F R Q complexLens (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (A:FiniteAssembly G R' Q' complexLens (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (δ ε:ℝ) (hδ:0<δ) (hε:0<ε)
    (hsource:∀i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior complexLens ∧
      sourceClosedBall i.val.val.2 δ⊆interior complexLens)
    (signs:P.representatives→Bool)
    (hleft:∀i:P.representatives,∀p∈branchCore ε,
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.1 p)=
        H0 (P.normal_form i) ((canonicalChange (signs i)).Lambda p))
    (hright:∀i:P.representatives,∀p∈branchCore ε,
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.2 p)=
        H1 (P.normal_form i) ((canonicalChange (signs i)).Lambda p))
    (e:Lens≃ₜClosedDisk) (he:BoundaryComparison e) :
    normalizedPrescribedMarkedCoreOutput hd hi hu Tn P δ ε (secondStageChange Z.K A.K 1) signs e he := by
  apply givenNormalizedMarkedCoreTarget_holds X d hd hi O u hu Tn P δ ε
    (secondStageChange Z.K A.K 1) signs e he
  exact normalizedCompatibleOutput_of_second_stage hd (compact_coordinate_preimage isCompact_lens)
    hi hu Tn P Z A δ ε hδ hε hsource signs hleft hright

end Poincare4D.ActualPrescribedMarkedCore
#print axioms Poincare4D.ActualPrescribedMarkedCore.markedCoreOutput_of_second_stage
