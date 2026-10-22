import PrescribedMarkedCoreGiven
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

/-- Extend one existing normalization output while retaining its exact E/V/G/C. -/
theorem givenNormalizedMarkedCoreTarget_holds : givenNormalizedMarkedCoreTarget := by
  intro X _ _ _ _ d hd hi O u hu Tn P δ ε C signs e he hnormalized
  obtain ⟨E,hEΩ,hEρ,hEH,hcols,V,hV,hfront,hVE,hfixed,hHeq,hveq,
    G,hGE,hGH,hGΩ,hGρ,hGρε,hGδ,hGδε,hjets,htrans⟩ := hnormalized
  have hmarked := givenCompatibleMarkedCoreTarget_holds X d O u Tn P C signs G e he hGH
    (fun z hz w=>(hfixed z (hfront hz) w).1) htrans
  exact ⟨E,hEΩ,hEρ,hEH,hcols,V,hV,hfront,hVE,hfixed,hHeq,hveq,
    G,hGE,hGH,hGΩ,hGρ,hGρε,hGδ,hGδε,hjets,htrans,hmarked⟩

/-- Original raw entry calls the actual normalized producer exactly once. -/
theorem prescribedMarkedCoreTarget_holds : prescribedMarkedCoreTarget := by
  intro X _ _ _ _ d hd hi O u hu Tn P δ ρ hδ hρ hρT hsource J oX e he
  letI : ContractibleSpace ClosedDisk :=
    (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,by simp⟩
  letI : ContractibleSpace Lens := e.contractibleSpace
  letI : ContractibleSpace complexLens := sourceLensHomeo.contractibleSpace
  have hcompact : IsCompact complexLens := compact_coordinate_preimage isCompact_lens
  obtain ⟨a,b,η,ha,haδ,hb,hbρ,hη,N,Z,s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,
    hpath,hleft,hright,hchart,hcollision,hnormalized⟩ :=
    normalizedPrescribedCompatibleTarget_holds X d hd complexLens hcompact hi O u hu Tn P
      δ ρ hδ hρ hρT hsource J oX
  refine ⟨a,b,η,ha,haδ,hb,hbρ,hη,N,Z,s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,
    hpath,hleft,hright,hchart,hcollision,?_⟩
  exact givenNormalizedMarkedCoreTarget_holds X d hd hi O u hu Tn P δ ε
    (secondStageChange Z.K A.K 1) (fun i=>decide (normalDet (J i).left_jet.change<0)) e he hnormalized

end Poincare4D.ActualPrescribedMarkedCore
#print axioms Poincare4D.ActualPrescribedMarkedCore.givenNormalizedMarkedCoreTarget_holds
#print axioms Poincare4D.ActualPrescribedMarkedCore.prescribedMarkedCoreTarget_holds
