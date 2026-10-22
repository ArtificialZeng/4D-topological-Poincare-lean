import PrescribedMarkedCoreGivenTarget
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

/-- Same-G marked core with the actual original prescribed full boundary values. -/
theorem givenCompatibleMarkedCoreTarget_holds : givenCompatibleMarkedCoreTarget := by
  intro X _ _ _ _ d O u Tn P C signs G e he hH hfront htrans
  letI : Fintype P.representatives := P.representatives_finite.fintype
  let n := Fintype.card P.representatives
  let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
  let sign : Fin n → Bool := fun j=>signs (κ.symm j)
  refine ⟨n,κ,?_⟩
  dsimp only
  intro rmax hrmax
  obtain ⟨a,ha,r,hr,hrr,hhalf,haA,h,hl,hu,hformula,⟨R⟩⟩ :=
    originalLensCutBridgeTarget_holds originalLensRoundRoomsTarget_holds X d P G n κ rmax hrmax
  have hsign : ∀ i,plumbingTransition (G.jets.left i).change (G.jets.right i).change=
      KinkyPlumbing.signedSwap (sign (κ i)) := by
    intro i
    simpa only [sign,κ.symm_apply_apply] using htrans i
  obtain ⟨χ,hA,hB,hχ0,hconj,hinner,houter,Out,Tr,Loc,hOut,hTr,F,hcore,hboundary⟩ :=
    markedOriginalCoreTarget_holds X d P G n κ a r ha hr hhalf h hl hu e he hformula sign hsign R
  refine ⟨a,ha,r,hr,hrr,hhalf,haA,h,hl,hu,hformula,χ,hA,hB,hχ0,hconj,hinner,houter,
    Out,Tr,Loc,hOut,hTr,R,F,hcore,F.realization_closed,hcore.2.2,?_,?_⟩
  · intro p
    rw [all_original_parameters_realized F p,hH]
    rfl
  · intro θ w
    rw [hboundary θ w,hH]
    change Tn.H (C ((sourcePoint e θ).val,w.val))=Tn.H ((sourcePoint e θ).val,w.val)
    rw [hfront _ (sourcePoint_frontier e he θ) w.val]

end Poincare4D.ActualPrescribedMarkedCore
#print axioms Poincare4D.ActualPrescribedMarkedCore.givenCompatibleMarkedCoreTarget_holds
