import OriginalQtProtectedSecondCapFingerTarget
import NativePipingCompactCapClearanceCore
import NativeWhitneyCapFingerSignedDoublesGeometry
import NativeWhitneyCapFingerDoubleLedgerGeometry
import OriginalQtCapFingerFreshArcTarget
import NativeWhitneyPipingWholeArcTubeTarget
import OriginalRelativeLensGeometryTarget
import OriginalQtCapFingerPuncturedRoomTarget
import OriginalQtCapFingerFullWitnessTarget
import OriginalQtProtectedCapFingerTarget
import OriginalQtSafeMatchedWindowTarget
import NativeWhitneyCapFingerSignedDoublesTarget
import ManifoldArcWholeMove
import CompactChartAmbientTarget
import ManifoldArcEuclideanCoordinates
import OriginalImmersionCapPairTarget
import OriginalMarkedTorusSphereTarget
import NativeWhitneySelectedCapFingerTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtProtectedSecondCapFinger
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualThirdCoreTrack (nativeCrossing)
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (selfPairs tangentTransport doublePointImages NativeSelfTransverse)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeChartMixedCoefficient (nativeChartPlaneCoefficient complexSheetMatrix)
open ActualFiniteTripleExclusion (selfTriples)
open CoreReembedding

open ManifoldArcRealization (ArcModel ArcParameters arcSplit)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)


/-- The actual second family and its full native signed double ledger, in the supplied matched chart. -/
theorem actual_second_cap_finger_native :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (R : ℝ) (g : ℂ → X),
    let K := closedBall (0 : ℂ) R
    ContMDiff 𝓘(ℝ,ℂ) JFour ∞ g →
    (∀ x ∈ K, Injective (mfderiv 𝓘(ℝ,ℂ) JFour g x)) →
    (∀ x ∈ K, JFour.IsInteriorPoint (g x)) →
    ∀ (a b : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞),
    (0 : ℂ) ∈ a.target → (0 : ℂ) ∈ b.target →
    a.source ⊆ ball (0 : ℂ) R → b.source ⊆ ball (0 : ℂ) R →
    Disjoint a.source b.source →
    ∀ (D : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ D.source) →
    K ∩ g ⁻¹' D.target ⊆ a.source ∪ b.source →
    (∀ x ∈ a.source, startAxis (a x) ∈ D.source ∧ g x = D (startAxis (a x))) →
    (∀ x ∈ b.source, exitAxis (b x) ∈ D.source ∧ g x = D (exitAxis (b x))) →
    ∀ (β : ℂ → X) (p y : ℂ) (Q : Set X),
    (∀ z ∈ complexLens, β z ∈ D.target →
      ∃ v : ℂ, (v,0) ∈ D.source ∧ v.re ≤ 1 ∧ β z = D (v,0)) →
    p ∈ interior complexLens → y ∈ a.source ∩ K → β p = g y →
    (∀ z ∈ interior complexLens, ∀ x ∈ a.source ∩ K,
      β z = g x → z = p ∧ x = y) →
    D.target ⊆ Qᶜ →
      ∃ (Rsrc r : ℝ) (hr : 0 < r) (Pmove : Set ℂ) (H : ℝ → ℂ → X),
        0 < Rsrc ∧ 4*r < Rsrc ∧ r < 1 ∧
        closedBall (0 : ℂ) Rsrc ⊆ a.target ∩ b.target ∧
        (∀ s ∈ Icc (0 : ℝ) (1+r^2), ∀ w : ℂ, ‖w‖ ≤ 4*r → ((s : ℂ),w) ∈ D.source) ∧
        Pmove = a.symm '' closedBall (0 : ℂ) (4*r) ∧ IsCompact Pmove ∧ Pmove ⊆ a.source ∧
        ContMDiff (𝓘(ℝ,ℝ).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => H q.1 q.2) ∧
        H 0 = g ∧ (∀ t : ℝ, EqOn (H t) g Pmoveᶜ) ∧
        (∀ (t : ℝ) (x : ℂ), x ∈ K →
          Injective (mfderiv IPlane JFour (H t) x) ∧ JFour.IsInteriorPoint (H t x)) ∧
        (∀ (t : ℝ) (x : ℂ), x ∈ a.source →
          StraightArcCassonMove.move r hr t (a x) ∈ D.source ∧
          H t x = D (StraightArcCassonMove.move r hr t (a x))) ∧
        (∀ x ∈ K, ∀ x' ∈ K, H 1 x = H 1 x' ↔ g x = g x' ∨
          StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x x' ∨
          StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x' x) ∧
        (∀ x ∈ K, ∀ z ∈ complexLens, H 1 x = β z ↔ x ∉ a.source ∧ g x = β z) ∧
        {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = H 1 q.2} =
          {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y)} ∧
        (∀ t : ℝ, Disjoint ((H t) '' Pmove) Q ∧
          K ∩ (H t) ⁻¹' Q = K ∩ g ⁻¹' Q ∧
          ((H t) '' K) ∩ Q = (g '' K) ∩ Q) ∧
      let uPlus := a.symm (r : ℂ)
      let uMinus := a.symm ((-r : ℝ) : ℂ)
      let vPlus := b.symm ((r : ℂ) * Complex.I)
      let vMinus := b.symm (((-r : ℝ) : ℂ) * Complex.I)
      let qPlus := D (1, (r : ℂ))
      let qMinus := D (1, ((-r : ℝ) : ℂ))
      let newPairs : Set (ℂ × ℂ) := {(uPlus,vPlus), (vPlus,uPlus), (uMinus,vMinus), (vMinus,uMinus)}
      let newImages : Set (X) := {qPlus, qMinus}
      uPlus ∈ K ∧ uMinus ∈ K ∧ vPlus ∈ K ∧ vMinus ∈ K ∧
      uPlus ≠ uMinus ∧ uPlus ≠ vPlus ∧ uPlus ≠ vMinus ∧
      uMinus ≠ vPlus ∧ uMinus ≠ vMinus ∧ vPlus ≠ vMinus ∧ qPlus ≠ qMinus ∧
      H 1 uPlus = qPlus ∧ H 1 vPlus = qPlus ∧ H 1 uMinus = qMinus ∧ H 1 vMinus = qMinus ∧
      K ∩ (H 1) ⁻¹' {qPlus} = {uPlus,vPlus} ∧
      K ∩ (H 1) ⁻¹' {qMinus} = {uMinus,vMinus} ∧
      selfPairs (H 1) K = selfPairs g K ∪ newPairs ∧
      doublePointImages (H 1) K = doublePointImages g K ∪ newImages ∧
      Disjoint newPairs (selfPairs g K) ∧
      Disjoint newImages (doublePointImages g K ∪ (Q ∪ β '' complexLens)) ∧
      selfTriples (H 1) K = selfTriples g K ∧
      ((selfPairs g K).Finite → (selfPairs (H 1) K).Finite) ∧
      ((doublePointImages g K).Finite → (doublePointImages (H 1) K).Finite) ∧
      (selfTriples g K = ∅ → selfTriples (H 1) K = ∅) ∧
      let fFinal := H 1
      let c := D.symm
      qPlus ∈ D.target ∧ qMinus ∈ D.target ∧
      c qPlus = (1, (r : ℂ)) ∧ c qMinus = (1, ((-r : ℝ) : ℂ)) ∧
      (∀ x y : ℂ, (x,y) ∈ newPairs → ∀ h : fFinal x = fFinal y,
        IsCompl (mfderiv IPlane JFour fFinal x).range
          (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour fFinal y)).range)) ∧
      (∃ (hPlus : fFinal uPlus = fFinal vPlus) (hMinus : fFinal uMinus = fFinal vMinus),
        let sigmaPlus := nativeChartPlaneCoefficient c fFinal fFinal uPlus vPlus hPlus
        let sigmaMinus := nativeChartPlaneCoefficient c fFinal fFinal uMinus vMinus hMinus
        (sigmaPlus = 1 ∨ sigmaPlus = -1) ∧ sigmaMinus = -sigmaPlus ∧
        nativeChartPlaneCoefficient c fFinal fFinal vPlus uPlus hPlus.symm = sigmaPlus ∧
        nativeChartPlaneCoefficient c fFinal fFinal vMinus uMinus hMinus.symm = sigmaMinus) ∧
      (NativeSelfTransverse g K → NativeSelfTransverse fFinal K) := by
  intro X _ _ _ _ R g
  dsimp only
  intro hg hgRank hgInterior a b haZero hbZero haBall hbBall hab B hAxis hClean hStart hExit
    β p y Q hLensRead hp hy hHit hUnique hSafe
  obtain ⟨Rsrc,r,hr,Pmove,H,hRsrc,hRadius,hrOne,hBall,hTube,hMoveSet,hMoveCompact,hMoveSource,
    hSmooth,hZero,hFixed,hRank,hMove,hFinal,hLens,hDelete,hProtect⟩ :=
    ActualNativePipingCompactCapClearance.nativePipingCompactCapClearanceTarget_holds
      X R g hg hgRank hgInterior a b haZero hbZero haBall hbBall hab B hAxis hClean hStart hExit
      β p y Q hLensRead hp hy hHit hUnique hSafe
  have hSlice : ContMDiff IPlane JFour ∞ (H 1) :=
    hSmooth.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
    hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hImages,
    hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hImagesFinite,hNoTriples⟩ :=
    ActualNativeWhitneyCapFingerDoubleLedger.doubleLedger_of_fingerRead
      g (H 1) β (closedBall (0 : ℂ) R) complexLens Q a b B Rsrc r hr Pmove
      (haBall.trans ball_subset_closedBall) (hbBall.trans ball_subset_closedBall)
      hab hClean hStart hExit hRadius hBall hTube hMoveSet hMoveSource (hFixed 1)
      (fun x hx => (hMove 1 x hx).2) hFinal hLens (hProtect 1).1
  obtain ⟨hqPlus,hqMinus,hReadPlus,hReadMinus,hNew,hSigns⟩ :=
    ActualNativeWhitneyCapFingerSignedDoubles.signedDoubles_of_fingerRead
      g (H 1) a b B Rsrc r hr Pmove hSlice hab hRadius hBall hTube
      hMoveSource (hFixed 1) (hMove 1) hExit hFPlus hFMinus hEPlus hEMinus
  have hTransfer :=
    ActualNativeWhitneyCapFingerSignedDoubles.nativeSelfTransverse_of_finger_ledger
      g (H 1) (closedBall (0 : ℂ) R) Pmove _ a b B hClean hStart hExit
      hMoveCompact hMoveSource (hFixed 1) hPairs hNew
  exact ⟨Rsrc,r,hr,Pmove,H,hRsrc,hRadius,hrOne,hBall,hTube,hMoveSet,hMoveCompact,hMoveSource,
    hSmooth,hZero,hFixed,hRank,hMove,hFinal,hLens,hDelete,hProtect,
    huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
    hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hImages,
    hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hImagesFinite,hNoTriples,
    hqPlus,hqMinus,hReadPlus,hReadMinus,hNew,hSigns,hTransfer⟩

end Poincare4D.ActualOriginalQtProtectedSecondCapFinger

#print axioms Poincare4D.ActualOriginalQtProtectedSecondCapFinger.actual_second_cap_finger_native
