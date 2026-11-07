import AccumulatedRoomCore
import AccumulatedRoomLiteral
import OriginalFingerAccumulatedRoomCore
import OriginalFingerAccumulatedRoomLiteral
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

namespace Poincare4D.ActualOriginalFingerAccumulatedRoom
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

/-- The full generic cumulative-room statement. -/
theorem exact_raw_accumulated_room :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (g f β₀ βbefore βafter : ℂ → X) (G : ℝ → ℂ → X) (R : ℝ)
    (Pacc Pnew A : Set ℂ) (Rm : Set (ℂ × ℂ)) (p y : ℂ),
    let K := closedBall (0 : ℂ) R
    let M₀ := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₀ q.1 = g q.2}
    let Mcurrent := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βafter q.1 = f q.2}
    let Bacc := g '' Pacc ∪ f '' Pacc
    Continuous g → Continuous f → (∀ t : ℝ, Continuous (G t)) →
    IsCompact Pacc → Pacc ⊆ ball (0 : ℂ) R → EqOn f g Paccᶜ →
    Rm ⊆ M₀ → Rm.Finite → Mcurrent = M₀ \ Rm → (p,y) ∈ Mcurrent →
    complexLens ∩ βbefore ⁻¹' Baccᶜ = complexLens \ (Prod.fst '' Rm) →
    (∀ z q, q ∈ Bacc → (βafter z = q ↔ βbefore z = q)) →
    IsCompact Pnew → Pnew ⊆ A → A ⊆ ball (0 : ℂ) R → y ∈ Pnew →
    G 0 = f → (∀ t : ℝ, EqOn (G t) f Pnewᶜ) →
    (∀ t : ℝ, Disjoint ((G t) '' Pnew) Bacc) →
    Disjoint A (f ⁻¹' (βafter '' frontier complexLens)) →
    (∀ x ∈ K, ∀ z ∈ complexLens, G 1 x = βafter z ↔ x ∉ A ∧ f x = βafter z) →
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βafter q.1 = G 1 q.2} =
      Mcurrent \ {(p,y)} →
    let f' := G 1
    let P' := Pacc ∪ Pnew
    let Rm' := insert (p,y) Rm
    let Z' := Prod.fst '' Rm'
    let B' := g '' P' ∪ f' '' P'
    let W' := B'ᶜ
    Disjoint Pnew Pacc ∧ EqOn f' f Pacc ∧ EqOn f g Pnew ∧
    IsCompact P' ∧ P' ⊆ ball (0 : ℂ) R ∧ (∀ t : ℝ, EqOn (G t) g P'ᶜ) ∧
    B' = Bacc ∪ (f '' Pnew ∪ f' '' Pnew) ∧ IsCompact B' ∧ IsOpen W' ∧
    Rm' ⊆ M₀ ∧ Rm'.Finite ∧ (p,y) ∉ Rm ∧
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βafter q.1 = f' q.2} = M₀ \ Rm' ∧
    Z' ⊆ interior complexLens ∧ complexLens ∩ βafter ⁻¹' W' = complexLens \ Z' ∧
    βafter '' frontier complexLens ⊆ W' ∧
    (βafter '' complexLens) ∩ W' = (βafter '' complexLens) \ (βafter '' Z') ∧
    (∀ q ∈ W', ∀ x : ℂ, f' x = q ↔ g x = q) ∧
    (∀ q ∈ W', f' ⁻¹' {q} = g ⁻¹' {q} ∧ K ∩ f' ⁻¹' {q} = K ∩ g ⁻¹' {q}) ∧
    (∀ q ∈ W', ∀ x : ℂ, g x = q → ∀ t : ℝ, (G t) =ᶠ[𝓝 x] g) ∧
    g '' K ⊆ f' '' K ∪ B'
 :=
  accumulatedRoomTarget_literal.mp accumulatedRoomTarget_holds

/-- The fully expanded original construction with its cumulative room. -/
theorem exact_raw_original_finger_accumulated_room :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
    ∀ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g →
    ∀ (ι : Type) (S : CellBoundary 3 → ieSet T v) (s₀ : CellBoundary 3)
      (E : ι ≃ expandedSphereHits S g R) (iPair jPair : ι)
      (D : ProtectedOriginalSignedBoundaryData S g R E iPair jPair)
      (C : CorrectedOriginalWhitneyData D) (β : ℂ → ieSet T v)
      (O : Set ℂ) (p y : ℂ) (t₀ : ℝ) (Favoid : Set ℂ)
      (γ : ℝ → ℂ) (Q : Set (ieSet T v))
      (A : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let AccumulatedTail := fun (β₂ f : ℂ → ieSet T v) (Pmove Pmove₂ : Set ℂ)
      (Hcap₂ : ℝ → ℂ → ieSet T v) (pNext yNext : ℂ) =>
      let f₂ := Hcap₂ 1
      let Pacc := Pmove ∪ Pmove₂
      let Removed : Set (ℂ × ℂ) := {(p,y), (pNext,yNext)}
      let Z := Prod.fst '' Removed
      let Bacc := g '' Pacc ∪ f₂ '' Pacc
      let Wacc := Baccᶜ
      let M₀ := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2}
      Disjoint Pmove₂ Pmove ∧ EqOn f₂ f Pmove ∧ EqOn f g Pmove₂ ∧
      IsCompact Pacc ∧ Pacc ⊆ ball (0 : ℂ) R ∧
      (∀ t : ℝ, EqOn (Hcap₂ t) g Paccᶜ) ∧
      Bacc = (g '' Pmove ∪ f '' Pmove) ∪ (f '' Pmove₂ ∪ f₂ '' Pmove₂) ∧
      IsCompact Bacc ∧ IsOpen Wacc ∧ Removed.Finite ∧ Removed ⊆ M₀ ∧
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = f₂ q.2} = M₀ \ Removed ∧
      Z ⊆ interior complexLens ∧ β₂ '' frontier complexLens ⊆ Wacc ∧
      complexLens ∩ β₂ ⁻¹' Wacc = complexLens \ Z ∧
      (β₂ '' complexLens) ∩ Wacc = (β₂ '' complexLens) \ (β₂ '' Z) ∧
      (∀ q ∈ Wacc, ∀ x : ℂ, f₂ x = q ↔ g x = q) ∧
      (∀ q ∈ Wacc, f₂ ⁻¹' {q} = g ⁻¹' {q} ∧ K ∩ f₂ ⁻¹' {q} = K ∩ g ⁻¹' {q}) ∧
      (∀ (t : ℝ) (x : ℂ), g x ∈ Wacc → (Hcap₂ t) =ᶠ[𝓝 x] g)
    let SecondNativeTail := fun (β₂ f : ℂ → ieSet T v) (Pmove : Set ℂ)
      (aCap bCap : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
      (BCap : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞)
      (rCap : ℝ)
      (Q₂ : Set (ieSet T v)) (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
      (Ewin : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞)
      (r₂ : ℝ) (Pmove₂ : Set ℂ) (Hcap₂ : ℝ → ℂ → ieSet T v) =>
      let uPlus := a.symm (r₂ : ℂ)
      let uMinus := a.symm ((-r₂ : ℝ) : ℂ)
      let vPlus := b.symm ((r₂ : ℂ) * Complex.I)
      let vMinus := b.symm (((-r₂ : ℝ) : ℂ) * Complex.I)
      let qPlus := Ewin (1, (r₂ : ℂ))
      let qMinus := Ewin (1, ((-r₂ : ℝ) : ℂ))
      let newPairs : Set (ℂ × ℂ) := {(uPlus,vPlus), (vPlus,uPlus), (uMinus,vMinus), (vMinus,uMinus)}
      let newImages : Set (ieSet T v) := {qPlus, qMinus}
      uPlus ∈ K ∧ uMinus ∈ K ∧ vPlus ∈ K ∧ vMinus ∈ K ∧
      uPlus ≠ uMinus ∧ uPlus ≠ vPlus ∧ uPlus ≠ vMinus ∧
      uMinus ≠ vPlus ∧ uMinus ≠ vMinus ∧ vPlus ≠ vMinus ∧ qPlus ≠ qMinus ∧
      Hcap₂ 1 uPlus = qPlus ∧ Hcap₂ 1 vPlus = qPlus ∧ Hcap₂ 1 uMinus = qMinus ∧ Hcap₂ 1 vMinus = qMinus ∧
      K ∩ (Hcap₂ 1) ⁻¹' {qPlus} = {uPlus,vPlus} ∧
      K ∩ (Hcap₂ 1) ⁻¹' {qMinus} = {uMinus,vMinus} ∧
      selfPairs (Hcap₂ 1) K = selfPairs f K ∪ newPairs ∧
      doublePointImages (Hcap₂ 1) K = doublePointImages f K ∪ newImages ∧
      Disjoint newPairs (selfPairs f K) ∧
      Disjoint newImages (doublePointImages f K ∪ (Q₂ ∪ β₂ '' complexLens)) ∧
      selfTriples (Hcap₂ 1) K = selfTriples f K ∧
      ((selfPairs f K).Finite → (selfPairs (Hcap₂ 1) K).Finite) ∧
      ((doublePointImages f K).Finite → (doublePointImages (Hcap₂ 1) K).Finite) ∧
      (selfTriples f K = ∅ → selfTriples (Hcap₂ 1) K = ∅) ∧
      let f₂ := Hcap₂ 1
      let c := Ewin.symm
      qPlus ∈ Ewin.target ∧ qMinus ∈ Ewin.target ∧
      c qPlus = (1, (r₂ : ℂ)) ∧ c qMinus = (1, ((-r₂ : ℝ) : ℂ)) ∧
      (∀ x y : ℂ, (x,y) ∈ newPairs → ∀ h : f₂ x = f₂ y,
        IsCompl (mfderiv IPlane JFour f₂ x).range
          (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f₂ y)).range)) ∧
      (∃ (hPlus : f₂ uPlus = f₂ vPlus) (hMinus : f₂ uMinus = f₂ vMinus),
        let sigmaPlus := nativeChartPlaneCoefficient c f₂ f₂ uPlus vPlus hPlus
        let sigmaMinus := nativeChartPlaneCoefficient c f₂ f₂ uMinus vMinus hMinus
        (sigmaPlus = 1 ∨ sigmaPlus = -1) ∧ sigmaMinus = -sigmaPlus ∧
        nativeChartPlaneCoefficient c f₂ f₂ vPlus uPlus hPlus.symm = sigmaPlus ∧
        nativeChartPlaneCoefficient c f₂ f₂ vMinus uMinus hMinus.symm = sigmaMinus) ∧
      (NativeSelfTransverse f K → NativeSelfTransverse f₂ K) ∧
      let uFirstPlus := aCap.symm (rCap : ℂ)
      let uFirstMinus := aCap.symm ((-rCap : ℝ) : ℂ)
      let vFirstPlus := bCap.symm ((rCap : ℂ) * Complex.I)
      let vFirstMinus := bCap.symm (((-rCap : ℝ) : ℂ) * Complex.I)
      let qFirstPlus := BCap (1, (rCap : ℂ))
      let qFirstMinus := BCap (1, ((-rCap : ℝ) : ℂ))
      let firstPairs : Set (ℂ × ℂ) :=
        {(uFirstPlus,vFirstPlus), (vFirstPlus,uFirstPlus), (uFirstMinus,vFirstMinus), (vFirstMinus,uFirstMinus)}
      let firstImages : Set (ieSet T v) := {qFirstPlus, qFirstMinus}
      let firstChart := BCap.symm
      Disjoint Pmove₂ Pmove ∧ qFirstPlus ∈ Q₂ ∧ qFirstMinus ∈ Q₂ ∧
      (∀ (t : ℝ) (x : ℂ) (q : ieSet T v), q ∈ Q₂ → (Hcap₂ t x = q ↔ f x = q)) ∧
      (∀ (t : ℝ) (x : ℂ), f x ∈ Q₂ → (Hcap₂ t) =ᶠ[𝓝 x] f) ∧
      (∀ t : ℝ, K ∩ (Hcap₂ t) ⁻¹' {qFirstPlus} = {uFirstPlus,vFirstPlus} ∧
        K ∩ (Hcap₂ t) ⁻¹' {qFirstMinus} = {uFirstMinus,vFirstMinus}) ∧
      (∀ (t : ℝ) (x : ℂ), x ∈ ({uFirstPlus,vFirstPlus,uFirstMinus,vFirstMinus} : Set ℂ) →
        (Hcap₂ t) =ᶠ[𝓝 x] f) ∧
      (∀ (hOld : f uFirstPlus = f vFirstPlus) (hNew : f₂ uFirstPlus = f₂ vFirstPlus),
        nativeChartPlaneCoefficient firstChart f₂ f₂ uFirstPlus vFirstPlus hNew =
          nativeChartPlaneCoefficient firstChart f f uFirstPlus vFirstPlus hOld) ∧
      (∀ (hOld : f uFirstMinus = f vFirstMinus) (hNew : f₂ uFirstMinus = f₂ vFirstMinus),
        nativeChartPlaneCoefficient firstChart f₂ f₂ uFirstMinus vFirstMinus hNew =
          nativeChartPlaneCoefficient firstChart f f uFirstMinus vFirstMinus hOld) ∧
      selfPairs f₂ K = selfPairs g K ∪ firstPairs ∪ newPairs ∧
      doublePointImages f₂ K = doublePointImages g K ∪ firstImages ∪ newImages ∧
      Disjoint newPairs firstPairs ∧ Disjoint newImages firstImages ∧
      selfTriples f₂ K = selfTriples g K ∧
      ((selfPairs g K).Finite → (selfPairs f₂ K).Finite) ∧
      ((doublePointImages g K).Finite → (doublePointImages f₂ K).Finite) ∧
      (selfTriples g K = ∅ → selfTriples f₂ K = ∅) ∧
      (NativeSelfTransverse g K → NativeSelfTransverse f₂ K) ∧
      (∀ (t : ℝ) (s : CellBoundary 3) (x : ℂ), S s = Hcap₂ t x ↔ S s = g x) ∧
      (∀ t : ℝ, K ∩ (Hcap₂ t) ⁻¹' Qt = K ∩ g ⁻¹' Qt ∧
        ((Hcap₂ t) '' K) ∩ Qt = (g '' K) ∩ Qt) ∧
      (∀ (t : ℝ) (x : ℂ), g x ∈ Qt → (Hcap₂ t) =ᶠ[𝓝 x] g) ∧
      (∀ (t : ℝ) (x : ℂ), f x ∈ β₂ '' frontier complexLens → (Hcap₂ t) =ᶠ[𝓝 x] f) ∧
      (∀ (t : ℝ) (x : ℂ), x ∈ sphere (0 : ℂ) R → (Hcap₂ t) =ᶠ[𝓝 x] f) ∧
      OriginalImmersionWitness T hT w F f₂ ∧
      ∀ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
        (1/8,7/36) ∈ ψ.source →
        ψ (1/8,7/36) = originalDiskGluing T w (originalHit T w) →
        diskChartedC3 T w (fun y : OriginalExpandedDisk T w => f₂ y) ψ
          =ᶠ[𝓝 nativeCrossing] diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ
    let SecondMoveTail := fun (β₂ f : ℂ → ieSet T v) (Pmove : Set ℂ)
      (aCap bCap : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
      (BCap : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞)
      (rCap : ℝ)
      (pNext yNext : ℂ) (Q₂ : Set (ieSet T v)) (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
      (Ewin : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞) =>
      ∃ (Rsrc₂ r₂ : ℝ) (hr₂ : 0 < r₂) (Pmove₂ : Set ℂ) (Hcap₂ : ℝ → ℂ → ieSet T v),
        0 < Rsrc₂ ∧ 4*r₂ < Rsrc₂ ∧ r₂ < 1 ∧
        closedBall (0 : ℂ) Rsrc₂ ⊆ a.target ∩ b.target ∧
        (∀ s ∈ Icc (0 : ℝ) (1+r₂^2), ∀ w : ℂ, ‖w‖ ≤ 4*r₂ → ((s : ℂ),w) ∈ Ewin.source) ∧
        Pmove₂ = a.symm '' closedBall (0 : ℂ) (4*r₂) ∧ IsCompact Pmove₂ ∧ Pmove₂ ⊆ a.source ∧
        ContMDiff (𝓘(ℝ,ℝ).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => Hcap₂ q.1 q.2) ∧
        Hcap₂ 0 = f ∧ (∀ t : ℝ, EqOn (Hcap₂ t) f Pmove₂ᶜ) ∧
        (∀ (t : ℝ) (x : ℂ), x ∈ K →
          Injective (mfderiv IPlane JFour (Hcap₂ t) x) ∧ JFour.IsInteriorPoint (Hcap₂ t x)) ∧
        (∀ (t : ℝ) (x : ℂ), x ∈ a.source →
          StraightArcCassonMove.move r₂ hr₂ t (a x) ∈ Ewin.source ∧
          Hcap₂ t x = Ewin (StraightArcCassonMove.move r₂ hr₂ t (a x))) ∧
        (∀ x ∈ K, ∀ x' ∈ K, Hcap₂ 1 x = Hcap₂ 1 x' ↔ f x = f x' ∨
          StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r₂ x x' ∨
          StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r₂ x' x) ∧
        (∀ x ∈ K, ∀ z ∈ complexLens, Hcap₂ 1 x = β₂ z ↔ x ∉ a.source ∧ f x = β₂ z) ∧
        {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = Hcap₂ 1 q.2} =
          {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = f q.2} \ {(pNext,yNext)} ∧
        (∀ t : ℝ, Disjoint ((Hcap₂ t) '' Pmove₂) Q₂ ∧
          K ∩ (Hcap₂ t) ⁻¹' Q₂ = K ∩ f ⁻¹' Q₂ ∧
          ((Hcap₂ t) '' K) ∩ Q₂ = (f '' K) ∩ Q₂) ∧
        (pNext,yNext) ≠ (p,y) ∧
        {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = Hcap₂ 1 q.2} =
          {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y), (pNext,yNext)} ∧
        SecondNativeTail β₂ f Pmove aCap bCap BCap rCap Q₂ a b Ewin r₂ Pmove₂ Hcap₂ ∧
        AccumulatedTail β₂ f Pmove Pmove₂ Hcap₂ pNext yNext
    let SecondCapTail := fun (β₂ f : ℂ → ieSet T v) (Pmove : Set ℂ)
      (aCap bCap : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
      (BCap : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞)
      (rCap : ℝ)
      (Qstar W : Set (ieSet T v)) (pNext yNext : ℂ) (γNext : ℝ → ℂ)
      (A₂ : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞) =>
      let Q₂ := Qstar ∪ Qt
      let W₂ := W ∩ (range S)ᶜ ∩ Qtᶜ
      let Γ := β₂ ∘ γNext
      let y₀ := yNext
      let y₁ := D.Δ t₀
      ∃ (c : ℝ) (σ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞) (V : Set ℂ)
        (dLens : OpenPartialHomeomorph complexLens {z : ℂ // z.re ≤ 1}),
        c ≠ 0 ∧ ContDiff ℝ ∞ (σ : ℂ → ℂ) ∧
        IsOpen V ∧ V ⊆ σ.source ∧ Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ V ∧
        (∀ t : ℝ, σ (t : ℂ) = γNext t) ∧
        ((fun u : ℝ => σ (1 + (u : ℂ) * Complex.I)) =ᶠ[𝓝 0]
          fun u => planeCoordinates.symm (upper (t₀ + c*u))) ∧
        (∀ z ∈ V, σ z ∈ complexLens ↔ z.re ≤ 1) ∧
        dLens.source = Subtype.val ⁻¹' (σ '' V) ∧ dLens.target = Subtype.val ⁻¹' V ∧
        (∀ x ∈ dLens.source, (dLens x).val = σ.symm x.val ∧ σ (dLens x).val = x.val) ∧
        (∀ z ∈ dLens.target, (dLens.symm z).val = σ z.val ∧ σ.symm (dLens.symm z).val = z.val) ∧
        let ψ : ℂ → ℂ := fun z => D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)
        let βs := β₂ ∘ σ
        let f₀ := fun z : ℂ => f (y₀ + z)
        let f₁ := f ∘ ψ
        ∃ Ψ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
          (0 : ℂ) ∈ Ψ.source ∧ Ψ 0 = y₁ ∧ Ψ.symm y₁ = 0 ∧
          Ψ.target ⊆ D.WD ∩ (ball (0 : ℂ) R ∩ Pmoveᶜ) ∧ EqOn Ψ ψ Ψ.source ∧
          EqOn (f ∘ ψ) (g ∘ ψ) Ψ.source ∧ ContMDiffOn IPlane JFour ∞ f₁ Ψ.source ∧
          (∀ x ∈ Ψ.target, f₁ (Ψ.symm x) = f x) ∧ f₁ 0 = βs 1 ∧
          f₁ =ᶠ[𝓝 0] (g ∘ ψ) ∧ mfderiv IPlane JFour f₁ 0 = mfderiv IPlane JFour (g ∘ ψ) 0 ∧
          (∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = βs (1 + (u : ℂ)*Complex.I)) ∧
          mfderiv IPlane JFour f₁ 0 Complex.I ∉ (mfderiv IPlane JFour βs 1).toLinearMap.range ∧
          ∃ (L : ℂ ≃L[ℝ] ℂ) (M : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞) (δM : ℝ),
            0 < δM ∧ M.target ⊆ A₂.target ∧
            ((fun z : ℂ => M (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ M.source ∧ M (axis t) = Γ t ∧
              Γ t ∈ M.target ∧ M.symm (Γ t) = axis t) ∧
            cthickening δM (axis '' Icc (0 : ℝ) 1) ⊆ M.source ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, ∀ w : ℂ,
              max |u| ‖w‖ ≤ δM → ((⟨t,u⟩ : ℂ),w) ∈ M.source) ∧
            (∀ᶠ w : ℂ in 𝓝 0, startAxis w ∈ M.source ∧ M (startAxis w) = f₀ (L w)) ∧
            (∀ᶠ z : ℂ in 𝓝 0, exitAxis z ∈ M.source ∧ M (exitAxis z) = f₁ z) ∧
            ∃ (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
              (Ewin : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞),
              Ewin.source ⊆ M.source ∧ Ewin.target ⊆ M.target ∧ Ewin.target ⊆ W₂ ∧ Ewin.target ⊆ Q₂ᶜ ∧
              (Ewin : (ℂ × ℂ) → (ieSet T v)) = M ∧ (Ewin.symm : (ieSet T v) → (ℂ × ℂ)) = M.symm ∧
              (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧ a.symm 0 = y₀ ∧ b.symm 0 = y₁ ∧
              a.source ⊆ ball (0 : ℂ) R ∧ b.source ⊆ ball (0 : ℂ) R ∧ Disjoint a.source b.source ∧
              Disjoint a.source (f ⁻¹' (β₂ '' frontier complexLens)) ∧
              (∀ x ∈ a.source, a x = L.symm (x - y₀)) ∧
              (∀ z : ℂ, a.symm z = y₀ + L z) ∧
              (∀ x ∈ b.source, b x = Ψ.symm x) ∧ (∀ z : ℂ, b.symm z = Ψ z) ∧
              (∀ z ∈ interior complexLens, ∀ x ∈ a.source ∩ K, β₂ z = f x → z = pNext ∧ x = y₀) ∧
              (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Ewin.source ∧ Ewin (axis t) = Γ t ∧
                Γ t ∈ Ewin.target ∧ Ewin.symm (Γ t) = axis t) ∧
              K ∩ f ⁻¹' Ewin.target ⊆ a.source ∪ b.source ∧
              (∀ x ∈ a.source, startAxis (a x) ∈ Ewin.source ∧ f x = Ewin (startAxis (a x))) ∧
              (∀ x ∈ b.source, exitAxis (b x) ∈ Ewin.source ∧ f x = Ewin (exitAxis (b x))) ∧
              ((fun z : ℂ => Ewin (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
              (∀ z ∈ complexLens, β₂ z ∈ Ewin.target →
                z ∈ σ '' V ∧ ∃ v ∈ V, v.re ≤ 1 ∧ σ v = z ∧
                  (v,0) ∈ Ewin.source ∧ β₂ z = Ewin (v,0)) ∧
              SecondMoveTail β₂ f Pmove aCap bCap BCap rCap pNext yNext Q₂ a b Ewin
    let EnhancedArcRead := fun (βa : ℂ → ieSet T v) (pa ya : ℂ) (obstacles : Set ℂ) (γa : ℝ → ℂ) =>
      let q := planeCoordinates.symm (upper t₀)
      let cap := g '' closedBall (0 : ℂ) R
      γa 0 = pa ∧ γa 1 = q ∧ Injective γa ∧ ContDiff ℝ ∞ γa ∧
      (∀ t : ℝ, deriv γa t ≠ 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, γa t ∈ interior complexLens) ∧
      deriv (pipingUpperHeight ∘ γa) 1 =
        (planeCoordinates (deriv γa 1)).2 - (1-2*t₀)*(planeCoordinates (deriv γa 1)).1 ∧
      0 < deriv (pipingUpperHeight ∘ γa) 1 ∧
      ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (βa ∘ γa) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour (βa ∘ γa) t (1 : ℝ) ≠ 0) ∧
      IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 => βa (γa t.val)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ complexLens, βa w = βa (γa t) → w = γa t) ∧
      βa (γa 0) = g ya ∧ βa (γa 1) = g (D.Δ t₀) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, βa (γa t) ∈ cap ↔ t = 0 ∨ t = 1) ∧
      (βa ∘ γa) '' Icc (0 : ℝ) 1 ∩ cap = {g ya,g (D.Δ t₀)} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γa t ∉ obstacles)
    let TerminalTransport := fun (βc f : ℂ → ieSet T v) (G B₂ : ℝ → ℂ → ieSet T v)
      (Qw W : Set (ieSet T v)) (pNext yNext : ℂ) (Fs : Set ℂ) (γNext : ℝ → ℂ) =>
      let β₂ := B₂ 1
      let Γ₂ := β₂ ∘ γNext
      EnhancedArcRead β₂ pNext yNext Fs γNext ∧
      (∀ z ∈ complexLens, JFour.IsInteriorPoint (β₂ z)) ∧
      Γ₂ '' Icc (0 : ℝ) 1 ⊆ W ∩ (range S)ᶜ ∩ Qtᶜ ∧
      g '' K ⊆ f '' K ∪ Qw ∧
      (∀ t z x, x ∈ g '' K → (B₂ t z = x ↔ βc z = x)) ∧
      (∀ t z, βc z ∈ g '' K → (B₂ t) =ᶠ[𝓝 z] βc) ∧
      (∀ z, β₂ z ∈ W ↔ βc z ∈ W) ∧
      β₂ '' frontier complexLens ⊆ W ∧
      complexLens ∩ β₂ ⁻¹' W = complexLens \ {p} ∧
      (β₂ '' complexLens) ∩ W = β₂ '' complexLens \ {β₂ p} ∧
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = f q.2} =
        {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y)} ∧
      β₂ pNext = f yNext ∧ β₂ (γNext 0) = f yNext ∧ β₂ (γNext 1) = f (D.Δ t₀) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, β₂ (γNext t) ∈ f '' K ↔ t = 0 ∨ t = 1) ∧
      (Γ₂ '' Icc (0 : ℝ) 1) ∩ (f '' K) = {f yNext,f (D.Δ t₀)} ∧
      K ∩ f ⁻¹' {β₂ (γNext 0)} = {yNext} ∧ K ∩ f ⁻¹' {β₂ (γNext 1)} = {D.Δ t₀} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, f x = β₂ (γNext t) ↔ g x = β₂ (γNext t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ,
        g x = β₂ (γNext t) → ∀ s : ℝ, (G s) =ᶠ[𝓝 x] g) ∧
      (∀ h : f yNext = β₂ pNext,
        IsCompl (mfderiv IPlane JFour β₂ pNext).range
          (((tangentTransport h).toContinuousLinearMap.comp
            (mfderiv IPlane JFour f yNext)).range))
    let SphereQtTail := fun (βc f : ℂ → ieSet T v) (G : ℝ → ℂ → ieSet T v)
      (Pmove O₁ : Set ℂ) (W : Set (ieSet T v)) (pNext yNext : ℂ) (γNext : ℝ → ℂ)
      (aCap bCap : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
      (BCap : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞)
      (rCap : ℝ) =>
      let Sfeet := {z : ℂ | z ∈ interior complexLens ∧ βc z ∈ range S}
      let Fs := {p} ∪ Sfeet
      let Qw := g '' Pmove ∪ f '' Pmove
      let Qstar := Qw ∪ range S
      let Γ := βc ∘ γNext
      Sfeet = {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S} ∧ Fs.Finite ∧
      EnhancedArcRead βc pNext yNext Fs γNext ∧
      Disjoint (Γ '' Icc (0 : ℝ) 1) (range S) ∧
      IsCompact Qstar ∧ Qstarᶜ = W ∩ (range S)ᶜ ∧ Disjoint Qstar (Γ '' Icc (0 : ℝ) 1) ∧
      ∃ (Tarc : PartialDiffeomorph ArcModel JFour ArcParameters (ieSet T v) ∞) (rArc : ℝ),
        (0 < rArc ∧
          (∀ t ∈ Icc (0 : ℝ) 1, Tarc (t,0) = Γ t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => Tarc (s,0)) =ᶠ[𝓝 t] Γ) ∧
          (∀ q : ClosedArcTubeDomain rArc, (q.1.val,q.2.val) ∈ Tarc.source) ∧
          IsClosedEmbedding (fun q : ClosedArcTubeDomain rArc => Tarc (q.1.val,q.2.val)) ∧
          (∀ q : ClosedArcTubeDomain rArc, Tarc (q.1.val,q.2.val) ∉ Qstar) ∧
          (∀ z ∈ Tarc.source, JFour.IsInteriorPoint (Tarc z))) ∧
        ∃ As : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞,
          let Araw := arcSplit.toPartialDiffeomorph.trans Tarc
          (As : (ℂ × ℂ) → ieSet T v) = Araw ∧ (As.symm : ieSet T v → (ℂ × ℂ)) = Araw.symm ∧
          As.source = Araw.source ∩ Araw ⁻¹' Qstarᶜ ∧ As.target = Araw.target ∩ Qstarᶜ ∧
          As.target ⊆ Qstarᶜ ∧ As.target ⊆ W ∩ (range S)ᶜ ∧
          (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ As.source ∧ As (axis t) = Γ t ∧
            Γ t ∈ As.target ∧ As.symm (Γ t) = axis t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, (fun u : ℝ => As (axis u)) =ᶠ[𝓝 t] Γ) ∧
          OriginalImmersionWitness T hT w F f ∧
          Qt ∩ (f '' K) = {f z₀} ∧ Qt ∩ (f '' K) ⊆ range S ∧
          ∃ qT₂ : CellBoundary 3 → ieSet T v,
            ContMDiff SphereModel JFour ∞ qT₂ ∧ range qT₂ = Qt ∧
            ∃ a₂ b₂ δ₂ : ℝ, 0 < a₂ ∧ a₂ < b₂ ∧ b₂ < 1 ∧ 0 < δ₂ ∧
              Disjoint ((βc ∘ γNext) '' (Icc 0 a₂ ∪ Icc b₂ 1)) Qt ∧
              cthickening δ₂ (axis '' Icc a₂ b₂) ⊆
                As.source ∩ As ⁻¹' ((f '' K ∪ βc '' frontier complexLens)ᶜ) ∧
              IsCompact (As '' cthickening δ₂ (axis '' Icc a₂ b₂)) ∧
              Disjoint (As '' cthickening δ₂ (axis '' Icc a₂ b₂))
                (f '' K ∪ βc '' frontier complexLens ∪ Qstar ∪ range S) ∧
              ∃ (P₂ : Set (ℂ × ℂ)) (Φ₂ : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ)))
                (H₂ : ℝ → Diffeomorph JFour JFour (ieSet T v) (ieSet T v) ∞),
                IsCompact P₂ ∧ P₂ ⊆ cthickening δ₂ (axis '' Icc a₂ b₂) ∧
                Disjoint P₂ (axis '' (Icc 0 a₂ ∪ Icc b₂ 1)) ∧
                ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => Φ₂ q.1 q.2) ∧
                ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (Φ₂ q.1).symm q.2) ∧
                Φ₂ 0 = Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞ ∧
                (∀ t x, x ∉ P₂ → Φ₂ t x = x ∧ (Φ₂ t).symm x = x) ∧
                (∀ t, MapsTo (Φ₂ t) As.source As.source ∧ MapsTo (Φ₂ t).symm As.source As.source) ∧
                (∀ t x, (ManifoldArcRealization.arcSplitLinear (Φ₂ t x)).1 =
                  (ManifoldArcRealization.arcSplitLinear x).1) ∧
                ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => H₂ q.1 q.2) ∧
                ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => (H₂ q.1).symm q.2) ∧
                H₂ 0 = Diffeomorph.refl JFour (ieSet T v) ∞ ∧
                (∀ t x, H₂ t x = OpenPartialHomeomorph.extendById As.symm.toOpenPartialHomeomorph (Φ₂ t) x) ∧
                (∀ t x, (H₂ t).symm x = OpenPartialHomeomorph.extendById As.symm.toOpenPartialHomeomorph (Φ₂ t).symm x) ∧
                (∀ t x, x ∈ As.source → H₂ t (As x) = As (Φ₂ t x) ∧ (H₂ t).symm (As x) = As ((Φ₂ t).symm x)) ∧
                IsCompact (As '' P₂) ∧ As '' P₂ ⊆ W ∩ (range S)ᶜ ∧
                Disjoint (As '' P₂) (f '' K ∪ βc '' frontier complexLens ∪ Qstar ∪ range S) ∧
                (∀ t x, x ∉ As '' P₂ → H₂ t x = x ∧ (H₂ t).symm x = x) ∧
                (∀ t x, x ∈ f '' K ∪ βc '' frontier complexLens ∪ Qstar ∪ range S →
                  (fun y => H₂ t y) =ᶠ[𝓝 x] id ∧ (fun y => (H₂ t).symm y) =ᶠ[𝓝 x] id) ∧
                (∀ t s, s ∈ Icc 0 a₂ ∪ Icc b₂ 1 → H₂ t (βc (γNext s)) = βc (γNext s) ∧
                  (H₂ t).symm (βc (γNext s)) = βc (γNext s)) ∧
                (∀ s ∈ Icc (0 : ℝ) 1, H₂ 1 (βc (γNext s)) ∉ Qt) ∧
                ∃ (Csrc₂ : Set ℂ) (B₂ : ℝ → ℂ → ieSet T v),
                  Csrc₂ = complexLens ∩ βc ⁻¹' (As '' P₂) ∧
                  IsCompact Csrc₂ ∧ Csrc₂ ⊆ interior complexLens ∧
                  Continuous (fun q : ℝ × ℂ => B₂ q.1 q.2) ∧
                  (ContMDiff IPlane JFour ∞ βc →
                    ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => B₂ q.1 q.2)) ∧
                  ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => B₂ q.1 q.2) ∧
                  B₂ 0 = βc ∧
                  (∀ t z, z ∈ complexLens → B₂ t z = H₂ t (βc z)) ∧
                  (∀ t z, z ∉ Csrc₂ → B₂ t z = βc z) ∧
                  (∀ t z, z ∉ complexLens → B₂ t z = βc z) ∧
                  (∀ t z y, y ∈ f '' K ∪ Qstar ∪ range S → (B₂ t z = y ↔ βc z = y)) ∧
                  (∀ t z, βc z ∈ f '' K ∪ Qstar ∪ range S → (B₂ t) =ᶠ[𝓝 z] βc) ∧
                  (∀ t s, s ∈ Icc 0 a₂ ∪ Icc b₂ 1 → B₂ t (γNext s) = βc (γNext s)) ∧
                  (∀ t s, s ∈ Icc (0 : ℝ) 1 → B₂ t (γNext s) = H₂ t (βc (γNext s))) ∧
                  (∀ s ∈ Icc (0 : ℝ) 1, B₂ 1 (γNext s) ∉ Qt) ∧
                  IsCompact Qt ∧
                  ∃ hOpen₂ : IsOpen (Qstar ∪ Qt)ᶜ,
                    let Apost := As.trans (H₂ 1).toPartialDiffeomorph
                    ∃ A₂ : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞,
                      A₂ = ManifoldArcRealization.manifoldAmbientWindow Apost (Qstar ∪ Qt)ᶜ hOpen₂ ∧
                      Apost.source = As.source ∧
                      A₂.source = Apost.source ∩ Apost ⁻¹' (Qstar ∪ Qt)ᶜ ∧
                      A₂.target = Apost.target ∩ (Qstar ∪ Qt)ᶜ ∧
                      (∀ x, A₂ x = H₂ 1 (As x)) ∧
                      (∀ y, A₂.symm y = As.symm ((H₂ 1).symm y)) ∧
                      A₂.target ⊆ (Qstar ∪ Qt)ᶜ ∧ A₂.target ⊆ W ∩ (range S)ᶜ ∩ Qtᶜ ∧
                      (∀ s ∈ Icc (0 : ℝ) 1,
                        axis s ∈ A₂.source ∧ A₂ (axis s) = B₂ 1 (γNext s) ∧
                        B₂ 1 (γNext s) ∈ A₂.target ∧ A₂.symm (B₂ 1 (γNext s)) = axis s) ∧
                      ContMDiff IPlane JFour ∞ (B₂ 1) ∧
                      (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour (B₂ 1) z)) ∧
                      ∃ U₂ : Set ℂ, IsOpen U₂ ∧ Csrc₂ ⊆ U₂ ∧ IsCompact (closure U₂) ∧
                        closure U₂ ⊆ interior complexLens ∧
                        let O₂ := O₁ ∪ U₂
                        IsOpen O₂ ∧ IsCompact (closure O₂) ∧ closure O₂ ⊆ interior complexLens ∧
                        EqOn (B₂ 1) d (closure O₂)ᶜ ∧
                        (∀ z ∈ frontier complexLens, (B₂ 1) =ᶠ[𝓝 z] βc) ∧
                        selfPairs (B₂ 1) complexLens = selfPairs βc complexLens ∧
                        {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧ z.2 ∈ K ∧ B₂ 1 z.1 = f z.2} =
                          {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧ z.2 ∈ K ∧ βc z.1 = f z.2} ∧
                        (∀ y ∈ Qstar ∪ range S, (B₂ 1) ⁻¹' {y} = βc ⁻¹' {y}) ∧
                        (∀ z, βc z ∈ f '' K → (B₂ 1) =ᶠ[𝓝 z] βc) ∧
                        TerminalTransport βc f G B₂ Qw W pNext yNext Fs γNext ∧
                        SecondCapTail (B₂ 1) f Pmove aCap bCap BCap rCap Qstar W pNext yNext γNext A₂
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2}.Finite →
    p ∈ interior complexLens → y ∈ ball (0 : ℂ) R →
    D.Δ t₀ ∈ ball (0 : ℂ) R → y ≠ D.Δ t₀ →
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    pipingArcAvoidanceRead D β p y t₀ Favoid γ →
    (∀ z ∈ K, g z = g y → z = y) →
    (∀ z ∈ K, g z = g (D.Δ t₀) → z = D.Δ t₀) →
    (∀ h : g y = β p, IsCompl (mfderiv IPlane JFour β p).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) →
    IsOpen O → IsCompact (closure O) → closure O ⊆ interior complexLens →
    EqOn β d (closure O)ᶜ → ContMDiff IPlane JFour ∞ β →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) →
    IsCompact Q → S s₀ = g z₀ → Continuous β → Continuous γ → range S ⊆ Q → A.target ⊆ Qᶜ →
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ A.source ∧ A (axis t) = β (γ t)) →
    (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ interior complexLens) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ complexLens, β z = β (γ t) → z = γ t) →
    (∀ t ∈ Icc (0 : ℝ) 1, β (γ t) ∈ g '' K ↔ t = 0 ∨ t = 1) →
    (∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, β z = β x → z = x) →
    (selfPairs β complexLens).Finite →
    (∀ z ∈ complexLens, JFour.IsInteriorPoint (β z)) →
    (∀ z ∈ interior complexLens, ∀ x ∈ K, β z = g x →
      x ∈ ball (0 : ℂ) R ∧
      K ∩ g ⁻¹' {β z} = {x} ∧ complexLens ∩ β ⁻¹' {g x} = {z} ∧
      ∀ h : g x = β z, IsCompl (mfderiv IPlane JFour β z).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range)) →
    Continuous S →
    {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S}.Finite →
    Disjoint (β '' interior complexLens) (range S ∩ (g '' K)) →
    OriginalImmersionWitness T hT w F g ∧
    Qt ∩ (g '' K) = {g z₀} ∧ Qt ∩ (g '' K) ⊆ range S ∧
    ∃ qT : CellBoundary 3 → ieSet T v,
      ContMDiff SphereModel JFour ∞ qT ∧ range qT = Qt ∧
      ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < δ ∧
        Disjoint ((β ∘ γ) '' (Icc 0 a ∪ Icc b 1)) Qt ∧
        cthickening δ (axis '' Icc a b) ⊆
          A.source ∩ A ⁻¹' ((g '' K ∪ β '' frontier complexLens)ᶜ) ∧
        IsCompact (A '' cthickening δ (axis '' Icc a b)) ∧
        Disjoint (A '' cthickening δ (axis '' Icc a b))
          (g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S) ∧
        ∃ (P : Set (ℂ × ℂ)) (Φ : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ)))
          (H : ℝ → Diffeomorph JFour JFour (ieSet T v) (ieSet T v) ∞),
          IsCompact P ∧ P ⊆ cthickening δ (axis '' Icc a b) ∧
          Disjoint P (axis '' (Icc 0 a ∪ Icc b 1)) ∧
          ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => Φ q.1 q.2) ∧
          ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (Φ q.1).symm q.2) ∧
          Φ 0 = Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞ ∧
          (∀ t x, x ∉ P → Φ t x = x ∧ (Φ t).symm x = x) ∧
          (∀ t, MapsTo (Φ t) A.source A.source ∧ MapsTo (Φ t).symm A.source A.source) ∧
          (∀ t x, (ManifoldArcRealization.arcSplitLinear (Φ t x)).1 =
            (ManifoldArcRealization.arcSplitLinear x).1) ∧
          ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => H q.1 q.2) ∧
          ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => (H q.1).symm q.2) ∧
          H 0 = Diffeomorph.refl JFour (ieSet T v) ∞ ∧
          (∀ t x, H t x = OpenPartialHomeomorph.extendById A.symm.toOpenPartialHomeomorph (Φ t) x) ∧
          (∀ t x, (H t).symm x = OpenPartialHomeomorph.extendById A.symm.toOpenPartialHomeomorph (Φ t).symm x) ∧
          (∀ t x, x ∈ A.source → H t (A x) = A (Φ t x) ∧ (H t).symm (A x) = A ((Φ t).symm x)) ∧
          IsCompact (A '' P) ∧
          Disjoint (A '' P) (g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S) ∧
          (∀ t x, x ∉ A '' P → H t x = x ∧ (H t).symm x = x) ∧
          (∀ t x, x ∈ g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S →
            (fun y => H t y) =ᶠ[𝓝 x] id ∧ (fun y => (H t).symm y) =ᶠ[𝓝 x] id) ∧
          (∀ t s, s ∈ Icc 0 a ∪ Icc b 1 → H t (β (γ s)) = β (γ s) ∧
            (H t).symm (β (γ s)) = β (γ s)) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, H 1 (β (γ s)) ∉ Qt) ∧
          ∃ (Csrc : Set ℂ) (B : ℝ → ℂ → ieSet T v),
            Csrc = complexLens ∩ β ⁻¹' (A '' P) ∧
            IsCompact Csrc ∧ Csrc ⊆ interior complexLens ∧
            Continuous (fun q : ℝ × ℂ => B q.1 q.2) ∧
            (ContMDiff IPlane JFour ∞ β →
              ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => B q.1 q.2)) ∧
            B 0 = β ∧
            (∀ t z, z ∈ complexLens → B t z = H t (β z)) ∧
            (∀ t z, z ∉ Csrc → B t z = β z) ∧
            (∀ t z, z ∉ complexLens → B t z = β z) ∧
            (∀ t z y, y ∈ g '' K ∪ Q ∪ range S → (B t z = y ↔ β z = y)) ∧
            (∀ t z, β z ∈ g '' K ∪ Q ∪ range S → (B t) =ᶠ[𝓝 z] β) ∧
            (∀ t s, s ∈ Icc 0 a ∪ Icc b 1 → B t (γ s) = β (γ s)) ∧
            (∀ t s, s ∈ Icc (0 : ℝ) 1 → B t (γ s) = H t (β (γ s))) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, B 1 (γ s) ∉ Qt) ∧
            IsCompact Qt ∧
            ∃ hOpen : IsOpen (Q ∪ Qt)ᶜ,
              let A₁ := A.trans (H 1).toPartialDiffeomorph
              ∃ AQt : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞,
                AQt = ManifoldArcRealization.manifoldAmbientWindow A₁ (Q ∪ Qt)ᶜ hOpen ∧
                A₁.source = A.source ∧
                AQt.source = A₁.source ∩ A₁ ⁻¹' (Q ∪ Qt)ᶜ ∧
                AQt.target = A₁.target ∩ (Q ∪ Qt)ᶜ ∧
                (∀ x, AQt x = H 1 (A x)) ∧
                (∀ y, AQt.symm y = A.symm ((H 1).symm y)) ∧
                AQt.target ⊆ (Q ∪ Qt)ᶜ ∧
                (∀ s ∈ Icc (0 : ℝ) 1,
                  axis s ∈ AQt.source ∧ AQt (axis s) = B 1 (γ s) ∧
                  B 1 (γ s) ∈ AQt.target ∧ AQt.symm (B 1 (γ s)) = axis s) ∧
                ContMDiff IPlane JFour ∞ (B 1) ∧
                (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour (B 1) z)) ∧
                ∃ U : Set ℂ, IsOpen U ∧ Csrc ⊆ U ∧ IsCompact (closure U) ∧
                  closure U ⊆ interior complexLens ∧
                  let O₁ := O ∪ U
                  IsOpen O₁ ∧ IsCompact (closure O₁) ∧ closure O₁ ⊆ interior complexLens ∧
                    EqOn (B 1) d (closure O₁)ᶜ ∧
                (∀ z ∈ frontier complexLens, (B 1) =ᶠ[𝓝 z] β) ∧
                selfPairs (B 1) complexLens = selfPairs β complexLens ∧
                {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧ z.2 ∈ K ∧ B 1 z.1 = g z.2} =
                  {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧ z.2 ∈ K ∧ β z.1 = g z.2} ∧
                (∀ y ∈ Q ∪ range S, (B 1) ⁻¹' {y} = β ⁻¹' {y}) ∧
                (∀ z, β z ∈ g '' K → (B 1) =ᶠ[𝓝 z] β) ∧
                  ∃ (aCap bCap : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
                    (BCap : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞)
                    (RsrcCap rCap : ℝ) (hrCap : 0 < rCap) (Pmove : Set ℂ) (G : ℝ → ℂ → (ieSet T v)),
                    (0 : ℂ) ∈ aCap.target ∧ (0 : ℂ) ∈ bCap.target ∧
                    aCap.symm 0 = y ∧ bCap.symm 0 = D.Δ t₀ ∧
                    aCap.source ⊆ ball (0 : ℂ) R ∧ bCap.source ⊆ ball (0 : ℂ) R ∧
                    Disjoint aCap.source bCap.source ∧
                    Disjoint aCap.source (g ⁻¹' ((B 1) '' frontier complexLens)) ∧
                    BCap.target ⊆ AQt.target ∧
                    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ BCap.source ∧ BCap (axis t) = (B 1) (γ t) ∧
                      BCap.symm ((B 1) (γ t)) = axis t) ∧
                    K ∩ g ⁻¹' BCap.target ⊆ aCap.source ∪ bCap.source ∧
                    (∀ x ∈ aCap.source, CoreReembedding.ActualArcCassonTransport.startAxis (aCap x) ∈ BCap.source ∧
                      g x = BCap (CoreReembedding.ActualArcCassonTransport.startAxis (aCap x))) ∧
                    (∀ x ∈ bCap.source, CoreReembedding.ActualArcCassonTransport.exitAxis (bCap x) ∈ BCap.source ∧
                      g x = BCap (CoreReembedding.ActualArcCassonTransport.exitAxis (bCap x))) ∧
                    (∀ z ∈ complexLens, (B 1) z ∈ BCap.target →
                      ∃ v : ℂ, (v,0) ∈ BCap.source ∧ v.re ≤ 1 ∧ (B 1) z = BCap (v,0)) ∧
                    0 < RsrcCap ∧ 4*rCap < RsrcCap ∧ rCap < 1 ∧
                    closedBall (0 : ℂ) RsrcCap ⊆ aCap.target ∩ bCap.target ∧
                    (∀ s ∈ Icc (0 : ℝ) (1+rCap^2), ∀ w : ℂ, ‖w‖ ≤ 4*rCap → ((s : ℂ),w) ∈ BCap.source) ∧
                    Pmove = aCap.symm '' closedBall (0 : ℂ) (4*rCap) ∧ IsCompact Pmove ∧ Pmove ⊆ aCap.source ∧
                    ContMDiff (𝓘(ℝ,ℝ).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => G q.1 q.2) ∧
                    G 0 = g ∧ (∀ t : ℝ, EqOn (G t) g Pmoveᶜ) ∧
                    (∀ (t : ℝ) (x : ℂ), x ∈ K →
                      Injective (mfderiv IPlane JFour (G t) x) ∧ JFour.IsInteriorPoint (G t x)) ∧
                    (∀ (t : ℝ) (x : ℂ), x ∈ aCap.source →
                      StraightArcCassonMove.move rCap hrCap t (aCap x) ∈ BCap.source ∧
                      G t x = BCap (StraightArcCassonMove.move rCap hrCap t (aCap x))) ∧
                    (∀ x ∈ K, ∀ x' ∈ K, G 1 x = G 1 x' ↔ g x = g x' ∨
                      StraightArcWholeMove.crossingPair aCap.toOpenPartialHomeomorph bCap.toOpenPartialHomeomorph rCap x x' ∨
                      StraightArcWholeMove.crossingPair aCap.toOpenPartialHomeomorph bCap.toOpenPartialHomeomorph rCap x' x) ∧
                    (∀ x ∈ K, ∀ z ∈ complexLens, G 1 x = (B 1) z ↔ x ∉ aCap.source ∧ g x = (B 1) z) ∧
                    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ (B 1) q.1 = G 1 q.2} =
                      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ (B 1) q.1 = g q.2} \ {(p,y)} ∧
                    (∀ t : ℝ, Disjoint ((G t) '' Pmove) (Q ∪ Qt) ∧
                      K ∩ (G t) ⁻¹' (Q ∪ Qt) = K ∩ g ⁻¹' (Q ∪ Qt) ∧ ((G t) '' K) ∩ (Q ∪ Qt) = (g '' K) ∩ (Q ∪ Qt)) ∧
                    (∀ t : ℝ, ∀ s : CellBoundary 3, ∀ x : ℂ, S s = G t x ↔ S s = g x) ∧
                    (∀ (t : ℝ) (x : ℂ), g x ∈ (Q ∪ Qt) → (G t) =ᶠ[𝓝 x] g) ∧
                    (∀ (t : ℝ) (x : ℂ), g x ∈ (B 1) '' frontier complexLens → (G t) =ᶠ[𝓝 x] g) ∧
                    (∀ (t : ℝ) (x : ℂ), x ∈ sphere (0 : ℂ) R → (G t) =ᶠ[𝓝 x] g) ∧
                    let uPlus := aCap.symm (rCap : ℂ)
                    let uMinus := aCap.symm ((-rCap : ℝ) : ℂ)
                    let vPlus := bCap.symm ((rCap : ℂ) * Complex.I)
                    let vMinus := bCap.symm (((-rCap : ℝ) : ℂ) * Complex.I)
                    let qPlus := BCap (1, (rCap : ℂ))
                    let qMinus := BCap (1, ((-rCap : ℝ) : ℂ))
                    let newPairs : Set (ℂ × ℂ) := {(uPlus,vPlus), (vPlus,uPlus), (uMinus,vMinus), (vMinus,uMinus)}
                    let newImages : Set (ieSet T v) := {qPlus, qMinus}
                    uPlus ∈ K ∧ uMinus ∈ K ∧ vPlus ∈ K ∧ vMinus ∈ K ∧
                    uPlus ≠ uMinus ∧ uPlus ≠ vPlus ∧ uPlus ≠ vMinus ∧
                    uMinus ≠ vPlus ∧ uMinus ≠ vMinus ∧ vPlus ≠ vMinus ∧ qPlus ≠ qMinus ∧
                    G 1 uPlus = qPlus ∧ G 1 vPlus = qPlus ∧ G 1 uMinus = qMinus ∧ G 1 vMinus = qMinus ∧
                    K ∩ (G 1) ⁻¹' {qPlus} = {uPlus,vPlus} ∧
                    K ∩ (G 1) ⁻¹' {qMinus} = {uMinus,vMinus} ∧
                    selfPairs (G 1) K = selfPairs g K ∪ newPairs ∧
                    doublePointImages (G 1) K = doublePointImages g K ∪ newImages ∧
                    Disjoint newPairs (selfPairs g K) ∧
                    Disjoint newImages (doublePointImages g K ∪ ((Q ∪ Qt) ∪ (B 1) '' complexLens)) ∧
                    selfTriples (G 1) K = selfTriples g K ∧
                    ((selfPairs g K).Finite → (selfPairs (G 1) K).Finite) ∧
                    ((doublePointImages g K).Finite → (doublePointImages (G 1) K).Finite) ∧
                    (selfTriples g K = ∅ → selfTriples (G 1) K = ∅) ∧
                    let f := G 1
                    let c := BCap.symm
                    qPlus ∈ BCap.target ∧ qMinus ∈ BCap.target ∧
                    c qPlus = (1, (rCap : ℂ)) ∧ c qMinus = (1, ((-rCap : ℝ) : ℂ)) ∧
                    (∀ x y : ℂ, (x,y) ∈ newPairs → ∀ h : f x = f y,
                      IsCompl (mfderiv IPlane JFour f x).range
                        (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range)) ∧
                    (∃ (hPlus : f uPlus = f vPlus) (hMinus : f uMinus = f vMinus),
                      let sigmaPlus := nativeChartPlaneCoefficient c f f uPlus vPlus hPlus
                      let sigmaMinus := nativeChartPlaneCoefficient c f f uMinus vMinus hMinus
                      (sigmaPlus = 1 ∨ sigmaPlus = -1) ∧ sigmaMinus = -sigmaPlus ∧
                      nativeChartPlaneCoefficient c f f vPlus uPlus hPlus.symm = sigmaPlus ∧
                      nativeChartPlaneCoefficient c f f vMinus uMinus hMinus.symm = sigmaMinus) ∧
                    (NativeSelfTransverse g K → NativeSelfTransverse f K) ∧
                  {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ B 1 q.1 = G 1 q.2} =
                    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y)} ∧
                  (∀ t : ℝ, K ∩ (G t) ⁻¹' Qt = K ∩ g ⁻¹' Qt ∧
                    ((G t) '' K) ∩ Qt = (g '' K) ∩ Qt) ∧
                  (∀ (t : ℝ) (z : ℂ), g z ∈ Qt → (G t) =ᶠ[𝓝 z] g) ∧
                  OriginalImmersionWitness T hT w F (G 1) ∧
                  (∀ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
                    (1/8,7/36) ∈ ψ.source →
                    ψ (1/8,7/36) = originalDiskGluing T w (originalHit T w) →
                    diskChartedC3 T w (fun z : OriginalExpandedDisk T w => G 1 z) ψ
                      =ᶠ[𝓝 nativeCrossing]
                    diskChartedC3 T w (fun z : OriginalExpandedDisk T w => g z) ψ) ∧
                  let W := (g '' Pmove ∪ (G 1) '' Pmove)ᶜ
                  IsOpen W ∧ (B 1) '' frontier complexLens ⊆ W ∧
                  complexLens ∩ (B 1) ⁻¹' W = complexLens \ {p} ∧
                  ((B 1) '' complexLens) ∩ W = (B 1) '' complexLens \ {(B 1) p} ∧
                  (∀ q ∈ W, ∀ x : ℂ, G 1 x = q ↔ g x = q) ∧
                  (∀ q ∈ W, (G 1) ⁻¹' {q} = g ⁻¹' {q} ∧
                    K ∩ (G 1) ⁻¹' {q} = K ∩ g ⁻¹' {q}) ∧
                  (∀ q ∈ W, ∀ x : ℂ, g x = q → ∀ t : ℝ, (G t) =ᶠ[𝓝 x] g) ∧
                  (∀ z ∈ complexLens, JFour.IsInteriorPoint (B 1 z)) ∧
                  (∀ pNext yNext : ℂ,
                    pNext ∈ interior complexLens → yNext ∈ K → B 1 pNext = G 1 yNext →
                    yNext ∈ ball (0 : ℂ) R ∧
                    ∃ γNext : ℝ → ℂ,
                      pipingArcAvoidanceRead D (B 1) pNext yNext t₀ {p} γNext ∧
                      ((B 1) ∘ γNext) '' Icc (0 : ℝ) 1 ⊆ W ∧
                      B 1 (γNext 0) = G 1 yNext ∧
                      B 1 (γNext 1) = G 1 (D.Δ t₀) ∧
                      (∀ t ∈ Icc (0 : ℝ) 1,
                        B 1 (γNext t) ∈ (G 1) '' K ↔ t = 0 ∨ t = 1) ∧
                      (((B 1) ∘ γNext) '' Icc (0 : ℝ) 1) ∩ ((G 1) '' K) =
                        {G 1 yNext, G 1 (D.Δ t₀)} ∧
                      K ∩ (G 1) ⁻¹' {B 1 (γNext 0)} = {yNext} ∧
                      K ∩ (G 1) ⁻¹' {B 1 (γNext 1)} = {D.Δ t₀} ∧
                      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ,
                        G 1 x = B 1 (γNext t) ↔ g x = B 1 (γNext t)) ∧
                      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ,
                        g x = B 1 (γNext t) → ∀ s : ℝ, (G s) =ᶠ[𝓝 x] g) ∧
                      (∀ h : G 1 yNext = B 1 pNext,
                        IsCompl (mfderiv IPlane JFour (B 1) pNext).range
                          (((tangentTransport h).toContinuousLinearMap.comp
                            (mfderiv IPlane JFour (G 1) yNext)).range)) ∧
                      SphereQtTail (B 1) (G 1) G Pmove (O ∪ U) W pNext yNext γNext aCap bCap BCap rCap) :=
  originalFingerAccumulatedRoomTarget_literal.mp originalFingerAccumulatedRoomTarget_holds

end Poincare4D.ActualOriginalFingerAccumulatedRoom

#print axioms Poincare4D.ActualOriginalFingerAccumulatedRoom.exact_raw_accumulated_room
#print axioms Poincare4D.ActualOriginalFingerAccumulatedRoom.exact_raw_original_finger_accumulated_room
