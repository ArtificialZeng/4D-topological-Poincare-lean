import OriginalSignedCornerAtTarget
import OriginalPairCornerThickeningTarget
import OriginalWhitneyThickenedAtTarget
import RepairedSphereAtTarget
import OriginalRetainedUnitMain
import NativeSpherePositiveFrameMain
import NativeSphereCoefficientGermMain
import MaskedResidualGlobalSignsMain
import OriginalIncomingOrientationMain
import ExpandedSphereResidualMain
import OriginalMaskedSphereMain
import OriginalTwoCapUnitNativeMain
import OriginalMixedHitApplicationMain
import MaskedTwoCapSphereMain
import OriginalWhitneyThickenedSelectedTarget
import OriginalSignedWhitneyCornersTarget
import NativeWhitneyJointFramedReplacementFromPairTarget
import OriginalWhitneyThickenedFamilyTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)
namespace Poincare4D.ActualOriginalWhitneyJointFramedFamily
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs sphereDoubleImages)
open ActualImmersionSelfPairs (doublePointImages NativeSelfTransverse tangentTransport selfPairs)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistSphereReadRetained (correctedSphereRead correctedAddedHitGeometry)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell correctedMixedDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier upperFrontier circleFrontier sameSourceDiskHomeo)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualFiniteTripleExclusion (selfTriples)
open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)

open ActualNativeWhitneyCapClosedCells (CapClosedCellFamily)
open ActualNativeWhitneyCapPuncturedSource (capPuncturedSource capPuncturedSourceProperty)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceBlendNonzero originalSpliceLeft originalSpliceMiddle originalSpliceRight
    signedSpliceNative originalSmoothSplice smoothSpliceFixedRegion originalFrontierSpliceHomotopy)
open ActualNativeWhitneySmoothSpliceTransport
  (selectedOriginalSmoothSplice correctedSmoothSpliceProperty correctedSpliceDisk correctedSpliceLift)
open ActualNativeWhitneySpliceTerminalTube (CorrectedContinuousFrameTube)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame)
open ActualNativeWhitneyTerminalTubeProtected (terminalTubeFirstRead)
open ActualNativeWhitneyTerminalTubeAfterReplacement (terminalTubeAfterReplacementProperty)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase)
open ActualIntegerFramingObstruction (Punctured diskTrivialization integerWinding)

/-- Complete output of the frozen same-pair joint framed supplier, with no hidden success input. -/
def jointFramedPairOutput {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) : Prop :=
    ∃ (D : ProtectedOriginalSignedBoundaryData S g R E i j)
      (C : CorrectedOriginalWhitneyData D),
      let d := correctedMixedDisk C
      let x := fun q : addedSource C.m => lowerTwistFitSource C.δ q.val
      (∀ t ∈ Icc (0 : ℝ) 1, D.Δ t ∈ ball (0 : ℂ) R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℂ) R,
        g y = g (D.Δ t) → y = D.Δ t) ∧
      correctedSphereRead C ∧ correctedAddedHitGeometry C ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) ∧
      (∀ side : Bool, signedSpliceBlendNonzero D.β side D.η
        (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) ∧
      ∃ v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)),
      selectedOriginalSmoothSplice D v ∧ correctedSmoothSpliceProperty C v ∧
      ∃ (s : addedSource C.m → CellBoundary 3) (h : ∀ q, S (s q) = d (x q))
        (V : addedSource C.m → Set X)
        (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q)),
        let Q := ⋃ q, mixedCell (P q).plumbing
        (addedSource C.m).Finite ∧ Injective (d ∘ x) ∧
        Pairwise (fun q q' => Disjoint (mixedCell (P q).plumbing) (mixedCell (P q').plumbing)) ∧
        IsCompact Q ∧ Disjoint Q (d '' frontier complexLens ∪
          (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)) ∧
        ∃ (O : Set ℂ) (β : ℂ → X),
          let feet := (Prod.fst '' selfPairs β complexLens) ∪
            (Prod.snd '' selfPairs β complexLens)
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ interior complexLens ∧
          RelativeReplacement d β O ∧ EqOn β d (closure O)ᶜ ∧
          (∀ z ∈ frontier complexLens, β =ᶠ[𝓝 z] d) ∧
          EqOn β D.β (frontier complexLens) ∧
          ContMDiff IPlane JFour ∞ β ∧
          (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) ∧
          (∀ z ∈ complexLens, JFour.IsInteriorPoint (β z)) ∧
          NativeSelfTransverse β complexLens ∧ selfTriples β complexLens = ∅ ∧
          (selfPairs β complexLens).Finite ∧
          (doublePointImages β complexLens).Finite ∧ feet.Finite ∧ feet ⊆ interior complexLens ∧
          (∀ z ∈ frontier complexLens, ∀ y ∈ complexLens, β z = β y → z = y) ∧
          MapsTo β (closure O) Qᶜ ∧
          MapsTo β (closure O)
            (Q ∪ (g '' sphere (0 : ℂ) R ∪ doublePointImages g (closedBall (0 : ℂ) R)))ᶜ ∧
          (∀ z ∈ interior complexLens, β z ∈ g '' closedBall (0 : ℂ) R → z ∈ O) ∧
          (∀ q, complexLens ∩ β ⁻¹' mixedCell (P q).plumbing =
            closedBall (x q) (P q).plumbing.plumbing.radius ∧
            β '' complexLens ∩ mixedCell (P q).plumbing =
              d '' complexLens ∩ mixedCell (P q).plumbing) ∧
          PlaneMixedSurjectiveOn β g (interior complexLens ×ˢ closedBall (0 : ℂ) R) ∧
          (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, ∀ hg : g y = β z,
            IsCompl (mfderiv IPlane JFour β z).range
              (((tangentTransport hg).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
          {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧
            p.2 ∈ closedBall (0 : ℂ) R ∧ β p.1 = g p.2}.Finite ∧
          Disjoint (β '' interior complexLens) (g '' sphere (0 : ℂ) R) ∧
          Disjoint (β '' interior complexLens) (doublePointImages g (closedBall (0 : ℂ) R)) ∧
          (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, β z = g y →
            y ∈ ball (0 : ℂ) R ∧
            (∀ y' ∈ closedBall (0 : ℂ) R, g y' = g y → y' = y) ∧
            (∀ z' ∈ complexLens, β z' = β z → z' = z)) ∧
          {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S}.Finite ∧
          Disjoint (β '' interior complexLens) (range S ∩ (g '' closedBall (0 : ℂ) R)) ∧
          ∃ N : CapClosedCellFamily β g R Q,
            capPuncturedSourceProperty N ∧
            let dₘ := correctedSpliceDisk C
            let e := sameSourceDiskHomeo D.χ
            let p := circleFrontier D.χ D.comparison
            let mark := fun a : Frontier =>
              (⟨frontierBase a,Submodule.Quotient.mk (correctedSpliceLift C v 1 a)⟩ :
                NormalTotal dₘ complexLens)
            ∃ loop : C(Circle,Punctured),
              (∀ u, (loop u).val = (diskTrivialization C.coordinates (mark (p u))).2) ∧
              C.newLoop.Homotopic loop ∧ integerWinding loop = 0 ∧
              ∃ (boundary : ActualBoundarySection dₘ complexLens e)
                (w : ∀ z : complexLens, DiskNormalQuotient dₘ z),
                (∀ u, (⟨boundaryBase e u,boundary.value u⟩ : NormalTotal dₘ complexLens) = mark (p u)) ∧
                Continuous (fun z : complexLens => (⟨z,w z⟩ : NormalTotal dₘ complexLens)) ∧
                (∀ z, w z ≠ 0) ∧ (∀ u, w (boundaryBase e u) = boundary.value u) ∧
                (∀ a : Frontier, (⟨frontierBase a,w (frontierBase a)⟩ :
                  NormalTotal dₘ complexLens) = mark a) ∧
                ∃ (F : WhitneyContinuousNormalFrame C.coordinates w)
                  (Pₜ : CorrectedContinuousFrameTube C w F),
                  (∀ z, F.fiber z 1 = w z) ∧
                  (∀ z, 0 < LinearMap.det (F.complexChange z : ℂ →ₗ[ℝ] ℂ)) ∧
                  (∀ a : Frontier, (⟨frontierBase a,F.fiber (frontierBase a) 1⟩ :
                    NormalTotal dₘ complexLens) = mark a) ∧
                  terminalTubeFirstRead v Pₜ ∧ terminalTubeAfterReplacementProperty v Pₜ β O Q

end Poincare4D.ActualOriginalWhitneyJointFramedFamily

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalWhitneyJointFramedFamily
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary loopCircle)
open Poincare4D.WhitneyBoundaryCircle
open ActualOriginalCleanBoundaryArcs (repairedSphereAtWithCleanArcsProperty cleanArcPairProperty)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualSelectedSphereRelativeSelfCleaning (NativeSphereSelfTransverse)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualOriginalResidualGroupLabels (retainedUnitWhiskers selectedResidualWhiskerClause)
open WhiskeredWhitney
open ActualOriginalRepairedSphereLedger (repairedSphereAtProperty)
open ActualOriginalMatchedWhitneyCircle (repairedSphereAtWithMatchedCirclesProperty matchedCircleForPairProperty)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualOriginalSignedWhitneyCorners (repairedSphereAtWithSignedCornersProperty)
open ActualCompressionCapSign (positiveFrame)

def repairedSphereAtWithJointFramedProperty {X J : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] [Fintype J]
    (S : C(CellBoundary 3,X)) (g : ℂ → X) (R : ℝ)
    (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
    (E : Option (Sum J J) ≃ expandedSphereHits S g R)
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = g (y0:ℂ))
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (mu : J → ℤ) (sigmaUnit : ℤ) : Prop :=
  let f : C(closedBall (0:ℂ) R,X) := ⟨fun y => g y.val,hg⟩
  ∃ S' : C(CellBoundary 3,X), ContMDiff SphereModel JFour ∞ S' ∧
    (∀ p, Injective (mfderiv SphereModel JFour S' p)) ∧
    (∀ p, JFour.IsInteriorPoint (S' p)) ∧ NativeSphereSelfTransverse S' ∧
    ({pq : CellBoundary 3 × CellBoundary 3 | pq.1 ≠ pq.2 ∧ S' pq.1 = S' pq.2}).Finite ∧
    ∃ H : C(unitInterval × CellBoundary 3,X),
      (∀ p, H (0,p) = S p ∧ H (1,p) = S' p) ∧
      ∃ V : Set (CellBoundary 3), IsOpen V ∧
        (∀ i, (E i).val.1 ∈ V) ∧ qUnit ∈ V ∧
        (∀ t p, p ∈ V → H (t,p) = S p) ∧
        (∀ t p, JFour.IsInteriorPoint (H (t,p))) ∧
        (∀ t p (y : closedBall (0:ℂ) R), H (t,p) = g (y:ℂ) ↔
          ∃ i, (p,y) = (E i).val) ∧
        ∃ E' : Option (Sum J J) ≃ expandedSphereHits S' g R,
          (∀ i, (E' i).val = (E i).val) ∧
          (E' none).val = (qUnit,y0) ∧
          (∀ i, S' (E' i).val.1 = S (E i).val.1) ∧
          Injective (fun i => S' (E' i).val.1) ∧
          (∀ p ∈ V, S' =ᶠ[𝓝 p] S) ∧
          (∀ p ∈ V, mfderiv SphereModel JFour S' p = mfderiv SphereModel JFour S p) ∧
          (∀ (i : Option (Sum J J)) (u wFrame : EuclideanSpace ℝ (Fin 2)),
            orientedSpherePlaneCoefficient oX S' g (E' i).val.1
              (E' i).val.2 (E' i).property u wFrame =
            orientedSpherePlaneCoefficient oX S g (E i).val.1
              (E i).val.2 (E i).property u wFrame) ∧
          cleanArcPairProperty S' g R E' ∧
          ∃ hu' : S' qUnit = g (y0:ℂ),
            NativeMixedSurjectiveOn g S' {((y0:ℂ),qUnit)} ∧
            selectedResidualWhiskerClause S' f E' qUnit y0 hu' mu sigmaUnit ∧
            (∀ L : Option (Sum J J) → FundamentalGroup X (f y0),
              (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
                  (E i).property p q) →
              ∀ i (p : Path qUnit (E' i).val.1) (q : Path y0 (E' i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S' f qUnit y0 hu')
                  (E' i).property p q) ∧
            (∀ L : Option (Sum J J) → FundamentalGroup X (f y0),
              (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
                  (E i).property p q) →
              ∀ i j : Option (Sum J J), i ≠ j → L i = L j →
                matchedCircleForPairProperty S' g R E' i j) ∧
            ∀ L : Option (Sum J J) → FundamentalGroup X (f y0),
              (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
                  (E i).property p q) →
              ∀ k : J, L (some (Sum.inl k)) = L (some (Sum.inr k)) →
                matchedCircleWithBothThickeningsForPairProperty S' g R E'
                  (some (Sum.inl k)) (some (Sum.inr k)) ∧
                jointFramedPairOutput oX S' g R E' (some (Sum.inl k)) (some (Sum.inr k))


def originalWhitneyJointFramedAtTarget : Prop :=
  ∀ (X J : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] [Fintype J]
    (S : C(CellBoundary 3,X)) (g : ℂ → X) (R : ℝ)
    (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
    (E : Option (Sum J J) ≃ expandedSphereHits S g R)
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = g (y0:ℂ))
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (mu : J → ℤ) (sigmaUnit : ℤ),
    0 < R → ContMDiff IPlane JFour ∞ g →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (ActualImmersionSelfPairs.doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    (∀ k, mu k = 1 ∨ mu k = -1) →
    (∀ k : J, ∀ u w : EuclideanSpace ℝ (Fin 2),
      let i : Option (Sum J J) := some (Sum.inl k)
      positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = -mu k) →
    (∀ k : J, ∀ u w : EuclideanSpace ℝ (Fin 2),
      let i : Option (Sum J J) := some (Sum.inr k)
      positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = mu k) →
    ActualOriginalWhitneyThickenedFamily.repairedSphereAtWithThickenedCornersProperty S g R hg E qUnit y0 hu oX mu sigmaUnit →
    repairedSphereAtWithJointFramedProperty S g R hg E qUnit y0 hu oX mu sigmaUnit

end Poincare4D.ActualOriginalWhitneyJointFramedFamily
#print axioms Poincare4D.ActualOriginalWhitneyJointFramedFamily.originalWhitneyJointFramedAtTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalWhitneyJointFramedFamily
open ActualOriginalCanonicalBoundaryJet ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualOriginalMarkedBoundarySolidTorus ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryPlacement
open ActualOriginalBoundaryPlacementAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalSameCapBoundaryFrame
open ActualOriginalSupportedWholeImageSDR ActualSupportedTwoStageSDR
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility ActualRealizedPlumbingCut ActualPlumbingCutPresentation
open ActualOriginalSupportedOverlap ActualSupportedCrossOverlapScaling ActualSupportedInnerEndpointCollars
open ActualOriginalFiniteSupportedKIsotopy ActualSupportedEndpointMatchingWindows
open ActualFootProductIsotopy ActualOriginalSupportedEndpointCollars
open ActualOriginalInteriorSelfPlumbing
open ActualOriginalClosedMixedPairs
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour ICoord)


open ManifoldRelativeImmersion (RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)

open ActualNativeCellCollapse
open ActualNativeNormalLinearization
open ActualCanonicalPatchRebuild
open ActualCanonicalResidualTubes
open ActualOriginalSourceGraph
open ActualOriginalPatchGluing
open ActualOriginalOpenNeighborhood
open ActualOriginalTubeWindows
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)


open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

open ActualOriginalBoundarySelfCleaning
open ActualOriginalFiniteSelfPlumbing
open ActualOriginalOpposingCleanRadius
open ActualOriginalCutOpposingSelfPlumbing
open ActualOriginalCutMixedSource
open ActualOriginalJointPlumbing
open ActualOriginalJointWholeSource
open ActualOriginalJointResidual
open ActualOriginalResidualBoundary
open ActualOriginalResidualNormalTubes
open ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition
open ActualOriginalPlumbingNormalLoop
open ActualOriginalFootProduct ActualOriginalFootCell ActualOriginalAttachingCollar ActualOriginalFiniteCollars ActualOriginalOpenWindows

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualOriginalSameCapCanonicalRealization
open ActualOriginalAnnularMarkedCollar ActualSameGProtectedAmbientCollar
open ActualOriginalProtectedAmbientCollar ActualProtectedMarkedWholeCut
open ActualOriginalProtectedMarkedWholeCut ActualProtectedRoundMarkedWholeCut ActualSameGMarkedRadialGauge

open ActualSameGProtectedNormalField ActualSameGProtectedAmbientCollar
open ActualSameGGlobalPushOff ActualRoundMarkerPullback ActualOriginalProtectedRoundMarkedWholeCut

open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

open ActualOriginalProtectedFieldEuler ActualSameGMixedHitContinuation

open ActualOriginalMixedHitApplication ActualMaskedTwoCapSphere ActualTwoCapCompressionSphere
open ActualIncomingJointCollar ActualRoundedCompressionProfiles

open ActualOriginalMaskedSphereApplication ActualExpandedSphereResidualLedger
open ActualCompressionCapPairing (lowerCore upperCore)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)

open ActualOriginalExpandedSphereLedgerApplication ActualNativeChartGlobalSignBridge
open ActualOriginalResidualGroupLabels (selectedResidualWhiskerClause)

def selectedJointFramedSphereProperty (cap g : ℂ → X)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (χ : ℂ → ℝ) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (r R κ : ℝ) (β : Circle) (δ a b etaOld : ℝ)
    (e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r))
    (y0 : closedBall (0:ℂ) R)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (mu : cutIndex cap g r → ℤ) : Prop :=
        let S := fun v : ℂ => ActualMaskedCapSphereFeet.selectedSphere c G χ κ β δ a b v
        ∃ (eta : ℝ) (_heta : 0<eta) (hetaOld : eta<etaOld),
          let oldv : ball (0:ℂ) eta → ball (0:ℂ) etaOld :=
            fun v=>⟨v.val,ball_subset_ball hetaOld.le v.property⟩
          ∃ (qUnit : CellBoundary 3)
            (qLower qUpper : ball (0:ℂ) eta → cutIndex cap g r → CellBoundary 3)
            (E : ∀ v : ball (0:ℂ) eta,
              Option (Sum (cutIndex cap g r) (cutIndex cap g r)) ≃ expandedSphereHits (S v.val) g R),
            |CompressionSphere.sh qUnit|<a ∧ qUnit∉lowerCore κ∪upperCore κ ∧
            (∀ v : ball (0:ℂ) eta,(E v none).val=(qUnit,y0)) ∧
            (∀ (v : ball (0:ℂ) eta) (j : cutIndex cap g r),
              qLower v j=(ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm
                ⟨(e (oldv v) j).val.1,(e (oldv v) j).property.1⟩).val ∧
              qUpper v j=(ActualCapCoordHemisphereIdentification.upperHomeomorph.symm
                ⟨(e (ActualMaskedCapSphereFeet.negParameter (oldv v)) j).val.1,
                  (e (ActualMaskedCapSphereFeet.negParameter (oldv v)) j).property.1⟩).val ∧
              (E v (some (Sum.inl j))).val.1=qLower v j ∧
              ((E v (some (Sum.inl j))).val.2:ℂ)=(e (oldv v) j).val.2 ∧
              (E v (some (Sum.inr j))).val.1=qUpper v j ∧
              ((E v (some (Sum.inr j))).val.2:ℂ)=
                (e (ActualMaskedCapSphereFeet.negParameter (oldv v)) j).val.2 ∧
              qLower v j∈lowerCore κ ∧ qUpper v j∈upperCore κ ∧
              Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (qLower v j)) ∧
              Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (qUpper v j))) ∧
            Continuous (fun p : ball (0:ℂ) eta × cutIndex cap g r=>qLower p.1 p.2) ∧
            Continuous (fun p : ball (0:ℂ) eta × cutIndex cap g r=>qUpper p.1 p.2) ∧
            (∀ v : ball (0:ℂ) eta,(univ : Set (expandedSphereHits (S v.val) g R)).Finite) ∧
            (∀ v : ball (0:ℂ) eta,v.val≠0 →
              Injective (fun i : Option (Sum (cutIndex cap g r) (cutIndex cap g r))=>
                S v.val (E v i).val.1)) ∧
            ∃ (etaSign : ℝ) (_hetaSign : 0<etaSign) (hSign : etaSign<eta),
              (∀ (v : ball (0:ℂ) etaSign) (j : cutIndex cap g r),
                let vi : ball (0:ℂ) eta :=
                  ⟨v.val,ball_subset_ball hSign.le v.property⟩
                ∃ (hL : S v.val (qLower vi j)=g (e (oldv vi) j).val.2)
                  (hU : S v.val (qUpper vi j)=
                    g (e (ActualMaskedCapSphereFeet.negParameter (oldv vi)) j).val.2),
                  (∀ (u w : EuclideanSpace ℝ (Fin 2)),
                    ActualCompressionCapSign.positiveFrame (qLower vi j) u w →
                    orientedSpherePlaneCoefficient oX (S v.val) g (qLower vi j)
                      (e (oldv vi) j).val.2 hL u w= -mu j) ∧
                  (∀ (u w : EuclideanSpace ℝ (Fin 2)),
                    ActualCompressionCapSign.positiveFrame (qUpper vi j) u w →
                    orientedSpherePlaneCoefficient oX (S v.val) g (qUpper vi j)
                      (e (ActualMaskedCapSphereFeet.negParameter (oldv vi)) j).val.2
                      hU u w=mu j)) ∧
              ∃ sigmaUnit : ℤ, (sigmaUnit=1 ∨ sigmaUnit= -1) ∧
                ∃ finiteJ : Fintype (cutIndex cap g r),
                  letI : Fintype (cutIndex cap g r) := finiteJ
                  ∃ nu : ℝ, 0 < nu ∧ nu < etaSign ∧
                    (∀ v ∈ ball (0:ℂ) nu, ∀ p, JFour.IsInteriorPoint (S v p)) ∧
                    ∀ v : ball (0:ℂ) etaSign,
                      ∃ hUnitHit : S v.val qUnit=g (y0:ℂ),
                        NativeMixedSurjectiveOn g (S v.val) {((y0:ℂ),qUnit)} ∧
                        (∀ u w : EuclideanSpace ℝ (Fin 2),
                          ActualCompressionCapSign.positiveFrame qUnit u w →
                          orientedSpherePlaneCoefficient oX (S v.val) g qUnit
                            (y0:ℂ) hUnitHit u w=sigmaUnit) ∧
                        ∃ (hS : Continuous (S v.val))
                          (hG : Continuous (fun y : closedBall (0:ℂ) R => g y.val)),
                          let vi : ball (0:ℂ) eta :=
                            ⟨v.val,ball_subset_ball hSign.le v.property⟩
                          selectedResidualWhiskerClause ⟨S v.val,hS⟩
                            ⟨fun y : closedBall (0:ℂ) R => g y.val,hG⟩
                            (E vi) qUnit y0 hUnitHit mu sigmaUnit ∧
                          (v.val ∈ ball (0:ℂ) nu → v.val ≠ 0 →
                            repairedSphereAtWithJointFramedProperty ⟨S v.val,hS⟩ g R hG
                              (E vi) qUnit y0 hUnitHit oX mu sigmaUnit)


def protectedJointFramedSphereFamilyProperty (cap g : ℂ → X) (r R : ℝ)
    (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P)
    (Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r))
    (aOriginal : ℝ) (U : Set X) (y0 : closedBall (0:ℂ) R)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (βMark : ℂ)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) : Prop :=
  ∀ caller : ℝ, 0<caller →
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ (interior sourceDisk ∩ G.Omega) \ (protectedSource aOriginal) ∧
      (∀ p : MixedPairs cap g sourceDisk (closedBall (0:ℂ) r), χ =ᶠ[𝓝 p.val.1] fun _ => 1) ∧
      ∃ V : Set ℂ, IsOpen V ∧ (protectedSource aOriginal) ⊆ V ∧ EqOn χ (fun _ => 0) V ∧
      ∃ ε : ℝ, ∃ hε : 0 < ε, ε < min caller G.rho ∧
      ContMDiffOn (IPlane.prod IPlane) JFour ∞
        (fun p : ℂ × ℂ => maskedParallel G χ p.2 p.1)
        (univ ×ˢ ball (0 : ℂ) ε) ∧
      ∃ e : ∀ v : ball (0 : ℂ) ε,
        MixedPairs cap g sourceDisk (closedBall (0:ℂ) r) ≃
          MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r),
        ∃ mu : cutIndex cap g r → ℤ,
        (∀ j,mu j=1 ∨ mu j= -1) ∧
        ((let v0 : ball (0 : ℂ) ε := ⟨0, mem_ball_self hε⟩
         ∀ p, (e v0 p).val = p.val) ∧
        Continuous (fun p : ball (0 : ℂ) ε × MixedPairs cap g sourceDisk (closedBall (0:ℂ) r) =>
          (e p.1 p.2).val) ∧
        (∀ (v : ball (0 : ℂ) ε) (p : MixedPairs cap g sourceDisk (closedBall (0:ℂ) r)),
          χ (e v p).val.1 = 1 ∧
          (e v p).val.1 ∈ interior sourceDisk ∧
          (e v p).val.2 ∈ interior (closedBall (0:ℂ) r) ∧
          dist (e v p).val.1 p.val.1 < (Q.localData p).plumbing.radius / 2 ∧
          dist (e v p).val.2 p.val.2 < (Q.localData p).plumbing.radius / 2 ∧
          maskedParallel G χ v.val (e v p).val.1 ∈ (Q.localData p).neighborhood) ∧
        (∀ (v w : ball (0 : ℂ) ε) (p q : MixedPairs cap g sourceDisk (closedBall (0:ℂ) r)),
          maskedParallel G χ v.val (e v p).val.1 =
            maskedParallel G χ w.val (e w q).val.1 → p = q ∧ v = w) ∧
        (∀ v : ball (0 : ℂ) ε,
          ContMDiff IPlane JFour ∞ (maskedParallel G χ v.val) ∧
          (∀ z ∈ sourceDisk, Injective
            (mfderiv IPlane JFour (maskedParallel G χ v.val) z)) ∧
          PlaneMixedSurjectiveOn (maskedParallel G χ v.val) g (sourceDisk ×ˢ (closedBall (0:ℂ) r)) ∧
          maskedParallel G χ v.val '' sourceDisk ⊆ U ∧
          (∀ z ∈ V, maskedParallel G χ v.val =ᶠ[𝓝 z] cap) ∧
          ∃ H : C(unitInterval × ℂ, X),
            (∀ z, H (0,z) = cap z ∧ H (1,z) = maskedParallel G χ v.val z) ∧
            (∀ t z, H (t,z) = maskedParallel G χ ((t : ℝ) • v.val) z) ∧
            ∀ t z, z ∈ V → H (t,z) = cap z)) ∧
        (∀ (βCircle : Circle), (βCircle:ℂ)=βMark →
          ∀ (κ : ℝ), 0<κ → κ<min (aOriginal/2) (TorusNeighborhood.collarWidth/2) →
            κ<1/4 → ∀ (δ : ℝ), 0<δ → δ<Real.pi →
              selectedMaskedSphereProperty cap P G χ c κ βCircle δ ε) ∧
        ∀ (βCircle : Circle), (βCircle:ℂ)=βMark →
          ∃ sigma : ℝ, 0<sigma ∧
            ∀ (κ : ℝ), 0<κ → κ<sigma →
              κ<min (aOriginal/2) (TorusNeighborhood.collarWidth/2) → κ<1/4 →
              ∀ (δ : ℝ), 0<δ → δ<Real.pi/4 →
                ∃ a b : ℝ,
                  fixedSelectedSphereProperty cap P G χ c κ βCircle δ ε a b ∧
                  selectedJointFramedSphereProperty cap g P G χ c r R κ βCircle δ a b ε e y0 oX mu


end Poincare4D.ActualOriginalWhitneyJointFramedFamily
#print axioms Poincare4D.ActualOriginalWhitneyJointFramedFamily.selectedJointFramedSphereProperty
#print axioms Poincare4D.ActualOriginalWhitneyJointFramedFamily.protectedJointFramedSphereFamilyProperty

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalWhitneyJointFramedFamily
open ActualOriginalCleanBoundaryArcs
open ActualOriginalSignedWhitneyCorners (OriginalSignedCornerReady originalSignedCornerPairTarget)
open ActualOriginalResidualGroupLabels
open ActualOriginalCanonicalBoundaryJet ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualOriginalMarkedBoundarySolidTorus ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryPlacement
open ActualOriginalBoundaryPlacementAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalSameCapBoundaryFrame
open ActualOriginalSupportedWholeImageSDR ActualSupportedTwoStageSDR
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility ActualRealizedPlumbingCut ActualPlumbingCutPresentation
open ActualOriginalSupportedOverlap ActualSupportedCrossOverlapScaling ActualSupportedInnerEndpointCollars
open ActualOriginalFiniteSupportedKIsotopy ActualSupportedEndpointMatchingWindows
open ActualFootProductIsotopy ActualOriginalSupportedEndpointCollars
open ActualOriginalInteriorSelfPlumbing
open ActualOriginalClosedMixedPairs
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour ICoord)


open ManifoldRelativeImmersion (RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)

open ActualNativeCellCollapse
open ActualNativeNormalLinearization
open ActualCanonicalPatchRebuild
open ActualCanonicalResidualTubes
open ActualOriginalSourceGraph
open ActualOriginalPatchGluing
open ActualOriginalOpenNeighborhood
open ActualOriginalTubeWindows
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)


open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

open ActualOriginalBoundarySelfCleaning
open ActualOriginalFiniteSelfPlumbing
open ActualOriginalOpposingCleanRadius
open ActualOriginalCutOpposingSelfPlumbing
open ActualOriginalCutMixedSource
open ActualOriginalJointPlumbing
open ActualOriginalJointWholeSource
open ActualOriginalJointResidual
open ActualOriginalResidualBoundary
open ActualOriginalResidualNormalTubes
open ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition
open ActualOriginalPlumbingNormalLoop
open ActualOriginalFootProduct ActualOriginalFootCell ActualOriginalAttachingCollar ActualOriginalFiniteCollars ActualOriginalOpenWindows

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualOriginalSameCapCanonicalRealization
open ActualOriginalAnnularMarkedCollar ActualSameGProtectedAmbientCollar
open ActualOriginalProtectedAmbientCollar ActualProtectedMarkedWholeCut
open ActualOriginalProtectedMarkedWholeCut ActualProtectedRoundMarkedWholeCut ActualSameGMarkedRadialGauge

open ActualSameGProtectedNormalField ActualSameGProtectedAmbientCollar
open ActualSameGGlobalPushOff ActualRoundMarkerPullback ActualOriginalProtectedRoundMarkedWholeCut

open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

open ActualOriginalProtectedFieldEuler ActualSameGMixedHitContinuation

open ActualOriginalMixedHitApplication ActualMaskedTwoCapSphere ActualTwoCapCompressionSphere
open ActualIncomingJointCollar ActualRoundedCompressionProfiles

open ActualOriginalMaskedSphereApplication ActualExpandedSphereResidualLedger
def NormalizedRealizedWithJointFramedLedger (cap g : ℂ → X) (r R : ℝ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (U : Set X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a aOriginal : ℝ)
    (Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r))
    (y0 : closedBall (0:ℂ) R)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) : Prop :=
  ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
      ∃ Z : GlobalNormalization G ε N, ∃ G' : CompatiblePlumbingData cap disk P,
      G'.H = finalMap Z ∧ G'.jets.free.H = finalMap Z ∧
      G'.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.jets.free.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.rho = min G.rho (ε/2) ∧ G'.jets.free.rho = min G.rho (ε/2) ∧
      G'.delta = min G.delta (ε/2) ∧ G'.jets.rooms = G.jets.rooms ∧
      (∀ i, (G'.jets.left i).change = canonicalChange
        (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ i, (G'.jets.right i).change = canonicalChange
        (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ i, plumbingTransition (G'.jets.left i).change (G'.jets.right i).change =
        KinkyPlumbing.signedSwap (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ z ∈ frontier disk, ∀ w : ℂ, G'.H (z,w) = G.H (z,w)) ∧
      (∀ rmax > 0, ∃ (a r : ℝ) (ha : CutRadius G' a),
        0 < r ∧ r < min rmax G'.rho ∧ ∃ Rc : RealizedCut G' a r ha, Set.range Rc.realization ⊆ U) ∧
      (∀ M : MarkedBoundaryFrame cap c β, ∃ D : NormalizedMarkedComparison cap P G' c β M,
        ∀ (u : Circle) (w : ℂ), D.transition u w =
          (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) (0,w)).2) ∧
      (∀ (S : MarkedBoundarySolidTorus cap c β a)
        (R : MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r) c β a S),
        ∃ Dov : SameGMarkedOverlap cap g (closedBall (0:ℂ) r) P G' c β a S R U,
          Nonempty (ActualSameGAnnularJetRoom.SameGAnnularJetRoom cap g (closedBall (0:ℂ) r) P G' c β a S R U Dov) ∧
          (∃ B : ProtectedAmbientCollar Dov,
            letI : Fintype P.representatives := P.representatives_finite.fintype
            let n := Fintype.card P.representatives
            let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
            let sign : Fin n → Bool := fun k =>
              decide (normalDet (G.jets.left (κ.symm k)).change < 0)
            (∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
                0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  Nonempty (ProtectedMarkedWholeCutData Dov B n κ sign aCut rCut haCut Rc)) ∧
            ∃ W : SameGMarkedRadialGauge Dov,(∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
                0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  Nonempty (ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc)) ∧
            (∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut) (hrCut : 0 < rCut),
                rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  ∃ Q : ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc,
                    ∀ (M : MarkedBoundaryFrame cap c β)
                      (D : NormalizedMarkedComparison cap P G' c β M),
                      Nonempty (RoundMarkerPullbackData Q hrCut D)))) ∧
      (letI : Fintype P.representatives := P.representatives_finite.fintype
       let n := Fintype.card P.representatives
       let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
       let sign : Fin n → Bool := fun k =>
         decide (normalDet (G.jets.left (κ.symm k)).change < 0)
       ∀ rmax : ℝ, 0 < rmax →
         ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
           0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
           ∃ Rc : RealizedCut G' aCut rCut haCut,
             Set.range Rc.realization ⊆ U ∧
             Nonempty (UnitWholeOuterMarkData cap P G' aCut rCut haCut n κ sign Rc)) ∧
      (∃ E : SameGGlobalPushOffData G',
        (∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U) ∧
        ∀ (S : MarkedBoundarySolidTorus cap c β a)
          (R : MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r) c β a S)
          (Dov : SameGMarkedOverlap cap g (closedBall (0:ℂ) r) P G' c β a S R U)
          (B : ProtectedAmbientCollar Dov) (M : MarkedBoundaryFrame cap c β)
          (D : NormalizedMarkedComparison cap P G' c β M),
          ∃ L : SameGProtectedNormalFieldData Dov B M D E,
            ∀ u ∈ disk, G'.H (u,L.h u) ∈ U) ∧
      protectedJointFramedSphereFamilyProperty cap g r R P G' Q aOriginal U y0 c β oX

def OriginalWhitneyJointFramedReady (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1)
    (oX : letI := lChartedSpace (ieFamily T (T.children 1 w).1);
      letI := lIsManifold (ieFamily T (T.children 1 w).1);
      DifferentialGeometry.ManifoldOrientation JFour (ieSet T (T.children 1 w).1) 4) : Prop :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  ∃ (d0 cap : ℂ → ieSet T v) (a : ℝ),
    0 < a ∧ a < TorusNeighborhood.collarWidth/2 ∧ a < 1 ∧
    ContMDiff IPlane JFour ∞ d0 ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d0 z)) ∧
    ContMDiff IPlane JFour ∞ cap ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour cap z)) ∧
    (∀ z:ℂ, JFour.IsInteriorPoint (cap z)) ∧
    NativeSelfTransverse cap (closedBall (0:ℂ) 1) ∧
    selfTriples cap (closedBall (0:ℂ) 1)=∅ ∧
    (selfPairs cap (closedBall (0:ℂ) 1)).Finite ∧
    ActualPairInvolution cap (closedBall (0:ℂ) 1) ∧
    (doublePointImages cap (closedBall (0:ℂ) 1)).Finite ∧
    RelativeReplacement d0 cap (ball (0:ℂ) (1-a/2)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 →
      d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
      cap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
    InjOn cap (compactSourceCollar (a/4)) ∧
    (∀ z:Circle, fVal T v (cap (z:ℂ)) =
      TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    (∀ z:ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    Disjoint (cap '' closedBall (0:ℂ) 1)
      (g '' sphere (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))) ∧
    {z:ℂ | z∈closedBall (0:ℂ) 1 ∧ cap z∈g '' (OriginalExpandedDisk T w : Set ℂ)}.Finite ∧
    {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧ p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧
      cap p.1 = g p.2}.Finite ∧
    PlaneMixedSurjectiveOn cap g (closedBall (0:ℂ) 1 ×ˢ (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ), ∀ h : g y=cap x,
      IsCompl (mfderiv IPlane JFour cap x).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
    ActualFixedSheetTransverseStep.NativeMixedSurjectiveOn cap
      (g ∘ (fun p : DifferentialGeometry.Topology.CellBoundary 3 =>
        ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) • CompressionSphere.sxy p))
      (closedBall (0:ℂ) 1 ×ˢ univ) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ x'∈closedBall (0:ℂ) 1,
      ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
        x≠x' → cap x=cap x' → cap x=g y → False)
 ∧
    Disjoint (cap '' closedBall (0:ℂ) 1) (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ y'∈(OriginalExpandedDisk T w : Set ℂ), y≠y' → g y=g y' → cap x=g y → False)
 ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ _h : cap x=g y, Nonempty (IsolatedMixedPlumbing cap g (closedBall (0:ℂ) 1)
        (OriginalExpandedDisk T w : Set ℂ) x y (cap x))) ∧
    Injective (fun z : {z : ℂ × ℂ // z.1∈closedBall (0:ℂ) 1 ∧
      z.2∈(OriginalExpandedDisk T w : Set ℂ) ∧ cap z.1=g z.2} => cap z.val.1)
 ∧
    ∃ Q : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1)
      (OriginalExpandedDisk T w : Set ℂ),
      (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧
      BoundarySelfClean cap ∧ FullSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧
      Nonempty (FiniteSelfPlumbingFamily cap g (closedBall (0:ℂ) 1)
        (OriginalExpandedDisk T w : Set ℂ) Q) ∧
      ∃ r : ℝ, FiniteKinkPorts.outerRadius (T.kinkCount 2 w)<r ∧
        r<(1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ∧
        (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
          ‖p.val.2‖<r) ∧ CutBoundaryClean g r (OriginalExpandedDisk T w : Set ℂ) ∧
        Nonempty (FiniteSelfAvoidingAtlas g (closedBall (0:ℂ) r)
          ((cap '' closedBall (0:ℂ) 1)∪
            ⋃ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
              mixedCell (Q.localData p))) ∧
        ∃ Qc : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
          (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            Nonempty (ClosedMixedPairRecognition (Qc.localData p))) ∧
          (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            closedBall p.val.2 (Qc.localData p).plumbing.radius⊆interior (closedBall (0:ℂ) r)) ∧
          {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧
            p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧ cap p.1=g p.2}=
          {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧
            p.2∈closedBall (0:ℂ) r ∧ cap p.1=g p.2} ∧
          ∃ J : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            ∃ Jc : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
              Jc.mixed=J.mixed ∧ Jc.opposingSelf=J.opposingSelf ∧
              (∀ q, Disjoint (Jc.capSelf.localData q).localData.neighborhood
                (g '' closedBall (0:ℂ) r)) ∧ WholeSourceRecognition Jc ∧ ResidualEmbedded Jc ∧ ResidualSourceBoundary Jc ∧ ResidualModelBoundary Jc ∧
              ∃ D : ResidualTubePair cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) Jc, AllAnnularOverlaps D ∧ AllOriginalNormalTransitions D ∧ AllOriginalFootLoops D ∧ AllOriginalFootProducts D ∧ AllOriginalFootCells D ∧ AllOriginalAttachingCollars D ∧
              ∃ B : ∀ i,BranchPacket D i,∃ H : SeparatedOriginalCollars D B,∃ _W : FiniteAttachingWindows D B H,∃ L : WindowLocalizedResidualTubes D B H,∃ N : PhysicalOpenNeighborhood D B H L,∃ G : MarkedPatchGluing D B H L N,∃ R : SourceImageRealization D B H L N G,∃ K : OriginalCanonicalTubePair D B H L N G R,∃ _P : CanonicalPatchRebuild D B H L N G R K,AllOriginalNativeLinearizations D B ∧ Nonempty (AllOriginalCrossCollapses D B H L) ∧ AllOriginalKFootIsotopies D B ∧
                ∃ Qiso : ∀ i, OriginalKFootBranch (branchBundle D i (B i)),
                  ∃ A : SupportedKTubePair D B H Qiso,
                    AllOriginalSupportedEndpointCollars D B H Qiso
                      A.aggregate A.capRoom A.opposingRoom ∧
                    ∃ E : ∀ i, OriginalSupportedEndpointCollar D B H Qiso
                        A.aggregate A.capRoom A.opposingRoom i,
                      ∃ M : SupportedEndpointMatchingWindows D B H Qiso
                          A.aggregate A.capRoom A.opposingRoom E (fun i => (E i).eps) (fun i => (E i).eta),
                        Nonempty (SupportedOverlapLocalization D B H Qiso A.aggregate A.capRoom
                          A.opposingRoom E (fun i => (E i).eps) (fun i => (E i).eta) M) ∧
                        ∃ Cx : AllOriginalCrossCollapses D B H L,
                          ∃ Cs : SupportedCrossOverlapScaling D B H L Cx Qiso A.aggregate
                              A.capRoom A.opposingRoom E,
                            Nonempty (SupportedInnerEndpointCollars D B H Qiso A.aggregate
                              A.capRoom A.opposingRoom E (crossEpsBound D B H L Cx)
                              (crossEtaBound D B H L Cx) Cs.matching Cs.localization) ∧
                            Nonempty (SupportedTwoStageSDR 1 r D B H L Cx Qiso A.aggregate
                              A.capRoom A.opposingRoom E Cs) ∧
                            ∃ sdr : SupportedTwoStageSDR 1 r D B H L Cx Qiso A.aggregate
                                A.capRoom A.opposingRoom E Cs,
                              ∃ Pcap : IsolatedDoublePointPacket cap (closedBall (0:ℂ) 1),
                                ∃ Gcap : CompatiblePlumbingData cap (closedBall (0:ℂ) 1) Pcap,
                                  (∀ rmax : ℝ, 0 < rmax →
                                    ∃ (aCut rCut : ℝ) (haCut : CutRadius Gcap aCut),
                                      0 < rCut ∧ rCut < min rmax Gcap.rho ∧
                                      ∃ Rc : RealizedCut Gcap aCut rCut haCut,
                                        Set.range Rc.realization ⊆
                                          ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                            sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho) ∧
                                  NormalizedRealizedWithJointFramedLedger cap g r ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) Pcap Gcap
                                    (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                    sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho) (ieMarkedChart T v hT j) (β:ℂ) (a/2) a Qc (originalDiskGluing T w (originalHit T w)) oX ∧
                                  Nonempty (MarkedBoundaryFrame cap (ieMarkedChart T v hT j) (β:ℂ)) ∧
                                  Nonempty (MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2)) ∧
                                  (∀ S : MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2),
                                    Nonempty (MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S)) ∧
                                  ∀ (S : MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2))
                                    (R : MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S),
                                    Nonempty (PlacedMarkedBoundary cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S R
                                      (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                        sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho))


open ActualOriginalExpandedSphereLedgerApplication ActualOriginalUnitPlaneNative
open ActualOriginalGlobalResidualLedger
open ActualOriginalMatchedWhitneyCircle (OriginalMatchedCircleReady originalMatchedCirclePairTarget)

def originalWhitneyJointFramedPairTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
      selfTriples g (OriginalExpandedDisk T w : Set ℂ)=∅ ∧
      (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
      (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ∃ oX : DifferentialGeometry.ManifoldOrientation JFour (ieSet T (T.children 1 w).1) 4,
        OriginalWhitneyJointFramedReady T hT w g oX ∧ OriginalUnitPlaneData T hT w g

end Poincare4D.ActualOriginalWhitneyJointFramedFamily
#print axioms Poincare4D.ActualOriginalWhitneyJointFramedFamily.originalWhitneyJointFramedPairTarget
