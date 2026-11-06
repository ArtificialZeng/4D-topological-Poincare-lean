import NativeWhitneyOriginalSignedBoundaryFromPairTarget
import NativeWhitneyLowerTwistProtectedRoomTarget
import NativeWhitneySignedBoundaryWindingTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)

namespace Poincare4D.ActualNativeWhitneySignedBoundaryProtectedRoom
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (Plane Lens lens diam upper BoundaryComparison)
open ActualOpenEdgeWhitney (VFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualNativeWhitneySignedEdgePaste (signedEdgeCorner signedEdgePaste)
open ActualWhitneyCircle (ClosedDisk)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead)
open ActualImmersionSelfPairs (selfPairs doublePointImages ActualPairInvolution NativeSelfTransverse)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualFiniteTripleExclusion (selfTriples)
open OriginalRawGenericWhitneyFilling (IsolatedDoublePointPacket)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier upperFrontier circleFrontier)
open ActualNormalQuotientBundle (NormalTotal)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (Punctured phase diskTrivialization)
open WhitneyBoundaryCircle (firstHalf secondHalf)

open ActualNativeWhitneyOriginalSignedBoundaryFromPair (OriginalSignedBoundaryFromPairData)
open ActualNativeWhitneyLowerTwistProtectedRoom (lowerTwistWholeSheetProtection protectedOriginalLowerTwistRoom)
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap)
open ActualNativeWhitneyOriginalPairCollarJets (OriginalPairEdgeJetRead)
open ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart)
open ActualNativeWhitneyCollarPaste (nativeEdgePatch)
open ActualWholeWhitneyBoundarySection (sameSourceDiskHomeo)
open ActualIntegerFramingObstruction (IntegerLoopData integerWinding)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase HasNonzeroExtension)

/-- One retained original disk supplies the signed frontier, the exact winding,
and the actual protected room in which a subsequent correction can be fitted. -/
structure ProtectedOriginalSignedBoundaryData {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    extends OriginalSignedBoundaryFromPairData S g R E i j where
  P : Plane → X
  Q : Plane → X
  δ : ℝ
  νS : ℝ → ℂ
  WS : Set ℂ
  WD : Set ℂ
  US : Set X
  UD : Set X
  ρS : ℝ
  ρD : ℝ
  l : ℝ
  u : ℝ
  etaPos : 0 < η
  etaSmall : η ≤ 1/8
  deltaPos : 0 < δ
  deltaSmall : δ ≤ η/8
  lowerTime : l < η/4
  upperTime : 1-η/4 < u
  middleTime : Ioo l u ⊆ Ioo (0 : ℝ) 1
  sphereChartSource : eS.source = {Γ 0}ᶜ
  sphereChartTarget : eS.target = univ
  tubeDisjoint : Disjoint ΦS.target ΦD.target
  lowerChart : nativeMiddleArcChartProperty ΦS WS US (range S) ρS l u
    (S ∘ eS.symm) (eS ∘ Γ) (S ∘ Γ)
  upperChart : nativeMiddleArcChartProperty ΦD WD UD (g '' closedBall (0 : ℂ) R) ρD l u
    g Δ (g ∘ Δ)
  lowerRegular : EdgeRegularOn P (S ∘ Γ) (η/2) (1-η/2) δ
  upperRegular : EdgeRegularOn Q (g ∘ Δ) (η/2) (1-η/2) δ
  lowerCollar : EqOn H (P ∘ seamEdgeChart false) (nativeEdgePatch false η δ)
  upperCollar : EqOn H (Q ∘ seamEdgeChart true) (nativeEdgePatch true η δ)
  lowerJet : OriginalPairEdgeJetRead ΦS (range S) false
    (originalPairCornerMap S g Γ Δ false G₀.chart)
    (originalPairCornerMap S g Γ Δ true G₁.chart) P (eS ∘ Γ) νS η δ
  upperJet : OriginalPairEdgeJetRead ΦD (g '' closedBall (0 : ℂ) R) true
    (originalPairCornerMap S g Γ Δ false G₀.chart)
    (originalPairCornerMap S g Γ Δ true G₁.chart) Q Δ νD η δ
  wholeSheetProtection : lowerTwistWholeSheetProtection S g R ΦS ΦD
  twistRoom : protectedOriginalLowerTwistRoom S Γ eS β P K η δ ΦS νS
    (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)
  boundarySection : ActualBoundarySection β complexLens (sameSourceDiskHomeo χ)
  winding : IntegerLoopData loop
  exactBoundary :
    let E' := sameSourceDiskHomeo χ
    let p := circleFrontier χ comparison
    ∀ w, (⟨boundaryBase E' w,boundarySection.value w⟩ : NormalTotal β complexLens) =
          ⟨frontierBase (p w),Submodule.Quotient.mk (lift (p w))⟩ ∧
      (loop w).val = (diskTrivialization B ⟨boundaryBase E' w,boundarySection.value w⟩).2 ∧
      unitLoop w = phase (loop w)
  windingValue : winding.value = integerWinding loop
  extensionIff : HasNonzeroExtension boundarySection ↔ winding.value = 0

def nativeWhitneySignedBoundaryProtectedRoomTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) (μ : ℤ),
    0 < R → ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) → (∀ z, JFour.IsInteriorPoint (S z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (spherePairs S).Finite → (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    matchedCircleWithBothThickeningsForPairProperty S g R E i j →
    (μ = 1 ∨ μ = -1) →
    (∀ v w, positiveFrame (E i).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2 (E i).property v w = -μ) →
    (∀ v w, positiveFrame (E j).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2 (E j).property v w = μ) →
    Nonempty (ProtectedOriginalSignedBoundaryData S g R E i j)

end Poincare4D.ActualNativeWhitneySignedBoundaryProtectedRoom
#print axioms Poincare4D.ActualNativeWhitneySignedBoundaryProtectedRoom.nativeWhitneySignedBoundaryProtectedRoomTarget
