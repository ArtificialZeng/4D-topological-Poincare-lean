import NativeWhitneySpliceTerminalExtensionTarget
import NativeWhitneyTwistCoordinateTubeTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySpliceTerminalTube
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistCoordinateTube (CorrectedWhitneyCoordinateTube)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceBlendNonzero originalSpliceLeft originalSpliceMiddle originalSpliceRight)
open ActualNativeWhitneySmoothSpliceTransport
  (selectedOriginalSmoothSplice correctedSpliceDisk correctedSpliceLift correctedSmoothSpliceProperty)
open ActualNativeWhitneySpliceTerminalExtension (correctedSpliceTerminalExtension)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame)

section Selected

variable {X ι : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
  {E : ι ≃ expandedSphereHits S g R} {i j : ι}
  {D : ProtectedOriginalSignedBoundaryData S g R E i j}

/-- A physical open product around the literal frontier, in the supplied
continuous frame, with a compact closed subproduct separated from the old
corrected disk exterior and the exact normal derivative on every fiber. -/
structure CorrectedContinuousFrameTube (C : CorrectedOriginalWhitneyData D)
    (w : ∀ z : complexLens, DiskNormalQuotient (correctedSpliceDisk C) z)
    (F : WhitneyContinuousNormalFrame C.coordinates w) where
  T : CorrectedWhitneyCoordinateTube C
  H : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)
  U : Set ℂ
  V : Set X
  W : Set ℂ
  radius : ℝ
  exterior_open : IsOpen U
  protected_open : IsOpen V
  base_open : IsOpen W
  frontier_in_base : (planeCoordinates ⁻¹' frontier lens) ⊆ W
  compact_base : IsCompact (closure W)
  base_inside : closure W ⊆ U
  radius_pos : 0 < radius
  compact_closed_product : IsCompact (closure W ×ˢ closedBall (0 : ℂ) radius)
  closed_product_source : closure W ×ˢ closedBall (0 : ℂ) radius ⊆ H.source
  inside_native : MapsTo H (closure W ×ˢ closedBall (0 : ℂ) radius)
    (T.room ×ˢ ball 0 T.radius)
  closed_product_protected : (T.map ∘ H) '' (closure W ×ˢ closedBall (0 : ℂ) radius) ⊆ V
  closed_product_injective : InjOn (T.map ∘ H) (closure W ×ˢ closedBall (0 : ℂ) radius)
  open_product_embedding : IsOpenEmbedding (fun q : W ×ˢ ball (0 : ℂ) radius => T.map (H q.val))
  exterior_disjoint : Disjoint ((T.map ∘ H) '' (closure W ×ˢ closedBall (0 : ℂ) radius))
    (correctedSpliceDisk C '' (complexLens \ U))
  zero_exact : ∀ z ∈ closure W, T.map (H (z,0)) = correctedSpliceDisk C z
  frame_parameter : ∀ (z : complexLens) (a : ℂ), H ((z : ℂ),a) = ((z : ℂ),F.complexChange z a)
  vertical_exact : ∀ (z : complexLens) (a : ℂ),
    Submodule.Quotient.mk (mfderiv IPlane JFour (fun u : ℂ => T.map (H ((z : ℂ),u))) 0 a) =
      F.fiber z a

/-- The supplied terminal section and its actual frame survive on the same
corrected disk, with the first vertical derivative matching time one. -/
def terminalMarkedTubeProperty (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p))) : Prop :=
  let d := correctedSpliceDisk C
  ∃ (w : ∀ z : complexLens, DiskNormalQuotient d z)
    (F : WhitneyContinuousNormalFrame C.coordinates w) (P : CorrectedContinuousFrameTube C w F),
    Continuous (fun z : complexLens => (⟨z,w z⟩ : NormalTotal d complexLens)) ∧
    (∀ z, w z ≠ 0) ∧
    (∀ p : Frontier, (⟨frontierBase p,w (frontierBase p)⟩ : NormalTotal d complexLens) =
      ⟨frontierBase p,Submodule.Quotient.mk (correctedSpliceLift C v 1 p)⟩) ∧
    ∀ p : Frontier,
      (⟨frontierBase p,Submodule.Quotient.mk
        (mfderiv IPlane JFour (fun a : ℂ => P.T.map (P.H (↑(frontierBase p),a))) 0 (1 : ℂ))⟩ :
          NormalTotal d complexLens) =
      ⟨frontierBase p,Submodule.Quotient.mk (correctedSpliceLift C v 1 p)⟩

end Selected

def nativeWhitneyContinuousFrameFrontierTubeTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D)
    (w : ∀ z : complexLens, DiskNormalQuotient (correctedSpliceDisk C) z)
    (F : WhitneyContinuousNormalFrame C.coordinates w),
    Nonempty (CorrectedContinuousFrameTube C w F)

def nativeWhitneySpliceTerminalTubeTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p))),
    correctedSpliceTerminalExtension C v → terminalMarkedTubeProperty C v

def nativeWhitneySpliceTerminalTubeFromPairTarget : Prop :=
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
    ∃ (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D),
      (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) ∧
      (∀ side : Bool, signedSpliceBlendNonzero D.β side D.η
        (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) ∧
      ∃ v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)),
        selectedOriginalSmoothSplice D v ∧ correctedSmoothSpliceProperty C v ∧
        correctedSpliceTerminalExtension C v ∧ terminalMarkedTubeProperty C v

end Poincare4D.ActualNativeWhitneySpliceTerminalTube
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalTube.nativeWhitneyContinuousFrameFrontierTubeTarget
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalTube.nativeWhitneySpliceTerminalTubeTarget
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalTube.nativeWhitneySpliceTerminalTubeFromPairTarget
