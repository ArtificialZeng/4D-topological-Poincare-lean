import NativeWhitneyOriginalSignedBoundaryTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)

namespace Poincare4D.ActualNativeWhitneyOriginalSignedBoundaryFromPair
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

/-- All geometric and boundary data use a single original matched-pair disk. -/
structure OriginalSignedBoundaryFromPairData {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) where
  Γ : ℝ → CellBoundary 3
  Δ : ℝ → ℂ
  edge : C(loopCircle,X)
  G₀ : OriginalPairCornerData S g R Γ Δ false
  G₁ : OriginalPairCornerData S g R Γ Δ true
  η : ℝ
  H : Plane → X
  K : Set Plane
  sphereZero : Γ 0 = (E i).val.1
  sphereOne : Γ 1 = (E j).val.1
  capZero : Δ 0 = (E i).val.2.val
  capOne : Δ 1 = (E j).val.2.val
  edgeEmbedding : IsClosedEmbedding edge
  edgeNullhomotopic : edge.Nullhomotopic
  edgeReads : ∀ t : unitInterval, edge (firstHalf t) = S (Γ t) ∧ edge (secondHalf t) = g (Δ t)
  χ : Lens ≃ₜ ClosedDisk
  comparison : BoundaryComparison χ
  D : C(ClosedDisk,X)
  F : C(Lens,X)
  F' : C(Lens,X)
  fillingBoundary : ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ = edge (retainedWhitneyCircleRead z)
  fillingRead : ∀ z : Lens, F z = D (χ z)
  fillingInterior : ∀ z : Lens, JFour.IsInteriorPoint (F' z)
  fillingFrontier : ∀ z : Lens, z.val ∈ frontier lens → F' z = F z
  β : ℂ → X
  smooth : ContMDiff IPlane JFour ∞ β
  interiorImage : ∀ z, JFour.IsInteriorPoint (β z)
  rank : ∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)
  compactK : IsCompact K
  frontierK : frontier lens ⊆ interior K
  protectedRead : ∀ z ∈ K, β (planeCoordinates.symm z) = H z
  protectedEmbedding : IsClosedEmbedding (fun z : K => β (planeCoordinates.symm z.val))
  selfTransverse : NativeSelfTransverse β complexLens
  noTriples : selfTriples β complexLens = ∅
  cleanFrontier : ∀ z ∈ planeCoordinates ⁻¹' frontier lens, ∀ y ∈ complexLens, β z = β y → z = y
  finitePairs : (selfPairs β complexLens).Finite
  involution : ActualPairInvolution β complexLens
  finiteImages : (doublePointImages β complexLens).Finite
  pairsInterior : selfPairs β complexLens ⊆
    (planeCoordinates ⁻¹' interior lens) ×ˢ (planeCoordinates ⁻¹' interior lens)
  packet : IsolatedDoublePointPacket β complexLens
  packetInterior : ∀ k : packet.representatives,
    k.val.val.1 ∈ interior complexLens ∧ k.val.val.2 ∈ interior complexLens
  boundaryRead : ∀ t ∈ Icc (0 : ℝ) 1, β (planeCoordinates.symm (diam t)) = S (Γ t) ∧
    β (planeCoordinates.symm (upper t)) = g (Δ t)
  homotopy : C(unitInterval × Lens,X)
  homotopyRead : ∀ z : Lens, homotopy (0,z) = F' z ∧ homotopy (1,z) = β (planeCoordinates.symm z.val)
  homotopyInterior : ∀ p, JFour.IsInteriorPoint (homotopy p)
  homotopyFixed : ∀ t (z : Lens), z.val ∈ frontier lens → homotopy (t,z) = F' z
  B : SmoothNormalCoordinateData β smooth complexLens
  radius : ℝ
  thickening : ℂ × ℂ → X
  radiusPos : 0 < radius
  tubeSmooth : ContMDiffOn (IPlane.prod IPlane) JFour ∞ thickening (B.room.omega ×ˢ ball (0 : ℂ) radius)
  tubeInterior : ∀ p ∈ B.room.omega ×ˢ ball (0 : ℂ) radius, JFour.IsInteriorPoint (thickening p)
  tubeZero : ∀ z ∈ B.room.omega, thickening (z,0) = β z
  tubeLocal : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ thickening (B.room.omega ×ˢ ball (0 : ℂ) radius)
  tubeVertical : ∀ (z : complexLens) (w : ℂ), (diskTrivialization B ⟨z, Submodule.Quotient.mk
    (mfderiv (IPlane.prod IPlane) JFour thickening (z,0) (0,w))⟩).2 = w
  eS : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞
  ΦS : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞
  ΦD : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞
  νD : ℝ → ℂ
  s₀ : ℝ
  s₁ : ℝ
  ε : ℝ
  signZero : s₀ = 1 ∨ s₀ = -1
  signOne : s₁ = 1 ∨ s₁ = -1
  signCap : ε = 1 ∨ ε = -1
  lift : ∀ p : Frontier, TangentSpace JFour (β (frontierBase p))
  c : C(Frontier,Punctured)
  loop : C(Circle,Punctured)
  unitLoop : C(Circle,Circle)
  nativeContinuous : Continuous (fun p : Frontier => (⟨β (frontierBase p),lift p⟩ : TangentBundle JFour X))
  quotientContinuous : Continuous (fun p : Frontier =>
    (⟨frontierBase p,Submodule.Quotient.mk (lift p)⟩ : NormalTotal β complexLens))
  quotientNonzero : ∀ p : Frontier, (Submodule.Quotient.mk (lift p) : DiskNormalQuotient β (frontierBase p)) ≠ 0
  literalEdges :
    let γ := eS ∘ Γ
    let mS : ℝ → VFour := fun t =>
      mfderiv TubeModel JFour ΦS (γ t,0) (Complex.I * fderiv ℝ γ t (1 : ℝ),0)
    let mD : ℝ → VFour := fun t => mfderiv TubeModel JFour ΦD (Δ t,0) (0,Complex.I * νD t)
    let vS := signedEdgePaste η (fun t => s₀ • signedEdgeCorner G₀ false t)
      (fun t => (1 : ℝ) • mS t) (fun t => s₁ • signedEdgeCorner G₁ false t)
    let vD := signedEdgePaste η (fun t => s₀ • signedEdgeCorner G₀ true t)
      (fun t => ε • mD t) (fun t => s₁ • signedEdgeCorner G₁ true t)
    ∀ t, lift (lowerFrontier t) = vS t.val ∧ lift (upperFrontier t) = vD t.val
  coordinateRead : ∀ p, (c p).val =
    (diskTrivialization B ⟨frontierBase p,Submodule.Quotient.mk (lift p)⟩).2
  loopRead : ∀ w, loop w = c (circleFrontier χ comparison w) ∧ unitLoop w = phase (loop w)

def nativeWhitneyOriginalSignedBoundaryFromPairTarget : Prop :=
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
    Nonempty (OriginalSignedBoundaryFromPairData S g R E i j)

end Poincare4D.ActualNativeWhitneyOriginalSignedBoundaryFromPair
#print axioms Poincare4D.ActualNativeWhitneyOriginalSignedBoundaryFromPair.nativeWhitneyOriginalSignedBoundaryFromPairTarget
