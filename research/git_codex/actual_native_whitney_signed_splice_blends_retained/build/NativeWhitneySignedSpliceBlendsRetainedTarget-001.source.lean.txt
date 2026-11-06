import NativeWhitneyOriginalSignedBoundaryTarget
import NativeWhitneySmoothBoundarySpliceTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySignedSpliceBlendsRetained
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (Plane Lens BoundaryComparison)
open ActualOpenEdgeWhitney (VFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyCornerAxisAnchor (OriginalCornerAxisAnchor)
open ActualNativeWhitneyAnchoredArcAxes (AnchoredOriginalArcAxes)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn)
open ActualNativeWhitneyOriginalPairCollarJets (OriginalPairEdgeJetRead)
open ActualNativeWhitneyOriginalPairEdgeClasses (CleanOriginalEdgeClasses)
open ActualNativeWhitneyPureCornerDiskGerm (PureCornerDiskGerm)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)
open ActualNativeWhitneySignedEdgePaste (signedEdgeCorner signedEdgePaste)
open ActualWhitneyCircle (ClosedDisk)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier upperFrontier circleFrontier)
open ActualNormalQuotientBundle (NormalTotal)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (Punctured phase diskTrivialization)

open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualImmersionSelfPairs (doublePointImages)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceBlendNonzero originalSpliceLeft originalSpliceMiddle originalSpliceRight)

/-- The exact old signed producer with its same four convex overlap certificates. -/
def nativeWhitneyOriginalSignedBoundaryWithBlendsTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) (μ : ℤ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
    (G₀ : OriginalPairCornerData S g R Γ Δ false)
    (G₁ : OriginalPairCornerData S g R Γ Δ true)
    (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β) (P Q : Plane → X) (η δ : ℝ)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (ΦS ΦD : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (WS WD : Set ℂ) (US UD : Set X) (ρS ρD l u : ℝ) (νS νD : ℝ → ℂ)
    (χ : Lens ≃ₜ ClosedDisk) (hχ : BoundaryComparison χ)
    (B : SmoothNormalCoordinateData β hβ complexLens),
    (μ = 1 ∨ μ = -1) →
    (∀ v w, positiveFrame (E i).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property v w = -μ) →
    (∀ v w, positiveFrame (E j).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2
        (E j).property v w = μ) →
    Γ 0 = (E i).val.1 → Γ 1 = (E j).val.1 → Injective Γ →
    (∀ t ∈ Icc (0 : ℝ) 1, Δ t ∈ ball (0 : ℂ) R) →
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    0 < η → η ≤ 1/8 → 0 < δ → l < η/4 → 1-η/4 < u →
    Ioo l u ⊆ Ioo (0 : ℝ) 1 → e.source = {Γ 0}ᶜ → e.target = univ →
    OriginalCornerAxisAnchor S g R E i G₀.chart →
    OriginalCornerAxisAnchor S g R E j G₁.chart →
    AnchoredOriginalArcAxes S g R E i G₀ → AnchoredOriginalArcAxes S g R E j G₁ →
    PureCornerDiskGerm G₀ β P false η → PureCornerDiskGerm G₁ β P false η →
    PureCornerDiskGerm G₀ β Q true η → PureCornerDiskGerm G₁ β Q true η →
    EndpointCornerDiskGerm G₀ β false η → EndpointCornerDiskGerm G₁ β false η →
    EndpointCornerDiskGerm G₀ β true η → EndpointCornerDiskGerm G₁ β true η →
    nativeMiddleArcChartProperty ΦS WS US (range S) ρS l u
      (S ∘ e.symm) (e ∘ Γ) (S ∘ Γ) →
    nativeMiddleArcChartProperty ΦD WD UD (g '' closedBall (0 : ℂ) R) ρD l u g Δ (g ∘ Δ) →
    EdgeRegularOn P (S ∘ Γ) (η/2) (1-η/2) δ →
    let H₀ := originalPairCornerMap S g Γ Δ false G₀.chart
    let H₁ := originalPairCornerMap S g Γ Δ true G₁.chart
    OriginalPairEdgeJetRead ΦS (range S) false H₀ H₁ P (e ∘ Γ) νS η δ →
    OriginalPairEdgeJetRead ΦD (g '' closedBall (0 : ℂ) R) true H₀ H₁ Q Δ νD η δ →
    CleanOriginalEdgeClasses β P false η ΦS (range S) (S ∘ e.symm) (e ∘ Γ) νS →
    CleanOriginalEdgeClasses β Q true η ΦD (g '' closedBall (0 : ℂ) R) g Δ νD →
    ∃ (s₀ s₁ ε : ℝ), (s₀ = 1 ∨ s₀ = -1) ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      let γ := e ∘ Γ
      let mS : ℝ → VFour := fun t =>
        mfderiv TubeModel JFour ΦS (γ t,0) (Complex.I * fderiv ℝ γ t (1 : ℝ),0)
      let mD : ℝ → VFour := fun t =>
        mfderiv TubeModel JFour ΦD (Δ t,0) (0,Complex.I * νD t)
      let vS := signedEdgePaste η (fun t => s₀ • signedEdgeCorner G₀ false t)
        (fun t => (1 : ℝ) • mS t) (fun t => s₁ • signedEdgeCorner G₁ false t)
      let vD := signedEdgePaste η (fun t => s₀ • signedEdgeCorner G₀ true t)
        (fun t => ε • mD t) (fun t => s₁ • signedEdgeCorner G₁ true t)
      ∃ (v : ∀ p : Frontier, TangentSpace JFour (β (frontierBase p)))
        (c : C(Frontier,Punctured)) (loop : C(Circle,Punctured)) (unitLoop : C(Circle,Circle)),
        let Q : Frontier → NormalTotal β complexLens :=
          fun p => ⟨frontierBase p,Submodule.Quotient.mk (v p)⟩
        Continuous (fun p : Frontier => (⟨β (frontierBase p),v p⟩ : TangentBundle JFour X)) ∧
        Continuous Q ∧
        (∀ p : Frontier, (Submodule.Quotient.mk (v p) :
          DiskNormalQuotient β (frontierBase p)) ≠ 0) ∧
        (∀ t, v (lowerFrontier t) = vS t.val ∧ v (upperFrontier t) = vD t.val) ∧
        (∀ p, (c p).val = (diskTrivialization B (Q p)).2) ∧
        (∀ w, loop w = c (circleFrontier χ hχ w) ∧ unitLoop w = phase (loop w)) ∧
        ∀ side : Bool, signedSpliceBlendNonzero β side η
          (fun t => s₀ • signedEdgeCorner G₀ side t)
          (if side then (fun t => ε • mD t) else (fun t => (1 : ℝ) • mS t))
          (fun t => s₁ • signedEdgeCorner G₁ side t)

/-- One original protected disk and its own exact convex overlap certificates. -/
def nativeWhitneyProtectedSignedBoundaryWithBlendsTarget : Prop :=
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
    ∃ D : ProtectedOriginalSignedBoundaryData S g R E i j,
      ∀ side : Bool, signedSpliceBlendNonzero D.β side D.η
        (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)

end Poincare4D.ActualNativeWhitneySignedSpliceBlendsRetained
#print axioms Poincare4D.ActualNativeWhitneySignedSpliceBlendsRetained.nativeWhitneyOriginalSignedBoundaryWithBlendsTarget
#print axioms Poincare4D.ActualNativeWhitneySignedSpliceBlendsRetained.nativeWhitneyProtectedSignedBoundaryWithBlendsTarget
