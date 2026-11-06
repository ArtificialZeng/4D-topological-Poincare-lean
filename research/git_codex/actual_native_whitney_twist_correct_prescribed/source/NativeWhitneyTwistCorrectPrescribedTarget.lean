import NativeWhitneySignedBoundaryProtectedRoomTarget
import NativeWhitneyTwistWindingAtRoomTarget
import NativeWhitneyTwistWholeBottomTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistCorrectPrescribed
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (lens)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs sphereDoubleImages)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistBaseline lowerTwistBox)
open ActualNativeWhitneyLowerTwistIsolation
  (lowerTwistOriginalSource lowerTwistDiskRoom lowerTwistClosedBox)
open ActualNativeWhitneyGlobalIntegerTwist (GlobalIntegerTwistData lowerTwistActualDisk)
open ActualNativeWhitneyTwistRelativeCoordinates (lowerTwistRelativePatchInterior)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase circleFrontier sameSourceDiskHomeo)
open ActualNormalQuotientBundle (NormalTotal)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (Punctured diskTrivialization integerWinding)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase HasNonzeroExtension)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

/-- One actual twisted immersion of the same disk, with the prescribed old
frontier vector extended in its new normal quotient. -/
structure CorrectedOriginalWhitneyData {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {E : ι ≃ expandedSphereHits S g R} {i j : ι}
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) where
  ε : ℝ
  Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞
  r₀ : ℝ
  r : ℝ
  V : Set X
  δ : ℝ
  m : ℤ
  sign : ℤ
  ε_pos : 0 < ε
  chart_source : Ψ.source = lowerTwistBox ε
  chart_target : Ψ.target ⊆ D.ΦS.target
  r₀_pos : 0 < r₀
  r₀_lt : r₀ < ε
  r_eq : r = min r₀ (1/16 : ℝ)
  box_source : lowerTwistClosedBox r ⊆ Ψ.source
  box_image : Ψ '' lowerTwistClosedBox r ⊆ V
  exterior_avoid : Disjoint V (D.β '' (complexLens \ lowerTwistDiskRoom ε))
  forbidden_avoid : Disjoint V (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)
  original_open_inverse : ∀ t ∈ ball (1/2 : ℝ) ε, ∀ s ∈ ball (0 : ℝ) ε,
    Ψ.symm (D.β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s
  twist : GlobalIntegerTwistData D.β Ψ r V (range S)
    (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S) δ m
  coordinates : SmoothNormalCoordinateData (lowerTwistActualDisk D.β Ψ δ m) twist.smooth complexLens
  relative_coordinates :
    ∀ (z : complexLens), z.val ∉ lowerTwistRelativePatchInterior δ →
      ∀ w : TangentSpace JFour (D.β z),
        (diskTrivialization D.B ⟨z,Submodule.Quotient.mk w⟩).2 =
        (diskTrivialization coordinates ⟨z,Submodule.Quotient.mk
          (tangentSpaceCast JFour (D.β z) (lowerTwistActualDisk D.β Ψ δ m z) w)⟩).2
  newLoop : C(Circle,Punctured)
  sign_unit : sign = 1 ∨ sign = -1
  winding_change : integerWinding newLoop = integerWinding D.loop + sign*m
  winding_zero : integerWinding newLoop = 0
  boundarySection : ActualBoundarySection (lowerTwistActualDisk D.β Ψ δ m)
    complexLens (sameSourceDiskHomeo D.χ)
  boundary_exact : ∀ u,
    let d := lowerTwistActualDisk D.β Ψ δ m
    let p := circleFrontier D.χ D.comparison u
    (⟨boundaryBase (sameSourceDiskHomeo D.χ) u,boundarySection.value u⟩ :
      NormalTotal d complexLens) =
      ⟨frontierBase p,Submodule.Quotient.mk
        (tangentSpaceCast JFour (D.β (frontierBase p)) (d (frontierBase p)) (D.lift p))⟩ ∧
    (newLoop u).val =
      (diskTrivialization coordinates ⟨boundaryBase (sameSourceDiskHomeo D.χ) u,
        boundarySection.value u⟩).2
  has_extension : HasNonzeroExtension boundarySection
  extension : ∀ z : complexLens, DiskNormalQuotient (lowerTwistActualDisk D.β Ψ δ m) z
  extension_continuous : Continuous (fun z : complexLens =>
    (⟨z,extension z⟩ : NormalTotal (lowerTwistActualDisk D.β Ψ δ m) complexLens))
  extension_nonzero : ∀ z, extension z ≠ 0
  extension_frontier : ∀ p : Frontier,
    let d := lowerTwistActualDisk D.β Ψ δ m
    (⟨frontierBase p,extension (frontierBase p)⟩ : NormalTotal d complexLens) =
    ⟨frontierBase p,Submodule.Quotient.mk
      (tangentSpaceCast JFour (D.β (frontierBase p)) (d (frontierBase p)) (D.lift p))⟩

def nativeWhitneyTwistCorrectPrescribedTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j),
    Nonempty (CorrectedOriginalWhitneyData D)

def nativeWhitneyTwistCorrectPrescribedFromPairTarget : Prop :=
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
    ∃ D : ProtectedOriginalSignedBoundaryData S g R E i j, Nonempty (CorrectedOriginalWhitneyData D)

end Poincare4D.ActualNativeWhitneyTwistCorrectPrescribed
#print axioms Poincare4D.ActualNativeWhitneyTwistCorrectPrescribed.nativeWhitneyTwistCorrectPrescribedTarget
#print axioms Poincare4D.ActualNativeWhitneyTwistCorrectPrescribed.nativeWhitneyTwistCorrectPrescribedFromPairTarget
