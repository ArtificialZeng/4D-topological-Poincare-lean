import NativeWhitneyTwistCorrectPrescribedTarget

noncomputable section
set_option autoImplicit false
open Set Function Bundle Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistNormalFrame
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualNormalQuotientBundle (NormalTotal NormalFiber)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (diskTrivialization)

def prescribedDiskCoordinate {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {d : ℂ → X} {hd : ContMDiff IPlane JFour ∞ d}
    (B : SmoothNormalCoordinateData d hd complexLens)
    (w : ∀ z : complexLens, DiskNormalQuotient d z) (z : complexLens) : ℂ :=
  (diskTrivialization B ⟨z,w z⟩).2

/-- Full continuous quotient frame in the actual native normal bundle. Its
first column is the supplied section at each source point of the same disk. -/
structure WhitneyContinuousNormalFrame {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {d : ℂ → X} {hd : ContMDiff IPlane JFour ∞ d}
    (B : SmoothNormalCoordinateData d hd complexLens)
    (w : ∀ z : complexLens, DiskNormalQuotient d z) where
  trivialization : Trivialization ℂ (π ℂ (NormalFiber d complexLens))
  whole_base : trivialization.baseSet = univ
  fiber_linear : trivialization.IsLinear ℝ
  fiber : ∀ z : complexLens, ℂ ≃L[ℝ] DiskNormalQuotient d z
  complexChange : complexLens → ℂ ≃L[ℝ] ℂ
  forward_exact : ∀ p : NormalTotal d complexLens,
    trivialization p = (p.proj,(diskTrivialization B p).2 / prescribedDiskCoordinate B w p.proj)
  inverse_exact : ∀ (z : complexLens) (u : ℂ),
    trivialization.toOpenPartialHomeomorph.symm (z,u) = ⟨z,fiber z u⟩
  forward_continuous : Continuous (fun p : NormalTotal d complexLens => trivialization p)
  inverse_continuous : Continuous (fun p : complexLens × ℂ =>
    (⟨p.1,fiber p.1 p.2⟩ : NormalTotal d complexLens))
  change_read : ∀ (z : complexLens) (u : ℂ),
    (diskTrivialization B ⟨z,fiber z u⟩).2 = complexChange z u
  change_mul : ∀ (z : complexLens) (u : ℂ), complexChange z u = prescribedDiskCoordinate B w z * u
  change_det : ∀ z : complexLens, LinearMap.det (complexChange z : ℂ →ₗ[ℝ] ℂ) =
    Complex.normSq (prescribedDiskCoordinate B w z)
  change_positive : ∀ z : complexLens, 0 < LinearMap.det (complexChange z : ℂ →ₗ[ℝ] ℂ)
  first_exact : ∀ z, fiber z 1 = w z
  second_read : ∀ z, (diskTrivialization B ⟨z,fiber z Complex.I⟩).2 =
    prescribedDiskCoordinate B w z * Complex.I

def continuousWhitneyNormalFrameTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (B : SmoothNormalCoordinateData d hd complexLens)
    (w : ∀ z : complexLens, DiskNormalQuotient d z),
    Continuous (fun z : complexLens => (⟨z,w z⟩ : NormalTotal d complexLens)) →
    (∀ z, w z ≠ 0) → Nonempty (WhitneyContinuousNormalFrame B w)

def nativeWhitneyTwistNormalFrameTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    ∃ F : WhitneyContinuousNormalFrame C.coordinates C.extension,
      ∀ p : Frontier,
        (⟨frontierBase p,F.fiber (frontierBase p) 1⟩ : NormalTotal d complexLens) =
          ⟨frontierBase p,Submodule.Quotient.mk
            (tangentSpaceCast JFour (D.β (frontierBase p)) (d (frontierBase p)) (D.lift p))⟩

end Poincare4D.ActualNativeWhitneyTwistNormalFrame
#print axioms Poincare4D.ActualNativeWhitneyTwistNormalFrame.continuousWhitneyNormalFrameTarget
#print axioms Poincare4D.ActualNativeWhitneyTwistNormalFrame.nativeWhitneyTwistNormalFrameTarget
