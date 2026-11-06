import NativeWhitneyGlobalIntegerTwistTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistBottomQuotient
open WholeWhitneyCollar (Plane planeModel lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualIntegerFrequencyTwistPatch (angle_m)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistBaseline lowerTwistSheetVector)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitDomain lowerTwistFitSource)
open ActualNativeWhitneyGlobalIntegerTwist (GlobalIntegerTwistData lowerTwistActualDisk)

def lowerTwistBottomTime : LowerTwistSource := ((1,0),(0,0))

def lowerTwistBottomInward (m : ℤ) (u : ℝ) : LowerTwistSource :=
  ((0,Real.sin (angle_m m u)),(Real.cos (angle_m m u),-Real.sin (angle_m m u)/2))

def nativeWhitneyTwistBottomQuotientTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r : ℝ) (V sphereSheet forbidden : Set X) (δ : ℝ) (m : ℤ),
    lowerTwistClosedBox r ⊆ Ψ.source → GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m →
    ∀ u : ℝ, (u,0) ∈ lowerTwistFitDomain →
      let q : Plane := (u,0)
      let z := lowerTwistFitSource δ q
      let p := lowerTwistBaseline (1/2+δ*(u-1/2)) 0
      let β' := lowerTwistActualDisk β Ψ δ m
      let D : ℂ →L[ℝ] TangentSpace JFour (β z) := mfderiv IPlane JFour β' z
      let C : LowerTwistSource →L[ℝ] TangentSpace JFour (β z) := mfderiv LowerTwistModel JFour Ψ p
      let M := Submodule.span ℝ ({lowerTwistBottomTime,lowerTwistBottomInward m u} : Set LowerTwistSource)
      z ∈ planeCoordinates ⁻¹' frontier lens ∧ β' z = β z ∧ Ψ p = β z ∧ p ∈ Ψ.source ∧
      (∀ w : Plane, D (mfderiv planeModel IPlane (lowerTwistFitSource δ) q w) =
        C (δ • (w.1 • lowerTwistBottomTime + w.2 • lowerTwistBottomInward m u))) ∧
      D.range = M.map C.toLinearMap ∧
      (Submodule.Quotient.mk (C lowerTwistSheetVector) : TangentSpace JFour (β z) ⧸ D.range) ≠ 0

end Poincare4D.ActualNativeWhitneyTwistBottomQuotient
#print axioms Poincare4D.ActualNativeWhitneyTwistBottomQuotient.nativeWhitneyTwistBottomQuotientTarget
