import NativeWhitneyCornerTubeInwardJetTarget
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyMiddleQuotientLine
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel middleTubeOverlap)

/-- At an actual middle-edge point, identify the sheet's image in the disk normal
quotient and the nonzero class of the true native tube's quarter-turn lift. -/
def nativeWhitneyMiddleQuotientLineTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (sheet : Set X) (d : ℂ → X) (W : Set ℂ) (z : ℂ)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (F : Plane → X) (t : ℝ) (ν : ℂ),
    middleTubeOverlap sheet d W z Φ →
    (z,0) ∈ Φ.source → F (t,0) = d z → Φ (z,0) = d z →
    ContMDiffAt planeModel JFour ∞ F (t,0) →
    Injective (mfderiv IPlane JFour d z) →
    let D := mfderiv planeModel JFour F (t,0)
    let N := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (mfderiv JFour TubeModel Φ.symm (d z))
    let L := (mfderiv IPlane JFour d z).range
    let v := mfderiv TubeModel JFour Φ (z,0) (0,Complex.I * ν)
    Injective D → N (D (1,0)) = 0 → N (D (0,1)) = ν → ν ≠ 0 →
    D.range ⊓ L = ℝ ∙ (D (1,0)) ∧
    Module.finrank ℝ (L.map D.range.mkQ) = 1 ∧
    N v = Complex.I * ν ∧
    (Submodule.Quotient.mk v : TangentSpace JFour (F (t,0)) ⧸ D.range) ≠ 0

end Poincare4D.ActualNativeWhitneyMiddleQuotientLine
#print axioms Poincare4D.ActualNativeWhitneyMiddleQuotientLine.nativeWhitneyMiddleQuotientLineTarget
