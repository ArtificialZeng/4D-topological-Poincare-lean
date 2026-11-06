import NativeWhitneyPureCornerDiskGermTarget
import NativeWhitneyOriginalCornerColumnTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyUpperOverlapBlend
open WholeWhitneyCollar (Plane planeModel)
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime seamEdgeChart)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open ActualNativeWhitneyOriginalPairEdgeClasses (CleanOriginalEdgeClasses)
open ActualNativeWhitneyPureCornerDiskGerm (PureCornerDiskGerm originalPureCornerOverlap)

/-- Imaginary coordinate after division by the literal inward normal read. -/
def upperOverlapTest (ν : ℂ) : ℂ →L[ℝ] ℝ :=
  ν⁻¹.im • Complex.reCLM + ν⁻¹.re • Complex.imCLM

def nativeWhitneyUpperOverlapBlendTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
    (G : OriginalPairCornerData S g R Γ Δ rev)
    (β : ℂ → X) (Q : Plane → X) (η : ℝ)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (ν : ℝ → ℂ),
    CleanOriginalEdgeClasses β Q true η Φ (g '' closedBall (0 : ℂ) R) g Δ ν →
    PureCornerDiskGerm G β Q true η →
    ∀ t ∈ originalPureCornerOverlap rev η,
      let z : Plane := (t,0)
      let read : Plane → ℂ := planeCoordinates.symm ∘ seamEdgeChart true
      let B : Submodule ℝ VFour := (mfderiv IPlane JFour β (read z)).range
      let L : Submodule ℝ VFour := (mfderiv IPlane JFour g (Δ t)).range
      let N : VFour →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        (mfderiv JFour TubeModel Φ.symm (β (read z)))
      let F := (upperOverlapTest (ν t)).comp N
      let vCorner : VFour := originalNativeCornerColumn G (0,seamTime rev t)
      let vMiddle : VFour := mfderiv TubeModel JFour Φ (Δ t,0) (0,Complex.I * ν t)
      ν t ≠ 0 ∧ (∀ v, F v = (N v / ν t).im) ∧
      (∀ v ∈ B, F v = 0) ∧ (∀ v ∈ L, F v = 0) ∧ F vMiddle = 1 ∧
      ∀ (σ ε : ℝ), ε = 1 ∨ ε = -1 →
        0 < ε * F (σ • vCorner) →
        ∀ s ∈ Icc (0 : ℝ) 1,
          let v := (1-s) • (σ • vCorner) + s • (ε • vMiddle)
          0 < ε * F v ∧ B.mkQ v ∉ L.map B.mkQ ∧ B.mkQ v ≠ 0

end Poincare4D.ActualNativeWhitneyUpperOverlapBlend
#print axioms Poincare4D.ActualNativeWhitneyUpperOverlapBlend.nativeWhitneyUpperOverlapBlendTarget
