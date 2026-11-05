import NativeTubeRoleNormalSigns

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] in
/-- Equality-certified complementarity has the same two actual derivative
images in their own preferred charts. Only the proved common physical point
permits comparison of the ambient charts. -/
theorem actual_native_transverse_own_chart_iff
    (f g : CellBoundary 3 → X) (u v : CellBoundary 3) (h : f u = g v) :
    MeetTransverseAt f g u v h ↔
      IsCompl
        (representDerivative (ContinuousLinearEquiv.refl ℝ NativeTwo)
          (chartTangentEquiv JFour (f u)) (mfderiv 𝓘(ℝ,NativeTwo) JFour f u)).range
        (representDerivative (ContinuousLinearEquiv.refl ℝ NativeTwo)
          (chartTangentEquiv JFour (g v)) (mfderiv 𝓘(ℝ,NativeTwo) JFour g v)).range := by
  let C := chartTangentEquiv JFour (f u)
  let D := chartTangentEquiv JFour (g v)
  let A := mfderiv 𝓘(ℝ,NativeTwo) JFour f u
  let B := mfderiv 𝓘(ℝ,NativeTwo) JFour g v
  let E := equalTangentFiber JFour h.symm
  have hB : representDerivative (ContinuousLinearEquiv.refl ℝ NativeTwo) D B =
      representDerivative (ContinuousLinearEquiv.refl ℝ NativeTwo) C
        (E.toContinuousLinearMap.comp B) := by
    apply ContinuousLinearMap.ext
    intro z
    change D (B z) = C (E (B z))
    exact (congrArg (fun L => L (B z)) (equalTangentFiber_chart JFour h.symm)).symm
  change MeetTransverseAt f g u v h ↔ IsCompl
    (representDerivative (ContinuousLinearEquiv.refl ℝ NativeTwo) C A).range
    (representDerivative (ContinuousLinearEquiv.refl ℝ NativeTwo) D B).range
  rw [hB,representDerivative_range,representDerivative_range]
  constructor
  · intro ht
    exact Submodule.isCompl_map C.toLinearEquiv ht
  · intro ht
    exact isCompl_reflect_equiv C.toLinearEquiv _ _ ht

omit [T2Space X] in
/-- Real transversality in both projection directions, from the SAME
complementary derivative pair; no reverse-position certificate is input. -/
theorem actual_native_transverse_swap
    (f g : CellBoundary 3 → X) (u v : CellBoundary 3) (h : f u = g v)
    (ht : MeetTransverseAt f g u v h) : MeetTransverseAt g f v u h.symm := by
  apply (actual_native_transverse_own_chart_iff g f v u h.symm).mpr
  exact ((actual_native_transverse_own_chart_iff f g u v h).mp ht).symm

#print axioms actual_native_transverse_own_chart_iff
#print axioms actual_native_transverse_swap
end Poincare4D.ActualNativeTubeRoleCoefficient
