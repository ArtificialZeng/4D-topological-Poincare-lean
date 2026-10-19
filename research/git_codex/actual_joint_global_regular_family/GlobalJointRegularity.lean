import ActualJointPatchProducer
import JointKernelRegularity
import CriticalFiberCapture

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointGlobalRegularFamily
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch ActualJointPatchRegularity ActualCriticalFiberCapture

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The actual moving narrow strip is regular on ALL of the original W.
No uniqueness of the critical point at c is assumed: the entire fibre is
captured by the constructed original kernels. -/
theorem jointFunction_noncritical_of_isolated_band [T2Space P]
    (A : JointRoundings F c η) {a : ℝ} (ha : 0 < a)
    (hband : Icc (c-a) (c+a) ⊆ Icc u v)
    (hisolated : ∀ x : CappedCylinder (U : Set P), g x ∈ Icc (c-a) (c+a) →
      IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x → g x = c)
    (hsmall : A.b/4 + 2*(A.b/200) ≤ a)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : CappedCylinder (U : Set P))
    (hstrip : |jointFunction A (x,s)-c+(A.b/4)*(1-2*s)| ≤ 2*(A.b/200)) :
    ¬ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (fun y => jointFunction A (y,s)) x := by
  by_cases hx : x ∈ allKernels A
  · exact jointFunction_noncritical_on_allKernels A x hx s hs hstrip
  · exact jointFunction_slice_notCritical_off_allKernels A ha hband hisolated hsmall s hs x hx hstrip

end Poincare4D.ActualJointGlobalRegularFamily

#print axioms Poincare4D.ActualJointGlobalRegularFamily.jointFunction_noncritical_of_isolated_band
