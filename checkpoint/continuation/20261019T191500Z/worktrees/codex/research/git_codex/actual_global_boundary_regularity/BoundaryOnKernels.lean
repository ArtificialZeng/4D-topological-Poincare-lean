import BoundaryKernelClassification

/-! The original end restrictions are regular on ALL original joint kernels.
The precise classification is essential: ambient regularity alone is not used. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualGlobalBoundaryRegularity

open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ActualJointRoundingContract ActualThreeStratumJointPatch
open ActualJointBoundaryRegularity

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

theorem jointFunction_bottom_noncritical_on_allKernels (A : JointRoundings F c η)
    (x : P) (hx : bottom (U : Set P) x ∈ allKernels A)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hband : |jointFunction A (bottom (U : Set P) x, s) - c +
      (A.b / 4) * (1 - 2 * s)| ≤ 2 * (A.b / 200)) :
    ¬ IsCriticalPointAt 𝓘(ℝ, Euclidean4)
      (fun z : P => jointFunction A (bottom (U : Set P) z, s)) x := by
  obtain ⟨p, hp⟩ := (bottom_mem_allKernels_iff A x).mp hx
  exact jointFunction_bottom_noncritical_on_own_kernel A p x hp s hs hband

theorem jointFunction_top_noncritical_on_allKernels (A : JointRoundings F c η)
    (x : U) (hx : top (U : Set P) x ∈ allKernels A)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hband : |jointFunction A (top (U : Set P) x, s) - c +
      (A.b / 4) * (1 - 2 * s)| ≤ 2 * (A.b / 200)) :
    ¬ IsCriticalPointAt 𝓘(ℝ, Euclidean4)
      (fun z : U => jointFunction A (top (U : Set P) z, s)) x := by
  obtain ⟨p, hp⟩ := (top_mem_allKernels_iff A x).mp hx
  exact jointFunction_top_noncritical_on_own_kernel A p x hp s hs hband

end Poincare4D.ActualGlobalBoundaryRegularity

#print axioms Poincare4D.ActualGlobalBoundaryRegularity.jointFunction_bottom_noncritical_on_allKernels
#print axioms Poincare4D.ActualGlobalBoundaryRegularity.jointFunction_top_noncritical_on_allKernels
