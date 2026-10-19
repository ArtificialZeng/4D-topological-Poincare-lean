import ActualJointPatch
import ActualJointRoundings

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualThreeStratumJointPatch
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- The original finite three-stratum family supplies the actual rounding AND
the actual native-smooth compactly supported joint function, not a certificate
assuming these conclusions. Baseline sublevel compactness is inherited. -/
theorem exists_actual_joint_smooth_compact_perturbation [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (c η : ℝ) (hη : 0 < η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a}) :
    ∃ A : JointRoundings F c η,
      ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
          (jointFunction A) ∧
      (∀ x, jointFunction A (x,1) = g x) ∧
      (∀ s : ℝ, HasCompactSupport
        (fun x : CappedCylinder (U : Set P) => jointFunction A (x,s) - g x)) ∧
      (∀ a l r : ℝ, IsCompact {z : CappedCylinder (U : Set P) × ℝ |
        jointFunction A z ≤ a ∧ z.2 ∈ Icc l r}) ∧
      (∀ i : Index F c, ∀ x ∈ range (oldMap F c i),
        ∀ᶠ y in 𝓝 x, ∀ s : ℝ,
          jointFunction A (y,s) = g y + correction A i (y,s)) := by
  obtain ⟨A⟩ := joint_roundings_input F c η hη
  exact ⟨A, jointFunction_smooth A hg, jointFunction_one A,
    jointFunction_correction_hasCompactSupport A,
    jointFunction_joint_compact_sublevels A hg hsub,
    fun i x hx => jointFunction_eventually_selected_on_oldMap A i x hx⟩

end Poincare4D.ActualThreeStratumJointPatch

#print axioms Poincare4D.ActualThreeStratumJointPatch.exists_actual_joint_smooth_compact_perturbation
