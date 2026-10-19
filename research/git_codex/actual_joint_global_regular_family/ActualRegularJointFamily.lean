import GlobalJointRegularity
import AllStrataCriticalValues

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointGlobalRegularFamily
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch HCAllStrataCriticalValueContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Actual finite critical-value isolation and actual small roundings supply
the globally regular moving family on the same original W. The isolated band
and the regularity conclusion are produced, rather than accepted as inputs. -/
theorem exists_actual_global_regular_joint_family [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) (η : ℝ) (hη : 0 < η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a}) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ∃ A : JointRoundings F c ρ,
      ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
          (jointFunction A) ∧
      (∀ x, jointFunction A (x,1) = g x) ∧
      (∀ s : ℝ, HasCompactSupport
        (fun x : CappedCylinder (U : Set P) => jointFunction A (x,s)-g x)) ∧
      (∀ a l r : ℝ, IsCompact {z : CappedCylinder (U : Set P) × ℝ |
        jointFunction A z ≤ a ∧ z.2 ∈ Icc l r}) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x : CappedCylinder (U : Set P),
        |jointFunction A (x,s)-c+(A.b/4)*(1-2*s)| ≤ 2*(A.b/200) →
        ¬ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
          (fun y => jointFunction A (y,s)) x) := by
  obtain ⟨a,ha,hband,hisolated,-,-⟩ := common_band_checkpoint F hends c hc
  let ρ := min η (a/2)
  have hρ : 0 < ρ := lt_min hη (half_pos ha)
  obtain ⟨A⟩ := joint_roundings_input F c ρ hρ
  have hba : A.b ≤ a/2 := A.small.trans (min_le_right η (a/2))
  have hsmall : A.b/4 + 2*(A.b/200) ≤ a := by
    have hb := A.positive
    linarith
  refine ⟨ρ,hρ,min_le_left _ _,A,jointFunction_smooth A hg,jointFunction_one A,
    jointFunction_correction_hasCompactSupport A,
    jointFunction_joint_compact_sublevels A hg hsub,?_⟩
  intro s hs x hx
  exact jointFunction_noncritical_of_isolated_band A ha
    (hband.trans Ioo_subset_Icc_self) hisolated hsmall s hs x hx

end Poincare4D.ActualJointGlobalRegularFamily

#print axioms Poincare4D.ActualJointGlobalRegularFamily.exists_actual_global_regular_joint_family
