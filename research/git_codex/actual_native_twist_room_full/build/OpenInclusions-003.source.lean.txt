import FullRoomTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoomFull
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  (I : ModelWithCorners ℝ V H) [TopologicalSpace M] [ChartedSpace H M]

def openInclusion (U : Opens M) (hne : Nonempty U) : OpenPartialHomeomorph U M :=
  U.openPartialHomeomorphSubtypeCoe hne

theorem openInclusion_smooth (U : Opens M) (hne : Nonempty U) :
    ContMDiffOn I I ∞ (openInclusion U hne) (openInclusion U hne).source :=
  contMDiff_subtype_val.contMDiffOn

theorem openInclusion_inverse_smooth (U : Opens M) (hne : Nonempty U) :
    ContMDiffOn I I ∞ (openInclusion U hne).symm (openInclusion U hne).target := by
  intro x hx
  apply (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ _).mp
  have he : EqOn (fun y : M=>((openInclusion U hne).symm y).val) id (openInclusion U hne).target := by
    intro y hy
    exact (openInclusion U hne).right_inv hy
  exact contMDiffWithinAt_id.congr (fun y hy=>he hy) (he hx)
end Poincare4D.ActualNativeTwistRoomFull
