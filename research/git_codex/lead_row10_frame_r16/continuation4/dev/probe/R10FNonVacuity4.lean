import R10FUnaryFork
import R10FAssociationAssembly
import R10FShrinkingRead
import R10FPlacementFamily

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R41

open JointAssociation (unary unaryOrdered)
open PlacementContractR3

theorem actual_unary_stage_point : Nonempty (Stage unary 5) := by
  let r := FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks unary)
  have hr : 0 < r := FiniteKinkPorts.outerRadius_pos _
  let a : RootTorus unary :=
    (⟨↑r, by rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]⟩,
      ⟨0, by simp⟩)
  exact ⟨rootMark unary 5 a⟩

theorem actual_unary_fixed_read :
    ∃ z : Stage unary 5, (FiniteReads.fixedOn (Stage unary 5)).read z = z := by
  obtain ⟨z⟩ := actual_unary_stage_point
  exact ⟨z, FiniteReads.fixedOn_read z⟩

def ballModel : ClosedFourBall FourBall :=
  ⟨ContinuousMap.id _, IsClosedEmbedding.id⟩

/-- Each individual chart and package of this test input is on the actual
unary sequence, including its nonempty finite packages. -/
def repeatedUnaryCharts : BranchChartFamily unaryOrdered Unary.data where
  tree _ := unary
  infinite _ := R4NonVacuity.unary_nonterminal
  branch_prefix _ _ := fun _ _ => rfl
  root _ := Unary.identityRoot
  into _ := Unary.topInto
  embedding _ := Unary.top_branch_embedding_onto.1
  negative _ := Unary.top_branch_negative
  top_onto := Unary.top_branch_embedding_onto.2
  package := Unary.packageMap
  package_embedding := Unary.packageMap_embedding

/-- These individually inhabited charts admit no extension at their first
actual fork. The extension equation pins the end point outside Stage 5. -/
theorem repeated_unary_first_fork_empty :
    IsEmpty (ForkChart repeatedUnaryCharts Unary.bottomBranch Unary.topBranch 0) := by
  refine ⟨fun A => ?_⟩
  have h : A.into Unary.endPoint = Unary.endPoint := A.reads Unary.endPoint
  have hpos : A.into Unary.endPoint ∈ Unary.data.positiveFrontier :=
    h.symm ▸ Unary.endPoint_mem_frontier
  exact Unary.endPoint_not_mem_prefix 5
    (A.frontier_cut Unary.endPoint Unary.endPoint_mem_frontier hpos)

end Poincare4D.R10F.R41
