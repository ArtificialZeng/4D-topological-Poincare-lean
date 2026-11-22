import ActualHalfSpaceEuclideanComparison
import ActualGlobalEuclideanLocus

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open PlacementContractR3 (RootTorus FullHandle standardMark)
open ActualStableStage (definingData region_eq)
open ActualOffLimitStage CorrectedPresentation
open HalfSpaceCollar (H4 E3)
open HalfSpaceBoundaryRestriction (Compatible boundaryChart boundaryChart_source)
open CassonDesignRealization.ArbitraryTree (rootOuter_not_mem_limit)

variable {T : LevelTree} (hT : NoTerminalVertices T)

theorem closedAttaching_continuous : Continuous (definingData T hT).closedAttaching := by
  let m : RootTorus T → FullHandle T := standardMark (rootKinks T)
  have hm : Continuous m := by
    change Continuous (fun a : RootTorus T =>
      (⟨a.1.val, Metric.sphere_subset_closedBall a.1.property⟩, a.2) : RootTorus T → FullHandle T)
    exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  exact (definingData T hT).q.continuous.comp hm

theorem isClosed_closedAttaching :
    IsClosed (range (definingData T hT).closedAttaching) := by
  let : T2Space (definingData T hT).K := definingQuotientT2 _ (region_eq hT)
  exact (isCompact_range (closedAttaching_continuous hT)).isClosed

theorem closedAttaching_mem_offLimit (a : RootTorus T) :
    (definingData T hT).closedAttaching a ∈ offLimit hT := by
  apply (q_mem_offLimit_iff hT (standardMark (rootKinks T) a)).mpr
  rw [definingData_limitSet_eq _ (region_eq hT), limitSet_eq]
  exact rootOuter_not_mem_limit T a

/-- On a genuine half-space chart restricted away from the full old
attaching torus, the zero hyperplane reads exactly the actual positive frontier. -/
theorem halfSpaceChart_compatible_positiveFrontier
    (c : OpenPartialHomeomorph H4 (definingData T hT).K) :
    Compatible (c.symm.restr (range (definingData T hT).closedAttaching)ᶜ)
      (definingData T hT).positiveFrontier := by
  let D := definingData T hT
  let U := (range D.closedAttaching)ᶜ
  have hU : IsOpen U := (isClosed_closedAttaching hT).isOpen_compl
  intro x hx
  have hx' : x ∈ c.target ∩ U := by
    change x ∈ (c.symm.restr U).source at hx
    rw [OpenPartialHomeomorph.restr_source' _ _ hU] at hx
    exact hx
  change (c.symm x).val 0 = 0 ↔ x ∈ D.positiveFrontier
  have he : x ∈ actualEuclideanLocus hT ↔ 0 < (c.symm x).val 0 :=
    euclideanChart_iff_positive c hx'.1
  have hn : 0 ≤ (c.symm x).val 0 := (c.symm x).property
  have hz : (c.symm x).val 0 = 0 ↔ ¬ 0 < (c.symm x).val 0 :=
    ⟨fun h => by simp [h], fun h => le_antisymm (not_lt.mp h) hn⟩
  rw [hz, ← he]
  change x ∈ (actualEuclideanLocus hT)ᶜ ↔ _
  rw [compl_actualEuclideanLocus hT]
  exact or_iff_left hx'.2

/-- If a collapsed end has a half-space chart in the actual four-dimensional
quotient, its actual positive frontier has an open three-dimensional chart
at the same point. The chart is the literal restriction with unchanged
tangential coordinates. -/
theorem positiveFrontier_chart_at_regular_end
    (y : (definingData T hT).positiveFrontier) (hy : y.val ∉ offLimit hT)
    (hr : y.val ∈ actualRegularLocus (definingData T hT)) :
    ∃ e : OpenPartialHomeomorph (definingData T hT).positiveFrontier E3, y ∈ e.source := by
  obtain ⟨c,hc⟩ := hr
  let D := definingData T hT
  let U := (range D.closedAttaching)ᶜ
  have hU : IsOpen U := (isClosed_closedAttaching hT).isOpen_compl
  have hyU : y.val ∈ U := by
    rintro ⟨a,ha⟩
    exact hy (ha ▸ closedAttaching_mem_offLimit hT a)
  let g := c.symm.restr U
  have hg : y.val ∈ g.source := by
    change y.val ∈ (c.symm.restr U).source
    rw [OpenPartialHomeomorph.restr_source' _ _ hU]
    exact ⟨hc,hyU⟩
  have hb := halfSpaceChart_compatible_positiveFrontier hT c
  have hne : Nonempty (HalfSpaceBoundaryRestriction.sourceBoundary g D.positiveFrontier) :=
    ⟨⟨y,hg⟩⟩
  refine ⟨boundaryChart g D.positiveFrontier hb hne,?_⟩
  rw [boundaryChart_source]
  exact hg

theorem not_regular_end_of_no_frontier_chart
    (y : (definingData T hT).positiveFrontier) (hy : y.val ∉ offLimit hT)
    (hn : ¬ ∃ e : OpenPartialHomeomorph (definingData T hT).positiveFrontier E3, y ∈ e.source) :
    y.val ∉ actualRegularLocus (definingData T hT) :=
  fun h => hn (positiveFrontier_chart_at_regular_end hT y hy h)

end Poincare4D.ActualFrontier
