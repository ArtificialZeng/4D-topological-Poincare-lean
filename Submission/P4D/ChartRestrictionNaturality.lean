import Submission.P4D.Port436
import Submission.P4D.SourceChartDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Restrictions of the actual regular/formal germs commute with the same
source chart. Used by the chart-handle relative comparison, retaining the
original sets and exact restriction morphisms. -/
noncomputable section
set_option autoImplicit false
universe u
open Set Topology CategoryTheory
open scoped ContinuousMap
namespace LashofChartHandleComparison
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {N M Q : Type u} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E N] [ChartedSpace E M] [ChartedSpace E Q]
  {X K : Set N} {Y L : Set M}

theorem regular_chart_restriction (e : OpenPartialHomeomorph N M)
    (hXK : X ⊆ K) (hYL : Y ⊆ L) (hK : K ⊆ e.source)
    (hXY : MapsTo e X Y) (hKL : MapsTo e K L) :
    LashofRegularGermSSet.restriction (Q := Q) hYL ≫
        LashofRegularSourceChart.pullbackMap e (hXK.trans hK) hXY =
      LashofRegularSourceChart.pullbackMap e hK hKL ≫
        LashofRegularGermSSet.restriction (Q := Q) hXK := by
  ext n f
  induction f using Quotient.inductionOn with
  | h f => rfl

theorem formal_chart_restriction (e : OpenPartialHomeomorph N M)
    (hXK : X ⊆ K) (hYL : Y ⊆ L) (hK : K ⊆ e.source)
    (hXY : MapsTo e X Y) (hKL : MapsTo e K L) :
    LashofFormalGermSSet.restriction (E := E) (Q := Q) hYL ≫
        LashofFormalSourceChart.pullbackMapTo e (hXK.trans hK) hXY =
      LashofFormalSourceChart.pullbackMapTo (E := E) e hK hKL ≫
        LashofFormalGermSSet.restriction (E := E) (Q := Q) hXK := by
  ext n f
  induction f using Quotient.inductionOn with
  | h f => rfl

#print axioms regular_chart_restriction
#print axioms formal_chart_restriction
end LashofChartHandleComparison
