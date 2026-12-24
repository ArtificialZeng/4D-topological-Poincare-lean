import Submission.P4D.Port436
import Submission.P4D.AnnularRecurrenceState
import Submission.P4D.EmptySpatialInitialization

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual empty ledger, followed by an exhaustion with two initial empty
sets. No regular map on the original whole manifold is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofFiniteAnnularStageIteration LashofEmptySpatialInitialization

namespace LashofInfiniteAnnularStages
variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]

def initialState
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ) :
    RecurrenceState φ where
  Index := Fin 0
  finite := inferInstance
  charts := Fin.elim0
  radii := Fin.elim0
  D := ∅
  closed := isClosed_empty
  source_one := fun i => Fin.elim0 i
  radius_bounds := fun i => Fin.elim0 i
  shells := fun i => Fin.elim0 i
  separated := fun i => Fin.elim0 i
  f := emptyRegularRepresentative
  H := emptyIntervalFormalRepresentative
  zero := LashofEmptySpatialGermExt.formal_germ_empty_ext _ _
  one := LashofEmptySpatialGermExt.formal_germ_empty_ext _ _

variable (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ)

omit [T2Space M] in
@[simp] theorem initialState_D : (initialState φ).D = ∅ := rfl

omit [T2Space M] in
@[simp] theorem initialState_holes : (initialState φ).holes = ∅ := by
  simp [RecurrenceState.holes, initialState]

omit [T2Space M] in
theorem initialState_core (K : CompactExhaustion M) (hK : K 1 = ∅) :
    CoreCoverage K 0 (initialState φ) := by
  change K 1 \ (initialState φ).holes ⊆ ∅
  rw [hK]
  exact sdiff_subset.trans (empty_subset _)

omit [T2Space M] [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M] in
@[simp] theorem shifted_exhaustion_one (K : CompactExhaustion M) :
    K.shiftr.shiftr 1 = ∅ := rfl

end LashofInfiniteAnnularStages
