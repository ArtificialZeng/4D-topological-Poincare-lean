import TimeMaps
import FormalReparam

noncomputable section
open Set Function
open LashofFormalSpatialGerms

namespace DS029

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {P : Type*} [TopologicalSpace P]
  {X : Set M}

/-- Reversing the time axis twice is the identity. -/
theorem timeReverse_comp_timeReverse :
    (DS028.timeReverse (P := P)).comp (DS028.timeReverse (P := P)) =
      ContinuousMap.id (P × unitInterval) := by
  apply ContinuousMap.ext
  intro z
  refine Prod.ext rfl ?_
  apply Subtype.ext
  show (1 : ℝ) - (1 - (z.2 : ℝ)) = z.2
  ring

/-- The reversal sends the zero time inclusion to the unit time inclusion. -/
theorem timeReverse_comp_atTime_zero :
    (DS028.timeReverse (P := P)).comp (DS028.atTime (P := P) 0) =
      DS028.atTime (P := P) 1 := by
  apply ContinuousMap.ext
  intro p
  refine Prod.ext rfl ?_
  apply Subtype.ext
  show (1 : ℝ) - (0 : ℝ) = 1
  norm_num

/-- The reversal sends the unit time inclusion to the zero time inclusion. -/
theorem timeReverse_comp_atTime_one :
    (DS028.timeReverse (P := P)).comp (DS028.atTime (P := P) 1) =
      DS028.atTime (P := P) 0 := by
  apply ContinuousMap.ext
  intro p
  refine Prod.ext rfl ?_
  apply Subtype.ext
  show (1 : ℝ) - (1 : ℝ) = 0
  norm_num

/-- The reversal of a formal path germ. -/
def reverse (H : FormalGerm (E := E) (P × unitInterval) M Q X) :
    FormalGerm (E := E) (P × unitInterval) M Q X :=
  reparam H (DS028.timeReverse (P := P))

/-- Reversing twice is the identity. -/
theorem reverse_reverse (H : FormalGerm (E := E) (P × unitInterval) M Q X) :
    reverse (P := P) (reverse (P := P) H) = H := by
  rw [reverse, reverse, reparam_comp, timeReverse_comp_timeReverse, reparam_id]

/-- At time zero the reversal is the original at time one. -/
theorem reparam_reverse_atTime_zero (H : FormalGerm (E := E) (P × unitInterval) M Q X) :
    reparam (reverse (P := P) H) (DS028.atTime (P := P) 0) =
      reparam H (DS028.atTime (P := P) 1) := by
  rw [reverse, reparam_comp, timeReverse_comp_atTime_zero]

/-- At time one the reversal is the original at time zero. -/
theorem reparam_reverse_atTime_one (H : FormalGerm (E := E) (P × unitInterval) M Q X) :
    reparam (reverse (P := P) H) (DS028.atTime (P := P) 1) =
      reparam H (DS028.atTime (P := P) 0) := by
  rw [reverse, reparam_comp, timeReverse_comp_atTime_one]

/-- Reversal commutes with spatial restriction. -/
theorem restrict_reverse {K : Set M} (hXK : X ⊆ K)
    (H : FormalGerm (E := E) (P × unitInterval) M Q K) :
    restrict hXK (reverse (P := P) H) = reverse (P := P) (restrict hXK H) := by
  rw [reverse, restrict_reparam, reverse]

/-- The parameter pullback at fixed time. -/
def paramPull {P' : Type*} [TopologicalSpace P'] (q : C(P', P)) :
    C(P' × unitInterval, P × unitInterval) :=
  ⟨fun z => (q z.1, z.2), (q.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- The time reversal commutes with the parameter pullback. -/
theorem timeReverse_paramPull {P' : Type*} [TopologicalSpace P'] (q : C(P', P)) :
    (DS028.timeReverse (P := P)).comp (paramPull (P := P) q) =
      (paramPull (P := P) q).comp (DS028.timeReverse (P := P')) := by
  apply ContinuousMap.ext
  intro z
  refine Prod.ext rfl ?_
  apply Subtype.ext
  rfl

/-- Reversal and the parameter pullback commute. -/
theorem reverse_paramPull {P' : Type*} [TopologicalSpace P'] (q : C(P', P))
    (H : FormalGerm (E := E) (P × unitInterval) M Q X) :
    reparam (reverse (P := P) H) (paramPull (P := P) q) =
      reverse (P := P') (reparam H (paramPull (P := P) q)) := by
  rw [reverse, reparam_comp, timeReverse_paramPull, ← reparam_comp, reverse]

end DS029
