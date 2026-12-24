import Submission.P4D.Port436
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Sets.Opens

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology

namespace LashofInitialCollar

/-- Every genuine time-open neighborhood of zero contains an actual positive
linear rescaling of the WHOLE unit interval. -/
theorem exists_initial_time_rescale (V : TopologicalSpace.Opens unitInterval)
    (hv : (0 : unitInterval) ∈ V) :
    ∃ ε : unitInterval, (0 : ℝ) < ε ∧ (ε : ℝ) ≤ 1 ∧
      ∃ r : C(unitInterval, V), r 0 = ⟨0, hv⟩ ∧
        ∀ t : unitInterval, (r t).val = ε * t := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp V.isOpen 0 hv
  have hepos : (0 : ℝ) < min (d / 2) 1 := lt_min (half_pos hd) zero_lt_one
  let ε : unitInterval := ⟨min (d / 2) 1, hepos.le, min_le_right _ _⟩
  have hed : (ε : ℝ) < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hmem (t : unitInterval) : ε * t ∈ V := by
    apply hball
    change dist ((ε : ℝ) * (t : ℝ)) (0 : ℝ) < d
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ε.property.1 t.property.1)]
    exact (mul_le_of_le_one_right ε.property.1 t.property.2).trans_lt hed
  have hc : Continuous (fun t : unitInterval => ε * t) :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  let r : C(unitInterval, V) := ⟨fun t => ⟨ε * t, hmem t⟩, hc.subtype_mk _⟩
  refine ⟨ε, hepos, ε.property.2, r, ?_, fun _ => rfl⟩
  apply Subtype.ext
  change ε * 0 = 0
  exact mul_zero ε

end LashofInitialCollar
