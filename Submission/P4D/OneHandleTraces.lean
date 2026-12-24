import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section

noncomputable section
set_option autoImplicit false
open Set Poincare4D LashofHandleContract
namespace DS042OneHandleTrace

def negativeTrace : Set Euclidean4 :=
  {x | x 0 = -1 ∧ ‖transverse x‖ ≤ 1}

def positiveTrace : Set Euclidean4 :=
  {x | x 0 = 1 ∧ ‖transverse x‖ ≤ 1}

theorem continuous_coord0 : Continuous (fun x : Euclidean4 => x 0) :=
  PiLp.continuous_apply 2 _ (0 : Fin 4)

theorem negative_closed : IsClosed negativeTrace := by
  unfold negativeTrace
  exact (isClosed_eq continuous_coord0 continuous_const).inter
    (isClosed_le continuous_transverse.norm continuous_const)

theorem positive_closed : IsClosed positiveTrace := by
  unfold positiveTrace
  exact (isClosed_eq continuous_coord0 continuous_const).inter
    (isClosed_le continuous_transverse.norm continuous_const)

theorem traces_disjoint : Disjoint negativeTrace positiveTrace := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h1 : x 0 = -1 := hx.1
  have h2 : x 0 = 1 := hy.1
  linarith

theorem mem_attaching_iff (x : Euclidean4) :
    x ∈ attaching ↔ (x 0 = -1 ∨ x 0 = 1) ∧ ‖transverse x‖ ≤ 1 := by
  unfold attaching
  constructor
  · rintro ⟨habs, hnorm⟩
    have h : x 0 = -1 ∨ x 0 = 1 := by
      rcases le_total (0:ℝ) (x 0) with hpos | hneg
      · right
        rw [abs_of_nonneg hpos] at habs
        linarith
      · left
        rw [abs_of_nonpos hneg] at habs
        linarith
    exact ⟨h, hnorm⟩
  · rintro ⟨h, hnorm⟩
    refine ⟨?_, hnorm⟩
    rcases h with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num

theorem traces_union : negativeTrace ∪ positiveTrace = attaching := by
  ext x
  rw [mem_attaching_iff]
  constructor
  · rintro (hx | hx)
    · exact ⟨Or.inl hx.1, hx.2⟩
    · exact ⟨Or.inr hx.1, hx.2⟩
  · rintro ⟨h | h, hnorm⟩
    · exact Or.inl ⟨h, hnorm⟩
    · exact Or.inr ⟨h, hnorm⟩

theorem negative_nonempty : negativeTrace.Nonempty := by
  refine ⟨-EuclideanSpace.single (0 : Fin 4) (1 : ℝ), ?_, ?_⟩
  · show (-EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = -1
    simp
  · show ‖transverse (-EuclideanSpace.single (0 : Fin 4) (1 : ℝ))‖ ≤ 1
    have h0 : (-EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = -1 := by simp
    have hz : transverse (-EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 := by
      ext i
      simp [transverse]
    rw [hz, norm_zero]
    norm_num

theorem positive_nonempty : positiveTrace.Nonempty := by
  refine ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), ?_, ?_⟩
  · show (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 1
    simp
  · show ‖transverse (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))‖ ≤ 1
    have hz : transverse (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 := by
      ext i
      simp [transverse]
    rw [hz, norm_zero]
    norm_num

end DS042OneHandleTrace
#print axioms DS042OneHandleTrace.negative_closed
#print axioms DS042OneHandleTrace.positive_closed
#print axioms DS042OneHandleTrace.traces_disjoint
#print axioms DS042OneHandleTrace.traces_union
#print axioms DS042OneHandleTrace.negative_nonempty
#print axioms DS042OneHandleTrace.positive_nonempty
