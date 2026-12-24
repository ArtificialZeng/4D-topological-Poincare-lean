import Submission.P4D.Port436
import Submission.P4D.CompressedProtectedChart
import Submission.P4D.RectangularHandleGeometry

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair EdwardsKirbyUniformHandle

def splitCoordinates (k : Index) : E4 ≃ₜ CoordinateProduct k.val where
  toFun v :=
    (fun i => v ⟨i.val, by have := k.isLt; omega⟩,
     fun j => v ⟨k.val + j.val, by have := k.isLt; omega⟩)
  invFun p := fun i => if h : i.val < k.val then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - k.val, by omega⟩
  left_inv v := by
    funext i
    dsimp only
    split_ifs with hi
    · rfl
    · apply congrArg v
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    apply Prod.ext
    · funext i
      dsimp only
      rw [dite_eq_left i.isLt]
    · funext j
      dsimp only
      rw [dite_eq_right (by omega : ¬k.val + j.val < k.val)]
      apply congrArg p.2
      apply Fin.ext
      dsimp only
      omega
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_pi fun i => continuous_apply _
    · exact continuous_pi fun j => continuous_apply _
  continuous_invFun := by
    apply continuous_pi
    intro i
    split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd

theorem splitCoordinates_lower_apply (k : Index) (v : E4) (i : Fin k.val) :
    (splitCoordinates k v).1 i = v ⟨i.val, by have := k.isLt; omega⟩ := rfl

theorem splitCoordinates_upper_apply (k : Index) (v : E4) (j : Fin (4 - k.val)) :
    (splitCoordinates k v).2 j = v ⟨k.val + j.val, by have := k.isLt; omega⟩ := rfl

theorem splitCoordinates_side_norm (k : Index) (v : E4) :
    ‖(splitCoordinates k v).1‖ = sideSize k v := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have hi : side k (⟨i.val, by have := k.isLt; omega⟩ : Fin 4) := i.isLt
    have h := norm_le_pi_norm (sideProjection k v) ⟨i.val, by have := k.isLt; omega⟩
    simpa only [splitCoordinates_lower_apply, sideProjection, ContinuousLinearMap.pi_apply, ite_eq_left hi, ContinuousLinearMap.proj_apply] using h
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    by_cases hi : side k i
    · have h := norm_le_pi_norm (splitCoordinates k v).1 ⟨i.val, hi⟩
      simpa only [splitCoordinates_lower_apply, sideProjection, ContinuousLinearMap.pi_apply, ite_eq_left hi, ContinuousLinearMap.proj_apply] using h
    · simp only [sideProjection, ContinuousLinearMap.pi_apply, ite_eq_right hi, zero_apply, norm_zero]
      exact norm_nonneg _

theorem splitCoordinates_free_norm (k : Index) (v : E4) :
    ‖(splitCoordinates k v).2‖ = freeSize k v := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    have hj : ¬side k (⟨k.val + j.val, by have := k.isLt; omega⟩ : Fin 4) := by
      change ¬k.val + j.val < k.val
      omega
    have h := norm_le_pi_norm (freeProjection k v) ⟨k.val + j.val, by have := k.isLt; omega⟩
    simpa only [splitCoordinates_upper_apply, freeProjection, ContinuousLinearMap.pi_apply, ite_eq_right hj, ContinuousLinearMap.proj_apply] using h
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    by_cases hi : side k i
    · simp only [freeProjection, ContinuousLinearMap.pi_apply, ite_eq_left hi, zero_apply, norm_zero]
      exact norm_nonneg _
    · have h := norm_le_pi_norm (splitCoordinates k v).2 ⟨i.val - k.val, by
        have := k.isLt
        change ¬i.val < k.val at hi
        omega⟩
      have heq : (⟨k.val + (i.val - k.val), by
          have := k.isLt
          change ¬i.val < k.val at hi
          omega⟩ : Fin 4) = i := Fin.ext (by
            change k.val + (i.val - k.val) = i.val
            change ¬i.val < k.val at hi
            omega)
      simpa only [splitCoordinates_upper_apply, heq, freeProjection,
        ContinuousLinearMap.pi_apply, ite_eq_right hi, ContinuousLinearMap.proj_apply] using h

end EdwardsKirbyExpandedDerivedChart
