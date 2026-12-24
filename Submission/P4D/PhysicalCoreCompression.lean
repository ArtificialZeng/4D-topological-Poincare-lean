import Submission.P4D.Port436
import Submission.P4D.CoreNeighborhoodCompression
import Submission.P4D.AllLocalHornLifting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LashofPhysicalCoreCompression

def oneCoordinates : Poincare4D.Euclidean4 ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun x := (x 0, LashofHandleContract.transverse x)
  invFun z := WithLp.toLp 2 (Fin.cons z.1 z.2)
  left_inv x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by apply Prod.ext; rfl; ext i; rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk
    LashofHandleContract.continuous_transverse
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

theorem one_core : oneCoordinates ⁻¹' closedBall 0 1 =
    LashofHandleContract.handleCore := by
  ext x
  simp [oneCoordinates,LashofHandleContract.handleCore,
    Prod.norm_def,Real.norm_eq_abs]

theorem one_expanded : oneCoordinates ⁻¹' ball 0 2 =
    (LashofHandleContract.expanded : Set Poincare4D.Euclidean4) := by
  ext x
  rw [mem_preimage,mem_ball_zero_iff]
  change max |x 0| ‖LashofHandleContract.transverse x‖ < 2 ↔
    |x 0| < 2 ∧ ‖LashofHandleContract.transverse x‖ < 2
  exact max_lt_iff

theorem index_one (V : TopologicalSpace.Opens Poincare4D.Euclidean4)
    (hV : LashofHandleContract.handleCore ⊆ V) :
    ∃ e : Poincare4D.Euclidean4 ≃ₜ Poincare4D.Euclidean4,
      (∀ x ∈ LashofHandleContract.handleCore, e x = x) ∧
      MapsTo e LashofHandleContract.expanded V := by
  simpa only [one_core,one_expanded] using
    LashofCoreNeighborhood.exists_compression_in_coordinates oneCoordinates V
      (by simpa only [one_core] using hV)

theorem index_two (V : TopologicalSpace.Opens LashofTwoHandleGeometry.Space)
    (hV : LashofTwoHandleGeometry.core ⊆ V) :
    ∃ e : LashofTwoHandleGeometry.Space ≃ₜ LashofTwoHandleGeometry.Space,
      (∀ x ∈ LashofTwoHandleGeometry.core, e x = x) ∧
      MapsTo e LashofTwoHandleGeometry.expanded V := by
  have hcore : closedBall (0:LashofTwoHandleGeometry.Space) 1 =
      LashofTwoHandleGeometry.core := by
    ext x
    simp [LashofTwoHandleGeometry.core,Prod.norm_def]
  have hexp : ball (0:LashofTwoHandleGeometry.Space) 2 =
      (LashofTwoHandleGeometry.expanded : Set LashofTwoHandleGeometry.Space) := by
    ext x
    rw [mem_ball_zero_iff]
    change max ‖x.1‖ ‖x.2‖ < 2 ↔ ‖x.1‖ < 2 ∧ ‖x.2‖ < 2
    exact max_lt_iff
  simpa only [hcore,hexp] using LashofCoreNeighborhood.exists_compression V
    (by simpa only [hcore] using hV)

theorem index_three (V : TopologicalSpace.Opens LashofThreeHandleGeometry.Space)
    (hV : LashofThreeHandleGeometry.core ⊆ V) :
    ∃ e : LashofThreeHandleGeometry.Space ≃ₜ LashofThreeHandleGeometry.Space,
      (∀ x ∈ LashofThreeHandleGeometry.core, e x = x) ∧
      MapsTo e LashofThreeHandleGeometry.expanded V := by
  have hcore : closedBall (0:LashofThreeHandleGeometry.Space) 1 =
      LashofThreeHandleGeometry.core := by
    ext x
    simp [LashofThreeHandleGeometry.core,Prod.norm_def]
  have hexp : ball (0:LashofThreeHandleGeometry.Space) 2 =
      (LashofThreeHandleGeometry.expanded : Set LashofThreeHandleGeometry.Space) := by
    ext x
    rw [mem_ball_zero_iff]
    change max ‖x.1‖ ‖x.2‖ < 2 ↔ ‖x.1‖ < 2 ∧ ‖x.2‖ < 2
    exact max_lt_iff
  simpa only [hcore,hexp] using LashofCoreNeighborhood.exists_compression V
    (by simpa only [hcore] using hV)

theorem index_zero (V : TopologicalSpace.Opens LashofZeroHandle.Space)
    (hV : LashofZeroHandle.core ⊆ V) :
    ∃ e : LashofZeroHandle.Space ≃ₜ LashofZeroHandle.Space,
      (∀ x ∈ LashofZeroHandle.core, e x = x) ∧
      MapsTo e LashofZeroHandle.expanded V := by
  have hcore : closedBall (0:LashofZeroHandle.Space) 1 = LashofZeroHandle.core := by
    ext x
    simp [LashofZeroHandle.core,Prod.norm_def]
  have hexp : ball (0:LashofZeroHandle.Space) 2 =
      (LashofZeroHandle.expanded : Set LashofZeroHandle.Space) := by
    ext x
    rw [mem_ball_zero_iff]
    change max ‖x.1‖ ‖x.2‖ < 2 ↔ ‖x.1‖ < 2 ∧ ‖x.2‖ < 2
    exact max_lt_iff
  simpa only [hcore,hexp] using LashofCoreNeighborhood.exists_compression V
    (by simpa only [hcore] using hV)

end LashofPhysicalCoreCompression
