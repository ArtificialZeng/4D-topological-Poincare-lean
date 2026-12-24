import Submission.P4D.Port436
import Submission.P4D.SampleCollarRegions

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A fixed precompact model source for parameter-local factorization.
The imported D₂ is the original SampleCollarRegions object used by CX-001;
this file does not introduce a second sample domain. -/

noncomputable section
set_option autoImplicit false

namespace LashofParameterLocalGerm
open Set Topology Metric Poincare4D LashofHandleContract LashofInitialPatch

/-- The fixed window has strict margins on both sides of closure D₂ and collar. -/
def W₀ : TopologicalSpace.Opens Euclidean4 :=
  ⟨{x | (9/16 : ℝ) < |x 0| ∧ |x 0| < 15/8 ∧ ‖transverse x‖ < 7/4},
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0).abs).inter
      ((isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
        (isOpen_lt continuous_transverse.norm continuous_const))⟩

private theorem isClosed_coordinate_bounds (a b c : ℝ) :
    IsClosed {x : Euclidean4 | a ≤ |x 0| ∧ |x 0| ≤ b ∧ ‖transverse x‖ ≤ c} :=
  (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0).abs).inter
    ((isClosed_le (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
      (isClosed_le continuous_transverse.norm continuous_const))

theorem closure_W₀_bounds {x : Euclidean4} (hx : x ∈ closure (W₀ : Set Euclidean4)) :
    (9/16 : ℝ) ≤ |x 0| ∧ |x 0| ≤ 15/8 ∧ ‖transverse x‖ ≤ 7/4 := by
  have hs : (W₀ : Set Euclidean4) ⊆
      {y : Euclidean4 | (9/16 : ℝ) ≤ |y 0| ∧ |y 0| ≤ 15/8 ∧ ‖transverse y‖ ≤ 7/4} :=
    fun _ hy => ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
  exact closure_minimal hs (isClosed_coordinate_bounds _ _ _) hx

theorem W₀_le_collar : W₀ ≤ collar := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩

theorem closure_W₀_subset_collar : closure (W₀ : Set Euclidean4) ⊆ collar := by
  intro x hx
  have h := closure_W₀_bounds hx
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

private def splitCoordinates : Euclidean4 ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun x := (x 0, transverse x)
  invFun z := WithLp.toLp 2 (Fin.cons z.1 z.2)
  left_inv x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by apply Prod.ext; rfl; ext i; rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk continuous_transverse
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

private theorem isCompact_coordinate_box (a b : ℝ) :
    IsCompact {x : Euclidean4 | |x 0| ≤ a ∧ ‖transverse x‖ ≤ b} := by
  have hp := (isCompact_Icc : IsCompact (Icc (-a) a)).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) b)
  have he : splitCoordinates.symm ''
      (Icc (-a) a ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 3)) b) =
      {x : Euclidean4 | |x 0| ≤ a ∧ ‖transverse x‖ ≤ b} := by
    ext x
    constructor
    · rintro ⟨⟨s,z⟩, ⟨hs,hz⟩, rfl⟩
      have ht : transverse (splitCoordinates.symm (s,z)) = z := by ext i; rfl
      exact ⟨abs_le.mpr hs, by rw [ht]; simpa only [mem_closedBall_zero_iff] using hz⟩
    · intro hx
      exact ⟨splitCoordinates x, ⟨abs_le.mp hx.1, by rw [mem_closedBall_zero_iff]; exact hx.2⟩,
        splitCoordinates.symm_apply_apply x⟩
  rw [← he]
  exact hp.image splitCoordinates.symm.continuous

theorem isCompact_closure_W₀ : IsCompact (closure (W₀ : Set Euclidean4)) :=
  (isCompact_coordinate_box (15/8) (7/4)).of_isClosed_subset isClosed_closure
    (fun _ hx => ⟨(closure_W₀_bounds hx).2.1,(closure_W₀_bounds hx).2.2⟩)

theorem closure_D₂_subset_W₀ : closure (D₂ : Set Euclidean4) ⊆ W₀ := by
  have hs : (D₂ : Set Euclidean4) ⊆
      {x : Euclidean4 | (5/8 : ℝ) ≤ |x 0| ∧ |x 0| ≤ 7/4 ∧ ‖transverse x‖ ≤ 3/2} :=
    fun _ hx => ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩
  intro x hx
  have h := closure_minimal hs (isClosed_coordinate_bounds _ _ _) hx
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

end LashofParameterLocalGerm
