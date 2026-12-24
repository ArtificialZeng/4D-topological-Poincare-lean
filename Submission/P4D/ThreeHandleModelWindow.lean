import Submission.P4D.Port436
import Submission.P4D.ThreeHandleCollarRegions

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A fixed precompact model source for parameter-local factorization.
The imported D₂ is the original physical p3 ThreeHandleCollarRegions object;
all four physical coordinates and the original Side3/Free1 collar are retained. -/

noncomputable section
set_option autoImplicit false

namespace LashofThreeHandleModelWindow
open Set Topology Metric LashofThreeHandleGeometry LashofThreeHandleInitialPatch

/-- The fixed window has strict margins on both sides of closure D₂ and collar. -/
def W₀ : TopologicalSpace.Opens Space :=
  ⟨{x | (9/16 : ℝ) < ‖x.1‖ ∧ ‖x.1‖ < 15/8 ∧ ‖x.2‖ < 7/4},
    (isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const))⟩

private theorem isClosed_coordinate_bounds (a b c : ℝ) :
    IsClosed {x : Space | a ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ b ∧ ‖x.2‖ ≤ c} :=
  (isClosed_le continuous_const continuous_fst.norm).inter
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const))

theorem closure_W₀_bounds {x : Space} (hx : x ∈ closure (W₀ : Set Space)) :
    (9/16 : ℝ) ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 15/8 ∧ ‖x.2‖ ≤ 7/4 := by
  have hs : (W₀ : Set Space) ⊆
      {y : Space | (9/16 : ℝ) ≤ ‖y.1‖ ∧ ‖y.1‖ ≤ 15/8 ∧ ‖y.2‖ ≤ 7/4} :=
    fun _ hy => ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
  exact closure_minimal hs (isClosed_coordinate_bounds _ _ _) hx

theorem W₀_le_collar : W₀ ≤ collar := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩

theorem closure_W₀_subset_collar : closure (W₀ : Set Space) ⊆ collar := by
  intro x hx
  have h := closure_W₀_bounds hx
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

private theorem isCompact_coordinate_box (a b : ℝ) :
    IsCompact {x : Space | ‖x.1‖ ≤ a ∧ ‖x.2‖ ≤ b} := by
  convert (isCompact_closedBall (0 : Side) a).prod
    (isCompact_closedBall (0 : Free) b) using 1
  ext x
  simp only [mem_prod,mem_closedBall,dist_zero_right,mem_ofPred_eq]

theorem isCompact_closure_W₀ : IsCompact (closure (W₀ : Set Space)) :=
  (isCompact_coordinate_box (15/8) (7/4)).of_isClosed_subset isClosed_closure
    (fun _ hx => ⟨(closure_W₀_bounds hx).2.1,(closure_W₀_bounds hx).2.2⟩)

theorem closure_D₂_subset_W₀ : closure (D₂ : Set Space) ⊆ W₀ := by
  have hs : (D₂ : Set Space) ⊆
      {x : Space | (5/8 : ℝ) ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 7/4 ∧ ‖x.2‖ ≤ 3/2} :=
    fun _ hx => ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩
  intro x hx
  have h := closure_minimal hs (isClosed_coordinate_bounds _ _ _) hx
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

end LashofThreeHandleModelWindow
