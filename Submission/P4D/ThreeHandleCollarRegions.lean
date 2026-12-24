import Submission.P4D.Port436
import Submission.P4D.ThreeHandleCollarDisplacement

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Metric LashofThreeHandleGeometry

namespace LashofThreeHandleInitialPatch

private theorem continuous_radius : Continuous (fun x : Space => ‖x.1‖) :=
  continuous_fst.norm

def M₁ : TopologicalSpace.Opens Space :=
  ⟨{x | ‖x.1‖ < 3 / 2 ∧ ‖x.2‖ < 5 / 4},
    (isOpen_lt continuous_radius continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)⟩

def D₂ : TopologicalSpace.Opens Space :=
  ⟨{x | 5 / 8 < ‖x.1‖ ∧ ‖x.1‖ < 7 / 4 ∧ ‖x.2‖ < 3 / 2},
    (isOpen_lt continuous_const continuous_radius).inter
      ((isOpen_lt continuous_radius continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const))⟩

def Qband : Set Space :=
  {x | 11 / 16 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 13 / 16 ∧ ‖x.2‖ ≤ 5 / 4}

def innerAnnulus : TopologicalSpace.Opens Space :=
  ⟨{x | 3 / 4 < ‖x.1‖ ∧ x ∈ M₁},
    (isOpen_lt continuous_const continuous_radius).inter M₁.isOpen⟩

private theorem isCompact_rectangle (a b : ℝ) :
    IsCompact {x : Space | ‖x.1‖ ≤ a ∧ ‖x.2‖ ≤ b} := by
  convert (isCompact_closedBall (0 : Side) a).prod
    (isCompact_closedBall (0 : Free) b) using 1
  ext x
  simp only [mem_prod, mem_closedBall, dist_zero_right, mem_ofPred_eq]

private theorem closure_D₂_bounds {x : Space} (hx : x ∈ closure (D₂ : Set Space)) :
    5 / 8 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 7 / 4 ∧ ‖x.2‖ ≤ 3 / 2 := by
  have hc : IsClosed {x : Space |
      5 / 8 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 7 / 4 ∧ ‖x.2‖ ≤ 3 / 2} :=
    (isClosed_le continuous_const continuous_radius).inter
      ((isClosed_le continuous_radius continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const))
  have hs : (D₂ : Set Space) ⊆ {x : Space |
      5 / 8 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 7 / 4 ∧ ‖x.2‖ ≤ 3 / 2} := by
    intro y hy
    exact ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
  exact closure_minimal hs hc hx

theorem isCompact_closure_D₂ : IsCompact (closure (D₂ : Set Space)) :=
  (isCompact_rectangle (7 / 4) (3 / 2)).of_isClosed_subset isClosed_closure
    (fun _ hx => ⟨(closure_D₂_bounds hx).2.1, (closure_D₂_bounds hx).2.2⟩)

theorem closure_D₂_subset_collar : closure (D₂ : Set Space) ⊆ collar := by
  intro x hx
  have hb := closure_D₂_bounds hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hb.1, hb.2.1, hb.2.2]

theorem D₂_subset_collar : D₂ ≤ collar :=
  fun _ hx => closure_D₂_subset_collar (subset_closure hx)

theorem isCompact_Qband : IsCompact Qband := by
  have hc : IsClosed Qband :=
    (isClosed_le continuous_const continuous_radius).inter
      ((isClosed_le continuous_radius continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const))
  exact (isCompact_rectangle (13 / 16) (5 / 4)).of_isClosed_subset hc
    (fun _ hx => ⟨hx.2.1, hx.2.2⟩)

theorem Qband_subset_D₂ : Qband ⊆ D₂ := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2]

theorem attaching_subset_D₂ : attaching ⊆ D₂ := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2]

theorem attaching_subset_M₁ : attaching ⊆ M₁ := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem innerAnnulus_subset_D₂ : innerAnnulus ≤ D₂ := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2]

theorem innerAnnulus_subset_collar : innerAnnulus ≤ collar :=
  innerAnnulus_subset_D₂.trans D₂_subset_collar

/-- On the actual M₁, exclusion of the concrete closed band forces one of the
actual radial regions on which the original q producer is pointwise fixed. -/
theorem radial_fixed_of_not_mem_Qband (x : M₁) (hx : x.val ∉ Qband) :
    ‖x.val.1‖ ≤ 11 / 16 ∨ 13 / 16 ≤ ‖x.val.1‖ := by
  by_cases hi : ‖x.val.1‖ ≤ 11 / 16
  · exact Or.inl hi
  by_cases ho : 13 / 16 ≤ ‖x.val.1‖
  · exact Or.inr ho
  exact False.elim (hx ⟨(lt_of_not_ge hi).le, (lt_of_not_ge ho).le, x.property.2.le⟩)

end LashofThreeHandleInitialPatch
