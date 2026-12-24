import Submission.P4D.Port436
import Submission.P4D.GenericFiniteFactorizationCover
import Submission.P4D.ThreeHandleGeometry

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
Finite centered source-factorization charts for the actual index-three collar.
The generic construction is invoked unchanged; all spatial data below are the
literal Side3 × Free1 coordinates of the original four-dimensional source.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Metric Function
open LashofHandleContract (RegularFamily AgreeNear Cube front)
open LashofThreeHandleGeometry

namespace LashofThreeHandleFiniteCharts

/-- A fixed compact band around the whole attaching sphere times closed disk.
It precedes the family, parameter charts, and every later front/germ choice. -/
def attachingWindow : Set Space :=
  {x | (3/4 : ℝ) ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 5/4 ∧ ‖x.2‖ ≤ 5/4}

theorem isCompact_attachingWindow : IsCompact attachingWindow := by
  have hb : IsCompact {x : Space | ‖x.1‖ ≤ 5/4 ∧ ‖x.2‖ ≤ 5/4} := by
    convert (isCompact_closedBall (0 : Side) (5/4)).prod
      (isCompact_closedBall (0 : Free) (5/4)) using 1
    ext x
    simp [mem_closedBall, dist_zero_right]
  have hc : IsClosed attachingWindow :=
    (isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const))
  exact hb.of_isClosed_subset hc (fun _ hx => ⟨hx.2.1, hx.2.2⟩)

theorem attaching_subset_window : attaching ⊆ attachingWindow := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2]

theorem attachingWindow_subset_collar : attachingWindow ⊆ collar := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2]

theorem attachingWindow_nonempty : attachingWindow.Nonempty := by
  obtain ⟨x, hx⟩ := attaching_nonempty
  exact ⟨x, attaching_subset_window hx⟩

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] [T2Space Q]

/-- The existing generic record on the same whole original physical collar. -/
abbrev FixedChart (g : RegularFamily P collar Q) :=
  LashofGenericRegularAmbient.FixedChart g attachingWindow

theorem exists_centered_attaching_chart [T2Space P]
    (g : RegularFamily P collar Q) (p₀ : P) :
    ∃ c : FixedChart g, c.center = p₀ :=
  LashofGenericRegularAmbient.exists_centered_chart g finrank_space p₀
    attachingWindow isCompact_attachingWindow attachingWindow_subset_collar

/-- Finite charts for the original g, with literal selected centers, joint
forward/inverse maps, compact support and a common window in each source germ. -/
theorem exists_finite_attaching_factorization_cover [T2Space P] [CompactSpace P]
    (g : RegularFamily P collar Q) :
    ∃ (s : Finset P) (c : s → FixedChart g),
      (∀ j, (c j).center = j.val) ∧ (∀ p : P, ∃ j : s, p ∈ (c j).V) :=
  LashofGenericRegularAmbient.exists_finite_fixed_factorization_cover
    finrank_space g attachingWindow isCompact_attachingWindow attachingWindow_subset_collar

/-- Literal original inclusion data for every cube dimension, together with
the finite chart cover on the same collar and the nonempty physical window. -/
theorem inclusion_handle_witness (k : ℕ) :
    AgreeNear attaching
      (RegularFamily.inclusion (Cube k) expanded).eval
      ((RegularFamily.inclusion (Cube k × unitInterval) collar).along (front k)) ∧
    attachingWindow.Nonempty ∧
      ∃ (s : Finset (Cube k × unitInterval))
        (c : s → FixedChart (RegularFamily.inclusion (Cube k × unitInterval) collar)),
        (∀ j, (c j).center = j.val) ∧
          (∀ p : Cube k × unitInterval, ∃ j : s, p ∈ (c j).V) := by
  refine ⟨?_, attachingWindow_nonempty,
    exists_finite_attaching_factorization_cover
      (RegularFamily.inclusion (Cube k × unitInterval) collar)⟩
  refine ⟨collar, attaching_subset_collar, (fun _ hx => hx.2), le_rfl, ?_⟩
  intro p x
  rfl

end LashofThreeHandleFiniteCharts
