import Submission.P4D.Port436
import Submission.P4D.SupportedShellCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The supported shell move in one actual globally sourced partial chart.
The chart image, outer attaching sphere, and small hole all use the same `c`. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open DifferentialGeometry.Topology
namespace LashofOriginalPuncturedTopcell

variable {M : Type*} [TopologicalSpace M] [T2Space M]

omit [T2Space M] in
theorem chart_closedBall_subset_interior (c : OpenPartialHomeomorph E4 M)
    (hc : c.source = univ) {r : ℝ} (hr : r < 1) :
    c '' closedBall (0 : E4) r ⊆ interior (c '' closedBall (0 : E4) 1) := by
  have hball : IsOpen (c '' ball (0 : E4) 1) :=
    (c.isOpenEmbedding hc).isOpenMap _ isOpen_ball
  apply Subset.trans (image_mono (closedBall_subset_ball hr))
  exact interior_maximal (image_mono ball_subset_closedBall) hball

/-- The actual outer-boundary-fixed move, for the closed shell remaining
after deleting the original open rho-ball. This also covers deletion of its
closed ball, but keeps the stronger original-open-hole conclusion. -/
theorem exists_original_chart_shell (c : OpenPartialHomeomorph E4 M)
    (hc : c.source = univ) (V : Set M) (hV : IsOpen V)
    (hTrace : c '' sphere (0 : E4) 1 ⊆ V) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ H : M ≃ₜ M,
      H '' (c '' closedBall (0 : E4) 1) = c '' closedBall (0 : E4) 1 ∧
      H '' ((c '' closedBall (0 : E4) 1) \ c '' ball (0 : E4) ρ) ⊆ V ∧
      (∀ x : M, x ∉ interior (c '' closedBall (0 : E4) 1) → H x = x) ∧
      ∃ O : TopologicalSpace.Opens M,
        c '' sphere (0 : E4) 1 ⊆ O ∧ ∀ x : M, x ∈ O → H x = x := by
  have hcOpen := c.isOpenEmbedding hc
  obtain ⟨e,b,_hb,hb1,hcore,hshell,hfix⟩ :=
    exists_supported_shell_compression (c ⁻¹' V) (hV.preimage hcOpen.continuous)
      (fun x hx => hTrace (mem_image_of_mem c hx)) hρ hρ1
  obtain ⟨H,hH,hHout,hHimage⟩ :=
    exists_homeomorph_extension_of_isOpenEmbedding hcOpen e
      (isCompact_closedBall (0 : E4) b) (by
        intro x hx
        apply hfix
        exact le_of_lt (lt_of_not_ge (by simpa only [mem_closedBall_zero_iff] using hx)))
  have hKinter := chart_closedBall_subset_interior c hc hb1
  let O : TopologicalSpace.Opens M :=
    ⟨(c '' closedBall (0 : E4) b)ᶜ,
      ((isCompact_closedBall (0 : E4) b).image hcOpen.continuous).isClosed.isOpen_compl⟩
  refine ⟨H,?_,?_,?_,O,?_,?_⟩
  · rw [hHimage,hcore]
  · rintro _ ⟨y,⟨⟨x,hx,hxy⟩,hyHole⟩,rfl⟩
    subst y
    rw [hH]
    exact hshell ⟨hx,fun hi => hyHole (mem_image_of_mem c hi)⟩
  · intro x hx
    exact hHout x (fun hm => hx (hKinter hm))
  · rintro _ ⟨x,hx,rfl⟩
    change c x ∉ c '' closedBall (0 : E4) b
    rintro ⟨y,hy,he⟩
    have hyx : y = x := hcOpen.injective he
    have hnorm : ‖x‖ ≤ b := hyx ▸ mem_closedBall_zero_iff.mp hy
    have hsphere : ‖x‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hx
    linarith
  · intro x hx
    exact hHout x hx

#print axioms chart_closedBall_subset_interior
#print axioms exists_original_chart_shell
end LashofOriginalPuncturedTopcell
