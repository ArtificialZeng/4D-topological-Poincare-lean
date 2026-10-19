import DifferentialGeometry.Topology.ClosedBall.RadialCompression

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology

namespace DSTopCellShell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The supported compression's inverse moves every point outside the small ball beyond radius `a`. -/
theorem compression_symm_norm_gt {e : E ≃ₜ E} {a ρ : ℝ}
    (hmaps : MapsTo e (closedBall (0 : E) a) (ball (0 : E) ρ))
    {x : E} (hx : ρ < ‖x‖) : a < ‖e.symm x‖ := by
  by_contra h
  push_neg at h
  have hca : e.symm x ∈ closedBall (0 : E) a := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hmem : e (e.symm x) ∈ ball (0 : E) ρ := hmaps hca
  rw [e.apply_symm_apply, Metric.mem_ball, dist_zero_right] at hmem
  linarith

/-- The supported compression with the prescribed parameters and the three properties the shell
needs: it fixes the inner `ρ/2`-ball and the outside of the `b`-ball, maps the `a`-ball into the
`ρ`-ball, and its inverse moves the outside of the `ρ`-ball beyond `a`. -/
theorem exists_shell_compression {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρa : ρ < a) (hab : a < b) (hb : b < 1) :
    ∃ e : E ≃ₜ E,
      MapsTo e (closedBall (0 : E) a) (ball (0 : E) ρ) ∧
      (∀ x : E, b ≤ ‖x‖ → e x = x) ∧
      (∀ x : E, ‖x‖ ≤ ρ / 2 → e x = x) ∧
      (∀ x : E, ρ < ‖x‖ → a < ‖e.symm x‖) := by
  have hδ : 0 < ρ / 2 := half_pos hρ
  have hδε : ρ / 2 < ρ := by linarith
  obtain ⟨e, hfix_in, hmaps, hfix_out⟩ :=
    exists_radial_compression_supported (E := E) (δ := ρ / 2) (ε := ρ) (R := a) (S := b)
      hδ hδε hρa hab
  exact ⟨e, hmaps, hfix_out, hfix_in, fun x hx => compression_symm_norm_gt hmaps hx⟩

end DSTopCellShell
