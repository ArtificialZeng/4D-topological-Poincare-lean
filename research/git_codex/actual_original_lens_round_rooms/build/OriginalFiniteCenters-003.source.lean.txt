import LensInteriorImages
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold unitInterval
namespace Poincare4D.ActualOriginalLensRoundRooms
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
  ActualWholeWhitneyBoundarySection CollarFillingInsertion

theorem supported_closedBall_mapsTo (f : ℂ ≃ₘ[ℝ] ℂ) (R : ℝ) (J : Set ℂ)
    (hJ : J ⊆ Metric.ball 0 R) (hinv : EqOn f.symm id Jᶜ) :
    MapsTo f (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  intro x hx
  by_contra hn
  have hnot : f x ∉ J := fun h => hn (Metric.ball_subset_closedBall (hJ h))
  have h := hinv hnot
  have he : x = f x := by simpa using h
  exact hn (he ▸ hx)

def supportedRoundRestriction (f : ℂ ≃ₘ[ℝ] ℂ) (R : ℝ) (J : Set ℂ)
    (hJ : J ⊆ Metric.ball 0 R) (hout : EqOn f id Jᶜ) (hinv : EqOn f.symm id Jᶜ) :
    ↥(Metric.closedBall (0 : ℂ) R) ≃ₜ ↥(Metric.closedBall (0 : ℂ) R) where
  toFun z := ⟨f z.val, supported_closedBall_mapsTo f R J hJ hinv z.property⟩
  invFun z := ⟨f.symm z.val, supported_closedBall_mapsTo f.symm R J hJ (by convert hout using 1; rfl) z.property⟩
  left_inv z := Subtype.ext (f.symm_apply_apply z.val)
  right_inv z := Subtype.ext (f.apply_symm_apply z.val)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem supported_fixes_round_sphere (f : ℂ ≃ₘ[ℝ] ℂ) (R : ℝ) (J : Set ℂ)
    (hJ : J ⊆ Metric.ball 0 R) (hout : EqOn f id Jᶜ) {x : ℂ} (hx : ‖x‖ = R) : f x = x := by
  apply hout
  intro h
  have hl : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hJ h
  linarith

/-- Actual finite center placement with the SAME prescribed entire boundary. This theorem
does not assert a reflected formula on a nonzero source room. -/
theorem actual_original_finite_centers (n : ℕ) (p : FiniteKinkPorts.Label n → ℂ)
    (hp : Injective p) (hpint : ∀ l, p l ∈ interior complexLens) :
    ∃ h : complexLens ≃ₜ ↥(Metric.closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n)),
      (∀ l, (h ⟨p l, interior_subset (hpint l)⟩).val = FiniteKinkPorts.center l) ∧
      (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t true).val) ∧
      (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t false).val) ∧
      ∀ (E : Lens ≃ₜ ClosedDisk), BoundaryComparison E →
        ∀ z : complexLens, z.val ∈ frontier complexLens →
          (h z).val = (FiniteKinkPorts.outerRadius n) • (sameSourceDiskHomeo E z).val := by
  obtain ⟨h, hl, hu, hi, hf⟩ := actual_scaled_original_comparison n
  obtain ⟨a, f, J, ha, _, _, hJ, hout, hinv, hmove⟩ :=
    actual_original_center_image_transport n p hp hpint 1 (by norm_num)
  let H := h.trans (supportedRoundRestriction f (FiniteKinkPorts.outerRadius n) J hJ hout hinv)
  have hfix : ∀ w : Circle, f ((FiniteKinkPorts.outerRadius n) • w.val) =
      (FiniteKinkPorts.outerRadius n) • w.val := by
    intro w
    apply supported_fixes_round_sphere f _ J hJ hout
    rw [norm_smul, Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos n).le, w.norm_coe, mul_one]
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro l
    change f (h ⟨p l, interior_subset (hpint l)⟩).val = _
    rw [hi _ (hpint l)]
    simpa only [add_zero] using hmove l 0 (by simpa using ha.le)
  · intro t
    change f (h (sourceLensHomeo.symm (lensDiam t))).val = _
    rw [hl, hfix]
  · intro t
    change f (h (sourceLensHomeo.symm (lensUpper t))).val = _
    rw [hu, hfix]
  · intro E hE z hz
    change f (h z).val = _
    rw [hf E hE z hz]
    apply supported_fixes_round_sphere f _ J hJ hout
    rw [norm_smul, Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos n).le]
    have hzf : (sourceLensHomeo z).val ∈ frontier lens := by
      change z.val ∈ planeCoordinates.toHomeomorph ⁻¹' frontier lens
      rw [planeCoordinates.toHomeomorph.preimage_frontier]
      exact hz
    rw [show ‖(sameSourceDiskHomeo E z).val‖ = 1 from comparison_frontier_norm E hE _ hzf, mul_one]
end Poincare4D.ActualOriginalLensRoundRooms
