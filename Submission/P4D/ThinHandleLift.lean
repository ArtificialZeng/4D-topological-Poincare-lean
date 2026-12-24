import Submission.P4D.Port436
import Submission.P4D.NormalizedHemisphereChart

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology
open LashofLocalGermRestriction LashofCofinalModelLift LashofCompactNormalThickening

namespace LashofThinHandleLift
universe u
variable {M N Q : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]

/-- Pull an already proved restriction lift back along its true coordinate
chart. The result retains the original carriers rather than relabelling them. -/
theorem horn_lift_of_chart {K X : Set M} {L Y : Set N}
    (hXK : X ⊆ K) (hYL : Y ⊆ L) (e : OpenPartialHomeomorph M N)
    (hKsrc : K ⊆ e.source) (hKimage : e '' K = L) (hXimage : e '' X = Y)
    (hmodel : HornRestrictionLifting N Q L Y hYL) :
    HornRestrictionLifting M Q K X hXK := by
  have hLsrc : L ⊆ e.symm.source := by
    rw [← hKimage]
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hKsrc hx)
  have hKback : e.symm '' L = K := by
    rw [← hKimage,Set.image_image]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change e.symm (e x) ∈ K
      simpa only [e.left_inv (hKsrc hx)] using hx
    · intro x hx
      exact ⟨x,hx,e.left_inv (hKsrc hx)⟩
  have hXback : e.symm '' Y = X := by
    rw [← hXimage,Set.image_image]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change e.symm (e x) ∈ X
      simpa only [e.left_inv (hKsrc (hXK hx))] using hx
    · intro x hx
      exact ⟨x,hx,e.left_inv (hKsrc (hXK hx))⟩
  have H := horn_lift_image hYL hmodel e.symm hLsrc
  simpa only [hKback,hXback] using H

variable {A F : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Restrict an actual full lower-index handle lift to the thin model via
proved compact normal thickenings. The ambient normal coordinate is retained. -/
theorem thin_horn_lift {K₀ X₀ : Set N} (hX₀K₀ : X₀ ⊆ K₀)
    (hmodel : HornRestrictionLifting N Q K₀ X₀ hX₀K₀)
    (e : N ≃ₜ (A × (ℝ × F)))
    (hKimage : e '' K₀ = thick (closedBall (0:A) 1) (closedBall (0:F) 1))
    (hXimage : e '' X₀ = thick (sphere (0:A) 1) (closedBall (0:F) 1)) :
    HornRestrictionLifting (A × (ℝ × F)) Q
      (thin (closedBall (0:A) 1) (closedBall (0:F) 1))
      (thin (sphere (0:A) 1) (closedBall (0:F) 1))
      (fun _ hx => ⟨sphere_subset_closedBall hx.1,hx.2⟩) := by
  have H := horn_lift_image hX₀K₀ hmodel e.toOpenPartialHomeomorph (subset_univ _)
  have H' : HornRestrictionLifting (A × (ℝ × F)) Q
      (thick (closedBall (0:A) 1) (closedBall (0:F) 1))
      (thick (sphere (0:A) 1) (closedBall (0:F) 1))
      (fun _ hx => ⟨sphere_subset_closedBall hx.1,hx.2⟩) := by
    simpa only [Homeomorph.toOpenPartialHomeomorph_apply,hKimage,hXimage] using H
  exact horn_lift_of_cofinal _ _ H'
    (compact_product_pair_cofinal (isCompact_closedBall _ _) (isCompact_sphere _ _)
      (isCompact_closedBall _ _))

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : E} (hv : ‖v‖ = 1) (a : A ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)

include hv a in
/-- The actual curved hemisphere pair inherits the genuine lower-index model
lift. All intermediate geometric coordinate and normal-thickness inputs are
proved internally; only the independently proved model lift and its literal
coordinate image are supplied. -/
theorem half_horn_lift {K₀ X₀ : Set N} (hX₀K₀ : X₀ ⊆ K₀)
    (hmodel : HornRestrictionLifting N Q K₀ X₀ hX₀K₀)
    (e : N ≃ₜ (A × (ℝ × F)))
    (hKimage : e '' K₀ = thick (closedBall (0:A) 1) (closedBall (0:F) 1))
    (hXimage : e '' X₀ = thick (sphere (0:A) 1) (closedBall (0:F) 1)) :
    HornRestrictionLifting (E × F) Q
      (LashofHemisphereSelfChart.half (v:=v) (F:=F))
      (LashofHemisphereSelfChart.seam (v:=v) (F:=F))
      (fun _ hx => ⟨⟨hx.1.1,hx.1.2.le⟩,hx.2⟩) := by
  exact horn_lift_of_chart _ _ (LashofNormalizedHemisphereChart.chart hv a)
    (LashofNormalizedHemisphereChart.half_subset_source hv a)
    (LashofNormalizedHemisphereChart.image_half hv a)
    (LashofNormalizedHemisphereChart.image_seam hv a)
    (thin_horn_lift hX₀K₀ hmodel e hKimage hXimage)

#print axioms horn_lift_of_chart
#print axioms thin_horn_lift
#print axioms half_horn_lift
end LashofThinHandleLift
