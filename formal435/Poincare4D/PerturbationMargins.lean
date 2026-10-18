import Poincare4D.MutualSeparation

/-!
# Compact containment margins under homeomorphism perturbation

Compact containment in the interior of an image set is stable under uniform
perturbation of the inverse map. This permits the mutual-separation
construction to retain the required compact containment in its new image set;
it does not require that the new image equal the old image.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.PerturbationMargins

open HomeomorphismSpace MutualSeparation

universe u

variable {X : Type u} [MetricSpace X]
variable {A B K V : Set X}

/-- A compact subset of the interior of an image remains in the image interior
after sufficiently small inverse perturbation. `B` can be an arbitrary set;
only the inverse maps on `K` need to be controlled. -/
theorem exists_inverse_margin (p : X ≃ₜ X) (hK : IsCompact K)
    (hKB : K ⊆ interior (p '' B)) :
    ∃ δ > 0, ∀ H : X ≃ₜ X,
      (∀ x ∈ K, dist (H.symm x) (p.symm x) < δ) →
      K ⊆ interior (H '' B) := by
  have hcompact : IsCompact (p.symm '' K) := hK.image p.symm.continuous
  have hsub : p.symm '' K ⊆ interior B := by
    rintro y ⟨x, hx, rfl⟩
    have hximage := hKB hx
    rw [← p.image_interior] at hximage
    obtain ⟨b, hb, hbx⟩ := hximage
    rw [← hbx, p.symm_apply_apply]
    exact hb
  obtain ⟨δ, hδ, hthick⟩ :=
    hcompact.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨δ, hδ, fun H hclose x hx => ?_⟩
  have hpre : H.symm x ∈ interior B := hthick (mem_thickening_iff.mpr
    ⟨p.symm x, mem_image_of_mem _ hx, hclose x hx⟩)
  rw [← H.image_interior]
  exact ⟨H.symm x, hpre, H.apply_symm_apply x⟩

/-- Uniform inverse control is a convenient sufficient condition for preserving
compact containment in the new image interior. -/
theorem exists_uniform_inverse_margin (p : X ≃ₜ X) (hK : IsCompact K)
    (hKB : K ⊆ interior (p '' B)) :
    ∃ δ > 0, ∀ H : X ≃ₜ X,
      (∀ x, dist (H.symm x) (p.symm x) < δ) →
      K ⊆ interior (H '' B) := by
  obtain ⟨δ, hδ, hpreserve⟩ := exists_inverse_margin p hK hKB
  exact ⟨δ, hδ, fun H hclose => hpreserve H (fun x _ => hclose x)⟩

variable [CompactSpace X]

/-- Mutual separation can be achieved while retaining a prescribed compact
set inside the interior of the newly constructed image `H '' B`. The initial
image need not be preserved as a set. -/
theorem exists_close_mutual_separation_preserving_compact (hA : IsSigmaCompact A)
    (hflat : HasFlatCellNeighborhoods A) (hN : IsNowhereDense A)
    (hV : IsOpen V) (hAV : A ⊆ V) (p : SupportedInversePair V)
    (hK : IsCompact K) (hKB : K ⊆ interior (supportedToHomeomorph p '' B))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ V, H x = x) ∧
      Disjoint (closure A) (H '' A) ∧ Disjoint A (closure (H '' A)) ∧
      K ⊆ interior (H '' B) ∧
      (∀ x, dist (H x) (supportedToHomeomorph p x) < ε) ∧
      (∀ x, dist (H.symm x) ((supportedToHomeomorph p).symm x) < ε) := by
  obtain ⟨δ, hδ, hpreserve⟩ :=
    exists_uniform_inverse_margin (supportedToHomeomorph p) hK hKB
  obtain ⟨H, hfix, hsep₁, hsep₂, hforward, hinverse⟩ :=
    exists_close_mutual_separation hA hflat hN hV hAV p (lt_min hε hδ)
  refine ⟨H, hfix, hsep₁, hsep₂, hpreserve H ?_, ?_, ?_⟩
  · intro x
    exact (hinverse x).trans_le (min_le_right _ _)
  · intro x
    exact (hforward x).trans_le (min_le_left _ _)
  · intro x
    exact (hinverse x).trans_le (min_le_left _ _)

end Poincare4D.PerturbationMargins
