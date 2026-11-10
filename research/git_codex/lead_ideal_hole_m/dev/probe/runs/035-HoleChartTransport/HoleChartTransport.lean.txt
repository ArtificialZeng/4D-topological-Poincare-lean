import HoleRayParam
import Mathlib.Topology.Constructions

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology

/-- Postcompose an injective open chart with an open partial homeomorphism,
restricting its parameter domain so the composite is an open embedding. -/
theorem transport_neighbourhood {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (F : X → Y) {V K : Set X} (hV : IsOpen V) (hKV : K ⊆ V)
    (hF : Topology.IsOpenEmbedding (V.domRestrict F)) (e : OpenPartialHomeomorph Y Z)
    (hKe : ∀ x ∈ K, F x ∈ e.source) :
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧
      (∀ x ∈ W, F x ∈ e.source) ∧
      Topology.IsOpenEmbedding (W.domRestrict (e ∘ F)) := by
  have hc : ContinuousOn F V := continuousOn_iff_continuous_domRestrict.mpr hF.continuous
  let W := V ∩ F ⁻¹' e.source
  have hW : IsOpen W := hc.isOpen_inter_preimage hV e.open_source
  have hWV : W ⊆ V := inter_subset_left
  have hmap : ∀ x ∈ W, F x ∈ e.source := fun _ hx => hx.2
  have hembF : Topology.IsEmbedding (W.domRestrict F) :=
    hF.isEmbedding.comp (Topology.IsEmbedding.inclusion hWV)
  have hemb : Topology.IsEmbedding (W.domRestrict (e ∘ F)) :=
    e.isOpenEmbedding_restrict.isEmbedding.comp
      (hembF.codRestrict e.source (fun x => hmap x.val x.property))
  have him : IsOpen (F '' W) := by
    have hi : (V.domRestrict F) '' (Subtype.val ⁻¹' W) = F '' W := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hWV hx⟩, hx, rfl⟩
    rw [← hi]
    exact hF.isOpenMap _ (hW.preimage continuous_subtype_val)
  refine ⟨W, hW, fun x hx => ⟨hKV hx, hKe x hx⟩, hWV, hmap, ⟨hemb, ?_⟩⟩
  rw [Set.range_domRestrict, Set.image_comp]
  exact e.isOpen_image_of_subset_source him (by rintro _ ⟨x, hx, rfl⟩; exact hmap x hx)

end Poincare4D.IdealDesign.HoleParam
