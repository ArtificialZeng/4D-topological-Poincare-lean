import H1I2LocalRetract
noncomputable section
open Set Function Topology
namespace Poincare4D.H1.Handle.H1I2
universe u v
/-- Pull back a local retraction through a split embedding when its local maps
preserve the range. All topology is on the literal preimage subspace. -/
theorem localRetraction_preimage {Y : Type u} {Z : Type v}
    [TopologicalSpace Y] [TopologicalSpace Z]
    (b : Y → Z) (r0 : Z → Y) (hb : Continuous b) (hr0 : Continuous r0)
    (hleft : LeftInverse r0 b) (S : Set Z)
    (h : ∀ a : S, ∃ O : Set Z, IsOpen O ∧ a.val ∈ O ∧ ∃ r : O → S,
      Continuous r ∧ (∀ w : O, w.val ∈ S → (r w).val = w.val) ∧
      (∀ w : O, w.val ∈ range b → (r w).val ∈ range b)) :
    HasLocalRetraction (b ⁻¹' S) := by
  intro a
  obtain ⟨O,hO,ha,r,hr,hfix,hpres⟩ := h ⟨b a.val,a.property⟩
  let V : Set Y := b ⁻¹' O
  let f : V → S := fun w => r ⟨b w.val,w.property⟩
  have hf : Continuous f := hr.comp ((hb.comp continuous_subtype_val).subtype_mk _)
  have hback (z : Z) (hz : z ∈ range b) : b (r0 z) = z := by
    obtain ⟨y,rfl⟩ := hz
    rw [hleft y]
  have hfS (w : V) : b (r0 (f w).val) ∈ S := by
    rw [hback (f w).val (hpres ⟨b w.val,w.property⟩ ⟨w.val,rfl⟩)]
    exact (f w).property
  refine ⟨V,hO.preimage hb,ha,fun w => ⟨r0 (f w).val,hfS w⟩,
    (hr0.comp (continuous_subtype_val.comp hf)).subtype_mk _,?_⟩
  intro w hw
  change r0 (f w).val = w.val
  have he : (f w).val = b w.val := hfix ⟨b w.val,w.property⟩ hw
  rw [he,hleft w.val]
end Poincare4D.H1.Handle.H1I2
