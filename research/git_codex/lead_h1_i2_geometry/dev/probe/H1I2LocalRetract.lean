import Mathlib.Topology.Connected.LocallyPathConnected
noncomputable section
open Set Function Topology Filter
namespace Poincare4D.H1.Handle.H1I2
universe u
/-- A local retraction may land beyond its own source neighbourhood. -/
def HasLocalRetraction {Z : Type u} [TopologicalSpace Z] (A : Set Z) : Prop :=
  ∀ a : A, ∃ O : Set Z, IsOpen O ∧ a.val ∈ O ∧
    ∃ r : O → A, Continuous r ∧ ∀ x : O, x.val ∈ A → (r x).val = x.val

/-- Local retractions supply a basis of path-connected neighbourhoods. -/
theorem locallyPathConnected_of_localRetraction
    {Z : Type u} [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
    {A : Set Z} (h : HasLocalRetraction A) : LocallyPathConnectedSpace A := by
  constructor
  intro a
  rw [hasBasis_self]
  intro t ht
  obtain ⟨O, hO, ha, r, hr, hfix⟩ := h a
  let o : O := ⟨a.val, ha⟩
  have hro : r o = a := Subtype.ext (hfix o a.property)
  letI : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  have hpre : r ⁻¹' t ∈ 𝓝 o := by
    apply hr.continuousAt.preimage_mem_nhds
    rwa [hro]
  obtain ⟨V, ⟨hV, hpV⟩, hVsub⟩ := (path_connected_basis o).mem_iff.mp hpre
  refine ⟨r '' V, ?_, hpV.image hr, ?_⟩
  · obtain ⟨B, hBV, hB, hoB⟩ := mem_nhds_iff.mp hV
    have hb : IsOpen ((Subtype.val : O → Z) '' B) :=
      hO.isOpenMap_subtype_val B hB
    have hnb : (Subtype.val : A → Z) ⁻¹' ((Subtype.val : O → Z) '' B) ∈ 𝓝 a :=
      (hb.preimage continuous_subtype_val).mem_nhds ⟨o, hoB, rfl⟩
    apply mem_of_superset hnb
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hx
    refine ⟨y, hBV hy, ?_⟩
    apply Subtype.ext
    have hyA : y.val ∈ A := by rw [hxy]; exact x.property
    exact (hfix y hyA).trans hxy
  · rintro _ ⟨x, hx, rfl⟩
    exact hVsub hx
end Poincare4D.H1.Handle.H1I2
