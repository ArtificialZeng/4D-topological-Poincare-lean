import Mathlib.Topology.IsLocalHomeomorph

noncomputable section
open Set

/-- The trace-neighbourhood refinement of the precomposition consumer: where `H` is the identity, the
precomposed regular family takes literally the original values at the same spatial point. -/
theorem regularFam_precomp_trace {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] (H : M ≃ₜ M) {W : Set M} (f : C(P × W, Q))
    (hf : IsLocalHomeomorph f) {O : Set M} (hHid : ∀ x : M, x ∈ O → H x = x) :
    ∃ f' : C(P × ↥(H ⁻¹' W), Q), IsLocalHomeomorph f' ∧
      (∀ (p : P) (x : ↥(H ⁻¹' W)), f' (p, x) = f (p, ⟨H x, x.property⟩)) ∧
      (∀ (p : P) (x : M) (hx : x ∈ H ⁻¹' W) (hxO : x ∈ O),
        f' (p, ⟨x, hx⟩) = f (p, ⟨x, by
          have hx' : H x ∈ W := hx
          have hid : H x = x := hHid x hxO
          rwa [hid] at hx'⟩)) := by
  classical
  let eW : ↥(H ⁻¹' W) ≃ₜ ↥W := Homeomorph.subtype H (fun x => Iff.rfl)
  let e : P × ↥(H ⁻¹' W) ≃ₜ P × ↥W := Homeomorph.prodCongr (Homeomorph.refl P) eW
  refine ⟨f.comp ⟨fun q => e q, e.continuous⟩, hf.comp e.isLocalHomeomorph, ?_, ?_⟩
  · intro p x
    rfl
  · intro p x hx hxO
    show f (e (p, ⟨x, hx⟩)) = f (p, ⟨x, _⟩)
    rw [show e (p, ⟨x, hx⟩) = (p, ⟨H x, hx⟩) from rfl]
    have hsub : (⟨H x, hx⟩ : ↥W) = ⟨x, by
        have hx' : H x ∈ W := hx
        exact (hHid x hxO) ▸ hx'⟩ := Subtype.ext (hHid x hxO)
    rw [hsub]

end
