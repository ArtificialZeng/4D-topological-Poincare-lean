import Mathlib.Topology.IsLocalHomeomorph

noncomputable section
open Set

/-- Precomposition by a homeomorphism preserves regularity: a regular family (a local
homeomorphism of the evaluation map) over `W` becomes one over the preimage `H ⁻¹' W`. -/
theorem regularFam_precomp_homeomorph {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] (H : M ≃ₜ M) {W : Set M} (f : C(P × W, Q))
    (hf : IsLocalHomeomorph f) :
    ∃ f' : C(P × ↥(H ⁻¹' W), Q), IsLocalHomeomorph f' ∧
      ∀ (p : P) (x : ↥(H ⁻¹' W)), f' (p, x) = f (p, ⟨H x, x.property⟩) := by
  classical
  let eW : ↥(H ⁻¹' W) ≃ₜ ↥W :=
    Homeomorph.subtype H (fun x => Iff.rfl)
  let e : P × ↥(H ⁻¹' W) ≃ₜ P × ↥W :=
    Homeomorph.prodCongr (Homeomorph.refl P) eW
  refine ⟨f.comp ⟨fun q => e q, e.continuous⟩, hf.comp e.isLocalHomeomorph, ?_⟩
  intro p x
  rfl

end
