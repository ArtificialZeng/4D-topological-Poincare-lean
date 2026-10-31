import CompactChartTopTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCompactChartTopExtension
open Set Function Filter Topology

variable {E X P : Type} [TopologicalSpace E] [TopologicalSpace X]

theorem inverse_fixed_outside (Phi : P → E ≃ₜ E) {K : Set E}
    (hfix : ∀ p z, z∉K → Phi p z=z) (p : P) (z : E) (hz : z∉K) :
    (Phi p).symm z=z := by
  simpa only [hfix p z hz] using (Phi p).symm_apply_apply z

/-- The genuine source restriction uses the existing Homeomorph.subtype API.
The preservation facts are proved from off-K fixation in the final producer. -/
def sourceFamily (e : OpenPartialHomeomorph E X) (Phi : P → E ≃ₜ E)
    (hmap : ∀ p, MapsTo (Phi p) e.source e.source)
    (hmi : ∀ p, MapsTo (Phi p).symm e.source e.source) (p : P) :
    e.source ≃ₜ e.source :=
  (Phi p).subtype (fun z => ⟨fun hz => hmap p hz, fun hz => by
    simpa only [(Phi p).symm_apply_apply] using hmi p hz⟩)

theorem sourceFamily_apply (e : OpenPartialHomeomorph E X) (Phi : P → E ≃ₜ E)
    (hmap : ∀ p, MapsTo (Phi p) e.source e.source)
    (hmi : ∀ p, MapsTo (Phi p).symm e.source e.source) (p : P) (z : e.source) :
    (sourceFamily e Phi hmap hmi p z : E)=Phi p z := rfl

theorem sourceFamily_inverse_apply (e : OpenPartialHomeomorph E X) (Phi : P → E ≃ₜ E)
    (hmap : ∀ p, MapsTo (Phi p) e.source e.source)
    (hmi : ∀ p, MapsTo (Phi p).symm e.source e.source) (p : P) (z : e.source) :
    ((sourceFamily e Phi hmap hmi p).symm z : E)=(Phi p).symm z := rfl

theorem sourceFamily_joint_forward [TopologicalSpace P]
    (e : OpenPartialHomeomorph E X) (Phi : P → E ≃ₜ E)
    (hmap : ∀ p, MapsTo (Phi p) e.source e.source)
    (hmi : ∀ p, MapsTo (Phi p).symm e.source e.source)
    (hPhi : Continuous (fun q : P × E => Phi q.1 q.2)) :
    Continuous (fun q : P × e.source => sourceFamily e Phi hmap hmi q.1 q.2) := by
  exact (hPhi.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem sourceFamily_joint_inverse [TopologicalSpace P]
    (e : OpenPartialHomeomorph E X) (Phi : P → E ≃ₜ E)
    (hmap : ∀ p, MapsTo (Phi p) e.source e.source)
    (hmi : ∀ p, MapsTo (Phi p).symm e.source e.source)
    (hPhiInv : Continuous (fun q : P × E => (Phi q.1).symm q.2)) :
    Continuous (fun q : P × e.source => (sourceFamily e Phi hmap hmi q.1).symm q.2) := by
  exact (hPhiInv.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem sourceFamily_identity (e : OpenPartialHomeomorph E X) (Phi : P → E ≃ₜ E)
    (hmap : ∀ p, MapsTo (Phi p) e.source e.source)
    (hmi : ∀ p, MapsTo (Phi p).symm e.source e.source)
    (p : P) (hp : Phi p=Homeomorph.refl E) :
    sourceFamily e Phi hmap hmi p=Homeomorph.refl e.source := by
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  change Phi p z=z
  rw [hp]
  rfl

theorem source_compact (e : OpenPartialHomeomorph E X) {K : Set E}
    (hK : IsCompact K) (hKs : K⊆e.source) :
    IsCompact ((Subtype.val : e.source → E) ⁻¹' K) := by
  exact IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK (by
    simpa only [Subtype.range_coe] using hKs)

theorem source_image (e : OpenPartialHomeomorph E X) (K : Set E)
    (hKs : K⊆e.source) :
    (fun z : e.source => e z) '' ((Subtype.val : e.source → E) ⁻¹' K)=e '' K := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z.val,hz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,hKs hz⟩,hz,rfl⟩

end Poincare4D.ActualCompactChartTopExtension
#print axioms Poincare4D.ActualCompactChartTopExtension.sourceFamily_joint_forward
#print axioms Poincare4D.ActualCompactChartTopExtension.sourceFamily_joint_inverse
