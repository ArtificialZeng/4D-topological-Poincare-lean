import BandCompactExtension

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace

namespace Poincare4D.ActualBandAmbientExtension

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {g : X → ℝ} {a b c : ℝ}

/-- The cutoff and the compact ambient support are CONSTRUCTED. This helper
is instantiated below by the genuine same-original level-tube isotopy. -/
theorem exists_supported_band_extension
    (F : HeightFlow g a b) (hg : Continuous g) (hc : c∈Ioo a b)
    (E : ℝ → HeightLevel g c ≃ₜ HeightLevel g c)
    (hE : Continuous (fun p : HeightLevel g c × ℝ => E p.2 p.1))
    (hEi : Continuous (fun p : HeightLevel g c × ℝ => (E p.2).symm p.1))
    (hzero : ∀x,E 0 x=x)
    (K : Set (HeightLevel g c)) (hK : IsCompact K)
    (hfix : ∀τ x,x∉K→E τ x=x)
    (A : Set X) (hFA : ∀x τ,x∈A→F.flow x τ∈A)
    (hEA : ∀τ (x : HeightLevel g c),x.val∈A→E τ x=x) :
    ∃ G : X ≃ₜ X, ∃ C : Set X,
      IsCompact C ∧ C⊆g ⁻¹' Ioo a b ∧
      (∀x,x∉C→G x=x) ∧ (∀x,g (G x)=g x) ∧
      (∀x : HeightLevel g c,G x.val=(E 1 x).val) ∧
      ∀x,x∈A→G x=x := by
  obtain ⟨δ,hδ,hδb⟩ := exists_closedBall_in_band hc
  let χ := triangularCutoff c δ
  have hχ := continuous_triangularCutoff c δ
  have hχoff : ∀s,s∉closedBall c δ→χ s=0 := fun _ hs => triangularCutoff_off hδ hs
  let G := extendBandHomeomorph F hg ⟨hc.1.le,hc.2.le⟩ E χ hχ hE hEi hzero
    K hK (closedBall c δ) (isCompact_closedBall c δ) hδb hfix hχoff
  refine ⟨G,compactBandImage F K (closedBall c δ),
    compactBandImage_compact F hK (isCompact_closedBall c δ),
    compactBandImage_subset F hg ⟨hc.1.le,hc.2.le⟩ hδb,?_,?_,?_,?_⟩
  · exact extendBandHomeomorph_off F hg ⟨hc.1.le,hc.2.le⟩ E χ hχ hE hEi hzero
      K hK (closedBall c δ) (isCompact_closedBall c δ) hδb hfix hχoff
  · exact extendBandHomeomorph_value F hg ⟨hc.1.le,hc.2.le⟩ E χ hχ hE hEi hzero
      K hK (closedBall c δ) (isCompact_closedBall c δ) hδb hfix hχoff
  · exact extendBandHomeomorph_at_level F hg ⟨hc.1.le,hc.2.le⟩ E χ hχ hE hEi hzero
      K hK (closedBall c δ) (isCompact_closedBall c δ) hδb hfix hχoff hc
      (triangularCutoff_center c δ)
  · exact extendBandHomeomorph_fixes F hg ⟨hc.1.le,hc.2.le⟩ E χ hχ hE hEi hzero
      K hK (closedBall c δ) (isCompact_closedBall c δ) hδb hfix hχoff A hFA hEA

end Poincare4D.ActualBandAmbientExtension
