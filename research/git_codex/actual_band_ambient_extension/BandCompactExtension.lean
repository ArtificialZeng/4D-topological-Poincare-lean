import BandConjugate
import BandIdentityExtension

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace

namespace Poincare4D.ActualBandAmbientExtension

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {g : X → ℝ} {a b c : ℝ}
  (F : HeightFlow g a b) (hg : Continuous g) (hc : c∈Icc a b)
  (E : ℝ → HeightLevel g c ≃ₜ HeightLevel g c)
  (χ : ℝ → ℝ) (hχ : Continuous χ)
  (hE : Continuous (fun p : HeightLevel g c × ℝ => E p.2 p.1))
  (hEi : Continuous (fun p : HeightLevel g c × ℝ => (E p.2).symm p.1))
  (hzero : ∀x,E 0 x=x)
  (K : Set (HeightLevel g c)) (hK : IsCompact K)
  (D : Set ℝ) (hD : IsCompact D) (hDb : D⊆Ioo a b)
  (hfix : ∀τ x,x∉K→E τ x=x) (hχoff : ∀s,s∉D→χ s=0)

/-- The original band map extends by identity to the SAME original ambient
space; one compact support is strictly inside the original regular band. -/
def extendBandHomeomorph : X ≃ₜ X :=
  extendClosedSupportHomeomorph (bandOpen g hg a b)
    (bandConjugate F hg hc E χ hχ hE hEi) (compactBandImage F K D)
    (compactBandImage_compact F hK hD).isClosed
    (compactBandImage_subset F hg hc hDb)
    (bandConjugate_stationary F hg hc E χ hχ hE hEi hzero hfix hχoff)

theorem extendBandHomeomorph_on (x : bandOpen g hg a b) :
    extendBandHomeomorph F hg hc E χ hχ hE hEi hzero K hK D hD hDb hfix hχoff x.val =
      (bandConjugate F hg hc E χ hχ hE hEi x).val :=
  extendClosedSupportHomeomorph_on _ _ _ _ _ _ x

theorem extendBandHomeomorph_off (x : X) (hx : x∉compactBandImage F K D) :
    extendBandHomeomorph F hg hc E χ hχ hE hEi hzero K hK D hD hDb hfix hχoff x=x :=
  extendClosedSupportHomeomorph_off _ _ _ _ _ _ x hx

theorem extendBandHomeomorph_value (x : X) :
    g (extendBandHomeomorph F hg hc E χ hχ hE hEi hzero K hK D hD hDb hfix hχoff x)=g x := by
  by_cases hx : x∈bandOpen g hg a b
  · change g (extendBandHomeomorph F hg hc E χ hχ hE hEi hzero K hK D hD hDb hfix hχoff
      (⟨x,hx⟩ : bandOpen g hg a b).val)=g x
    rw [extendBandHomeomorph_on]
    exact bandConjugate_value F hg hc E χ hχ hE hEi ⟨x,hx⟩
  · rw [extendBandHomeomorph_off]
    exact fun h => hx (compactBandImage_subset F hg hc hDb h)

theorem extendBandHomeomorph_at_level (hc' : c∈Ioo a b) (hχc : χ c=1)
    (x : HeightLevel g c) :
    extendBandHomeomorph F hg hc E χ hχ hE hEi hzero K hK D hD hDb hfix hχoff x.val=(E 1 x).val := by
  let z : bandOpen g hg a b := ⟨x.val,by
    change g x.val∈Ioo a b
    rw [x.property]
    exact hc'⟩
  change extendBandHomeomorph F hg hc E χ hχ hE hEi hzero K hK D hD hDb hfix hχoff z.val=_
  rw [extendBandHomeomorph_on]
  exact bandConjugate_at_level F hg hc E χ hχ hE hEi hc' hχc x

theorem extendBandHomeomorph_fixes
    (A : Set X) (hFA : ∀x τ,x∈A→F.flow x τ∈A)
    (hEA : ∀τ (x : HeightLevel g c),x.val∈A→E τ x=x)
    (x : X) (hxA : x∈A) :
    extendBandHomeomorph F hg hc E χ hχ hE hEi hzero K hK D hD hDb hfix hχoff x=x := by
  by_cases hx : x∈bandOpen g hg a b
  · let z : bandOpen g hg a b := ⟨x,hx⟩
    let C := flowBandHomeomorph F hg hc
    let p := C.symm z
    have hpA : p.1.val∈A := hFA x (g x-c) hxA
    have he := hEA (χ p.2.val) p.1 hpA
    change extendBandHomeomorph F hg hc E χ hχ hE hEi hzero K hK D hD hDb hfix hχoff z.val=x
    rw [extendBandHomeomorph_on]
    change (C (E (χ p.2.val) p.1,p.2)).val=x
    rw [he]
    exact congrArg Subtype.val (C.apply_symm_apply z)
  · exact extendBandHomeomorph_off F hg hc E χ hχ hE hEi hzero K hK D hD hDb hfix hχoff x
      (fun h => hx (compactBandImage_subset F hg hc hDb h))

end Poincare4D.ActualBandAmbientExtension
