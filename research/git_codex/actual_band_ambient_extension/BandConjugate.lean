import BandSkewHomeomorph

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace

namespace Poincare4D.ActualBandAmbientExtension

variable {X : Type} [TopologicalSpace X]
  {g : X → ℝ} {a b c : ℝ}
  (F : HeightFlow g a b) (hg : Continuous g) (hc : c∈Icc a b)
  (E : ℝ → HeightLevel g c ≃ₜ HeightLevel g c)
  (χ : ℝ → ℝ) (hχ : Continuous χ)
  (hE : Continuous (fun p : HeightLevel g c × ℝ => E p.2 p.1))
  (hEi : Continuous (fun p : HeightLevel g c × ℝ => (E p.2).symm p.1))

/-- A genuine homeomorphism of the SAME original open band, not of an
unrelated replacement product. -/
def bandConjugate : bandOpen g hg a b ≃ₜ bandOpen g hg a b :=
  ((flowBandHomeomorph F hg hc).symm.trans
    (skewHomeomorph E (fun s : Ioo a b => χ s.val)
      (hχ.comp continuous_subtype_val) hE hEi)).trans
    (flowBandHomeomorph F hg hc)

/-- The actual common support transported by the same original flow. -/
def compactBandImage (K : Set (HeightLevel g c)) (D : Set ℝ) : Set X :=
  (fun p : HeightLevel g c × ℝ => F.flow p.1.val (c-p.2)) '' (K ×ˢ D)

theorem compactBandImage_compact
    {K : Set (HeightLevel g c)} {D : Set ℝ}
    (hK : IsCompact K) (hD : IsCompact D) :
    IsCompact (compactBandImage F K D) := by
  apply (hK.prod hD).image
  exact F.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.sub continuous_snd))

include hc in
theorem compactBandImage_subset
    {K : Set (HeightLevel g c)} {D : Set ℝ} (hD : D⊆Ioo a b) :
    compactBandImage F K D ⊆ bandOpen g hg a b := by
  rintro _ ⟨⟨x,s⟩,⟨_hx,hs⟩,rfl⟩
  change g (F.flow x.val (c-s))∈Ioo a b
  rw [flow_from_level_value F hc x s ⟨(hD hs).1.le,(hD hs).2.le⟩]
  exact hD hs

theorem bandConjugate_value (x : bandOpen g hg a b) :
    g ((bandConjugate F hg hc E χ hχ hE hEi x).val)=g x.val := by
  change g ((flowBandHomeomorph F hg hc
    (E (χ ((flowBandHomeomorph F hg hc).symm x).2.val)
      ((flowBandHomeomorph F hg hc).symm x).1,
      ((flowBandHomeomorph F hg hc).symm x).2)).val)=g x.val
  exact flowBandHomeomorph_value F hg hc _

theorem bandConjugate_stationary
    (hzero : ∀x,E 0 x=x)
    {K : Set (HeightLevel g c)} {D : Set ℝ}
    (hfix : ∀τ x,x∉K→E τ x=x)
    (hχoff : ∀s,s∉D→χ s=0)
    (x : bandOpen g hg a b) (hx : x.val∉compactBandImage F K D) :
    bandConjugate F hg hc E χ hχ hE hEi x=x := by
  let C := flowBandHomeomorph F hg hc
  let p := C.symm x
  have hp : F.flow p.1.val (c-p.2.val)=x.val := congrArg Subtype.val (C.apply_symm_apply x)
  have hmove : E (χ p.2.val) p.1=p.1 := by
    by_cases hs : p.2.val∈D
    · exact hfix _ _ (fun hk => hx ⟨(p.1,p.2.val),⟨hk,hs⟩,hp⟩)
    · rw [hχoff _ hs,hzero]
  change C (E (χ p.2.val) p.1,p.2)=x
  rw [hmove]
  exact C.apply_symm_apply x

theorem bandConjugate_at_level
    (hc' : c∈Ioo a b) (hχc : χ c=1) (x : HeightLevel g c) :
    (bandConjugate F hg hc E χ hχ hE hEi
      ⟨x.val,by change g x.val∈Ioo a b; rw [x.property]; exact hc'⟩).val=(E 1 x).val := by
  let C := flowBandHomeomorph F hg hc
  let z : bandOpen g hg a b := ⟨x.val,by
    change g x.val∈Ioo a b
    rw [x.property]
    exact hc'⟩
  have hC : C (x,⟨c,hc'⟩)=z := by
    apply Subtype.ext
    change F.flow x.val (c-c)=x.val
    rw [sub_self,F.zero]
  have hp : C.symm z=(x,⟨c,hc'⟩) := by rw [←hC,C.symm_apply_apply]
  change (C (E (χ (C.symm z).2.val) (C.symm z).1,(C.symm z).2)).val=(E 1 x).val
  rw [hp]
  simp only [hχc]
  change F.flow (E 1 x).val (c-c)=(E 1 x).val
  rw [sub_self,F.zero]

end Poincare4D.ActualBandAmbientExtension
