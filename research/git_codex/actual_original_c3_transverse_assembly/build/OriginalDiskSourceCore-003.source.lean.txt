import OriginalDiskSourceTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas.Incoming (ieSet fVal)
variable (T : LevelTree) (w : Vertex T 2)

lemma diskGluing_inl (x : FiniteKinkCore.SourceDisk (T.kinkCount 2 w)) :
    (originalDiskGluing T w (Sum.inl x) : ℂ) = x := rfl

lemma diskGluing_inr_norm (p : {p : I × ThirdCircle T w // (p.1 : ℝ) ≤ t₁}) :
    ‖(originalDiskGluing T w (Sum.inr p) : ℂ)‖ =
      (1+(p.1.1:ℝ))*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) := by
  change ‖(1+(p.1.1:ℝ)) • (p.1.2:ℂ)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by have := p.1.1.2.1; linarith),
    mem_sphere_zero_iff_norm.mp p.1.2.2]

lemma diskGluing_continuous : Continuous (originalDiskGluing T w) := by
  refine continuous_sum_dom.mpr ⟨?_, ?_⟩
  · exact continuous_subtype_val.subtype_mk _
  · have ht : Continuous (fun p : {p : I × ThirdCircle T w // (p.1:ℝ)≤t₁} =>
        (p.1.1:ℝ)) := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hz : Continuous (fun p : {p : I × ThirdCircle T w // (p.1:ℝ)≤t₁} =>
        (p.1.2:ℂ)) := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    exact ((continuous_const.add ht).smul hz).subtype_mk _

lemma diskGluing_inr_injective : Injective (fun p => originalDiskGluing T w (Sum.inr p)) := by
  intro p q h
  have hn := congrArg (fun x : OriginalExpandedDisk T w => ‖(x:ℂ)‖) h
  rw [diskGluing_inr_norm, diskGluing_inr_norm] at hn
  have hR := FiniteKinkPorts.outerRadius_pos (T.kinkCount 2 w)
  have ht : (p.1.1:ℝ) = (q.1.1:ℝ) := by nlinarith
  have hts : p.1.1 = q.1.1 := Subtype.ext ht
  have hv := congrArg Subtype.val h
  change (1+(p.1.1:ℝ)) • (p.1.2:ℂ) = (1+(q.1.1:ℝ)) • (q.1.2:ℂ) at hv
  rw [← ht] at hv
  have hp : (1+(p.1.1:ℝ)) ≠ 0 := ne_of_gt (by have := p.1.1.2.1; linarith)
  have hz : p.1.2 = q.1.2 := Subtype.ext (smul_right_injective ℂ hp hv)
  exact Subtype.ext (Prod.ext hts hz)

lemma diskGluing_cross (x : FiniteKinkCore.SourceDisk (T.kinkCount 2 w))
    (p : {p : I × ThirdCircle T w // (p.1 : ℝ) ≤ t₁})
    (h : originalDiskGluing T w (Sum.inl x) = originalDiskGluing T w (Sum.inr p)) :
    (p.1.1:ℝ) = 0 ∧ (x:ℂ) = (p.1.2:ℂ) := by
  have hn := congrArg (fun x : OriginalExpandedDisk T w => ‖(x:ℂ)‖) h
  rw [diskGluing_inr_norm] at hn
  change ‖(x:ℂ)‖ = _ at hn
  have hx := mem_closedBall_zero_iff.mp x.2
  have hR := FiniteKinkPorts.outerRadius_pos (T.kinkCount 2 w)
  have ht : (p.1.1:ℝ) = 0 := by nlinarith [p.1.1.2.1]
  refine ⟨ht, ?_⟩
  have hv := congrArg Subtype.val h
  change (x:ℂ) = (1+(p.1.1:ℝ)) • (p.1.2:ℂ) at hv
  simpa only [ht, add_zero, one_smul] using hv

lemma diskGluing_surjective : Surjective (originalDiskGluing T w) := by
  intro x
  let R := FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  have hR : 0<R := FiniteKinkPorts.outerRadius_pos _
  have hx : ‖(x:ℂ)‖ ≤ (1+t₁)*R := mem_closedBall_zero_iff.mp x.2
  by_cases hi : ‖(x:ℂ)‖ ≤ R
  · exact ⟨Sum.inl ⟨x,mem_closedBall_zero_iff.mpr hi⟩,rfl⟩
  · have hn : 0<‖(x:ℂ)‖ := hR.trans (lt_of_not_ge hi)
    have ht0 : 0 ≤ ‖(x:ℂ)‖/R-1 := by
      have hge : 1*R ≤ ‖(x:ℂ)‖ := by linarith [lt_of_not_ge hi]
      have := (le_div_iff₀ hR).mpr hge
      linarith
    have ht1 : ‖(x:ℂ)‖/R-1 ≤ t₁ := by
      have := (div_le_iff₀ hR).mpr hx
      linarith
    let t : I := ⟨‖(x:ℂ)‖/R-1,ht0,ht1.trans (by norm_num [t₁])⟩
    have hz : ‖(R/‖(x:ℂ)‖) • (x:ℂ)‖ = R := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR hn)]
      exact div_mul_cancel₀ R (ne_of_gt hn)
    let z : ThirdCircle T w := ⟨(R/‖(x:ℂ)‖) • (x:ℂ),mem_sphere_zero_iff_norm.mpr hz⟩
    refine ⟨Sum.inr ⟨(t,z),ht1⟩,Subtype.ext ?_⟩
    change (1+(‖(x:ℂ)‖/R-1)) • ((R/‖(x:ℂ)‖) • (x:ℂ)) = (x:ℂ)
    rw [smul_smul]
    have hs : (1+(‖(x:ℂ)‖/R-1))*(R/‖(x:ℂ)‖) = 1 := by
      field_simp
      ring
    rw [hs,one_smul]

lemma diskGluing_quotient : IsQuotientMap (originalDiskGluing T w) :=
  IsQuotientMap.of_surjective_continuous (diskGluing_surjective T w) (diskGluing_continuous T w)

lemma originalMap_cross (x : FiniteKinkCore.SourceDisk (T.kinkCount 2 w))
    (y : {p : I × ThirdCircle T w // (p.1 : ℝ) ≤ t₁})
    (he : originalDiskGluing T w (Sum.inl x) = originalDiskGluing T w (Sum.inr y)) :
    truncC3Map T w (Sum.inl x) = truncC3Map T w (Sum.inr y) := by
  obtain ⟨ht,hxy⟩ := diskGluing_cross T w x y he
  have ht0 : y.1.1 = 0 := Subtype.ext ht
  apply Subtype.ext
  apply Subtype.ext
  change CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 2 w
    (FiniteKinkCore.coreDisk (T.sign 2 w) x) = ActualThirdCoreTrack.thirdCoreTrack T w y.1.1 y.1.2
  rw [ht0,track_zero_seam]
  have hsrc : x = ⟨y.1.2,sphere_subset_closedBall y.1.2.2⟩ := Subtype.ext hxy
  rw [hsrc]

lemma originalMap_agrees_on_gluing :
    ∀ x y, originalDiskGluing T w x = originalDiskGluing T w y →
      truncC3Map T w x = truncC3Map T w y := by
  intro x y he
  rcases x with x|x <;> rcases y with y|y
  · have hv := congrArg (fun z : OriginalExpandedDisk T w => (z:ℂ)) he
    have hxy : x=y := Subtype.ext hv
    rw [hxy]
  · exact originalMap_cross T w x y he
  · exact (originalMap_cross T w y x he.symm).symm
  · rw [diskGluing_inr_injective T w he]

lemma originalHit_unique_gluing :
    ∀ y, originalDiskGluing T w y = originalDiskGluing T w (originalHit T w) ↔
      y=originalHit T w := by
  intro y
  constructor
  · intro h
    rcases y with y|y
    · obtain ⟨ht,_⟩ := diskGluing_cross T w y _ h
      norm_num [originalHit] at ht
    · exact congrArg Sum.inr (diskGluing_inr_injective T w h)
  · rintro rfl
    rfl

end Poincare4D.ActualOriginalC3TransverseAssembly
