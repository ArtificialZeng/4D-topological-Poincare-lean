import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_57C_ActualBFreeThickSweep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_58B_CountableTranslationTransverse4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! One Sard translation makes all contacts with a locally finite
countable family of smooth compact two-dimensional carriers finite,
simultaneously. A single free puncture can remove all of these contacts. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def lowSweepAngles58 (t : Euc2) : Euc2 × Euc2 :=
  (rotAngle2D (t 0) torusBaseE0, rotAngle2D (t 1) torusBaseE0)

private lemma lowSweepAngles58_smooth : ContDiff ℝ ∞ lowSweepAngles58 := by
  have hrot : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) =
        fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t] := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact Real.contDiff_cos; exact Real.contDiff_sin
  have h0 : ContDiff ℝ ∞ (fun t : Euc2 => t 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun t : Euc2 => t 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (hrot.comp h0).prodMk (hrot.comp h1)

private lemma lowSweepAngles58_surj {p : Euc2 × Euc2}
    (hp : p ∈ cdxUltra25_lowSweepDomain) :
    ∃ t ∈ closedBall (0:Euc2) (2*Real.pi), lowSweepAngles58 t = p := by
  obtain ⟨a,ha0,ha1,ha⟩ := s32c_exists_angle_boundaryS1 ⟨p.1,hp.1⟩
  obtain ⟨b,hb0,hb1,hb⟩ := s32c_exists_angle_boundaryS1 ⟨p.2,hp.2⟩
  let t : Euc2 := WithLp.toLp 2 ![a,b]
  have ha' : |a| ≤ Real.pi := abs_le.mpr ⟨ha0,ha1⟩
  have hb' : |b| ≤ Real.pi := abs_le.mpr ⟨hb0,hb1⟩
  have ht_sq : ‖t‖^2 = a^2+b^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [t,Real.norm_eq_abs,sq_abs]
  refine ⟨t,mem_closedBall_zero_iff.mpr ?_,Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)⟩
  nlinarith [sq_abs a,sq_abs b,Real.pi_pos,norm_nonneg t,
    mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ Real.pi+|a| by positivity),
    mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ Real.pi+|b| by positivity)]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}


variable {I : Type} [Countable I]

/-- The union of all smooth-carrier contacts is finite, not merely each
individual intersection: the translated sweep never leaves the compact
chart ball, so only finitely many family members can meet it. -/
theorem cdxUltra25_exists_translated_lowSweep_finite_family_hits
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ)
    (F : I → Euc2 → M) (hF : ∀ i, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (F i))
    (D : Set Euc2) (hD : IsCompact D)
    (hLF : LocallyFinite fun i => F i '' D)
    (Z : Set M) (hZ : IsClosed Z)
    (hClear : Disjoint (C.scaledEmbed '' cdxUltra25_lowSweepSet α) Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧
      (∀ z ∈ cdxUltra25_lowSweepSet α, C.scaledAffine z+v ∈ C.e.target) ∧
      cdxUltra25_translatedLowSweep C α v ⊆ C.imgOpenBall ∧
      Disjoint (cdxUltra25_translatedLowSweep C α v) Z ∧
      (cdxUltra25_translatedLowSweep C α v ∩ ⋃ i, F i '' D).Finite := by
  let A := C.scaledAffine '' cdxUltra25_lowSweepSet α
  have hA : IsCompact A :=
    (((isCompact_sphere (0:Euc2) 1).prod (isCompact_sphere (0:Euc2) 1)).image
      (cdxUltra25_lowSweep_contDiff α).continuous).image C.scaledAffineHomeo.continuous
  let W := (C.e.target ∩ ball C.center C.radius) ∩ C.e.symm ⁻¹' Zᶜ
  have hW : IsOpen W := (C.e.continuousOn_symm.mono inter_subset_left).isOpen_inter_preimage
    (C.e.open_target.inter isOpen_ball) hZ.isOpen_compl
  have hAW : A ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    have hR : (4:ℝ) ≤ C.radius/C.scale := (le_div_iff₀ C.scale_pos).mpr hC
    have hb := C.scaledAffine_mem_ball_of_mem_ball
      (ball_subset_ball hR (cdxUltra25_lowSweepSet_sub_ball4 α hx))
    exact ⟨⟨C.closedBall_subset_target (ball_subset_closedBall hb),hb⟩,
      fun h => Set.disjoint_left.mp hClear ⟨x,hx,rfl⟩ h⟩
  obtain ⟨δ,hδ,hδW⟩ := hA.exists_thickening_subset_open hW hAW
  let U₁ (i : I) := (F i) ⁻¹' C.e.source
  let K₁ (i : I) := D ∩ (F i) ⁻¹' C.imgBall
  have hU₁ (i : I) : IsOpen (U₁ i) := C.e.open_source.preimage (hF i).continuous
  have hK₁ (i : I) : IsCompact (K₁ i) :=
    hD.inter_right (C.isCompact_imgBall.isClosed.preimage (hF i).continuous)
  have hKU (i : I) : K₁ i ⊆ U₁ i := fun _ h => C.imgBall_subset_source h.2
  let f₁ (i : I) := C.e ∘ F i
  have hf₁ (i : I) : ContDiffOn ℝ ∞ (f₁ i) (U₁ i) := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).comp (hF i).contMDiffOn (fun _ h => h))
  let f₂ : Euc2 → Euc4 := fun t => C.scaledAffine (cdxUltra25_lowSweep α (lowSweepAngles58 t))
  have hf₂ : ContDiff ℝ ∞ f₂ := by
    change ContDiff ℝ ∞ (fun t => C.center + C.scale • cdxUltra25_lowSweep α (lowSweepAngles58 t))
    exact contDiff_const.add (((cdxUltra25_lowSweep_contDiff α).comp lowSweepAngles58_smooth).const_smul C.scale)
  obtain ⟨v,hv,ht⟩ := cdxUltra25_exists_small_translation_transverse_family (rfl : 2+2=4)
    hU₁ isOpen_univ (fun i => (hf₁ i).differentiableOn (by simp)) (hf₂.differentiable (by simp)).differentiableOn
    (lt_min hε hδ)
  have hvδ := hv.trans_le (min_le_right ε δ)
  have hW_v (x : Euc4) (hx : x ∈ cdxUltra25_lowSweepSet α) : C.scaledAffine x+v ∈ W :=
    hδW (mem_thickening_iff.mpr ⟨C.scaledAffine x,⟨x,hx,rfl⟩,by
      rw [dist_eq_norm, show (C.scaledAffine x+v)-C.scaledAffine x = v by abel]; exact hvδ⟩)
  have hInside : cdxUltra25_translatedLowSweep C α v ⊆ C.imgOpenBall := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨C.scaledAffine x+v,(hW_v x hx).1.2,rfl⟩
  refine ⟨v,hv.trans_le (min_le_left ε δ),fun z hz => (hW_v z hz).1.1,hInside,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hz
    exact (hW_v x hx).2 hz
  have hEach (i : I) : (cdxUltra25_translatedLowSweep C α v ∩ F i '' D).Finite := by
    have hFin := finite_transverse_intersections (rfl : 2+2=4)
      (hU₁ i) isOpen_univ ((hf₁ i).of_le (by simp))
      ((hf₂.add contDiff_const).contDiffOn.of_le (by simp))
      (hK₁ i) (isCompact_closedBall (0:Euc2) (2*Real.pi)) (hKU i) (subset_univ _) (ht i)
    refine (hFin.image (fun p : Euc2 × Euc2 => F i p.1)).subset ?_
    rintro y ⟨⟨z,⟨p,hp,rfl⟩,hy⟩,⟨d,hd,hdy⟩⟩
    have hK : d ∈ K₁ i := ⟨hd,by
      change F i d ∈ C.imgBall
      rw [hdy]
      exact C.imgOpenBall_subset_imgBall (hInside
        ⟨cdxUltra25_lowSweep α p,⟨p,hp,rfl⟩,hy⟩)⟩
    obtain ⟨t,htK,htp⟩ := lowSweepAngles58_surj hp
    refine ⟨(d,t),⟨hK,htK,?_⟩,hdy⟩
    change C.e (F i d) = C.scaledAffine (cdxUltra25_lowSweep α (lowSweepAngles58 t))+v
    rw [hdy,← hy,htp,C.e.right_inv (hW_v _ ⟨p,hp,rfl⟩).1.1]

  let J : Set I := {i | (F i '' D ∩ C.imgBall).Nonempty}
  have hJ : J.Finite := hLF.finite_nonempty_inter_compact C.isCompact_imgBall
  refine (hJ.biUnion fun i _ => hEach i).subset ?_
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz.2
  refine mem_iUnion₂.mpr ⟨i,⟨z,hi,C.imgOpenBall_subset_imgBall (hInside hz.1)⟩,hz.1,hi⟩

private theorem translatedParam_range58
    (C : SmoothChart4D M K) (α : ℝ) (v : Euc4) :
    Set.range (cdxUltra25_translatedLowSweepParam C α v) =
      cdxUltra25_translatedLowSweep C α v := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨(w.1.1,w.2.1),⟨w.1.2,w.2.2⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨(⟨w.1,hw.1⟩,⟨w.2,hw.2⟩),rfl⟩

private theorem translatedParam_props58
    (C : SmoothChart4D M K) (α : ℝ) (v : Euc4)
    (hT : ∀ z ∈ cdxUltra25_lowSweepSet α, C.scaledAffine z+v ∈ C.e.target) :
    Injective (cdxUltra25_translatedLowSweepParam C α v) ∧
      Continuous (cdxUltra25_translatedLowSweepParam C α v) := by
  let G := fun w : BoundaryS1 × BoundaryS1 => C.scaledAffine (cdxUltra25_lowSweep α (w.1.1,w.2.1)) + v
  have hG (w : BoundaryS1 × BoundaryS1) : G w ∈ C.e.target :=
    hT _ ⟨(w.1.1,w.2.1),⟨w.1.2,w.2.2⟩,rfl⟩
  refine ⟨?_, C.e.continuousOn_symm.comp_continuous ?_ hG⟩
  · intro w q h
    have he := C.e.symm.injOn (hG w) (hG q) h
    have he' : C.scaledAffine (cdxUltra25_lowSweep α (w.1.1,w.2.1)) =
        C.scaledAffine (cdxUltra25_lowSweep α (q.1.1,q.2.1)) := add_right_cancel he
    have hw : (w.1.1,w.2.1) ∈ cdxUltra25_lowSweepDomain := ⟨w.1.2,w.2.2⟩
    have hq : (q.1.1,q.2.1) ∈ cdxUltra25_lowSweepDomain := ⟨q.1.2,q.2.2⟩
    have he'' : cdxUltra25_lowSweep α (w.1.1,w.2.1) = cdxUltra25_lowSweep α (q.1.1,q.2.1) :=
      C.scaledAffineHomeo.injective he'
    have hp : (w.1.1,w.2.1) = (q.1.1,q.2.1) :=
      cdxUltra25_lowSweep_injOn α hw hq he''
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  · have h₁ : Continuous (fun w : BoundaryS1 × BoundaryS1 => (w.1 : Euc2)) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun w : BoundaryS1 × BoundaryS1 => (w.2 : Euc2)) :=
      continuous_subtype_val.comp continuous_snd
    have h₃ : Continuous (fun w : BoundaryS1 × BoundaryS1 =>
      cdxUltra25_lowSweep α (w.1.1,w.2.1)) :=
        (cdxUltra25_lowSweep_contDiff α).continuous.comp (h₁.prodMk h₂)
    exact (C.scaledAffineHomeo.continuous.comp h₃).add continuous_const


/-- One regular full-thickness free punctured torus avoids the ENTIRE
locally finite family of smooth compact two-dimensional carriers.
All additional closed obstacle clearance is preserved. -/
theorem cdxUltra25_exists_regular_freeSweep_clear_smoothFamily
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ)
    (F : I → Euc2 → M) (hF : ∀ i, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (F i))
    (D : Set Euc2) (hD : IsCompact D)
    (hLF : LocallyFinite fun i => F i '' D)
    (Z : Set M) (hZ : IsClosed Z)
    (hClear : Disjoint (C.scaledEmbed '' cdxUltra25_lowSweepSet α) Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ R t : ℝ,
      0 < R ∧ 0 < t ∧ t < 1/8 ∧
      let A := Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R
      let T := cdxUltra25_freeThickModel A
      let G := cdxUltra25_freeSweepBody C α v t
      let E := G '' T
      (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ A ∧
      InjOn G T ∧
      (∀ z ∈ T, ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G z ∧
        Bijective (fderiv ℝ (cdxUltra25_freeSweepCoord C α v t) z)) ∧
      E ⊆ C.imgOpenBall ∧ Disjoint E (Z ∪ ⋃ i, F i '' D) := by
  obtain ⟨v,hv,hT,hIn,hDisj,hFin⟩ :=
    cdxUltra25_exists_translated_lowSweep_finite_family_hits C hC α F hF D hD hLF Z hZ hClear ε hε
  let f := cdxUltra25_translatedLowSweepParam C α v
  have hrange : Set.range f = cdxUltra25_translatedLowSweep C α v :=
    translatedParam_range58 C α v
  obtain ⟨hi,hcont⟩ := translatedParam_props58 C α v hT
  have hFin' : (Set.range f ∩ ⋃ i, F i '' D).Finite := by rw [hrange]; exact hFin
  obtain ⟨p,q,R,hR,hAvoid,hSlices⟩ :=
    cdxUltra25_finite_ambient_hits_puncturable f hi (⋃ i, F i '' D) hFin'
  let A := Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R
  have hA : IsCompact A := cdxUltra25_productStereo_retained_compact p q R
  have hsub : f '' A ⊆ cdxUltra25_translatedLowSweep C α v := by
    rw [← hrange]
    exact image_subset_range _ _
  let U := C.imgOpenBall ∩ (Z ∪ ⋃ i, F i '' D)ᶜ
  have hU : IsOpen U := C.isOpen_imgOpenBall.inter
    ((hZ.union (hLF.isClosed_iUnion fun i => (hD.image (hF i).continuous).isClosed)).isOpen_compl)
  have hAU : f '' A ⊆ U := by
    intro x hx
    refine ⟨hIn (hsub hx),?_⟩
    rintro (hz|h)
    · exact Set.disjoint_left.mp hDisj (hsub hx) hz
    · exact Set.disjoint_left.mp hAvoid hx h
  obtain ⟨t,ht,ht8,hSub,hI,hReg⟩ := cdxUltra25_exists_freeSweepBody_in_open C α v A hA U hU hT hAU
  refine ⟨v,hv,p,q,R,t,hR,ht,ht8,hSlices,hI,hReg,hSub.trans inter_subset_left,?_⟩
  rw [Set.disjoint_left]
  exact fun x hx h => (hSub hx).2 h

#print axioms cdxUltra25_exists_translated_lowSweep_finite_family_hits
#print axioms cdxUltra25_exists_regular_freeSweep_clear_smoothFamily
end Poincare4DModern.Core
