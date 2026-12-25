import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_58_LocalRadialPatch4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

/-- Annular radial set with arbitrary closed full-signature footprint. -/
def cdx24P2RadialSetPatch (b : ℝ) (T : Set (Euc4 × ℝ × ℝ)) : Set Euc4 :=
  {w | cliffR0^2 ≤ cliffRhoSq w ∧ cliffRhoSq w ≤ b^2 ∧ cdx24P2RaySignature w ∈ T}

lemma cdx24P2_radialSetPatch_compact {b : ℝ} {T : Set (Euc4 × ℝ × ℝ)}
    (hb0 : 0 ≤ b) (hb : b ≤ 1/12) (hT : IsClosed T) :
    IsCompact (cdx24P2RadialSetPatch b T) := by
  let A : Set Euc4 := {w | cliffR0^2 ≤ cliffRhoSq w ∧ cliffRhoSq w ≤ b^2}
  have hA : IsClosed A :=
    (isClosed_le continuous_const continuous_cliffRhoSq).inter
      (isClosed_le continuous_cliffRhoSq continuous_const)
  have hAc : IsCompact A := (isCompact_closedBall (0:Euc4) 2).of_isClosed_subset hA
    (fun w hw => Metric.ball_subset_closedBall
      (cliffRhoSq_lt_bounds hb0 (by linarith) hw.2).2.2.2.2)
  have hcont : ContinuousOn cdx24P2RaySignature A :=
    cdx24P2_raySignature_continuousOn.mono (by exact fun w hw => ⟨hw.1,hw.2.trans (by nlinarith)⟩)
  have heq : cdx24P2RadialSetPatch b T = A ∩ cdx24P2RaySignature ⁻¹' T := by
    ext w; simp [cdx24P2RadialSetPatch,A,and_assoc]
  rw [heq]
  exact hAc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hA hT) (fun _ h => h.1)

lemma cdx24P2_radialSetPatch_backward {w : Euc4} {b t : ℝ} {T : Set (Euc4 × ℝ × ℝ)}
    (hw0 : cliffR0^2 ≤ cliffRhoSq w) (hw : cliffRhoSq w ≤ (1/12:ℝ)^2)
    (ht : 0 ≤ t) (he : Real.exp t ≤ 3)
    (hp : sub24CliffordRadPush t w ∈ cdx24P2RadialSetPatch b T) :
    w ∈ cdx24P2RadialSetPatch b T := by
  have h := hp.2.1
  rw [sub24_cliffordRadPush_cliffRhoSq hw ht he] at h
  refine ⟨hw0,?_ ,?_⟩
  · have hm : 1 ≤ Real.exp (2*t) := Real.one_le_exp (by linarith)
    nlinarith [cliffRhoSq_nonneg w]
  · have hh := hp.2.2
    rwa [cdx24P2_raySignature_push (lt_of_lt_of_le (sq_pos_of_pos cliffR0_pos) hw0) hw ht he] at hh

lemma cdx24P2_radialSetPatch_push {w : Euc4} {b t L : ℝ} {T : Set (Euc4 × ℝ × ℝ)}
    (hb0 : 0 ≤ b) (hb : b ≤ 1/12) (ht : 0 ≤ t)
    (he : Real.exp t ≤ 3) (hle : Real.exp t ≤ L)
    (hw : w ∈ cdx24P2RadialSetPatch b T) :
    sub24CliffordRadPush t w ∈ cdx24P2RadialSetPatch (L*b) T := by
  have hw' : cliffRhoSq w ≤ (1/12 : ℝ)^2 := hw.2.1.trans (by nlinarith)
  have hpos := lt_of_lt_of_le (sq_pos_of_pos cliffR0_pos) hw.1
  refine ⟨?_,?_,?_⟩
  · rw [sub24_cliffordRadPush_cliffRhoSq hw' ht he]
    have hm : 1 ≤ Real.exp (2*t) := Real.one_le_exp (by linarith)
    exact hw.1.trans (le_mul_of_one_le_left (cliffRhoSq_nonneg w) hm)
  · rw [sub24_cliffordRadPush_cliffRhoSq hw' ht he,show (2:ℝ)*t=t+t by ring,Real.exp_add,← sq,mul_pow]
    exact (mul_le_mul_of_nonneg_left hw.2.1 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos t]) (sq_nonneg _))
  · rw [cdx24P2_raySignature_push hpos hw' ht he]
    exact hw.2.2

lemma cdx24P2_raySignature_continuousAt_boundary {z : Euc4}
    (hz : cliffRhoSq z = cliffR0^2) : ContinuousAt cdx24P2RaySignature z := by
  unfold cdx24P2RaySignature
  obtain ⟨h1,h2⟩ := sub24_cliffRhoSq_coord_bounds cliffR0_pos.le hz.le
  have hp1 : 0 < ‖euc4FstCLM z‖ := by linarith [(abs_le.mp h1).1,cliffR0_lt_16]
  have hp2 : 0 < ‖euc4SndCLM z‖ := by linarith [(abs_le.mp h2).1,cliffR0_lt_16]
  have hd : ContinuousAt cliffDirPair z :=
    continuousOn_cliffDirPair.continuousAt
      ((isOpen_ne.preimage euc4FstCLM.continuous |>.inter
        (isOpen_ne.preimage euc4SndCLM.continuous)).mem_nhds
        ⟨norm_pos_iff.mp hp1,norm_pos_iff.mp hp2⟩)
  have hsq : Real.sqrt (cliffRhoSq z) ≠ 0 :=
    (Real.sqrt_pos.2 (by rw [hz]; exact sq_pos_of_pos cliffR0_pos)).ne'
  exact hd.prodMk
    (((euc4FstCLM.continuous.norm.sub continuous_const).continuousAt.div
      (Real.continuous_sqrt.comp continuous_cliffRhoSq).continuousAt hsq).prodMk
    ((euc4SndCLM.continuous.norm.sub continuous_const).continuousAt.div
      (Real.continuous_sqrt.comp continuous_cliffRhoSq).continuousAt hsq))

/-- Uniform annular guard for an entire compact subset of the carrier
frontier. The swept exterior guard stays inside any chosen open room,
and the inner guard contains the exterior part of a neighborhood of
the whole compact subset. No extension down to the central torus. -/
theorem cdx24P2_exists_compact_radialGuard
    (H : Set Euc4) (hH : IsCompact H)
    (hRad : ∀ z ∈ H, cliffRhoSq z = cliffR0^2)
    (O : Set Euc4) (hO : IsOpen O) (hHO : H ⊆ O) :
    ∃ (e : ℝ) (T : Set (Euc4 × ℝ × ℝ)) (V : Set Euc4),
      0 < e ∧ cliffR0+2*e ≤ 1/16 ∧ e ≤ cliffR0/2 ∧ IsClosed T ∧
      IsOpen V ∧ H ⊆ V ∧
      cdx24P2RadialSetPatch (cliffR0+4*e) T ⊆ O ∧
      ∀ w ∈ V, cliffR0^2 ≤ cliffRhoSq w →
        w ∈ cdx24P2RadialSetPatch (cliffR0+e) T := by
  let A : Set Euc4 := {w | cliffR0^2 ≤ cliffRhoSq w ∧ cliffRhoSq w ≤ (1/12:ℝ)^2}
  let F : Euc4 → ℝ × (Euc4 × ℝ × ℝ) := fun w => (cliffRhoSq w,cdx24P2RaySignature w)
  have hA : IsClosed A :=
    (isClosed_le continuous_const continuous_cliffRhoSq).inter (isClosed_le continuous_cliffRhoSq continuous_const)
  have hAc : IsCompact A := (isCompact_closedBall (0:Euc4) 2).of_isClosed_subset hA
    (fun w hw => Metric.ball_subset_closedBall
      (cliffRhoSq_lt_bounds (by norm_num : (0:ℝ) ≤ 1/12) (by norm_num) hw.2).2.2.2.2)
  have hF : ContinuousOn F A :=
    continuous_cliffRhoSq.continuousOn.prodMk cdx24P2_raySignature_continuousOn
  have hHA : H ⊆ A := fun z hz => ⟨(hRad z hz).ge,
    (hRad z hz).trans_le (by nlinarith [cliffR0_pos,cliffR0_lt_16])⟩
  have hBad : IsClosed (F '' (A ∩ Oᶜ)) :=
    ((hAc.inter_right hO.isClosed_compl).image_of_continuousOn (hF.mono inter_subset_left)).isClosed
  have hFH : IsCompact (F '' H) := hH.image_of_continuousOn (hF.mono hHA)
  have hSep : F '' H ⊆ (F '' (A ∩ Oᶜ))ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
    have h := cdx24P2_raySignature_radius_inj (z := z) (w := w)
      (by rw [hRad z hz]; exact sq_pos_of_pos cliffR0_pos) (hHA hz).2
      (congrArg Prod.fst heq.symm) (congrArg Prod.snd heq.symm)
    exact hw.2 (h ▸ hHO hz)
  obtain ⟨δ,hδ,hδsub⟩ := hFH.exists_thickening_subset_open hBad.isOpen_compl hSep
  let e : ℝ := min (δ/16) (min ((1/16-cliffR0)/8) (cliffR0/2))
  have he : 0 < e := lt_min (by positivity) (lt_min
    (by linarith [cliffR0_lt_16]) (half_pos cliffR0_pos))
  have heδ : e ≤ δ/16 := min_le_left _ _
  have he16 : e ≤ (1/16-cliffR0)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have heR : e ≤ cliffR0/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hb : cliffR0+4*e ≤ 1/12 := by linarith [cliffR0_lt_16]
  let T₀ := cdx24P2RaySignature '' H
  have hTc : IsCompact T₀ := hH.image_of_continuousOn (cdx24P2_raySignature_continuousOn.mono hHA)
  let T := Metric.cthickening (δ/2) T₀
  let V := interior ({w : Euc4 | cliffRhoSq w < (cliffR0+e)^2} ∩
    cdx24P2RaySignature ⁻¹' Metric.thickening (δ/2) T₀)
  refine ⟨e,T,V,he,by linarith,heR,Metric.isClosed_cthickening,isOpen_interior,?_,?_,?_⟩
  · intro z hz
    have h₁ : cliffRhoSq z < (cliffR0+e)^2 := by rw [hRad z hz]; nlinarith [cliffR0_pos]
    have h₂ : cdx24P2RaySignature z ∈ Metric.thickening (δ/2) T₀ :=
      Metric.self_subset_thickening (half_pos hδ) _ ⟨z,hz,rfl⟩
    rw [mem_interior_iff_mem_nhds]
    exact Filter.inter_mem
      ((isOpen_lt continuous_cliffRhoSq continuous_const).mem_nhds h₁)
      ((cdx24P2_raySignature_continuousAt_boundary (hRad z hz)).preimage_mem_nhds
        (Metric.isOpen_thickening.mem_nhds h₂))
  · intro w hw
    have hwA : w ∈ A := ⟨hw.1,hw.2.1.trans (by nlinarith [cliffR0_pos])⟩
    by_contra hwo
    have hsig := hw.2.2
    change cdx24P2RaySignature w ∈ Metric.cthickening (δ/2) T₀ at hsig
    rw [hTc.cthickening_eq_biUnion_closedBall (half_pos hδ).le] at hsig
    obtain ⟨_,⟨z,hz,rfl⟩,hds⟩ := Set.mem_iUnion₂.mp hsig
    have hmem : F w ∈ Metric.thickening δ (F '' H) := by
      refine Metric.mem_thickening_iff.mpr ⟨F z,⟨z,hz,rfl⟩,?_⟩
      rw [Prod.dist_eq,max_lt_iff]
      refine ⟨?_,(Metric.mem_closedBall.mp hds).trans_lt (half_lt_self hδ)⟩
      change dist (cliffRhoSq w) (cliffRhoSq z) < δ
      rw [Real.dist_eq,hRad z hz,abs_of_nonneg (sub_nonneg.mpr hw.1)]
      have hprod : 8*e*(cliffR0+2*e) ≤ 8*e := by
        apply mul_le_of_le_one_right (by positivity)
        linarith
      nlinarith [hw.2.1]
    exact hδsub hmem ⟨w,⟨hwA,hwo⟩,rfl⟩
  · intro w hw hr
    have hw' := interior_subset hw
    exact ⟨hr,hw'.1.le,Metric.thickening_subset_cthickening _ _ hw'.2⟩

#print axioms cdx24P2_radialSetPatch_compact
#print axioms cdx24P2_radialSetPatch_backward
#print axioms cdx24P2_radialSetPatch_push
#print axioms cdx24P2_exists_compact_radialGuard
end Poincare4DModern.Core
