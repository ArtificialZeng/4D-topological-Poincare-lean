import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

/-- Both signed normal deviations, normalized by their radial length,
together with the two torus directions. Keeping both deviations is
essential for distinguishing reflected radial rays. -/
def cdx24P2RaySignature (z : Euc4) : Euc4 × ℝ × ℝ :=
  (cliffDirPair z, (‖euc4FstCLM z‖ - 1) / Real.sqrt (cliffRhoSq z),
    (‖euc4SndCLM z‖ - 1) / Real.sqrt (cliffRhoSq z))

lemma cdx24P2_raySignature_continuousOn :
    ContinuousOn cdx24P2RaySignature
      {z : Euc4 | cliffR0 ^ 2 ≤ cliffRhoSq z ∧ cliffRhoSq z ≤ (1/12 : ℝ)^2} := by
  have hn (z : Euc4) (hz : cliffR0 ^ 2 ≤ cliffRhoSq z ∧ cliffRhoSq z ≤ (1/12 : ℝ)^2) :
      Real.sqrt (cliffRhoSq z) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_lt_of_le (sq_pos_of_pos cliffR0_pos) hz.1)).ne'
  refine (continuousOn_cliffDirPair.mono ?_).prodMk
    (((euc4FstCLM.continuous.norm.sub continuous_const).continuousOn.div
      (Real.continuous_sqrt.comp continuous_cliffRhoSq).continuousOn hn).prodMk
    ((euc4SndCLM.continuous.norm.sub continuous_const).continuousOn.div
      (Real.continuous_sqrt.comp continuous_cliffRhoSq).continuousOn hn))
  intro z hz
  obtain ⟨h1,h2⟩ := sub24_cliffRhoSq_coord_bounds (by norm_num : (0:ℝ) ≤ 1/12) hz.2
  exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp h1).1]),
    norm_pos_iff.mp (by linarith [(abs_le.mp h2).1])⟩

lemma cdx24P2_raySignature_push {z : Euc4} {t : ℝ}
    (hz0 : 0 < cliffRhoSq z) (hz : cliffRhoSq z ≤ (1/12 : ℝ)^2)
    (ht : 0 ≤ t) (he : Real.exp t ≤ 3) :
    cdx24P2RaySignature (sub24CliffordRadPush t z) = cdx24P2RaySignature z := by
  obtain ⟨h1,h2,_,_,_,_⟩ := sub24_cliffordRadPush_norms hz ht he
  have hr : Real.sqrt (cliffRhoSq (sub24CliffordRadPush t z)) =
      Real.exp t * Real.sqrt (cliffRhoSq z) := by
    rw [sub24_cliffordRadPush_cliffRhoSq hz ht he,
      show (2:ℝ)*t=t+t by ring, Real.exp_add, ← sq,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos t).le]
  unfold cdx24P2RaySignature
  rw [sub24_cliffordRadPush_dir hz ht he, h1,h2,hr]
  congr 1
  apply Prod.ext
  · dsimp
    field_simp [(Real.exp_pos t).ne', (Real.sqrt_pos.2 hz0).ne']
    ring
  · dsimp
    field_simp [(Real.exp_pos t).ne', (Real.sqrt_pos.2 hz0).ne']
    ring

/-- The full signature and radius determine the point in the annulus. -/
lemma cdx24P2_raySignature_radius_inj {z w : Euc4}
    (hz0 : 0 < cliffRhoSq z)
    (hz : cliffRhoSq z ≤ (1/12 : ℝ)^2)
    (hr : cliffRhoSq z = cliffRhoSq w)
    (hs : cdx24P2RaySignature z = cdx24P2RaySignature w) : z = w := by
  have hw : cliffRhoSq w ≤ (1/12 : ℝ)^2 := hr ▸ hz
  obtain ⟨hz1,hz2⟩ := sub24_cliffRhoSq_coord_bounds (by norm_num : (0:ℝ) ≤ 1/12) hz
  obtain ⟨hw1,hw2⟩ := sub24_cliffRhoSq_coord_bounds (by norm_num : (0:ℝ) ≤ 1/12) hw
  have hpz1 : 0 < ‖euc4FstCLM z‖ := by linarith [(abs_le.mp hz1).1]
  have hpz2 : 0 < ‖euc4SndCLM z‖ := by linarith [(abs_le.mp hz2).1]
  have hR1 := congrArg (fun p : Euc4 × ℝ × ℝ => p.2.1) hs
  have hR2 := congrArg (fun p : Euc4 × ℝ × ℝ => p.2.2) hs
  dsimp [cdx24P2RaySignature] at hR1 hR2
  rw [← hr] at hR1 hR2
  have hsqrt := Real.sqrt_pos.2 hz0
  have hn1 : ‖euc4FstCLM z‖ = ‖euc4FstCLM w‖ := by
    have h := (div_left_inj' hsqrt.ne').mp hR1
    linarith
  have hn2 : ‖euc4SndCLM z‖ = ‖euc4SndCLM w‖ := by
    have h := (div_left_inj' hsqrt.ne').mp hR2
    linarith
  have hd := congrArg Prod.fst hs
  change cliffDirPair z = cliffDirPair w at hd
  unfold cliffDirPair at hd
  have hD := congrArg euc4ToEuc2Prod hd
  rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] at hD
  have hF := congrArg Prod.fst hD
  have hS := congrArg Prod.snd hD
  dsimp at hF hS
  rw [← hn1] at hF
  rw [← hn2] at hS
  have hF' := congrArg (fun x : Euc 2 => ‖euc4FstCLM z‖ • x) hF
  have hS' := congrArg (fun x : Euc 2 => ‖euc4SndCLM z‖ • x) hS
  simp only [smul_smul,mul_inv_cancel₀ hpz1.ne',one_smul] at hF'
  simp only [smul_smul,mul_inv_cancel₀ hpz2.ne',one_smul] at hS'
  have hprod : euc4ToEuc2Prod z = euc4ToEuc2Prod w := Prod.ext hF' hS'
  simpa only [euc2ProdToEuc4_euc4ToEuc2Prod] using congrArg euc2ProdToEuc4 hprod

def cdx24P2RadialPatch (z : Euc4) (b d : ℝ) : Set Euc4 :=
  {w | cliffR0 ^ 2 ≤ cliffRhoSq w ∧ cliffRhoSq w ≤ b^2 ∧
    dist (cdx24P2RaySignature w) (cdx24P2RaySignature z) ≤ d}

lemma cdx24P2_radialPatch_compact (z : Euc4) {b d : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ 1/12) :
    IsCompact (cdx24P2RadialPatch z b d) := by
  let A : Set Euc4 := {w | cliffR0 ^ 2 ≤ cliffRhoSq w ∧ cliffRhoSq w ≤ b^2}
  have hA : IsClosed A :=
    (isClosed_le continuous_const continuous_cliffRhoSq).inter
      (isClosed_le continuous_cliffRhoSq continuous_const)
  have hAc : IsCompact A := (isCompact_closedBall (0:Euc4) 2).of_isClosed_subset hA
    (fun w hw => Metric.ball_subset_closedBall
      (cliffRhoSq_lt_bounds hb0 (by linarith) hw.2).2.2.2.2)
  have hcont : ContinuousOn cdx24P2RaySignature A :=
    cdx24P2_raySignature_continuousOn.mono (by exact fun w hw => ⟨hw.1,hw.2.trans (by nlinarith)⟩)
  have heq : cdx24P2RadialPatch z b d =
      A ∩ cdx24P2RaySignature ⁻¹' Metric.closedBall (cdx24P2RaySignature z) d := by
    ext w; simp [cdx24P2RadialPatch,A,and_assoc]
  rw [heq]
  exact hAc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hA Metric.isClosed_closedBall) (fun _ h => h.1)

lemma cdx24P2_radialPatch_backward {z w : Euc4} {b d t : ℝ}
    (hw0 : cliffR0 ^ 2 ≤ cliffRhoSq w) (hw : cliffRhoSq w ≤ (1/12 : ℝ)^2)
    (ht : 0 ≤ t) (he : Real.exp t ≤ 3)
    (hp : sub24CliffordRadPush t w ∈ cdx24P2RadialPatch z b d) :
    w ∈ cdx24P2RadialPatch z b d := by
  have h := hp.2.1
  rw [sub24_cliffordRadPush_cliffRhoSq hw ht he] at h
  refine ⟨hw0,?_ ,?_⟩
  · have hm : 1 ≤ Real.exp (2*t) := Real.one_le_exp (by linarith)
    nlinarith [cliffRhoSq_nonneg w]
  · have hh := hp.2.2
    rwa [cdx24P2_raySignature_push (lt_of_lt_of_le (sq_pos_of_pos cliffR0_pos) hw0) hw ht he] at hh

lemma cdx24P2_radialPatch_push {z w : Euc4} {b d t L : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ 1/12) (ht : 0 ≤ t)
    (he : Real.exp t ≤ 3) (hle : Real.exp t ≤ L)
    (hw : w ∈ cdx24P2RadialPatch z b d) :
    sub24CliffordRadPush t w ∈ cdx24P2RadialPatch z (L*b) d := by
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

/-- Localized radial patch. Unlike a box extending all the way to the
Clifford torus, its portion outside the carrier can be made to lie in
an arbitrary prescribed open neighborhood of the boundary point. -/
theorem cdx24P2_exists_local_radialPatch
    (z : Euc4) (hz : cliffRhoSq z = cliffR0^2)
    (O : Set Euc4) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ ε d : ℝ, 0 < ε ∧ 0 < d ∧ cliffR0 + 2*ε ≤ 1/16 ∧
      ε ≤ cliffR0/2 ∧
      cdx24P2RadialPatch z (cliffR0+4*ε) d ⊆ O ∧
      ∃ V : Set Euc4, IsOpen V ∧ z ∈ V ∧
        ∀ w ∈ V, cliffR0^2 ≤ cliffRhoSq w →
          w ∈ cdx24P2RadialPatch z (cliffR0+ε) d := by
  let A : Set Euc4 := {w | cliffR0^2 ≤ cliffRhoSq w ∧ cliffRhoSq w ≤ (1/12:ℝ)^2}
  let F : Euc4 → ℝ × (Euc4 × ℝ × ℝ) := fun w => (cliffRhoSq w,cdx24P2RaySignature w)
  have hA : IsClosed A :=
    (isClosed_le continuous_const continuous_cliffRhoSq).inter (isClosed_le continuous_cliffRhoSq continuous_const)
  have hAc : IsCompact A := (isCompact_closedBall (0:Euc4) 2).of_isClosed_subset hA
    (fun w hw => Metric.ball_subset_closedBall
      (cliffRhoSq_lt_bounds (by norm_num : (0:ℝ) ≤ 1/12) (by norm_num) hw.2).2.2.2.2)
  have hF : ContinuousOn F A :=
    continuous_cliffRhoSq.continuousOn.prodMk cdx24P2_raySignature_continuousOn
  have hzA : z ∈ A := ⟨hz.ge,hz.trans_le (by nlinarith [cliffR0_pos,cliffR0_lt_16])⟩
  have hBad : IsClosed (F '' (A ∩ Oᶜ)) :=
    ((hAc.inter_right hO.isClosed_compl).image_of_continuousOn (hF.mono inter_subset_left)).isClosed
  have hn : F z ∉ F '' (A ∩ Oᶜ) := by
    rintro ⟨w,hw,heq⟩
    have h := cdx24P2_raySignature_radius_inj (z := z) (w := w)
      (hz ▸ sq_pos_of_pos cliffR0_pos) hzA.2
      (congrArg Prod.fst heq.symm) (congrArg Prod.snd heq.symm)
    exact hw.2 (h ▸ hzO)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.isOpen_iff.mp hBad.isOpen_compl (F z) hn
  let ε : ℝ := min (δ/16) (min ((1/16-cliffR0)/8) (cliffR0/2))
  have he : 0 < ε := lt_min (by positivity) (lt_min
    (by linarith [cliffR0_lt_16]) (half_pos cliffR0_pos))
  have heδ : ε ≤ δ/16 := min_le_left _ _
  have he16 : ε ≤ (1/16-cliffR0)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have heR : ε ≤ cliffR0/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hb : cliffR0+4*ε ≤ 1/12 := by linarith [cliffR0_lt_16]
  have hSub : cdx24P2RadialPatch z (cliffR0+4*ε) (δ/2) ⊆ O := by
    intro w hw
    have hwA : w ∈ A := ⟨hw.1,hw.2.1.trans (by nlinarith [cliffR0_pos])⟩
    by_contra hwo
    have hmem : F w ∈ Metric.ball (F z) δ := by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      refine ⟨?_,hw.2.2.trans_lt (half_lt_self hδ)⟩
      change dist (cliffRhoSq w) (cliffRhoSq z) < δ
      rw [Real.dist_eq,hz,abs_of_nonneg (sub_nonneg.mpr hw.1)]
      have hprod : 8*ε*(cliffR0+2*ε) ≤ 8*ε := by
        apply mul_le_of_le_one_right (by positivity)
        linarith
      nlinarith [hw.2.1]
    exact hδsub hmem ⟨w,⟨hwA,hwo⟩,rfl⟩
  have hcont : ContinuousAt cdx24P2RaySignature z := by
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
  have hEv : ∀ᶠ w in 𝓝 z, dist (cdx24P2RaySignature w) (cdx24P2RaySignature z) < δ/2 :=
    hcont.eventually (Metric.ball_mem_nhds _ (half_pos hδ))
  obtain ⟨b,hb0,hbsub⟩ := Metric.eventually_nhds_iff.mp hEv
  let V : Set Euc4 := Metric.ball z b ∩ {w | cliffRhoSq w < (cliffR0+ε)^2}
  refine ⟨ε,δ/2,he,half_pos hδ,by linarith,heR,hSub,V,
    Metric.isOpen_ball.inter (isOpen_lt continuous_cliffRhoSq continuous_const),
    ⟨Metric.mem_ball_self hb0,by change cliffRhoSq z < (cliffR0+ε)^2; rw [hz]; nlinarith [cliffR0_pos]⟩,?_⟩
  intro w hw hr
  exact ⟨hr,hw.2.le,(hbsub hw.1).le⟩

#print axioms cdx24P2_raySignature_continuousOn
#print axioms cdx24P2_raySignature_push
#print axioms cdx24P2_raySignature_radius_inj
#print axioms cdx24P2_radialPatch_compact
#print axioms cdx24P2_radialPatch_backward
#print axioms cdx24P2_radialPatch_push
#print axioms cdx24P2_exists_local_radialPatch
end Poincare4DModern.Core
