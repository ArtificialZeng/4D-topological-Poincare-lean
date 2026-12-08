import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_06_MeridianProjectionObstruction4D

/-! The fixed-wall-clear large sweep has its own linking obstruction.
A continuous map vanishing exactly on the full sweep detects every
filling of the B attaching core. The chart version below extends by a
constant outside the corner, so no containment of the pushed cap in the
corner is assumed. This is an obstruction for this specific large
sweep, not for arbitrary punctured surfaces. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdxUltra25_disk_extension_hits_inner
    (f : ClosedD2 → Euc 2) (hf : Continuous f)
    (hb : ∀ w : BoundaryS1, f (boundaryS1ToD2 w) = w.1)
    (a : Euc 2) (ha : ‖a‖ < 1) : ∃ u : ClosedD2, f u = a := by
  by_contra! h
  let g : ClosedD2 → Euc 2 := fun u => -(‖f u-a‖⁻¹ • (f u-a))
  have hne (u : ClosedD2) : f u-a ≠ 0 := sub_ne_zero.mpr (h u)
  have hgn (u : ClosedD2) : ‖g u‖ = 1 := by
    dsimp [g]
    rw [norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne u))]
  let G : ClosedD2 → ClosedD2 := fun u => ⟨g u,mem_closedBall_zero_iff.mpr (hgn u).le⟩
  have hfc : Continuous (fun u => f u-a) := hf.sub continuous_const
  have hgc : Continuous g :=
    ((hfc.norm.inv₀ (fun u => norm_ne_zero_iff.mpr (hne u))).smul hfc).neg
  obtain ⟨u,hu⟩ := brouwer_fixed_point_closedBall G (hgc.subtype_mk _)
  have he : g u = u.1 := congrArg Subtype.val hu
  have hn : ‖u.1‖ = 1 := he ▸ hgn u
  let w : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hn⟩
  have hwu : boundaryS1ToD2 w = u := Subtype.ext rfl
  have hfu : f u = u.1 := by simpa only [hwu] using hb w
  have hN : 0 < ‖f u-a‖ := norm_pos_iff.mpr (hne u)
  have hm := congrArg (fun v : Euc 2 => ‖f u-a‖ • v) he
  dsimp [g] at hm
  rw [smul_neg,smul_smul,mul_inv_cancel₀ hN.ne',one_smul] at hm
  have haa : a = (1+‖f u-a‖) • u.1 := by
    rw [add_smul,one_smul,← hm,hfu,neg_sub]
    abel
  have han := congrArg (fun v : Euc 2 => ‖v‖) haa
  rw [norm_smul,Real.norm_of_nonneg (by positivity),hn,mul_one] at han
  linarith

private lemma link_center_bounds (α : ℝ) (i : Fin 2) :
    (63/64 : ℝ) ≤ outCorT1Center α i ∧ outCorT1Center α i ≤ 65/64 := by
  have hh := abs_le.mp (Real.abs_sin_le_one α)
  fin_cases i <;> simp [outCorT1Center] <;> constructor <;> linarith

/-- First component is the signed equation of the large meridian circle
in the negative second-axis half-plane, with a squared off-axis term. -/
def cdxUltra25_lowLinkFun (α : ℝ) (z : Euc4) : Euc 2 :=
  WithLp.toLp 2 ![
    (‖euc4FstCLM z‖ - outCorT1Center α 0)^2 +
      ((euc4SndCLM z) 0 + outCorT1Center α 1)^2 +
      ((euc4SndCLM z) 1)^2 - (3/4 : ℝ)^2,
    (euc4SndCLM z) 1]

theorem cdxUltra25_lowLinkFun_continuous (α : ℝ) :
    Continuous (cdxUltra25_lowLinkFun α) := by
  have h0 := euc4FstCLM.continuous.norm
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
  apply continuous_pi
  intro i; fin_cases i
  · exact (((h0.sub continuous_const).pow 2).add ((h1.add continuous_const).pow 2)).add (h2.pow 2) |>.sub continuous_const
  · exact h2

private lemma link_snd_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖^2 = ((euc4SndCLM z) 0)^2+((euc4SndCLM z) 1)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [Real.norm_eq_abs,sq_abs]

/-- A zero of the linking map is on the actual full torus sweep, not
merely in an unspecified radial barrier. -/
theorem cdxUltra25_lowLinkFun_zero_on_sweep (α : ℝ) {z : Euc4}
    (hz : cdxUltra25_lowLinkFun α z = 0) :
    z ∈ cdxUltra25_lowSweep α '' (sphere (0 : Euc 2) 1 ×ˢ sphere (0 : Euc 2) 1) := by
  have h0 := congrArg (fun v : Euc 2 => v 0) hz
  have h1 := congrArg (fun v : Euc 2 => v 1) hz
  change (‖euc4FstCLM z‖ - outCorT1Center α 0)^2 +
    ((euc4SndCLM z) 0 + outCorT1Center α 1)^2 +
    ((euc4SndCLM z) 1)^2 - (3/4 : ℝ)^2 = 0 at h0
  change (euc4SndCLM z) 1 = 0 at h1
  rw [h1,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero] at h0
  obtain ⟨hl0,hu0⟩ := link_center_bounds α 0
  obtain ⟨hl1,hu1⟩ := link_center_bounds α 1
  have hf : 0 < ‖euc4FstCLM z‖ := by
    by_contra! h
    nlinarith [sq_nonneg ((euc4SndCLM z) 0 + outCorT1Center α 1),
      mul_nonneg (show 0 ≤ outCorT1Center α 0 - ‖euc4FstCLM z‖ - 63/64 by linarith)
        (show 0 ≤ outCorT1Center α 0 - ‖euc4FstCLM z‖ + 63/64 by linarith)]
  let p : Euc 2 := ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z
  let q : Euc 2 := WithLp.toLp 2 ![(‖euc4FstCLM z‖ - outCorT1Center α 0)/(3/4),
    (-(euc4SndCLM z) 0 - outCorT1Center α 1)/(3/4)]
  have hp : ‖p‖ = 1 := by
    dsimp [p]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hf.le),inv_mul_cancel₀ hf.ne']
  have hq : ‖q‖ = 1 := by
    have hsq : ‖q‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [q,Real.norm_eq_abs]
      simp only [div_pow,sq_abs]
      norm_num
      nlinarith
    nlinarith [norm_nonneg q]
  refine ⟨(p,q),⟨mem_sphere_zero_iff_norm.mpr hp,mem_sphere_zero_iff_norm.mpr hq⟩,?_⟩
  unfold cdxUltra25_lowSweep
  have he0 : outCorT1Center α 0 + (3/4 : ℝ)*q 0 = ‖euc4FstCLM z‖ := by
    dsimp [q]; ring
  have he1 : outCorT1Center α 1 + (3/4 : ℝ)*q 1 = -(euc4SndCLM z) 0 := by
    dsimp [q]; ring
  dsimp only
  rw [he0,he1]
  have hf' : ‖euc4FstCLM z‖ • p = euc4FstCLM z := by
    dsimp [p]; rw [smul_smul,mul_inv_cancel₀ hf.ne',one_smul]
  have hs' : (-(euc4SndCLM z) 0) • torusAntiE0 = euc4SndCLM z := by
    ext i; fin_cases i <;> simp [torusAntiE0,h1]
  rw [hf',hs']
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

/-- The first coordinate is positive outside radius three, permitting
a global extension across a corner-chart boundary. -/
theorem cdxUltra25_lowLinkFun_positive_far (α : ℝ) {z : Euc4} (hz : 3 ≤ ‖z‖) :
    0 < cdxUltra25_lowLinkFun α z 0 := by
  by_contra! h
  change (‖euc4FstCLM z‖ - outCorT1Center α 0)^2 +
    ((euc4SndCLM z) 0 + outCorT1Center α 1)^2 +
    ((euc4SndCLM z) 1)^2 - (3/4 : ℝ)^2 ≤ 0 at h
  obtain ⟨hl0,hu0⟩ := link_center_bounds α 0
  obtain ⟨hl1,hu1⟩ := link_center_bounds α 1
  have ha : |‖euc4FstCLM z‖ - outCorT1Center α 0| ≤ 3/4 := by
    by_contra! hh
    have hm := mul_pos (sub_pos.mpr hh) (show 0 < |‖euc4FstCLM z‖ - outCorT1Center α 0| + 3/4 by positivity)
    nlinarith [sq_abs (‖euc4FstCLM z‖ - outCorT1Center α 0),
      sq_nonneg ((euc4SndCLM z) 0 + outCorT1Center α 1),sq_nonneg ((euc4SndCLM z) 1)]
  have hb : |(euc4SndCLM z) 0 + outCorT1Center α 1| ≤ 3/4 := by
    by_contra! hh
    have hm := mul_pos (sub_pos.mpr hh) (show 0 < |(euc4SndCLM z) 0 + outCorT1Center α 1| + 3/4 by positivity)
    nlinarith [sq_abs ((euc4SndCLM z) 0 + outCorT1Center α 1),
      sq_nonneg (‖euc4FstCLM z‖ - outCorT1Center α 0),sq_nonneg ((euc4SndCLM z) 1)]
  have hc : ((euc4SndCLM z) 1)^2 ≤ (3/4 : ℝ)^2 := by
    nlinarith [sq_nonneg (‖euc4FstCLM z‖ - outCorT1Center α 0),sq_nonneg ((euc4SndCLM z) 0 + outCorT1Center α 1)]
  have hf : ‖euc4FstCLM z‖ ≤ 113/64 := by linarith [(abs_le.mp ha).2]
  have hs : |(euc4SndCLM z) 0| ≤ 113/64 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  have hfs := mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ 113/64 + ‖euc4FstCLM z‖ by positivity)
  have hss := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 113/64+|(euc4SndCLM z) 0| by positivity)
  have hnorm := v0_euc4_norm_sq_split z
  rw [link_snd_norm_sq] at hnorm
  nlinarith [sq_abs ((euc4SndCLM z) 0),mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ ‖z‖+3 by positivity)]

private def link_cutoff (z : Euc4) : ℝ := max 0 (min 1 (4-‖z‖))
private def link_cut (α : ℝ) (z : Euc4) : Euc 2 :=
  link_cutoff z • cdxUltra25_lowLinkFun α z + (1-link_cutoff z) • torusBaseE0

private lemma link_cut_cont (α : ℝ) : Continuous (link_cut α) := by
  have h : Continuous link_cutoff :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  exact (h.smul (cdxUltra25_lowLinkFun_continuous α)).add ((continuous_const.sub h).smul continuous_const)

private lemma link_cut_of_le3 (α : ℝ) {z : Euc4} (hz : ‖z‖ ≤ 3) :
    link_cut α z = cdxUltra25_lowLinkFun α z := by
  unfold link_cut link_cutoff
  rw [min_eq_left (by linarith : (1:ℝ) ≤ 4-‖z‖),max_eq_right zero_le_one,one_smul,sub_self,zero_smul,add_zero]

private lemma link_cut_of_ge4 (α : ℝ) {z : Euc4} (hz : 4 ≤ ‖z‖) :
    link_cut α z = torusBaseE0 := by
  unfold link_cut link_cutoff
  rw [min_eq_right (by linarith : (4-‖z‖:ℝ) ≤ 1),max_eq_left (by linarith : (4-‖z‖:ℝ) ≤ 0),zero_smul,sub_zero,one_smul,zero_add]

private lemma link_cut_zero (α : ℝ) {z : Euc4} (hz : link_cut α z = 0) :
    cdxUltra25_lowLinkFun α z = 0 := by
  by_cases hb : ‖z‖ ≤ 3
  · rwa [link_cut_of_le3 α hb] at hz
  · have hpos := cdxUltra25_lowLinkFun_positive_far α (le_of_lt (lt_of_not_ge hb))
    have h0 : 0 ≤ link_cutoff z := le_max_left _ _
    have h1 : link_cutoff z ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have he := congrArg (fun v : Euc 2 => v 0) hz
    change link_cutoff z * cdxUltra25_lowLinkFun α z 0 + (1-link_cutoff z)*torusBaseE0 0 = 0 at he
    have hE : torusBaseE0 0 = 1 := by rfl
    rw [hE,mul_one] at he
    by_cases hc : link_cutoff z = 0
    · rw [hc] at he; norm_num at he
    · have h := mul_pos (lt_of_le_of_ne h0 (Ne.symm hc)) hpos
      linarith

section Corner
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M}

/-- Cut off inside radius four, then extend by a positive constant. -/
def cdxUltra25_lowGlobalLink (C : SmoothChart4D M K) (α : ℝ) (x : M) : Euc 2 :=
  if x ∈ C.scaledEmbed '' closedBall (0 : Euc4) 4 then link_cut α (v0ChartUnscale C x) else torusBaseE0

theorem cdxUltra25_lowGlobalLink_on_ball3 (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius)
    (α : ℝ) {z : Euc4} (hz : ‖z‖ ≤ 3) :
    cdxUltra25_lowGlobalLink C α (C.scaledEmbed z) = cdxUltra25_lowLinkFun α z := by
  have hz4 : z ∈ closedBall (0:Euc4) 4 := mem_closedBall_zero_iff.mpr (by linarith)
  rw [cdxUltra25_lowGlobalLink,ite_eq_left ⟨z,hz4,rfl⟩,v0ChartUnscale_scaledEmbed C hC hz4,link_cut_of_le3 α hz]

theorem cdxUltra25_lowGlobalLink_continuous (C : SmoothChart4D M K)
    (hC : 4*C.scale ≤ C.radius) (α : ℝ) :
    Continuous (cdxUltra25_lowGlobalLink C α) := by
  let A := C.scaledEmbed '' closedBall (0:Euc4) 4
  let B := (C.scaledEmbed '' ball (0:Euc4) 4)ᶜ
  have hA : IsClosed A := ((isCompact_closedBall (0:Euc4) 4).image_of_continuousOn (C.scaledEmbed_continuousOn hC)).isClosed
  have hB : IsClosed B := (C.scaledEmbed_isOpen_of_subset_ball isOpen_ball (by
    intro z hz; rw [mem_ball_zero_iff] at hz ⊢
    exact (lt_div_iff₀ C.scale_pos).mpr ((mul_lt_mul_of_pos_right hz C.scale_pos).trans_le hC))).isClosed_compl
  have hUn : ContinuousOn (v0ChartUnscale C) A := by
    have hSub : A ⊆ C.e.source := by
      rintro _ ⟨z,hz,rfl⟩
      apply C.e.map_target
      apply C.closedBall_subset_target
      rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg C.scale_pos.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) C.scale_pos.le).trans (by simpa [mul_comm] using hC)
    have hE : ContinuousOn (fun x => C.e x - C.center) A :=
      (C.e.continuousOn_toFun.mono hSub).sub continuousOn_const
    exact hE.const_smul C.scale⁻¹
  have hfA : ContinuousOn (cdxUltra25_lowGlobalLink C α) A := by
    apply ((link_cut_cont α).comp_continuousOn hUn).congr
    intro x hx
    rw [cdxUltra25_lowGlobalLink,ite_eq_left hx]
    rfl
  have hfB : ContinuousOn (cdxUltra25_lowGlobalLink C α) B := by
    apply continuousOn_const.congr
    intro x hx
    unfold cdxUltra25_lowGlobalLink
    by_cases h : x ∈ A
    · rw [ite_eq_left h]
      obtain ⟨z,hz,rfl⟩ := h
      rw [v0ChartUnscale_scaledEmbed C hC hz]
      apply link_cut_of_ge4
      by_contra! hlt
      exact hx ⟨z,mem_ball_zero_iff.mpr hlt,rfl⟩
    · rw [ite_eq_right h]
  have hun : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ C.scaledEmbed '' ball (0:Euc4) 4
    · exact Or.inl ((image_mono ball_subset_closedBall) hx)
    · exact Or.inr hx
  exact continuousOn_univ.mp (hun ▸ outCor_continuousOn_union_closed hA hB hfA hfB)

theorem cdxUltra25_lowGlobalLink_zero_on_sweep (C : SmoothChart4D M K)
    (hC : 4*C.scale ≤ C.radius) (α : ℝ) {x : M}
    (hx : cdxUltra25_lowGlobalLink C α x = 0) :
    x ∈ C.scaledEmbed '' (cdxUltra25_lowSweep α '' (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1)) := by
  unfold cdxUltra25_lowGlobalLink at hx
  split_ifs at hx with h
  · obtain ⟨z,hz,rfl⟩ := h
    rw [v0ChartUnscale_scaledEmbed C hC hz] at hx
    exact ⟨z,cdxUltra25_lowLinkFun_zero_on_sweep α (link_cut_zero α hx),rfl⟩
  · have hn := congrArg norm hx
    rw [norm_torusBaseE0,norm_zero] at hn
    norm_num at hn
end Corner

#print axioms cdxUltra25_disk_extension_hits_inner
#print axioms cdxUltra25_lowLinkFun_continuous
#print axioms cdxUltra25_lowLinkFun_zero_on_sweep
#print axioms cdxUltra25_lowLinkFun_positive_far
#print axioms cdxUltra25_lowGlobalLink_on_ball3
#print axioms cdxUltra25_lowGlobalLink_continuous
#print axioms cdxUltra25_lowGlobalLink_zero_on_sweep
end Poincare4DModern.Core
