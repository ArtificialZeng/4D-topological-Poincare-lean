import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53A_LowSweepThickPuncture4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact smooth local inverse for the positive-thickness low sweep map.
The regularity proof uses the literal model and does not impose a new
surface embedding premise. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private rotByUnit_norm rotByUnit_left_inv rotByUnit_contDiff
  normal_first_pos53 normalDecodeRadial53 normal_decode_radial53
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53A_LowSweepThickPuncture4D
open private torusThickInv_unit_and_v
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelCopy4D

private def lowSweepConj55 (a : Euc 2) : Euc 2 := WithLp.toLp 2 ![a 0,-a 1]

/-- Local inverse of the thickened sweep using its first direction,
large meridian direction and two normal coordinates. -/
def cdxUltra25_lowSweepBodyInv (α : ℝ) (a b : Euc 2) (ε : ℝ) (z : Euc4) : Euc4 :=
  torusThickMap
    (cdxUltra25_rotByUnit (lowSweepConj55 a) (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))
    (cdxUltra25_rotByUnit (lowSweepConj55 b) (‖normalDecodeRadial53 α z‖⁻¹ • normalDecodeRadial53 α z))
    (ε⁻¹ • (WithLp.toLp 2 ![‖normalDecodeRadial53 α z‖-3/4,(euc4SndCLM z) 1]))

private theorem decode_fst_norm55 (α : ℝ) (a b : Euc 2) (p : (Euc 2 × Euc 2) × Euc 2)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p.1.1‖ = 1) (hq : ‖p.1.2‖ = 1) (hn : ‖p.2‖ ≤ 1/8) :
    ‖euc4FstCLM (cdxUltra25_lowSweepNormal α a b p)‖ =
      outCorT1Center α 0+(3/4+p.2 0)*(cdxUltra25_rotByUnit b p.1.2) 0 := by
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg
    (normal_first_pos53 α b p hb hq hn).le,rotByUnit_norm a p.1.1 ha,hp,mul_one]

private theorem decode_radial_norm55 (α : ℝ) (a b : Euc 2) (p : (Euc 2 × Euc 2) × Euc 2)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p.1.1‖ = 1) (hq : ‖p.1.2‖ = 1) (hn : ‖p.2‖ ≤ 1/8) :
    ‖normalDecodeRadial53 α (cdxUltra25_lowSweepNormal α a b p)‖ = 3/4+p.2 0 := by
  have h0 : 0 < 3/4+p.2 0 := by
    linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2 0).trans hn)).1]
  rw [normal_decode_radial53 α a b p ha hb hp hq hn,norm_smul,Real.norm_of_nonneg h0.le,
    rotByUnit_norm b p.1.2 hb,hq,mul_one]

theorem cdxUltra25_lowSweepBodyInv_left
    (α : ℝ) (a b : Euc 2) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {ε : ℝ} (hε : ε ≠ 0) {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hn : ‖ε • torusThickInvV z‖ ≤ 1/8) :
    cdxUltra25_lowSweepBodyInv α a b ε (cdxUltra25_lowSweepBodyMap α a b ε z) = z := by
  let p := ((torusThickInvTheta z,torusThickInvPhi z),ε • torusThickInvV z)
  obtain ⟨hp,hq,_,_⟩ := torusThickInv_unit_and_v hz
  have hfirst := decode_fst_norm55 α a b p ha hb hp hq hn
  have hrad := decode_radial_norm55 α a b p ha hb hp hq hn
  have hpos := normal_first_pos53 α b p hb hq hn
  have h0 : 0 < 3/4+p.2 0 := by
    linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2 0).trans hn)).1]
  have h1 : ‖euc4FstCLM (cdxUltra25_lowSweepNormal α a b p)‖⁻¹ •
      euc4FstCLM (cdxUltra25_lowSweepNormal α a b p) = cdxUltra25_rotByUnit a p.1.1 := by
    rw [hfirst]
    change _ • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]
  have h2 : ‖normalDecodeRadial53 α (cdxUltra25_lowSweepNormal α a b p)‖⁻¹ •
      normalDecodeRadial53 α (cdxUltra25_lowSweepNormal α a b p) = cdxUltra25_rotByUnit b p.1.2 := by
    rw [hrad,normal_decode_radial53 α a b p ha hb hp hq hn,smul_smul,inv_mul_cancel₀ h0.ne',one_smul]
  have h3 : (WithLp.toLp 2 ![‖normalDecodeRadial53 α (cdxUltra25_lowSweepNormal α a b p)‖-3/4,
      (euc4SndCLM (cdxUltra25_lowSweepNormal α a b p)) 1] : Euc 2) = p.2 := by
    rw [hrad]
    ext i; fin_cases i
    · change 3/4+p.2 0-3/4=p.2 0
      ring
    · change (euc4SndCLM (cdxUltra25_lowSweepNormal α a b p)) 1 = p.2 1
      unfold cdxUltra25_lowSweepNormal
      change ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) 1 = p.2 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rfl
  change cdxUltra25_lowSweepBodyInv α a b ε (cdxUltra25_lowSweepNormal α a b p) = z
  unfold cdxUltra25_lowSweepBodyInv
  rw [h1,h2,h3]
  rw [show cdxUltra25_rotByUnit (lowSweepConj55 a) (cdxUltra25_rotByUnit a p.1.1) = p.1.1
      from rotByUnit_left_inv a p.1.1 ha,
    show cdxUltra25_rotByUnit (lowSweepConj55 b) (cdxUltra25_rotByUnit b p.1.2) = p.1.2
      from rotByUnit_left_inv b p.1.2 hb]
  dsimp only [p]
  rw [smul_smul,inv_mul_cancel₀ hε,one_smul]
  exact torusThickMap_rightInverse hz

private theorem contDiffAt_radial55 (α : ℝ) {z : Euc4} (hz : euc4FstCLM z ≠ 0) :
    ContDiffAt ℝ ∞ (normalDecodeRadial53 α) z := by
  have h1 := (contDiffAt_norm ℝ (n := ∞) hz).comp z euc4FstCLM.contDiff.contDiffAt
  have h2 : ContDiff ℝ ∞ (fun w : Euc4 => (euc4SndCLM w) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  apply PiLp.contDiff_toLp.contDiffAt.comp
  apply contDiffAt_pi.mpr
  intro i; fin_cases i
  · exact h1.sub contDiffAt_const
  · exact h2.contDiffAt.neg.sub contDiffAt_const

theorem cdxUltra25_lowSweepBodyInv_smoothAt
    (α : ℝ) (a b : Euc 2) (ε : ℝ) {z : Euc4}
    (hf : euc4FstCLM z ≠ 0) (hr : normalDecodeRadial53 α z ≠ 0) :
    ContDiffAt ℝ ∞ (cdxUltra25_lowSweepBodyInv α a b ε) z := by
  have hF : ContDiffAt ℝ ∞ (fun w : Euc4 => euc4FstCLM w) z := euc4FstCLM.contDiff.contDiffAt
  have hFn := (contDiffAt_norm ℝ (n := ∞) hf).comp z hF
  have hD := contDiffAt_radial55 α hf
  have hDn := (contDiffAt_norm ℝ (n := ∞) hr).comp z hD
  have hA : ContDiffAt ℝ ∞ (fun w : Euc4 => cdxUltra25_rotByUnit (lowSweepConj55 a)
      (‖euc4FstCLM w‖⁻¹ • euc4FstCLM w)) z :=
    (rotByUnit_contDiff (lowSweepConj55 a)).contDiffAt.comp z
      ((hFn.inv (norm_ne_zero_iff.mpr hf)).smul hF)
  have hB : ContDiffAt ℝ ∞ (fun w : Euc4 => cdxUltra25_rotByUnit (lowSweepConj55 b)
      (‖normalDecodeRadial53 α w‖⁻¹ • normalDecodeRadial53 α w)) z :=
    (rotByUnit_contDiff (lowSweepConj55 b)).contDiffAt.comp z
      ((hDn.inv (norm_ne_zero_iff.mpr hr)).smul hD)
  have hs : ContDiffAt ℝ ∞ (fun w : Euc4 => (euc4SndCLM w) 1) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
  have hV0 : ContDiffAt ℝ ∞ (fun w : Euc4 =>
      (WithLp.toLp 2 ![‖normalDecodeRadial53 α w‖-3/4,(euc4SndCLM w) 1] : Euc 2)) z := by
    apply PiLp.contDiff_toLp.contDiffAt.comp
    apply contDiffAt_pi.mpr
    intro i; fin_cases i
    · exact hDn.sub contDiffAt_const
    · exact hs
  have hV : ContDiffAt ℝ ∞ (fun w : Euc4 => ε⁻¹ •
      (WithLp.toLp 2 ![‖normalDecodeRadial53 α w‖-3/4,(euc4SndCLM w) 1] : Euc 2)) z :=
    (contDiffAt_const (c := ε⁻¹)).smul hV0
  have hT : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => torusThickMap p.1.1 p.1.2 p.2) := by
    unfold torusThickMap
    have hθ : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.1.1) := contDiff_fst.comp contDiff_fst
    have hφ : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.1.2) := contDiff_snd.comp contDiff_fst
    have hv0 : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hv1 : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    exact euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const.add (contDiff_const.mul hv0)).smul hθ).prodMk
       ((contDiff_const.add (contDiff_const.mul hv1)).smul hφ))
  exact hT.contDiffAt.comp z ((hA.prodMk hB).prodMk hV)

/-- Bijective derivative throughout an open neighborhood of the
thickened punctured torus whenever the normal radius stays below 1/8. -/
theorem cdxUltra25_lowSweepBodyMap_bijective_fderiv
    (α : ℝ) (a b : Euc 2) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {ε : ℝ} (hε : ε ≠ 0) {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hn : ‖ε • torusThickInvV z‖ < 1/8) :
    Bijective (fderiv ℝ (cdxUltra25_lowSweepBodyMap α a b ε) z) := by
  let F := cdxUltra25_lowSweepBodyMap α a b ε
  let G := cdxUltra25_lowSweepBodyInv α a b ε
  let p := ((torusThickInvTheta z,torusThickInvPhi z), ε • torusThickInvV z)
  obtain ⟨hp,hq,_,_⟩ := torusThickInv_unit_and_v hz
  have hfirst : euc4FstCLM (F z) ≠ 0 := norm_pos_iff.mp
    (by change 0 < ‖euc4FstCLM (cdxUltra25_lowSweepNormal α a b p)‖
        rw [decode_fst_norm55 α a b p ha hb hp hq hn.le]
        exact normal_first_pos53 α b p hb hq hn.le)
  have hrad : normalDecodeRadial53 α (F z) ≠ 0 := norm_pos_iff.mp
    (by change 0 < ‖normalDecodeRadial53 α (cdxUltra25_lowSweepNormal α a b p)‖
        rw [decode_radial_norm55 α a b p ha hb hp hq hn.le]
        linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2 0).trans hn.le)).1])
  have hF : ContDiffAt ℝ ∞ F z :=
    (cdxUltra25_lowSweepBodyMap_smooth α a b ε).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)
  have hG : ContDiffAt ℝ ∞ G (F z) := cdxUltra25_lowSweepBodyInv_smoothAt α a b ε hfirst hrad
  have hN : ContinuousOn (fun w => ‖ε • torusThickInvV w‖) torusThickOpenDom :=
    (((contDiffOn_const (c := ε)).smul contDiffOn_torusThickInv.snd.snd).continuousOn).norm
  let U := torusThickOpenDom ∩ (fun w => ‖ε • torusThickInvV w‖) ⁻¹' Iio (1/8:ℝ)
  have hU : IsOpen U := hN.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio
  have hzU : z ∈ U := ⟨hz,hn⟩
  have hL : G ∘ F =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    exact cdxUltra25_lowSweepBodyInv_left α a b ha hb hε hw.1 (le_of_lt hw.2)
  exact bijective_fderiv_of_local_leftInverse_A3
    (hF.differentiableAt (by simp)) (hG.differentiableAt (by simp)) hL

theorem cdxUltra25_lowSweepBodyMap_regular_model
    (α : ℝ) (a b : Euc 2) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) :
    ∀ z ∈ modelPuncturedTorus4D, Bijective (fderiv ℝ (cdxUltra25_lowSweepBodyMap α a b ε) z) := by
  rintro _ ⟨⟨⟨p,q⟩,u⟩,_,rfl⟩
  have hp := mem_sphere_zero_iff_norm.mp p.2
  have hq := mem_sphere_zero_iff_norm.mp q.2
  have hu := mem_closedBall_zero_iff.mp u.2
  apply cdxUltra25_lowSweepBodyMap_bijective_fderiv α a b ha hb hε.ne'
    (torusThickMap_mem_openDom hp hq hu)
  rw [(torusThickInv_leftInverse hp hq hu).2.2,norm_smul,Real.norm_of_nonneg hε.le]
  exact (mul_le_of_le_one_right hε.le hu).trans_lt hε8

#print axioms cdxUltra25_lowSweepBodyInv_left
#print axioms cdxUltra25_lowSweepBodyInv_smoothAt
#print axioms cdxUltra25_lowSweepBodyMap_bijective_fderiv
#print axioms cdxUltra25_lowSweepBodyMap_regular_model
end Poincare4DModern.Core
