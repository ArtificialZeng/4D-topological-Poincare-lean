import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16H_CaseASelectedEntry4D

/-! Normalize the body-dependent narrow collar to the prescribed
standard input annulus. The full attaching region is fixed and the
radial reparametrization has a smooth local inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdx25p1_radialEntry (c : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (((1-c*(1-‖euc4FstCLM z‖))/‖euc4FstCLM z‖) • euc4FstCLM z,
    euc4SndCLM z)

private lemma cdx25p1_radialEntry_fst (c : ℝ) (z : Euc4) :
    euc4FstCLM (cdx25p1_radialEntry c z) =
      ((1-c*(1-‖euc4FstCLM z‖))/‖euc4FstCLM z‖) • euc4FstCLM z := by
  unfold cdx25p1_radialEntry
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (_, _))).1 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma cdx25p1_radialEntry_snd (c : ℝ) (z : Euc4) :
    euc4SndCLM (cdx25p1_radialEntry c z) = euc4SndCLM z := by
  unfold cdx25p1_radialEntry
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (_, _))).2 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma cdx25p1_radialEntry_norm_fst (c : ℝ) {z : Euc4}
    (hz : 0 < ‖euc4FstCLM z‖) (h : 0 ≤ 1-c*(1-‖euc4FstCLM z‖)) :
    ‖euc4FstCLM (cdx25p1_radialEntry c z)‖ = 1-c*(1-‖euc4FstCLM z‖) := by
  rw [cdx25p1_radialEntry_fst,norm_smul,Real.norm_of_nonneg (div_nonneg h hz.le),div_mul_cancel₀ _ hz.ne']

lemma cdx25p1_radialEntry_contDiffAt (c : ℝ) {z : Euc4} (hz : 0 < ‖euc4FstCLM z‖) :
    ContDiffAt ℝ ∞ (cdx25p1_radialEntry c) z := by
  have hN : ContDiffAt ℝ ∞ (fun z => ‖euc4FstCLM z‖) z :=
    (contDiffAt_norm ℝ (norm_ne_zero_iff.mp hz.ne')).comp z euc4FstCLM.contDiff.contDiffAt
  have hA : ContDiffAt ℝ ∞ (fun z => (1-c*(1-‖euc4FstCLM z‖))/‖euc4FstCLM z‖) z :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub hN))).div hN hz.ne'
  exact contDiff_euc2ProdToEuc4.contDiffAt.comp z
    ((hA.smul euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)

lemma cdx25p1_radialEntry_leftInv {c : ℝ} (hc : 0 < c) {z : Euc4}
    (hz : 0 < ‖euc4FstCLM z‖) (h : 0 < 1-c*(1-‖euc4FstCLM z‖)) :
    cdx25p1_radialEntry c⁻¹ (cdx25p1_radialEntry c z) = z := by
  have hN := cdx25p1_radialEntry_norm_fst c hz h.le
  unfold cdx25p1_radialEntry at ⊢
  change euc2ProdToEuc4
    (((1-c⁻¹*(1-‖euc4FstCLM (cdx25p1_radialEntry c z)‖))/‖euc4FstCLM (cdx25p1_radialEntry c z)‖) •
      euc4FstCLM (cdx25p1_radialEntry c z),euc4SndCLM (cdx25p1_radialEntry c z)) = z
  rw [hN,cdx25p1_radialEntry_fst,cdx25p1_radialEntry_snd,smul_smul]
  rw [show ((1-c⁻¹*(1-(1-c*(1-‖euc4FstCLM z‖))))/(1-c*(1-‖euc4FstCLM z‖))) *
      ((1-c*(1-‖euc4FstCLM z‖))/‖euc4FstCLM z‖) = 1 by
      field_simp [hc.ne',hz.ne',h.ne']; ring,one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

theorem cdx25p1_radialEntry_bijective_fderiv {c : ℝ} (hc : 0 < c) {z : Euc4}
    (hz : 0 < ‖euc4FstCLM z‖) (h : 0 < 1-c*(1-‖euc4FstCLM z‖)) :
    Function.Bijective (fderiv ℝ (cdx25p1_radialEntry c) z) := by
  have hcd := cdx25p1_radialEntry_contDiffAt c hz
  have hcd' := cdx25p1_radialEntry_contDiffAt c⁻¹
    (show 0 < ‖euc4FstCLM (cdx25p1_radialEntry c z)‖ by rw [cdx25p1_radialEntry_norm_fst c hz h.le]; exact h)
  have hpos : {w : Euc4 | 0 < ‖euc4FstCLM w‖} ∈ 𝓝 z :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hz
  have hpos' : {w : Euc4 | 0 < 1-c*(1-‖euc4FstCLM w‖)} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_const.sub
      (continuous_const.mul (continuous_const.sub euc4FstCLM.continuous.norm)))).mem_nhds h
  have hev : cdx25p1_radialEntry c⁻¹ ∘ cdx25p1_radialEntry c =ᶠ[𝓝 z] id := by
    filter_upwards [hpos,hpos'] with w hw hw'
    exact cdx25p1_radialEntry_leftInv hc hw hw'
  have hcomp : (fderiv ℝ (cdx25p1_radialEntry c⁻¹) (cdx25p1_radialEntry c z)).comp
      (fderiv ℝ (cdx25p1_radialEntry c) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hcd'.differentiableAt (by simp)) (hcd.differentiableAt (by simp)),
      hev.fderiv_eq,fderiv_id]
  have hi : Function.Injective (fderiv ℝ (cdx25p1_radialEntry c) z) := by
    intro u v huv
    have hu := congrArg (fun A : Euc4 →L[ℝ] Euc4 => A u) hcomp
    have hv := congrArg (fun A : Euc4 →L[ℝ] Euc4 => A v) hcomp
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hu hv
    rw [← hu,huv,hv]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

/-- Normalize any positive-length body-clear collar to the annulus
29/32 ≤ r ≤ 1. This transfers the full open-region clearance without
assuming that the unnormalized entry was clear away from its germ. -/
theorem cdx25p1_radialEntry_normalize {a : ℝ} (ha : 29/32 ≤ a) (ha1 : a < 1) :
    ∃ R : Euc4 → Euc4,
      let K : Set Euc4 :=
        {z | 29/32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
      (∃ U : Set Euc4, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ ∞ R U) ∧
      (∀ z ∈ K, Function.Bijective (fderiv ℝ R z)) ∧
      (∀ z ∈ K, a ≤ ‖euc4FstCLM (R z)‖ ∧ ‖euc4FstCLM (R z)‖ ≤ 1 ∧
        (‖euc4FstCLM z‖ < 1 → ‖euc4FstCLM (R z)‖ < 1) ∧
        euc4SndCLM (R z) = euc4SndCLM z) ∧
      (∀ z ∈ s2bAttachingCompact, R z = z) ∧ Set.InjOn R K := by
  let c := (1-a)/(3/32 : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have hpos {z : Euc4} (hz : 29/32 ≤ ‖euc4FstCLM z‖) :
      a ≤ 1-c*(1-‖euc4FstCLM z‖) := by
    have h := mul_le_mul_of_nonneg_left (show 1-‖euc4FstCLM z‖ ≤ 3/32 by linarith) hc.le
    have he : c * (3/32 : ℝ) = 1-a := by dsimp [c]; ring
    linarith
  refine ⟨cdx25p1_radialEntry c,?_,?_,?_,?_,?_⟩
  · refine ⟨{z : Euc4 | 0 < ‖euc4FstCLM z‖},isOpen_lt continuous_const euc4FstCLM.continuous.norm,
      fun z hz => ?_,fun z hz => (cdx25p1_radialEntry_contDiffAt c hz).contDiffWithinAt⟩
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<29/32) hz.1
  · intro z hz
    exact cdx25p1_radialEntry_bijective_fderiv hc (by linarith [hz.1])
      (lt_of_lt_of_le (by linarith : 0 < a) (hpos hz.1))
  · intro z hz
    rw [cdx25p1_radialEntry_norm_fst c (by linarith [hz.1]) (by linarith [hpos hz.1])]
    refine ⟨hpos hz.1,by nlinarith [hz.2.1],fun h => ?_,cdx25p1_radialEntry_snd c z⟩
    nlinarith [mul_pos hc (show 0 < 1-‖euc4FstCLM z‖ by linarith)]
  · intro z hz
    unfold cdx25p1_radialEntry
    rw [hz.1]
    simp only [sub_self,mul_zero,sub_zero,div_one,one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  · intro x hx y hy hxy
    have h1 := cdx25p1_radialEntry_leftInv hc (show 0 < ‖euc4FstCLM x‖ by linarith [hx.1])
      (lt_of_lt_of_le (by linarith : 0 < a) (hpos hx.1))
    have h2 := cdx25p1_radialEntry_leftInv hc (show 0 < ‖euc4FstCLM y‖ by linarith [hy.1])
      (lt_of_lt_of_le (by linarith : 0 < a) (hpos hy.1))
    rw [← h1,hxy,h2]

#print axioms cdx25p1_radialEntry_norm_fst
#print axioms cdx25p1_radialEntry_contDiffAt
#print axioms cdx25p1_radialEntry_leftInv
#print axioms cdx25p1_radialEntry_bijective_fderiv
#print axioms cdx25p1_radialEntry_normalize
end Poincare4DModern.Core
