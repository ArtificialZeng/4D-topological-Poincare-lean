import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_21_BaseAnnulusCoordinates4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Full 4D radial/normal exchange at the punctured dual sphere.
The full two-dimensional framing disc is matched, including its boundary. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma fst_prod (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u,v)) = u := by
  ext i; fin_cases i <;> rfl
private lemma snd_prod (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u,v)) = v := by
  ext i; fin_cases i <;> rfl

def cdx25B_arrivalCoord (x : Euc 2) (ρ C L : ℝ) (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  euc2ProdToEuc4 (x+ρ • w, ((C+L*(‖u‖-1))/‖u‖) • u)

def cdx25B_arrivalInv (x : Euc 2) (ρ C L : ℝ) (z : Euc4) : Euc4 :=
  let p := euc4FstCLM z
  let v := euc4SndCLM z
  euc2ProdToEuc4 ((((‖v‖-C)/L+1)/‖v‖) • v, ρ⁻¹ • (p-x))

def cdx25B_arrivalDom (C L : ℝ) : Set Euc4 :=
  {z | euc4FstCLM z ≠ 0 ∧ 0 < C+L*(‖euc4FstCLM z‖-1)}

lemma cdx25B_arrivalDom_open (C L : ℝ) : IsOpen (cdx25B_arrivalDom C L) :=
  (isOpen_ne.preimage euc4FstCLM.continuous).inter
    (isOpen_lt continuous_const (continuous_const.add
      (continuous_const.mul (euc4FstCLM.continuous.norm.sub continuous_const))))

lemma cdx25B_arrival_norm (x : Euc 2) (ρ C L : ℝ)
    {z : Euc4} (hz : z ∈ cdx25B_arrivalDom C L) :
    ‖euc4SndCLM (cdx25B_arrivalCoord x ρ C L z)‖ = C+L*(‖euc4FstCLM z‖-1) := by
  unfold cdx25B_arrivalCoord
  rw [snd_prod,norm_smul,Real.norm_of_nonneg (div_nonneg hz.2.le (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz.1)]

lemma cdx25B_arrival_left_inv (x : Euc 2) {ρ C L : ℝ}
    (hρ : ρ ≠ 0) (hL : L ≠ 0) {z : Euc4} (hz : z ∈ cdx25B_arrivalDom C L) :
    cdx25B_arrivalInv x ρ C L (cdx25B_arrivalCoord x ρ C L z) = z := by
  have hnorm := cdx25B_arrival_norm x ρ C L hz
  have hu : ‖euc4FstCLM z‖ ≠ 0 := norm_ne_zero_iff.mpr hz.1
  have hr : C+L*(‖euc4FstCLM z‖-1) ≠ 0 := ne_of_gt hz.2
  unfold cdx25B_arrivalInv
  dsimp only
  rw [hnorm]
  unfold cdx25B_arrivalCoord
  simp only [fst_prod,snd_prod,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hρ,one_smul]
  have he : L*(‖euc4FstCLM z‖-1)/L+1 = ‖euc4FstCLM z‖ := by field_simp; ring
  rw [he]
  have hf : ‖euc4FstCLM z‖ / (C+L*(‖euc4FstCLM z‖-1)) *
    ((C+L*(‖euc4FstCLM z‖-1))/‖euc4FstCLM z‖) = 1 := by field_simp
  rw [hf,one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma cdx25B_arrival_contDiffOn (x : Euc 2) (ρ C L : ℝ) :
    ContDiffOn ℝ ∞ (cdx25B_arrivalCoord x ρ C L) (cdx25B_arrivalDom C L) := by
  let U := cdx25B_arrivalDom C L
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) U := fun z hz =>
    ((contDiffAt_norm ℝ hz.1).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hr : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (C+L*(‖euc4FstCLM z‖-1))/‖euc4FstCLM z‖) U :=
    (contDiffOn_const.add (contDiffOn_const.mul (hn.sub contDiffOn_const))).div hn
      (fun z hz => norm_ne_zero_iff.mpr hz.1)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((contDiffOn_const.add (euc4SndCLM.contDiff.contDiffOn.const_smul ρ)).prodMk
      (hr.smul euc4FstCLM.contDiff.contDiffOn))

lemma cdx25B_arrivalInv_contDiffOn (x : Euc 2) (ρ C L : ℝ) :
    ContDiffOn ℝ ∞ (cdx25B_arrivalInv x ρ C L) {z : Euc4 | euc4SndCLM z ≠ 0} := by
  let V := {z : Euc4 | euc4SndCLM z ≠ 0}
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4SndCLM z‖) V := fun z hz =>
    ((contDiffAt_norm ℝ hz).comp z euc4SndCLM.contDiff.contDiffAt).contDiffWithinAt
  have hr : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (((‖euc4SndCLM z‖-C)/L+1)/‖euc4SndCLM z‖)) V :=
    (((hn.sub contDiffOn_const).div_const L).add contDiffOn_const).div hn
      (fun z hz => norm_ne_zero_iff.mpr hz)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((hr.smul euc4SndCLM.contDiff.contDiffOn).prodMk
      ((euc4FstCLM.contDiff.contDiffOn.sub contDiffOn_const).const_smul ρ⁻¹))

theorem cdx25B_arrival_regular (x : Euc 2) {ρ C L : ℝ} (hρ : ρ ≠ 0) (hL : L ≠ 0) :
    Set.InjOn (cdx25B_arrivalCoord x ρ C L) (cdx25B_arrivalDom C L) ∧
    (∀ z ∈ cdx25B_arrivalDom C L,
      Function.Bijective (fderiv ℝ (cdx25B_arrivalCoord x ρ C L) z)) := by
  let F := cdx25B_arrivalCoord x ρ C L
  let I := cdx25B_arrivalInv x ρ C L
  let U := cdx25B_arrivalDom C L
  let V := {z : Euc4 | euc4SndCLM z ≠ 0}
  have hU := cdx25B_arrivalDom_open C L
  have hV : IsOpen V := isOpen_ne.preimage euc4SndCLM.continuous
  have hleft : ∀ z ∈ U, I (F z) = z := fun z hz => cdx25B_arrival_left_inv x hρ hL hz
  refine ⟨fun a ha b hb eq => (hleft a ha).symm.trans ((congrArg I eq).trans (hleft b hb)),?_⟩
  intro z hz
  have hzV : F z ∈ V := norm_ne_zero_iff.mp
    (by rw [cdx25B_arrival_norm x ρ C L hz]; exact ne_of_gt hz.2)
  have hF := ((cdx25B_arrival_contDiffOn x ρ C L).contDiffAt
    (hU.mem_nhds hz)).differentiableAt (by simp)
  have hI := ((cdx25B_arrivalInv_contDiffOn x ρ C L).contDiffAt
    (hV.mem_nhds hzV)).differentiableAt (by simp)
  have hev : I ∘ F =ᶠ[𝓝 z] id := Filter.eventually_of_mem (hU.mem_nhds hz) hleft
  have hc : (fderiv ℝ I (F z)).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ Euc4 :=
    ((hI.hasFDerivAt.comp z hF.hasFDerivAt).congr_of_eventuallyEq hev.symm).fderiv.symm.trans
      (hasFDerivAt_id z).fderiv
  have hi : Function.Injective (fderiv ℝ F z) := by
    intro a b hab
    have h1 := congrArg (fun A : Euc4 →L[ℝ] Euc4 => A a) hc
    have h2 := congrArg (fun A : Euc4 →L[ℝ] Euc4 => A b) hc
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1,← h2,hab]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

/-- Exact model arrival boundary at both radii, including all framing
parameters, not just their zero sections. -/
theorem cdx25B_arrival_boundary (x : Euc 2) (ρ C L : ℝ) {t : ℝ}
    (ht : 0 < t) (q : attachingRegion) :
    cdx25B_arrivalCoord x ρ C L (euc2ProdToEuc4 (t • q.1.1.1,q.1.2.1)) =
      euc2ProdToEuc4 (x+ρ • q.1.2.1,(C+L*(t-1)) • q.1.1.1) := by
  have hq := mem_sphere_zero_iff_norm.mp q.2
  unfold cdx25B_arrivalCoord
  rw [fst_prod,snd_prod]
  dsimp only
  rw [norm_smul,Real.norm_of_nonneg ht.le,hq,mul_one,smul_smul]
  rw [show (C+L*(t-1))/t*t = C+L*(t-1) by field_simp]

#print axioms cdx25B_arrival_norm
#print axioms cdx25B_arrival_left_inv
#print axioms cdx25B_arrival_contDiffOn
#print axioms cdx25B_arrivalInv_contDiffOn
#print axioms cdx25B_arrival_regular
#print axioms cdx25B_arrival_boundary
end Poincare4DModern.Core
