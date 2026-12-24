import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_08_ExteriorAnnulusAssembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Positive affine radial changes of coordinates preserve the full framing disk.
These are used to normalize two adjoining annular pieces to the same seam. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdx25B2_annBand (a b : ℝ) : Set Euc4 :=
  {z | a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ b ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

def cdx25B2_radScale (c : ℝ) : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp ((c • euc4FstCLM).prod euc4SndCLM)

lemma cdx25B2_radScale_eq (c : ℝ) (z : Euc4) :
    cdx25B2_radScale c z = euc2ProdToEuc4 (c • (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2) := rfl

lemma cdx25B2_radScale_bij {c : ℝ} (hc : c ≠ 0) :
    Function.Bijective (cdx25B2_radScale c) := by
  have hl : ∀ z : Euc4, cdx25B2_radScale c⁻¹ (cdx25B2_radScale c z) = z := by
    intro z
    rw [cdx25B2_radScale_eq,cdx25B2_radScale_eq,euc4ToEuc2Prod_euc2ProdToEuc4,
      smul_smul,inv_mul_cancel₀ hc,one_smul,euc2ProdToEuc4_euc4ToEuc2Prod]
  have hr : ∀ z : Euc4, cdx25B2_radScale c (cdx25B2_radScale c⁻¹ z) = z := by
    intro z
    rw [cdx25B2_radScale_eq,cdx25B2_radScale_eq,euc4ToEuc2Prod_euc2ProdToEuc4,
      smul_smul,mul_inv_cancel₀ hc,one_smul,euc2ProdToEuc4_euc4ToEuc2Prod]
  exact ⟨Function.LeftInverse.injective hl,Function.RightInverse.surjective hr⟩

def cdx25B2_radAffine (c L : ℝ) : Euc4 → Euc4 :=
  cdx25B2_radScale c ∘ collarLinMap L

def cdx25B2_radAffineDom (L : ℝ) : Set Euc4 :=
  {z | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ 0 < 1-L*(1-‖(euc4ToEuc2Prod z).1‖)}

lemma cdx25B2_radAffineDom_open (L : ℝ) : IsOpen (cdx25B2_radAffineDom L) :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul
      (continuous_const.sub euc4FstCLM.continuous.norm))))

lemma cdx25B2_radAffine_norm {c L : ℝ} (hc : 0 < c) {z : Euc4}
    (hz : z ∈ cdx25B2_radAffineDom L) :
    ‖(euc4ToEuc2Prod (cdx25B2_radAffine c L z)).1‖ =
      c*(1-L*(1-‖(euc4ToEuc2Prod z).1‖)) := by
  simp only [cdx25B2_radAffine,Function.comp_apply,cdx25B2_radScale_eq,
    euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg hc.le]
  rw [collarLinMap_norm_fst hz.1 hz.2]

lemma cdx25B2_radAffine_snd (c L : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (cdx25B2_radAffine c L z)).2 = (euc4ToEuc2Prod z).2 := by
  simp [cdx25B2_radAffine,cdx25B2_radScale_eq,euc4ToEuc2Prod_euc2ProdToEuc4,collarLinMap_snd]

theorem cdx25B2_radAffine_regular {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    ContDiffOn ℝ ∞ (cdx25B2_radAffine c L) (cdx25B2_radAffineDom L) ∧
    (∀ z ∈ cdx25B2_radAffineDom L, Function.Bijective (fderiv ℝ (cdx25B2_radAffine c L) z)) ∧
    InjOn (cdx25B2_radAffine c L) (cdx25B2_radAffineDom L) := by
  have hcd := (collarLinMap_contDiffOn L).mono
    (show cdx25B2_radAffineDom L ⊆ {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} from fun _ hz => hz.1)
  refine ⟨(cdx25B2_radScale c).contDiff.comp_contDiffOn hcd,?_,?_⟩
  · intro z hz
    unfold cdx25B2_radAffine
    rw [fderiv_comp z (cdx25B2_radScale c).differentiableAt
      ((hcd.contDiffAt ((cdx25B2_radAffineDom_open L).mem_nhds hz)).differentiableAt (by simp)),
      ContinuousLinearMap.fderiv]
    exact (cdx25B2_radScale_bij hc.ne').comp (collarLinMap_bijective_fderiv hL hz.1 hz.2)
  · intro z hz w hw he
    have hEq := (cdx25B2_radScale_bij hc.ne').injective he
    rw [← collarLinMap_leftInv hL hz.1 hz.2,← collarLinMap_leftInv hL hw.1 hw.2,hEq]

theorem cdx25B2_radAffine_boundary (c L : ℝ) {s : ℝ} (hs : 0 < s) (q : attachingRegion) :
    cdx25B2_radAffine c L (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
      euc2ProdToEuc4 ((c*(1-L*(1-s))) • q.1.1.1,q.1.2.1) := by
  have hq := mem_sphere_zero_iff_norm.mp q.2
  simp only [cdx25B2_radAffine,Function.comp_apply,cdx25B2_radScale_eq,collarLinMap,
    euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg hs.le,hq,mul_one,smul_smul]
  congr 1
  apply Prod.ext
  · congr 1
    field_simp
  · rfl

#print axioms cdx25B2_radScale_bij
#print axioms cdx25B2_radAffine_regular
#print axioms cdx25B2_radAffine_boundary
end Poincare4DModern.Core
