import Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_08_ExteriorAnnulusAssembly4D

/-! Frame-preserving radial changes of coordinates for annular concatenation. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra3A_annScale (c : ℝ) : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp ((c • euc4FstCLM).prod euc4SndCLM)

theorem cdxUltra3A_annScale_apply (c : ℝ) (z : Euc4) :
    cdxUltra3A_annScale c z =
      euc2ProdToEuc4 (c • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := rfl

theorem cdxUltra3A_annScale_bij {c : ℝ} (hc : c ≠ 0) :
    Function.Bijective (cdxUltra3A_annScale c) := by
  have hleft : Function.LeftInverse (cdxUltra3A_annScale c⁻¹) (cdxUltra3A_annScale c) := by
    intro z
    rw [cdxUltra3A_annScale_apply, cdxUltra3A_annScale_apply,
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc, one_smul,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  have hright : Function.RightInverse (cdxUltra3A_annScale c⁻¹) (cdxUltra3A_annScale c) := by
    intro z
    rw [cdxUltra3A_annScale_apply, cdxUltra3A_annScale_apply,
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hc, one_smul,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  exact ⟨hleft.injective, hright.surjective⟩

def cdxUltra3A_annReparam (c L : ℝ) : Euc4 → Euc4 :=
  cdxUltra3A_annScale c ∘ collarLinMap L

def cdxUltra3A_annReparamDom (L : ℝ) : Set Euc4 :=
  {z | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ 0 < 1-L*(1-‖(euc4ToEuc2Prod z).1‖)}

theorem cdxUltra3A_annReparamDom_open (L : ℝ) : IsOpen (cdxUltra3A_annReparamDom L) :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul
      (continuous_const.sub euc4FstCLM.continuous.norm))))

theorem cdxUltra3A_annReparam_norm {c L : ℝ} (hc : 0 < c) {z : Euc4}
    (hz : z ∈ cdxUltra3A_annReparamDom L) :
    ‖(euc4ToEuc2Prod (cdxUltra3A_annReparam c L z)).1‖ =
      c * (1-L*(1-‖(euc4ToEuc2Prod z).1‖)) ∧
    (euc4ToEuc2Prod (cdxUltra3A_annReparam c L z)).2 = (euc4ToEuc2Prod z).2 := by
  unfold cdxUltra3A_annReparam
  rw [Function.comp_apply, cdxUltra3A_annScale_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact ⟨by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, collarLinMap_norm_fst hz.1 hz.2],
    collarLinMap_snd L z⟩

theorem cdxUltra3A_annReparam_endpoint (c L a : ℝ) {u v : Euc2}
    (ha : 0 < a) (hu : ‖u‖ = 1) :
    cdxUltra3A_annReparam c L (euc2ProdToEuc4 (a • u,v)) =
      euc2ProdToEuc4 ((c*(1-L*(1-a))) • u,v) := by
  unfold cdxUltra3A_annReparam collarLinMap
  rw [Function.comp_apply, cdxUltra3A_annScale_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
    euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hu, mul_one, smul_smul]
  congr 2
  field_simp [ha.ne']

theorem cdxUltra3A_annReparam_regular {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    ContDiffOn ℝ ∞ (cdxUltra3A_annReparam c L) (cdxUltra3A_annReparamDom L) ∧
    (∀ z ∈ cdxUltra3A_annReparamDom L,
      Function.Bijective (fderiv ℝ (cdxUltra3A_annReparam c L) z)) ∧
    Set.InjOn (cdxUltra3A_annReparam c L) (cdxUltra3A_annReparamDom L) := by
  have hcd := (collarLinMap_contDiffOn L).mono
    (show cdxUltra3A_annReparamDom L ⊆ {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} from
      fun _ hz => hz.1)
  have hbij := cdxUltra3A_annScale_bij hc.ne'
  refine ⟨(cdxUltra3A_annScale c).contDiff.comp_contDiffOn hcd, ?_, ?_⟩
  · intro z hz
    have hf := (hcd.contDiffAt ((cdxUltra3A_annReparamDom_open L).mem_nhds hz)).differentiableAt
      (by simp)
    unfold cdxUltra3A_annReparam
    rw [fderiv_comp z (cdxUltra3A_annScale c).differentiableAt hf,
      ContinuousLinearMap.fderiv]
    exact hbij.comp (collarLinMap_bijective_fderiv hL hz.1 hz.2)
  · intro z hz w hw hEq
    have h := hbij.injective hEq
    rw [← collarLinMap_leftInv hL hz.1 hz.2, ← collarLinMap_leftInv hL hw.1 hw.2, h]

theorem cdxUltra3A_annReparam_precompose
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {F : Euc4 → M} {U : Set Euc4}
    (hU : IsOpen U) (hFcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U)
    (hFbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    let R := cdxUltra3A_annReparam c L
    let W := (cdxUltra3A_annReparamDom L) ∩ R ⁻¹' U
    IsOpen W ∧ ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F ∘ R) W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F (R z)) ∘ (F ∘ R)) z)) := by
  intro R W
  obtain ⟨hcd,hbij,_⟩ := cdxUltra3A_annReparam_regular hc hL
  have hW : IsOpen W := hcd.continuousOn.isOpen_inter_preimage
    (cdxUltra3A_annReparamDom_open L) hU
  refine ⟨hW, hFcd.comp (hcd.mono inter_subset_left).contMDiffOn
    (fun _ hz => hz.2), ?_⟩
  intro z hz
  let ch := chartAt Euc4 (F (R z))
  have hDc : DifferentiableAt ℝ (ch ∘ F) (R z) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hFcd.contMDiffAt (hU.mem_nhds hz.2)))).differentiableAt (by simp)
  have hDR := (hcd.contDiffAt ((cdxUltra3A_annReparamDom_open L).mem_nhds hz.1)).differentiableAt
    (by simp)
  change Function.Bijective (fderiv ℝ ((ch ∘ F) ∘ R) z)
  rw [fderiv_comp _ hDc hDR]
  exact (hFbij _ hz.2).comp (hbij _ hz.1)

#print axioms cdxUltra3A_annReparam_regular
#print axioms cdxUltra3A_annReparam_precompose
end Poincare4DModern.Core
