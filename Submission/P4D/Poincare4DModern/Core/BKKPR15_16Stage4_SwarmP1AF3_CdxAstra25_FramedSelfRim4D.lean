import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelfTransferRim4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_90_ActualDistinctSourceRim4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The embedded framed band left after a transferred self-intersection
parametrizes a regular source annulus at its full certified normal width. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- The two faces have source radii `d` and `3*d/2`. Both inherit the given
framing at width `q`, and the whole thick annulus lies in the certified band. -/
theorem cdxAstra25_regular_self_source_annulus (W : CInfFramedDisc b) (u : Euc2) {d q : ℝ}
    (hd : 0 < d) (hroom : ‖u‖ + 2*d < 1) (hq : 0 < q) (hq1 : q ≤ 1/2)
    (hreg : ∀ t : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 t)) ∘ W.extMap) (handleToEuc4 t)))
    (hinj : InjOn W.framing (cdxAstra25_selfSourceBand u d q)) :
    ∃ A : Cdx25B2RegularAnnulus M,
      A.F = W.extMap ∘ affDisc4D u d ∘ scaleV4D q ∧
      A.F '' cdx25B_annulus ⊆ W.framing '' cdxAstra25_selfSourceBand u d q := by
  let J := affDisc4D u d ∘ scaleV4D q
  have hJ (z : Euc4) : J z =
      euc2ProdToEuc4 (u+d • (euc4ToEuc2Prod z).1,q • (euc4ToEuc2Prod z).2) := by
    simp only [J,comp_apply,affDisc4D,scaleV4D,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hJcd : ContDiff ℝ ∞ J := (contDiff_affDisc4D u d).comp (contDiff_scaleV4D q)
  have hJbij (z : Euc4) : Bijective (fderiv ℝ J z) := by
    change Bijective (fderiv ℝ (affDisc4D u d ∘ scaleV4D q) z)
    rw [fderiv_comp z ((contDiff_affDisc4D u d).differentiable (by simp) _)
      ((contDiff_scaleV4D q).differentiable (by simp) _)]
    exact (affDisc4D_bijective_fderiv u hd.ne' _).comp (scaleV4D_bijective_fderiv hq.ne' _)
  have hJinj : Injective J :=
    (show LeftInverse (affDisc4DInv u d) (affDisc4D u d) from affDisc4D_leftInv u hd.ne').injective.comp
      (show LeftInverse (scaleV4D q⁻¹) (scaleV4D q) from scaleV4D_leftInv hq.ne').injective
  let V : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hV : IsOpen V :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hWbij (z : Euc4) (hz : z ∈ V) :
      Bijective (fderiv ℝ (chartAt Euc4 (W.extMap z) ∘ W.extMap) z) := by
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr hz.1.le⟩,
       ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hz.2.le⟩)
    have hp : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    simpa only [hp] using hreg p
  have hBand (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      J z ∈ V ∧ ∃ p ∈ cdxAstra25_selfSourceBand u d q, J z = handleToEuc4 p := by
    let v := u + d • (euc4ToEuc2Prod z).1
    let w := q • (euc4ToEuc2Prod z).2
    have hdist : ‖v-u‖ = d * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [v]; rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    have hlo : d ≤ ‖v-u‖ := by
      rw [hdist]; exact le_mul_of_one_le_right hd.le hz.1
    have hhi : ‖v-u‖ ≤ 2*d := by
      rw [hdist]
      linarith [mul_le_mul_of_nonneg_left hz.2.1 hd.le]
    have hv : ‖v‖ < 1 := calc
      ‖v‖ = ‖(v-u)+u‖ := by rw [sub_add_cancel]
      _ ≤ ‖v-u‖ + ‖u‖ := norm_add_le _ _
      _ < 1 := by linarith
    have hw : ‖w‖ ≤ q := by
      dsimp only [w]; rw [norm_smul,Real.norm_of_nonneg hq.le]
      exact mul_le_of_le_one_right hq.le hz.2.2
    have hw1 : ‖w‖ < 1 := hw.trans_lt (hq1.trans_lt (by norm_num))
    let p : StandardHandle :=
      (⟨v,mem_closedBall_zero_iff.mpr hv.le⟩,⟨w,mem_closedBall_zero_iff.mpr hw1.le⟩)
    refine ⟨?_,p,⟨hlo,hhi,hw⟩,hJ z⟩
    change ‖(euc4ToEuc2Prod (J z)).1‖ < 1 ∧ ‖(euc4ToEuc2Prod (J z)).2‖ < 1
    rw [hJ,euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨hv,hw1⟩
  obtain ⟨hOpen,hcd,hbij⟩ := cdx25B2_precomp_regular isOpen_univ hV
    W.contMDiff_extMap.contMDiffOn hWbij hJcd.contDiffOn (fun z _ => hJbij z)
  let A : Cdx25B2RegularAnnulus M := ⟨univ ∩ J ⁻¹' V,W.extMap ∘ J,hOpen,
    fun z hz => ⟨trivial,(hBand z hz).1⟩,hcd,hbij,by
      intro z hz y hy he
      obtain ⟨p,hp,hz'⟩ := (hBand z hz).2
      obtain ⟨s,hs,hy'⟩ := (hBand y hy).2
      have hps : p = s := hinj hp hs (by
        change W.extMap (J z) = W.extMap (J y) at he
        rwa [hz',hy',W.extMap_eq,W.extMap_eq] at he)
      exact hJinj (hz'.trans ((congrArg handleToEuc4 hps).trans hy'.symm))⟩
  refine ⟨A,rfl,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨p,hp,hz'⟩ := (hBand z hz).2
  exact ⟨p,hp,(W.extMap_eq p).symm.trans (congrArg W.extMap hz').symm⟩

#print axioms cdxAstra25_regular_self_source_annulus
end Poincare4DModern.Core
