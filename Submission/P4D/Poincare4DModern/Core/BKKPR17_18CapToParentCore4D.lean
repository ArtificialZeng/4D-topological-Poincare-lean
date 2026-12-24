import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CapExitParent4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SeamCollarAndGlue4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Extend an actual cap across its native attaching seam to the parent's
zero torus. The inner cap may be immersed, not globally embedded. We
use regular seam gluing on the full framed slab, not piecewise gluing
of zero sheets. A closed protected set and the parent core are excluded
from the seam smoothing neighborhood. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology
open Poincare4DModern.DiffTop

def capToCoreBand : Set Euc4 :=
  {z | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 4/3 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1/2}

def capToCoreEnd : Set Euc4 :=
  {z | ‖(euc4ToEuc2Prod z).1‖ = 4/3 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1/2}

private lemma capToCore_end_sub : capToCoreEnd ⊆ capToCoreBand := by
  intro z hz
  exact ⟨by rw [hz.1]; norm_num, hz.1.le, hz.2⟩

private lemma capToCore_aff_fst (z : Euc4) :
    ‖(euc4ToEuc2Prod (affDisc4D 0 (3/4) z)).1‖ =
      (3/4 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
  rw [affDisc4D,euc4ToEuc2Prod_euc2ProdToEuc4,zero_add,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3/4)]

private lemma capToCore_aff_snd (z : Euc4) :
    (euc4ToEuc2Prod (affDisc4D 0 (3/4) z)).2 = (euc4ToEuc2Prod z).2 := by
  rw [affDisc4D,euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma capToCore_aff_T (z : Euc4) :
    basisFramedT (affDisc4D 0 (3/4) z) =
      4 - 3 * ‖(euc4ToEuc2Prod z).1‖ := by
  rw [basisFramedT,capToCore_aff_fst]
  ring

theorem capToCoreBand_subset_dom : capToCoreBand ⊆ capExitModelDom := by
  intro z hz
  change affDisc4D 0 (3/4) z ∈ basisFramedTransportDom
  unfold basisFramedTransportDom
  rw [mem_ofPred_eq,capToCore_aff_fst,capToCore_aff_T,capToCore_aff_snd]
  refine ⟨by linarith [hz.1],abs_lt.mpr ⟨by linarith [hz.2.1],
    by linarith [hz.1]⟩,?_ ,?_⟩
  · exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans
      hz.2.2).trans_lt (by norm_num)
  · exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans
      hz.2.2).trans_lt (by norm_num)

theorem capToCoreBand_mem_torus (side : Bool) {z : Euc4} (hz : z ∈ capToCoreBand) :
    capExitModel4D side z ∈ modelPuncturedTorus4D := by
  apply basisFramedTransport4D_mem_torus side (capToCoreBand_subset_dom hz)
  rw [capToCore_aff_T]
  exact abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.1]⟩

private lemma capToCore_modelCore_subset : modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨(q,⟨0,mem_closedBall_self zero_le_one⟩),⟨hq,mem_univ _⟩,rfl⟩

private lemma capToCore_modelCore_V {w : Euc4} (hw : w ∈ modelPuncturedTorusCore) :
    torusThickInvV w = 0 := by
  rcases hw with ⟨q,_,rfl⟩
  exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.1.2)
    (mem_sphere_zero_iff_norm.mp q.2.2) (by simpa : ‖(0 : Euc2)‖ ≤ 1)).2.2

private lemma capToCore_punct_gt (side : Bool) {z : Euc4} (hz : z ∈ capToCoreBand) :
    (1/16 : ℝ) < ‖torusThickInvTheta (capExitModel4D side z) - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi (capExitModel4D side z) - torusBaseE0‖ ^ 2 := by
  let a := affDisc4D 0 (3/4) z
  have ha : a ∈ basisFramedTransportDom := capToCoreBand_subset_dom hz
  obtain ⟨_,hθ,hφ,_⟩ := basisFramedTransport_inverseCoords side ha
  change (1/16 : ℝ) < ‖torusThickInvTheta (basisFramedTransport4D side a) - torusBaseE0‖ ^ 2 +
    ‖torusThickInvPhi (basisFramedTransport4D side a) - torusBaseE0‖ ^ 2
  rw [hθ,hφ]
  have hp : 1 ≤ ‖basisFramedCrossAngle a - torusBaseE0‖ := by
    have h := PiLp.norm_apply_le (basisFramedCrossAngle a - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs] at h
    have hc : (basisFramedCrossAngle a - torusBaseE0) 0 < -1 := by
      simp [torusBaseE0]; linarith [basisFramedCrossAngle_coord0_lt_zero ha]
    rw [abs_of_neg (by linarith : (basisFramedCrossAngle a - torusBaseE0) 0 < 0)] at h
    linarith
  cases side
  · change (1/16 : ℝ) < ‖basisFramedDirection a - torusBaseE0‖ ^ 2 +
      ‖basisFramedCrossAngle a - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg ‖basisFramedDirection a - torusBaseE0‖]
  · change (1/16 : ℝ) < ‖basisFramedCrossAngle a - torusBaseE0‖ ^ 2 +
      ‖basisFramedDirection a - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg ‖basisFramedDirection a - torusBaseE0‖]

private lemma capToCore_V_zero_imp_end (side : Bool) {z : Euc4} (hz : z ∈ capToCoreBand)
    (hv : torusThickInvV (capExitModel4D side z) = 0) : z ∈ capToCoreEnd := by
  let a := affDisc4D 0 (3/4) z
  have ha : a ∈ basisFramedTransportDom := capToCoreBand_subset_dom hz
  have hv' : basisFramedV side a = 0 :=
    (basisFramedTransport_inverseCoords side ha).2.2.2.symm.trans hv
  have hc := basisNormalRect_cos_pos ha.2.2.2
  have hsign : basisFramedSign side ≠ 0 := by cases side <;> simp [basisFramedSign]
  have ht : basisFramedT a = 0 := by
    have he := congrArg (fun v : Euc2 => v 0) hv'
    change basisFramedSign side * (basisFramedT a * Real.cos ((euc4ToEuc2Prod a).2 1 / 8)) = 0 at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hsign)).resolve_right hc.ne'
  change basisFramedT (affDisc4D 0 (3/4) z) = 0 at ht
  rw [capToCore_aff_T] at ht
  exact ⟨by linarith,hz.2.2⟩

section Ambient
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

def capToCoreOut (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (side : Bool) : Euc4 → M := S.torusMap j ∘ capExitModel4D side

theorem capToCoreOut_mem_thickening (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) {z : Euc4} (hz : z ∈ capToCoreBand) :
    capToCoreOut S j side z ∈ S.toThickened.thickening := by
  rw [S.thickening_eq]
  exact Or.inr (mem_iUnion.mpr ⟨j,capExitModel4D side z,capToCoreBand_mem_torus side hz,rfl⟩)

theorem capToCoreOut_mem_core_imp_end (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) {z : Euc4} (hz : z ∈ capToCoreBand)
    (hc : capToCoreOut S j side z ∈ S.toThickened.coreSurface) : z ∈ capToCoreEnd := by
  have hm := capToCoreBand_mem_torus side hz
  rw [S.coreSurface_eq] at hc
  rcases hc with hb | ht
  · exact False.elim (torusMap_not_mem_base_of_punct_gt S j hm
      (capToCore_punct_gt side hz) (image_mono (image_mono inter_subset_left) hb))
  · obtain ⟨l,hl⟩ := mem_iUnion.mp ht
    obtain ⟨w,hw,he⟩ := hl
    have hlj : l = j := by
      by_contra hn
      exact Set.disjoint_left.mp (S.torus_pw_disjoint hn)
        ⟨w,capToCore_modelCore_subset hw,he⟩ ⟨_,hm,rfl⟩
    subst l
    have he' : w = capExitModel4D side z :=
      S.injOn_torus j (capToCore_modelCore_subset hw) hm he
    exact capToCore_V_zero_imp_end side hz (he' ▸ capToCore_modelCore_V hw)

def capToCoreScale (z : Euc4) : Euc4 := affDisc4D 0 (4/3) (scaleV4D (1/2) z)

private lemma capToCoreScale_pair (z : Euc4) :
    euc4ToEuc2Prod (capToCoreScale z) =
      ((4/3 : ℝ) • (euc4ToEuc2Prod z).1,(1/2 : ℝ) • (euc4ToEuc2Prod z).2) := by
  simp [capToCoreScale,affDisc4D,scaleV4D,euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma capToCoreScale_norms (z : Euc4) :
    ‖(euc4ToEuc2Prod (capToCoreScale z)).1‖ = (4/3 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod (capToCoreScale z)).2‖ = (1/2 : ℝ) * ‖(euc4ToEuc2Prod z).2‖ := by
  rw [capToCoreScale_pair]
  constructor <;> rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]

private lemma capToCoreScale_contDiff : ContDiff ℝ ∞ capToCoreScale :=
  (contDiff_affDisc4D 0 (4/3)).comp (contDiff_scaleV4D (1/2))

private lemma capToCoreScale_inj : Injective capToCoreScale :=
  (show LeftInverse (affDisc4DInv 0 (4/3)) (affDisc4D 0 (4/3)) from
    affDisc4D_leftInv 0 (by norm_num)).injective.comp
    (show LeftInverse (scaleV4D (1/2 : ℝ)⁻¹) (scaleV4D (1/2)) from
      scaleV4D_leftInv (by norm_num)).injective

private lemma capToCoreScale_bij (z : Euc4) : Bijective (fderiv ℝ capToCoreScale z) := by
  change Bijective (fderiv ℝ (affDisc4D 0 (4/3) ∘ scaleV4D (1/2)) z)
  rw [fderiv_comp z ((contDiff_affDisc4D 0 (4/3)).differentiable (by simp) _)
    ((contDiff_scaleV4D (1/2)).differentiable (by simp) _)]
  exact (affDisc4D_bijective_fderiv 0 (by norm_num) _).comp
    (scaleV4D_bijective_fderiv (by norm_num) _)

private lemma capToCoreScale_end (p : attachingRegion) :
    capToCoreScale (handleToEuc4 p.1) ∈ capToCoreEnd := by
  have hn := capToCoreScale_norms (handleToEuc4 p.1)
  rw [euc4ToEuc2Prod_handleToEuc4] at hn
  exact ⟨by rw [hn.1,mem_sphere_zero_iff_norm.mp p.2,mul_one],
    by rw [hn.2]; nlinarith [mem_closedBall_zero_iff.mp p.1.2.2]⟩

/-- The cap is attached to the zero-section longitude with normal
coordinate given by the native full framed transport. Its core boundary
is exactly the old offset basis transported to zero. -/
theorem SmoothCap4D.exists_capToParentCore
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_cap : FramedDiskBoundary M K} (D : SmoothCap4D b_cap)
    (hboundary : ∀ p : attachingRegion, b_cap.map p =
      S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V Z : Set M) (hVo : IsOpen V) (hZc : IsClosed Z) (hKc : IsClosed K)
    (hD : range D.disc.framing ⊆ V \ Z)
    (hBand : capToCoreOut S j side '' capToCoreBand ⊆ V \ Z) :
    ∃ (b' : FramedDiskBoundary M K) (C : SmoothCap4D b'),
      (∀ p : attachingRegion, b'.map p = capToCoreOut S j side (capToCoreScale (handleToEuc4 p.1))) ∧
      range C.disc.framing ⊆ V \ Z ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.coreSurface ∧
      (∀ θ : BoundaryS1, C.disc.core (boundaryS1ToD2 θ) =
        basisCoreTransport S j side (θ,⟨0,by constructor <;> norm_num⟩)) ∧
      (∀ u : ClosedD2, ‖(u : Euc2)‖ ≤ 1/2 →
        C.disc.core u = D.zeroSheetPush ((4/3 : ℝ) • u.1)) := by
  classical
  let F_out := capToCoreOut S j side
  let F_in := D.disc.extMap
  let Uout := capExitModelDom ∩ (capExitModel4D side) ⁻¹' S.torusOpenDom j
  have hUout : IsOpen Uout :=
    (capExitModel4D_contDiffOn side).continuousOn.isOpen_inter_preimage capExitModelDom_open
      (S.isOpen_torusOpenDom j)
  have hBandU : capToCoreBand ⊆ Uout := fun z hz =>
    ⟨capToCoreBand_subset_dom hz,S.torus_subset_dom j (capToCoreBand_mem_torus side hz)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F_out Uout :=
    (S.contMDiffOn_torusMap j).comp
      ((capExitModel4D_contDiffOn side).contMDiffOn.mono inter_subset_left) (fun _ hz => hz.2)
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := by
    intro z hz
    let c := chartAt Euc4 (S.torusMap j (capExitModel4D side z))
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c
        (S.torusMap j (capExitModel4D side z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hTcd : ContDiffAt ℝ ∞ (c ∘ S.torusMap j) (capExitModel4D side z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds hz.2)))
    have hMcd := (capExitModel4D_contDiffOn side).contDiffAt (capExitModelDom_open.mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((c ∘ S.torusMap j) ∘ capExitModel4D side) z)
    rw [fderiv_comp z (hTcd.differentiableAt (by simp)) (hMcd.differentiableAt (by simp))]
    exact (S.bij_fderiv_torusMap j _ hz.2).comp (capExitModel4D_bijective_fderiv side hz.1)
  have hFout_inj : InjOn F_out capToCoreBand := fun z hz w hw h =>
    capExitModel4D_injOn side (capToCoreBand_subset_dom hz) (capToCoreBand_subset_dom hw)
      (S.injOn_torus j (capToCoreBand_mem_torus side hz) (capToCoreBand_mem_torus side hw) h)
  have hAgree (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ = 1)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1/2) : F_in z = F_out z := by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1,
      mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr (hv.trans (by norm_num))⟩),
        mem_sphere_zero_iff_norm.mpr hu⟩
    have hp : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hp]
    change D.disc.extMap (handleToEuc4 p.1) = S.torusMap j
      (capExitModel4D side (handleToEuc4 p.1))
    rw [D.disc.extMap_eq p.1,D.disc.agrees_boundary p,hboundary p,capExitModel4D_seam]
  have hIn_range (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) : F_in z ∈ range D.disc.framing := by
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr hu⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hv⟩)
    have hp : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    refine ⟨p,?_⟩
    rw [← D.disc.extMap_eq p,hp]
  have hIn_int (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ < 1)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) : F_in z ∈ D.disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hv⟩)
    have hp : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    refine ⟨p,mem_ball_zero_iff.mpr hu,?_⟩
    rw [← D.disc.extMap_eq p,hp]
  let E := F_out '' capToCoreEnd
  have hEndc : IsCompact capToCoreEnd := by
    have hEq : capToCoreEnd = euc2ProdToEuc4 '' ((sphere (0:Euc2) (4/3)) ×ˢ (closedBall (0:Euc2) (1/2))) := by
      ext z
      constructor
      · intro hz
        exact ⟨euc4ToEuc2Prod z,⟨mem_sphere_zero_iff_norm.mpr hz.1,
          mem_closedBall_zero_iff.mpr hz.2⟩,euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨q,hq,rfl⟩
        change _ = _ ∧ _ ≤ _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨mem_sphere_zero_iff_norm.mp hq.1,mem_closedBall_zero_iff.mp hq.2⟩
    rw [hEq]
    exact ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  have hEc : IsClosed E := (hEndc.image_of_continuousOn
    (hFout_cd.continuousOn.mono (capToCore_end_sub.trans hBandU))).isClosed
  let Vseam := (V \ Z) \ (K ∪ S.toThickened.coreSurface ∪ E)
  have hVseam : IsOpen Vseam :=
    (hVo.sdiff hZc).sdiff ((hKc.union S.toThickened.isCompact_coreSurface.isClosed).union hEc)
  have hSeamV (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ = 1)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1/2) : F_out z ∈ Vseam := by
    have hz : z ∈ capToCoreBand := ⟨hu.ge,by rw [hu]; norm_num,hv⟩
    refine ⟨hBand ⟨z,hz,rfl⟩,?_⟩
    rintro ((hK|hC)|hE)
    · exact Set.disjoint_left.mp S.toThickened.disjoint_K
        (capToCoreOut_mem_thickening S j side hz) hK
    · have he := capToCoreOut_mem_core_imp_end S j side hz hC
      linarith [he.1]
    · obtain ⟨w,hw,he⟩ := hE
      have hzw := hFout_inj (capToCore_end_sub hw) hz he
      have hr := hw.1
      rw [hzw,hu] at hr
      norm_num at hr
  obtain ⟨Uin,hUin,hInU,hFin_bij⟩ := D.exists_open_bij_fderiv
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 1/3 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1/2} = capToCoreBand := by
    ext z
    change (_ ∧ _ ≤ 1+1/3 ∧ _) ↔ (_ ∧ _ ≤ 4/3 ∧ _)
    rw [show (1:ℝ)+1/3 = 4/3 by norm_num]
  obtain ⟨δ,W,F_glue,hδ,hδ8,hWo,hDeepW,hSlabW,hGc,hGbij,hGin,hGout,hGseam,hGimage,hGinj⟩ :=
    glueSmooth4DAlongSeamWithInner (r_in := 1/2) (ε₀ := 1/3) (ρ := 1/2)
      le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hUout hUin hVseam (by rw [hOut_sub]; exact hBandU)
      (fun z hz => hInU ⟨hz.2.1,hz.2.2.trans (by norm_num)⟩)
      hFout_cd hFout_bij (by rw [hOut_sub]; exact hFout_inj) D.disc.contMDiff_extMap.contMDiffOn hFin_bij hAgree
      (by
        rw [hOut_sub,Set.disjoint_left]
        rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
        exact Set.disjoint_left.mp hdisj (hIn_int z hz.2.1 (hz.2.2.trans (by norm_num)))
          (by change D.disc.extMap z ∈ S.toThickened.thickening
              rw [← he]
              exact capToCoreOut_mem_thickening S j side hw))
      (by rintro _ ⟨z,hz,rfl⟩; exact hSeamV z hz.1 hz.2)
  let W' := capToCoreScale ⁻¹' W
  let G := F_glue ∘ capToCoreScale
  have hW'o : IsOpen W' := hWo.preimage capToCoreScale_contDiff.continuous
  have hZmem (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 4/3)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1/2) : z ∈ W := by
    by_cases hr : ‖(euc4ToEuc2Prod z).1‖ ≤ 1-δ
    · exact hDeepW z (hInU ⟨by linarith,hv.trans (by norm_num)⟩) hr
    · exact hSlabW ⟨by linarith,by linarith,hv⟩
  have hScale_norm (p : StandardHandle) :
      ‖(euc4ToEuc2Prod (capToCoreScale (handleToEuc4 p))).1‖ ≤ 4/3 ∧
      ‖(euc4ToEuc2Prod (capToCoreScale (handleToEuc4 p))).2‖ ≤ 1/2 := by
    have hn := capToCoreScale_norms (handleToEuc4 p)
    rw [euc4ToEuc2Prod_handleToEuc4] at hn
    exact ⟨by rw [hn.1]; nlinarith [mem_closedBall_zero_iff.mp p.1.2],
      by rw [hn.2]; nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩
  have hW'sub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ W' := by
    rintro _ ⟨p,_,rfl⟩
    exact hZmem _ (hScale_norm p).1 (hScale_norm p).2
  have hGcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G W' :=
    hGc.comp capToCoreScale_contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
  have hG'_bij (z : Euc4) (hz : z ∈ W') :
      Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z) := by
    let c := chartAt Euc4 (G z)
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (G z) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hcd : ContDiffAt ℝ ∞ (c ∘ F_glue) (capToCoreScale z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp (capToCoreScale z) (hGc.contMDiffAt (hWo.mem_nhds hz)))
    change Bijective (fderiv ℝ ((c ∘ F_glue) ∘ capToCoreScale) z)
    rw [fderiv_comp z (hcd.differentiableAt (by simp)) (capToCoreScale_contDiff.differentiable (by simp) z)]
    exact (hGbij _ hz).comp (capToCoreScale_bij z)
  have hE_thick : E ⊆ S.toThickened.thickening := by
    rintro _ ⟨z,hz,rfl⟩
    exact capToCoreOut_mem_thickening S j side (capToCore_end_sub hz)
  have hG_range (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 4/3)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1/2) : F_glue z ∈ V \ Z ∧ F_glue z ∉ K := by
    by_cases hdeep : ‖(euc4ToEuc2Prod z).1‖ ≤ 1-δ
    · rw [hGin z (hZmem z hu hv) hdeep]
      have hm := hIn_range z (by linarith) (hv.trans (by norm_num))
      exact ⟨hD hm,fun hk => Set.disjoint_left.mp D.disc.disjoint_K hm hk⟩
    by_cases hin : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
    · have hm := hGseam z (le_of_not_ge hdeep) hin hv
      exact ⟨hm.1,fun hk => hm.2 (Or.inl (Or.inl hk))⟩
    · obtain ⟨w,hw,he⟩ := hGimage z (le_of_not_ge hin) (by linarith) hv
      rw [hOut_sub] at hw
      rw [← he]
      exact ⟨hBand ⟨w,hw,rfl⟩,fun hk => Set.disjoint_left.mp S.toThickened.disjoint_K
        (capToCoreOut_mem_thickening S j side hw) hk⟩
  -- The endpoint is reached only on the new boundary. The actual parent
  -- core in the outer image is also confined to these endpoint points.
  have hG_avoid (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ < 4/3)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1/2) :
      F_glue z ∉ S.toThickened.coreSurface ∧ F_glue z ∉ E := by
    by_cases hd : ‖(euc4ToEuc2Prod z).1‖ ≤ 1-δ
    · rw [hGin z (hZmem z hu.le hv) hd]
      have hm := hIn_int z (by linarith) (hv.trans (by norm_num))
      exact ⟨fun hc => Set.disjoint_left.mp hdisj hm (S.toThickened.coreSurface_subset hc),
        fun he => Set.disjoint_left.mp hdisj hm (hE_thick he)⟩
    by_cases hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
    · have hm := hGseam z (le_of_not_ge hd) hi hv
      exact ⟨fun hc => hm.2 (Or.inl (Or.inr hc)),fun he => hm.2 (Or.inr he)⟩
    · have hAvoidE : F_glue z ∉ E := by
        rintro ⟨w,hw,he⟩
        have hwW := hZmem w hw.1.le hw.2
        have he' : F_glue w = F_glue z := (hGout w hwW (by rw [hw.1]; norm_num)).trans he
        have hwz := hGinj ⟨by rw [hw.1]; linarith,by rw [hw.1]; norm_num,hw.2⟩
          ⟨by linarith,by linarith,hv⟩ he'
        have ht := hw.1
        rw [hwz] at ht
        linarith
      refine ⟨?_,hAvoidE⟩
      intro hc
      obtain ⟨w,hw,he⟩ := hGimage z (le_of_not_ge hi) (by linarith) hv
      rw [hOut_sub] at hw
      have hc' : capToCoreOut S j side w ∈ S.toThickened.coreSurface := by
        change F_out w ∈ S.toThickened.coreSurface
        rw [he]
        exact hc
      exact hAvoidE ⟨w,capToCoreOut_mem_core_imp_end S j side hw hc',he⟩
  let B : attachingRegion → M := fun p => F_out (capToCoreScale (handleToEuc4 p.1))
  have hB_E : range B ⊆ E := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,capToCoreScale_end p,rfl⟩
  have hBcont : Continuous B :=
    hFout_cd.continuousOn.comp_continuous
      (capToCoreScale_contDiff.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
      (fun p => hBandU (capToCore_end_sub (capToCoreScale_end p)))
  have hBinj : Injective B := by
    intro p q h
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (capToCoreScale_inj
      (hFout_inj (capToCore_end_sub (capToCoreScale_end p))
        (capToCore_end_sub (capToCoreScale_end q)) h)))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := by infer_instance
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let b' : FramedDiskBoundary M K :=
    { map := B
      isEmbedding := (hBcont.isClosedEmbedding hBinj).isEmbedding
      disjoint_obstacle := S.toThickened.disjoint_K.mono_left (hB_E.trans hE_thick) }
  obtain ⟨Gglob,hGlobcd,hGlobev,hGlobeq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hW'o hW'sub hGcd
  have hGlob_bij (p : StandardHandle) :
      Bijective (fderiv ℝ (chartAt Euc4 (Gglob (handleToEuc4 p)) ∘ Gglob) (handleToEuc4 p)) := by
    have hev : (chartAt Euc4 (Gglob (handleToEuc4 p)) ∘ Gglob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (G (handleToEuc4 p)) ∘ G) := by
      rw [hGlobeq p]
      exact (hGlobev (handleToEuc4 p) ⟨p,mem_univ p,rfl⟩).mono fun y hy => congrArg _ hy
    rw [hev.fderiv_eq]
    exact hG'_bij _ (hW'sub ⟨p,mem_univ p,rfl⟩)
  have hGlob_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p,
      InjOn (fun q : StandardHandle => Gglob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (Gglob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ Gglob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hGlobcd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ Gglob) z₀)
      (LinearMap.ker_eq_bot.mpr (hGlob_bij p).1) (LinearMap.range_eq_top.mpr (hGlob_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ Gglob) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ Gglob)
    have hmem : z₀ ∈ ph.source := hstrict.mem_toOpenPartialHomeomorph_source
    refine ⟨handleToEuc4 ⁻¹' ph.source,isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hmem),fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hGlobRange (p : StandardHandle) : Gglob (handleToEuc4 p) ∈ V \ Z ∧
      Gglob (handleToEuc4 p) ∉ K := by
    rw [hGlobeq p]
    exact hG_range _ (hScale_norm p).1 (hScale_norm p).2
  have hGlobAvoid (p : StandardHandle) (hp : (p.1 : Euc2) ∈ OpenD2) :
      Gglob (handleToEuc4 p) ∉ S.toThickened.coreSurface ∧
      Gglob (handleToEuc4 p) ∉ E := by
    rw [hGlobeq p]
    have hn := capToCoreScale_norms (handleToEuc4 p)
    rw [euc4ToEuc2Prod_handleToEuc4] at hn
    exact hG_avoid _ (by rw [hn.1]; nlinarith [mem_ball_zero_iff.mp hp]) (hScale_norm p).2
  have hGlobB (p : attachingRegion) : Gglob (handleToEuc4 p.1) = B p := by
    rw [hGlobeq p.1]
    exact hGout _ (hW'sub ⟨p.1,mem_univ p.1,rfl⟩) (by rw [(capToCoreScale_end p).1]; norm_num)
  let disc' : CInfFramedDisc b' :=
    { framing := ⟨fun p => Gglob (handleToEuc4 p),hGlobcd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := hGlobB
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨p,rfl⟩ hp
        exact (hGlobRange p).2 hp
      locally_injective := hGlob_inj
      extMap := Gglob
      contMDiff_extMap := hGlobcd
      extMap_eq := fun _ => rfl }
  let C : SmoothCap4D b' :=
    { disc := disc'
      bij_fderiv := hGlob_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]
        rintro _ ⟨p,hp,rfl⟩ hb'
        exact (hGlobAvoid p hp).2 (hB_E hb') }
  refine ⟨b',C,fun _ => rfl,?_,?_,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact (hGlobRange p).1
  · rw [Set.disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ hc
    exact (hGlobAvoid p hp).1 hc
  · intro θ
    let p : attachingRegion := ⟨(boundaryS1ToD2 θ,⟨0,mem_closedBall_self zero_le_one⟩),θ.2⟩
    rw [C.disc.core_agrees_boundary θ]
    change F_out (capToCoreScale (handleToEuc4 p.1)) =
      basisCoreTransport S j side (θ,⟨0,by constructor <;> norm_num⟩)
    have he : affDisc4D 0 (3/4) (capToCoreScale (handleToEuc4 p.1)) =
        euc2ProdToEuc4 ((1-(0:ℝ)/4) • θ.1,0) := by
      simp [affDisc4D,capToCoreScale_pair,euc4ToEuc2Prod_handleToEuc4,p,boundaryS1ToD2,smul_smul] <;> norm_num
    change S.torusMap j (basisFramedTransport4D side
      (affDisc4D 0 (3/4) (capToCoreScale (handleToEuc4 p.1)))) = _
    rw [he]
    exact congrArg (S.torusMap j) (basisFramedTransport_at_core side
      (θ,⟨0,by constructor <;> norm_num⟩))
  · intro u hu
    let p : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
    change Gglob (handleToEuc4 p) = D.zeroSheetPush ((4/3 : ℝ) • u.1)
    rw [hGlobeq p]
    have hn := capToCoreScale_norms (handleToEuc4 p)
    rw [euc4ToEuc2Prod_handleToEuc4] at hn
    change F_glue (capToCoreScale (handleToEuc4 p)) = _
    rw [hGin _ (hW'sub ⟨p,mem_univ p,rfl⟩) (by rw [hn.1]; change (4/3:ℝ)*‖u.1‖ ≤ _; nlinarith)]
    apply congrArg D.disc.extMap
    apply (show Injective euc4ToEuc2Prod from
      (show LeftInverse euc2ProdToEuc4 euc4ToEuc2Prod from euc2ProdToEuc4_euc4ToEuc2Prod).injective)
    simp [capToCoreScale_pair,euc4ToEuc2Prod_handleToEuc4,p,SmoothCap4D.zeroSheetPush,zeroLocPush,
      euc4ToEuc2Prod_euc2ProdToEuc4]

end Ambient

#print axioms capToCoreOut_mem_core_imp_end
#print axioms SmoothCap4D.exists_capToParentCore

end Poincare4DModern.Core
