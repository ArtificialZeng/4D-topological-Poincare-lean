import Poincare4DModern.Core.BKKPR17_18CapToParentCore4D
import Poincare4DModern.Core.BKKPR17_18CapCleanCollarReparam4D

/-! The framed extension from an offset basis to the parent core
can preserve the original cap's entire finite self/cross packet,
by using a compact injective inner annulus in the seam glue. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology
open Poincare4DModern.DiffTop

def capRelativeScale (ρ : ℝ) (z : Euc4) : Euc4 := affDisc4D 0 (4/3) (scaleV4D ρ z)

private lemma capRelativeScale_pair (ρ : ℝ) (z : Euc4) :
    euc4ToEuc2Prod (capRelativeScale ρ z) =
      ((4/3 : ℝ) • (euc4ToEuc2Prod z).1,ρ • (euc4ToEuc2Prod z).2) := by
  simp [capRelativeScale,affDisc4D,scaleV4D,euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma capRelativeScale_norms {ρ : ℝ} (hρ : 0 < ρ) (z : Euc4) :
    ‖(euc4ToEuc2Prod (capRelativeScale ρ z)).1‖ = (4/3 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod (capRelativeScale ρ z)).2‖ = ρ * ‖(euc4ToEuc2Prod z).2‖ := by
  rw [capRelativeScale_pair]
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]

private lemma capRelativeScale_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (capRelativeScale ρ) :=
  (contDiff_affDisc4D 0 (4/3)).comp (contDiff_scaleV4D ρ)

private lemma capRelativeScale_inj {ρ : ℝ} (hρ : 0 < ρ) : Injective (capRelativeScale ρ) :=
  (show LeftInverse (affDisc4DInv 0 (4/3)) (affDisc4D 0 (4/3)) from
    affDisc4D_leftInv 0 (by norm_num)).injective.comp
    (show LeftInverse (scaleV4D ρ⁻¹) (scaleV4D ρ) from
      scaleV4D_leftInv hρ.ne').injective

private lemma capRelativeScale_bij {ρ : ℝ} (hρ : 0 < ρ) (z : Euc4) : Bijective (fderiv ℝ (capRelativeScale ρ) z) := by
  change Bijective (fderiv ℝ (affDisc4D 0 (4/3) ∘ scaleV4D ρ) z)
  rw [fderiv_comp z ((contDiff_affDisc4D 0 (4/3)).differentiable (by simp) _)
    ((contDiff_scaleV4D ρ).differentiable (by simp) _)]
  exact (affDisc4D_bijective_fderiv 0 (by norm_num) _).comp
    (scaleV4D_bijective_fderiv hρ.ne' _)

def capRelativeBand (ρ : ℝ) : Set Euc4 :=
  {z | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 4/3 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}

def capRelativeEnd (ρ : ℝ) : Set Euc4 :=
  {z | ‖(euc4ToEuc2Prod z).1‖ = 4/3 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}

private lemma capRelative_end_sub (ρ : ℝ) : capRelativeEnd ρ ⊆ capRelativeBand ρ := by
  intro z hz
  exact ⟨by rw [hz.1]; norm_num,hz.1.le,hz.2⟩

private lemma capRelative_band_sub {ρ : ℝ} (hρ : ρ ≤ 1/2) :
    capRelativeBand ρ ⊆ capToCoreBand := fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans hρ⟩

private lemma capRelativeScale_end {ρ : ℝ} (hρ : 0 < ρ) (p : attachingRegion) :
    capRelativeScale ρ (handleToEuc4 p.1) ∈ capRelativeEnd ρ := by
  have hn := capRelativeScale_norms hρ (handleToEuc4 p.1)
  rw [euc4ToEuc2Prod_handleToEuc4] at hn
  exact ⟨by rw [hn.1,mem_sphere_zero_iff_norm.mp p.2,mul_one],
    by rw [hn.2]; nlinarith [mem_closedBall_zero_iff.mp p.1.2.2]⟩

section Ambient
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- The actual extension has exactly the original crossings with A and
all self-crossing parameters correspond to the original using the
given smooth base reparametrization. A is allowed to intersect the
original cap, but is closed and misses the transport band. -/
theorem SmoothCap4D.exists_capToParentCore_preserving
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_cap : FramedDiskBoundary M K} (D : SmoothCap4D b_cap)
    (hboundary : ∀ p : attachingRegion, b_cap.map p =
      S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V Z A : Set M) (hVo : IsOpen V) (hZc : IsClosed Z) (hAc : IsClosed A) (hKc : IsClosed K)
    (hD : range D.disc.framing ⊆ V \ Z)
    (hBand : capToCoreOut S j side '' capToCoreBand ⊆ V \ Z)
    (hBA : Disjoint (capToCoreOut S j side '' capToCoreBand) A) :
    ∃ (φ : SmoothEucDiffeo 2) (ρ : ℝ) (b' : FramedDiskBoundary M K) (C : SmoothCap4D b'),
      0 < ρ ∧ ρ ≤ 1/2 ∧
      (∀ p : attachingRegion, b'.map p = capToCoreOut S j side (capRelativeScale ρ (handleToEuc4 p.1))) ∧
      range C.disc.framing ⊆ V \ Z ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.coreSurface ∧
      (∀ θ : BoundaryS1, C.disc.core (boundaryS1ToD2 θ) =
        basisCoreTransport S j side (θ,⟨0,by constructor <;> norm_num⟩)) ∧
      (∀ u : ClosedD2, ‖(u : Euc2)‖ ≤ 3/8 →
        C.disc.core u = D.zeroSheetPush (φ.toEquiv ((4/3 : ℝ) • u.1))) ∧
      (range C.disc.core ∩ A = range D.disc.core ∩ A) ∧
      (∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
        ‖(u : Euc2)‖ < 3/8 ∧ ‖(v : Euc2)‖ < 3/8 ∧
        φ.toEquiv ((4/3 : ℝ) • u.1) ∈ ClosedD2 ∧ φ.toEquiv ((4/3 : ℝ) • v.1) ∈ ClosedD2) ∧
      (∀ u : ClosedD2, C.disc.core u ∈ A →
        ‖(u : Euc2)‖ < 3/8 ∧ φ.toEquiv ((4/3 : ℝ) • u.1) ∈ ClosedD2) ∧
      ({u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
          D.zeroSheetPush u = D.zeroSheetPush v}.Finite →
        {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
          C.zeroSheetPush u = C.zeroSheetPush v}.Finite) ∧
      ({u : Euc2 | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ A}.Finite →
        {u : Euc2 | u ∈ ClosedD2 ∧ C.zeroSheetPush u ∈ A}.Finite) := by
  classical
  let F_out := capToCoreOut S j side
  have hSeamA (θ : BoundaryS1) : D.zeroSheetPush θ.1 ∉ A := by
    let p : attachingRegion := ⟨(boundaryS1ToD2 θ,⟨0,mem_closedBall_self zero_le_one⟩),θ.2⟩
    have hEq : D.zeroSheetPush θ.1 = F_out (handleToEuc4 p.1) := by
      change D.disc.extMap (handleToEuc4 p.1) = F_out (handleToEuc4 p.1)
      rw [D.disc.extMap_eq p.1,D.disc.agrees_boundary p,hboundary p]
      change _ = S.torusMap j (capExitModel4D side (handleToEuc4 p.1))
      rw [capExitModel4D_seam]
    rw [hEq]
    exact Set.disjoint_left.mp hBA ⟨handleToEuc4 p.1,by
      change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
      rw [euc4ToEuc2Prod_handleToEuc4]
      simp [p,boundaryS1ToD2,norm_eq_one_of_boundaryS1] <;> norm_num,rfl⟩
  obtain ⟨φ,ρ,hρ,hρ1,hFix,hLe,hLt,hFinInj,hNoSelf,hAvoidA⟩ := D.exists_glueReadyReparam A hAc hSeamA
  let L := capBaseReparam4D φ
  let F_in := D.disc.extMap ∘ L.toEquiv
  let Old := fun u : Euc2 => D.zeroSheetPush (φ.toEquiv u)
  have hOld (u : Euc2) : F_in (zeroLocPush u) = Old u := by
    change D.disc.extMap (L.toEquiv (zeroLocPush u)) = _
    rw [capBaseReparam4D_zero]
    rfl
  have hφD (u : Euc2) (hu : ‖u‖ ≤ 1) : φ.toEquiv u ∈ ClosedD2 :=
    mem_closedBall_zero_iff.mpr ((hLe u).mpr hu)
  have hφOpen (u : Euc2) (hu : ‖u‖ < 1) : φ.toEquiv u ∈ OpenD2 :=
    mem_ball_zero_iff.mpr ((hLt u).mpr hu)
  have hBandToOld : capRelativeBand ρ ⊆ capToCoreBand := capRelative_band_sub hρ1
  have hBand' : F_out '' capRelativeBand ρ ⊆ V \ Z := (image_mono hBandToOld).trans hBand
  have hBandA : Disjoint (F_out '' capRelativeBand ρ) A := hBA.mono_left (image_mono hBandToOld)
  have hThick {z : Euc4} (hz : z ∈ capRelativeBand ρ) :
      F_out z ∈ S.toThickened.thickening := capToCoreOut_mem_thickening S j side (hBandToOld hz)
  have hCoreEnd {z : Euc4} (hz : z ∈ capRelativeBand ρ)
      (hc : F_out z ∈ S.toThickened.coreSurface) : z ∈ capRelativeEnd ρ :=
    ⟨(capToCoreOut_mem_core_imp_end S j side (hBandToOld hz) hc).1,hz.2.2⟩
  let Uout := capExitModelDom ∩ (capExitModel4D side) ⁻¹' S.torusOpenDom j
  have hUout : IsOpen Uout :=
    (capExitModel4D_contDiffOn side).continuousOn.isOpen_inter_preimage capExitModelDom_open
      (S.isOpen_torusOpenDom j)
  have hBandU : capRelativeBand ρ ⊆ Uout := fun z hz =>
    ⟨capToCoreBand_subset_dom (hBandToOld hz),S.torus_subset_dom j (capToCoreBand_mem_torus side (hBandToOld hz))⟩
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
  have hFout_inj : InjOn F_out (capRelativeBand ρ) := fun z hz w hw h =>
    capExitModel4D_injOn side (capToCoreBand_subset_dom (hBandToOld hz)) (capToCoreBand_subset_dom (hBandToOld hw))
      (S.injOn_torus j (capToCoreBand_mem_torus side (hBandToOld hz)) (capToCoreBand_mem_torus side (hBandToOld hw)) h)
  have hAgree (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ = 1)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ) : F_in z = F_out z := by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr (hv.trans (hρ1.trans (by norm_num)))⟩),
      mem_sphere_zero_iff_norm.mpr hu⟩
    have hp : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hLz : L.toEquiv z = z := by
      apply (show Injective euc4ToEuc2Prod from
        (show LeftInverse euc2ProdToEuc4 euc4ToEuc2Prod from euc2ProdToEuc4_euc4ToEuc2Prod).injective)
      rw [capBaseReparam4D_pair,hFix _ hu]
    change D.disc.extMap (L.toEquiv z) = F_out z
    rw [hLz,← hp]
    change D.disc.extMap (handleToEuc4 p.1) = S.torusMap j (capExitModel4D side (handleToEuc4 p.1))
    rw [D.disc.extMap_eq p.1,D.disc.agrees_boundary p,hboundary p,capExitModel4D_seam]
  have hIn_range (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) : F_in z ∈ range D.disc.framing := by
    let p : StandardHandle := (⟨φ.toEquiv (euc4ToEuc2Prod z).1,hφD _ hu⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hv⟩)
    have hp : handleToEuc4 p = L.toEquiv z := rfl
    refine ⟨p,?_⟩
    rw [← D.disc.extMap_eq p,hp] <;> rfl
  have hIn_int (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ < 1)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) : F_in z ∈ D.disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    let p : StandardHandle := (⟨φ.toEquiv (euc4ToEuc2Prod z).1,hφD _ hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hv⟩)
    have hp : handleToEuc4 p = L.toEquiv z := rfl
    refine ⟨p,hφOpen _ hu,?_⟩
    rw [← D.disc.extMap_eq p,hp] <;> rfl
  let Deep := Old '' closedBall (0:Euc2) (1/2)
  have hOldcd : Continuous Old := D.disc.contMDiff_extMap.continuous.comp
    ((euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).comp φ.contDiff_toFun.continuous)
  have hDeepc : IsClosed Deep := ((isCompact_closedBall _ _).image hOldcd).isClosed
  have hDeepIn : Deep ⊆ D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨u,hu,rfl⟩
    rw [← hOld u]
    apply hIn_int
    · rw [zeroLocPush,euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp hu]
    · rw [zeroLocPush,euc4ToEuc2Prod_euc2ProdToEuc4,norm_zero]
      norm_num
  let E := F_out '' capRelativeEnd ρ
  have hEndc : IsCompact (capRelativeEnd ρ) := by
    have hEq : capRelativeEnd ρ = euc2ProdToEuc4 '' ((sphere (0:Euc2) (4/3)) ×ˢ (closedBall (0:Euc2) (ρ))) := by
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
    (hFout_cd.continuousOn.mono ((capRelative_end_sub ρ).trans hBandU))).isClosed
  let Vseam := (V \ Z) \ (K ∪ S.toThickened.coreSurface ∪ E ∪ A ∪ Deep)
  have hVseam : IsOpen Vseam :=
    (hVo.sdiff hZc).sdiff ((((hKc.union S.toThickened.isCompact_coreSurface.isClosed).union hEc).union hAc).union hDeepc)
  have hSeamV (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ = 1)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ) : F_out z ∈ Vseam := by
    have hz : z ∈ capRelativeBand ρ := ⟨hu.ge,by rw [hu]; norm_num,hv⟩
    refine ⟨hBand' ⟨z,hz,rfl⟩,?_⟩
    rintro ((((hK|hC)|hE)|hA)|hDeep)
    · exact Set.disjoint_left.mp S.toThickened.disjoint_K (hThick hz) hK
    · have he := hCoreEnd hz hC
      linarith [he.1]
    · obtain ⟨w,hw,he⟩ := hE
      have hzw := hFout_inj (capRelative_end_sub ρ hw) hz he
      have hr := hw.1
      rw [hzw,hu] at hr
      norm_num at hr
    · exact Set.disjoint_left.mp hBandA ⟨z,hz,rfl⟩ hA
    · exact Set.disjoint_left.mp hdisj (hDeepIn hDeep) (hThick hz)
  obtain ⟨U0,hU0,hU0sub,hU0bij⟩ := D.exists_open_bij_fderiv
  let Uin := L.toEquiv ⁻¹' U0
  have hUin : IsOpen Uin := hU0.preimage L.contDiff_toFun.continuous
  have hInU (z : Euc4) (hz : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1) : z ∈ Uin := by
    apply hU0sub
    rw [capBaseReparam4D_pair]
    exact ⟨(hLe _).mpr hz.1,hz.2⟩
  have hFin_cd : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F_in :=
    D.disc.contMDiff_extMap.comp L.contDiff_toFun.contMDiff
  have hFin_bij (z : Euc4) (hz : z ∈ Uin) :
      Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z) := by
    let c := chartAt Euc4 (F_in z)
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (F_in z) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hcd : ContDiffAt ℝ ∞ (c ∘ D.disc.extMap) (L.toEquiv z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp (L.toEquiv z) D.disc.contMDiff_extMap.contMDiffAt)
    change Bijective (fderiv ℝ ((c ∘ D.disc.extMap) ∘ L.toEquiv) z)
    rw [fderiv_comp z (hcd.differentiableAt (by simp)) (L.contDiff_toFun.differentiable (by simp) z)]
    exact (hU0bij _ hz).comp (L.bijective_fderiv z)
  let Kin : Set Euc4 := {z | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  have hKinc : IsCompact Kin := by
    have hEq : Kin = euc2ProdToEuc4 '' ((closedBall (0:Euc2) 1 \ ball (0:Euc2) (1/2)) ×ˢ closedBall (0:Euc2) ρ) := by
      ext z
      constructor
      · intro hz
        exact ⟨euc4ToEuc2Prod z,⟨⟨mem_closedBall_zero_iff.mpr hz.2.1,
          fun h => (not_lt_of_ge hz.1) (mem_ball_zero_iff.mp h)⟩,mem_closedBall_zero_iff.mpr hz.2.2⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨q,hq,rfl⟩
        change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨le_of_not_gt (fun h => hq.1.2 (mem_ball_zero_iff.mpr h)),
          mem_closedBall_zero_iff.mp hq.1.1,mem_closedBall_zero_iff.mp hq.2⟩
    rw [hEq]
    exact (((isCompact_closedBall _ _).diff isOpen_ball).prod (isCompact_closedBall _ _)).image
      euc2ProdToEuc4CLM.continuous
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 1/3 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} = capRelativeBand ρ := by
    ext z
    change (_ ∧ _ ≤ 1+1/3 ∧ _) ↔ (_ ∧ _ ≤ 4/3 ∧ _)
    rw [show (1:ℝ)+1/3 = 4/3 by norm_num]
  obtain ⟨δ,W,F_glue,hδ,hδ8,hWo,hDeepW,hSlabW,hGc,hGbij,hGin,hGout,hGseam,hGimage,hGinj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (K_in := Kin) (r_in := 1/2) (ε₀ := 1/3) (ρ := ρ)
      le_rfl (by norm_num) (by norm_num) hρ (hρ1.trans (by norm_num))
      hUout hUin hVseam hKinc
      (fun z hz => hInU z ⟨hz.2.1,hz.2.2.trans (hρ1.trans (by norm_num))⟩)
      (fun z hz => hz.2.1) (fun z hz => hz.2.2) Subset.rfl
      (by rw [hOut_sub]; exact hBandU)
      hFout_cd hFout_bij (by rw [hOut_sub]; exact hFout_inj) hFin_cd.contMDiffOn hFin_bij hFinInj hAgree
      (by
        rw [hOut_sub,Set.disjoint_left]
        rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
        exact Set.disjoint_left.mp hdisj
          (hIn_int z hz.2 (hz.1.2.2.trans (hρ1.trans (by norm_num))))
          (by rw [← he]; exact hThick hw))
      (by rintro _ ⟨z,hz,rfl⟩; exact hSeamV z hz.1 hz.2)
  have hGinj' : InjOn F_glue {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 4/3 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
    apply hGinj.mono
    intro z hz
    by_cases hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
    · exact Or.inl ⟨hz.1,hi,hz.2.2⟩
    · exact Or.inr ⟨le_of_not_ge hi,by linarith [hz.2.1],hz.2.2⟩
  let W' := capRelativeScale ρ ⁻¹' W
  let G := F_glue ∘ capRelativeScale ρ
  have hW'o : IsOpen W' := hWo.preimage (capRelativeScale_contDiff ρ).continuous
  have hZmem (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 4/3)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ) : z ∈ W := by
    by_cases hr : ‖(euc4ToEuc2Prod z).1‖ ≤ 1-δ
    · exact hDeepW z (hInU z ⟨by linarith,hv.trans (hρ1.trans (by norm_num))⟩) hr
    · apply hSlabW
      by_cases hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
      · exact Or.inl ⟨by linarith,hi,hv⟩
      · exact Or.inr ⟨le_of_not_ge hi,by linarith,hv⟩
  have hScale_norm (p : StandardHandle) :
      ‖(euc4ToEuc2Prod (capRelativeScale ρ (handleToEuc4 p))).1‖ ≤ 4/3 ∧
      ‖(euc4ToEuc2Prod (capRelativeScale ρ (handleToEuc4 p))).2‖ ≤ ρ := by
    have hn := capRelativeScale_norms hρ (handleToEuc4 p)
    rw [euc4ToEuc2Prod_handleToEuc4] at hn
    exact ⟨by rw [hn.1]; nlinarith [mem_closedBall_zero_iff.mp p.1.2],
      by rw [hn.2]; nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩
  have hW'sub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ W' := by
    rintro _ ⟨p,_,rfl⟩
    exact hZmem _ (hScale_norm p).1 (hScale_norm p).2
  have hGcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G W' :=
    hGc.comp (capRelativeScale_contDiff ρ).contMDiff.contMDiffOn (fun _ hz => hz)
  have hG'_bij (z : Euc4) (hz : z ∈ W') :
      Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z) := by
    let c := chartAt Euc4 (G z)
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (G z) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hcd : ContDiffAt ℝ ∞ (c ∘ F_glue) (capRelativeScale ρ z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp (capRelativeScale ρ z) (hGc.contMDiffAt (hWo.mem_nhds hz)))
    change Bijective (fderiv ℝ ((c ∘ F_glue) ∘ capRelativeScale ρ) z)
    rw [fderiv_comp z (hcd.differentiableAt (by simp)) ((capRelativeScale_contDiff ρ).differentiable (by simp) z)]
    exact (hGbij _ hz).comp (capRelativeScale_bij hρ z)
  have hE_thick : E ⊆ S.toThickened.thickening := by
    rintro _ ⟨z,hz,rfl⟩
    exact hThick (capRelative_end_sub ρ hz)
  have hG_range (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 4/3)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ) : F_glue z ∈ V \ Z ∧ F_glue z ∉ K := by
    by_cases hdeep : ‖(euc4ToEuc2Prod z).1‖ ≤ 1-δ
    · rw [hGin z (hZmem z hu hv) hdeep]
      have hm := hIn_range z (by linarith) (hv.trans (hρ1.trans (by norm_num)))
      exact ⟨hD hm,fun hk => Set.disjoint_left.mp D.disc.disjoint_K hm hk⟩
    by_cases hin : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
    · have hm := hGseam z (le_of_not_ge hdeep) hin hv
      exact ⟨hm.1,fun hk => hm.2 (Or.inl (Or.inl (Or.inl (Or.inl hk))))⟩
    · obtain ⟨w,hw,he⟩ := hGimage z (le_of_not_ge hin) (by linarith) hv
      rw [hOut_sub] at hw
      rw [← he]
      exact ⟨hBand' ⟨w,hw,rfl⟩,fun hk => Set.disjoint_left.mp S.toThickened.disjoint_K
        (hThick hw) hk⟩
  -- The endpoint is reached only on the new boundary. The actual parent
  -- core in the outer image is also confined to these endpoint points.
  have hG_avoid (z : Euc4) (hu : ‖(euc4ToEuc2Prod z).1‖ < 4/3)
      (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ) :
      F_glue z ∉ S.toThickened.coreSurface ∧ F_glue z ∉ E := by
    by_cases hd : ‖(euc4ToEuc2Prod z).1‖ ≤ 1-δ
    · rw [hGin z (hZmem z hu.le hv) hd]
      have hm := hIn_int z (by linarith) (hv.trans (hρ1.trans (by norm_num)))
      exact ⟨fun hc => Set.disjoint_left.mp hdisj hm (S.toThickened.coreSurface_subset hc),
        fun he => Set.disjoint_left.mp hdisj hm (hE_thick he)⟩
    by_cases hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
    · have hm := hGseam z (le_of_not_ge hd) hi hv
      exact ⟨fun hc => hm.2 (Or.inl (Or.inl (Or.inl (Or.inr hc)))),fun he => hm.2 (Or.inl (Or.inl (Or.inr he)))⟩
    · have hAvoidE : F_glue z ∉ E := by
        rintro ⟨w,hw,he⟩
        have hwW := hZmem w hw.1.le hw.2
        have he' : F_glue w = F_glue z := (hGout w hwW (by rw [hw.1]; norm_num)).trans he
        have hwz := hGinj' ⟨by rw [hw.1]; norm_num,hw.1.le,hw.2⟩
          ⟨by linarith,hu.le,hv⟩ he'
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
      exact hAvoidE ⟨w,hCoreEnd hw hc',he⟩
  let B : attachingRegion → M := fun p => F_out (capRelativeScale ρ (handleToEuc4 p.1))
  have hB_E : range B ⊆ E := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,capRelativeScale_end hρ p,rfl⟩
  have hBcont : Continuous B :=
    hFout_cd.continuousOn.comp_continuous
      ((capRelativeScale_contDiff ρ).continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
      (fun p => hBandU ((capRelative_end_sub ρ) (capRelativeScale_end hρ p)))
  have hBinj : Injective B := by
    intro p q h
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (capRelativeScale_inj hρ
      (hFout_inj ((capRelative_end_sub ρ) (capRelativeScale_end hρ p))
        ((capRelative_end_sub ρ) (capRelativeScale_end hρ q)) h)))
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
      hcd.hasStrictFDerivAt (by simp)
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
    have hn := capRelativeScale_norms hρ (handleToEuc4 p)
    rw [euc4ToEuc2Prod_handleToEuc4] at hn
    exact hG_avoid _ (by rw [hn.1]; nlinarith [mem_ball_zero_iff.mp hp]) (hScale_norm p).2
  have hGlobB (p : attachingRegion) : Gglob (handleToEuc4 p.1) = B p := by
    rw [hGlobeq p.1]
    exact hGout _ (hW'sub ⟨p.1,mem_univ p.1,rfl⟩) (by rw [(capRelativeScale_end hρ p).1]; norm_num)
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
  let J := fun u : Euc2 => F_glue (zeroLocPush u)
  have hAxis (u : Euc2) : euc4ToEuc2Prod (zeroLocPush u) = (u,0) :=
    euc4ToEuc2Prod_euc2ProdToEuc4 _
  have hJ_old (u : Euc2) (hu : ‖u‖ ≤ 1-δ) : J u = Old u := by
    change F_glue (zeroLocPush u) = Old u
    rw [hGin _ (hZmem _ (by rw [hAxis]; linarith)
      (by rw [hAxis,norm_zero]; exact hρ.le)) (by rwa [hAxis]),hOld]
  have hJ_deep (u : Euc2) (hu : ‖u‖ ≤ 1/2) : J u = Old u :=
    hJ_old u (by linarith)
  have hJ_seam (u : Euc2) (hu : 1-δ ≤ ‖u‖) (hu1 : ‖u‖ ≤ 1) :
      J u ∈ Vseam :=
    hGseam _ (by rwa [hAxis]) (by rwa [hAxis]) (by rw [hAxis,norm_zero]; exact hρ.le)
  have hJ_outer (u : Euc2) (hu : 1 ≤ ‖u‖) (hu4 : ‖u‖ ≤ 4/3) :
      J u ∈ F_out '' capRelativeBand ρ := by
    rw [← hOut_sub]
    exact hGimage _ (by rwa [hAxis]) (by rw [hAxis]; linarith) (by rw [hAxis,norm_zero]; exact hρ.le)
  have hJ_deepMem (u : Euc2) (hu : ‖u‖ ≤ 1/2) : J u ∈ Deep := by
    rw [hJ_deep u hu]
    exact ⟨u,mem_closedBall_zero_iff.mpr hu,rfl⟩
  have hJ_avoidA (u : Euc2) (hu : ‖u‖ ≤ 4/3) (hu0 : 1/2 ≤ ‖u‖) : J u ∉ A := by
    by_cases hd : ‖u‖ ≤ 1-δ
    · rw [hJ_old u hd]
      exact hAvoidA u (mem_closedBall_zero_iff.mpr (by linarith)) hu0
    by_cases hi : ‖u‖ ≤ 1
    · have hm := hJ_seam u (le_of_not_ge hd) hi
      intro h
      exact hm.2 (Or.inl (Or.inr h))
    · exact Set.disjoint_left.mp hBandA (hJ_outer u (le_of_not_ge hi) hu)
  have hJ_outer_inj (u v : Euc2) (hu : ‖u‖ ≤ 4/3) (hv : ‖v‖ ≤ 4/3)
      (hu0 : 1/2 ≤ ‖u‖) (hv0 : 1/2 ≤ ‖v‖) (he : J u = J v) : u = v := by
    have hu' : zeroLocPush u ∈ {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 4/3 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
      change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
      rw [hAxis,norm_zero]
      exact ⟨hu0,hu,hρ.le⟩
    have hv' : zeroLocPush v ∈ {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 4/3 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
      change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
      rw [hAxis,norm_zero]
      exact ⟨hv0,hv,hρ.le⟩
    have h := hGinj' hu' hv' he
    simpa only [hAxis] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h
  have hJ_unique (u v : Euc2) (hu : ‖u‖ ≤ 4/3) (hv : ‖v‖ ≤ 4/3)
      (hu0 : 1/2 ≤ ‖u‖) (he : J u = J v) : v = u := by
    by_cases hv0 : 1/2 ≤ ‖v‖
    · exact (hJ_outer_inj u v hu hv hu0 hv0 he).symm
    have hvdeep := hJ_deepMem v (le_of_lt (lt_of_not_ge hv0))
    by_cases hud : ‖u‖ ≤ 1-δ
    · rw [hJ_old u hud,hJ_deep v (le_of_lt (lt_of_not_ge hv0))] at he
      exact hNoSelf u (mem_closedBall_zero_iff.mpr (by linarith)) hu0 v
        (mem_closedBall_zero_iff.mpr (by linarith [lt_of_not_ge hv0])) he
    by_cases hui : ‖u‖ ≤ 1
    · have h := hJ_seam u (le_of_not_ge hud) hui
      exact False.elim (h.2 (Or.inr (by rw [he]; exact hvdeep)))
    · obtain ⟨w,hw,hew⟩ := hJ_outer u (le_of_not_ge hui) hu
      have h := hThick hw
      rw [hew,he] at h
      exact False.elim (Set.disjoint_left.mp hdisj (hDeepIn hvdeep) h)
  have hC_J (u : ClosedD2) : C.disc.core u = J ((4/3 : ℝ) • u.1) := by
    let p : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
    change Gglob (handleToEuc4 p) = _
    rw [hGlobeq p]
    apply congrArg F_glue
    apply (show Injective euc4ToEuc2Prod from
      (show LeftInverse euc2ProdToEuc4 euc4ToEuc2Prod from euc2ProdToEuc4_euc4ToEuc2Prod).injective)
    simp [capRelativeScale_pair,euc4ToEuc2Prod_handleToEuc4,p,hAxis]
  have hScale4 (u : Euc2) : ‖(4/3 : ℝ) • u‖ = (4/3 : ℝ) * ‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  have hJ_param (u : ClosedD2) : ‖(4/3 : ℝ) • u.1‖ ≤ 4/3 := by
    rw [hScale4]; nlinarith [mem_closedBall_zero_iff.mp u.2]
  have hC_deep (u : ClosedD2) (hu : ‖(u : Euc2)‖ ≤ 3/8) :
      C.disc.core u = D.zeroSheetPush (φ.toEquiv ((4/3 : ℝ) • u.1)) := by
    rw [hC_J,hJ_deep _ (by rw [hScale4]; linarith)]
    rfl
  have hC_cross (u : ClosedD2) (h : C.disc.core u ∈ A) :
      ‖(u : Euc2)‖ < 3/8 ∧ φ.toEquiv ((4/3 : ℝ) • u.1) ∈ ClosedD2 := by
    rw [hC_J] at h
    have hu : ‖(4/3 : ℝ) • u.1‖ < 1/2 :=
      lt_of_not_ge (fun hn => hJ_avoidA _ (hJ_param u) hn h)
    exact ⟨by rw [hScale4] at hu; linarith,hφD _ (by linarith)⟩
  have hScale_inj : Injective (fun u : Euc2 => (4/3 : ℝ) • u) := by
    intro u v he
    have h := congrArg (fun w : Euc2 => (3/4 : ℝ) • w) he
    simpa [smul_smul,show (3/4:ℝ)*(4/3)=1 by norm_num] using h
  have hC_self (u v : ClosedD2) (hne : u ≠ v) (he : C.disc.core u = C.disc.core v) :
      ‖(u : Euc2)‖ < 3/8 ∧ ‖(v : Euc2)‖ < 3/8 ∧
      φ.toEquiv ((4/3 : ℝ) • u.1) ∈ ClosedD2 ∧ φ.toEquiv ((4/3 : ℝ) • v.1) ∈ ClosedD2 := by
    rw [hC_J,hC_J] at he
    have hu : ‖(4/3 : ℝ) • u.1‖ < 1/2 := lt_of_not_ge fun hn =>
      hne (Subtype.ext (hScale_inj ((hJ_unique _ _ (hJ_param u) (hJ_param v) hn he).symm)))
    have hv : ‖(4/3 : ℝ) • v.1‖ < 1/2 := lt_of_not_ge fun hn =>
      hne (Subtype.ext (hScale_inj (hJ_unique _ _ (hJ_param v) (hJ_param u) hn he.symm)))
    exact ⟨by rw [hScale4] at hu; linarith,by rw [hScale4] at hv; linarith,
      hφD _ (by linarith),hφD _ (by linarith)⟩
  refine ⟨φ,ρ,b',C,hρ,hρ1,fun _ => rfl,?_,?_,?_,hC_deep,?_,hC_self,hC_cross,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact (hGlobRange p).1
  · rw [Set.disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ hc
    exact (hGlobAvoid p hp).1 hc
  · intro θ
    let p : attachingRegion := ⟨(boundaryS1ToD2 θ,⟨0,mem_closedBall_self zero_le_one⟩),θ.2⟩
    rw [C.disc.core_agrees_boundary θ]
    change F_out (capRelativeScale ρ (handleToEuc4 p.1)) =
      basisCoreTransport S j side (θ,⟨0,by constructor <;> norm_num⟩)
    have he : affDisc4D 0 (3/4) (capRelativeScale ρ (handleToEuc4 p.1)) =
        euc2ProdToEuc4 ((1-(0:ℝ)/4) • θ.1,0) := by
      simp [affDisc4D,capRelativeScale_pair,euc4ToEuc2Prod_handleToEuc4,p,boundaryS1ToD2,smul_smul] <;> norm_num
    change S.torusMap j (basisFramedTransport4D side
      (affDisc4D 0 (3/4) (capRelativeScale ρ (handleToEuc4 p.1)))) = _
    rw [he]
    exact congrArg (S.torusMap j) (basisFramedTransport_at_core side
      (θ,⟨0,by constructor <;> norm_num⟩))
  · ext y
    constructor
    · rintro ⟨⟨u,rfl⟩,hu⟩
      obtain ⟨hr,hparam⟩ := hC_cross u hu
      let v : ClosedD2 := ⟨φ.toEquiv ((4/3 : ℝ) • u.1),hparam⟩
      exact ⟨⟨v,(D.zeroSheetPush_eq_core v).symm.trans (hC_deep u hr.le).symm⟩,hu⟩
    · rintro ⟨⟨v,rfl⟩,hv⟩
      let t := φ.toEquiv.symm v.1
      have htφ : φ.toEquiv t = v.1 := φ.toEquiv.apply_symm_apply v.1
      have ht : ‖t‖ ≤ 1 := (hLe t).mp (by rw [htφ]; exact mem_closedBall_zero_iff.mp v.2)
      have hd : ‖t‖ < 1/2 := lt_of_not_ge fun hn =>
        hAvoidA t (mem_closedBall_zero_iff.mpr ht) hn (by
          rw [htφ,D.zeroSheetPush_eq_core v]; exact hv)
      have hq : ‖(3/4 : ℝ) • t‖ < 3/8 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]; linarith
      let u : ClosedD2 := ⟨(3/4 : ℝ) • t,mem_closedBall_zero_iff.mpr (by linarith)⟩
      have he : (4/3 : ℝ) • u.1 = t := by
        change (4/3 : ℝ) • ((3/4 : ℝ) • t) = t
        rw [smul_smul,show (4/3 : ℝ)*(3/4)=1 by norm_num,one_smul]
      exact ⟨⟨u,by rw [hC_deep u hq.le,he,htφ,D.zeroSheetPush_eq_core v]⟩,hv⟩
  · intro hSelf
    let pmap := fun u : Euc2 => φ.toEquiv ((4/3 : ℝ) • u)
    have hPinj : Injective pmap := φ.toEquiv.injective.comp hScale_inj
    refine (hSelf.preimage hPinj.injOn).subset ?_
    rintro u ⟨hu,v,hv,hne,he⟩
    let u' : ClosedD2 := ⟨u,hu⟩
    let v' : ClosedD2 := ⟨v,hv⟩
    have he' : C.disc.core u' = C.disc.core v' := by
      rw [← C.zeroSheetPush_eq_core u',← C.zeroSheetPush_eq_core v']
      exact he
    obtain ⟨hu0,hv0,huD,hvD⟩ := hC_self u' v' (fun h => hne (congrArg Subtype.val h).symm) he'
    rw [hC_deep u' hu0.le,hC_deep v' hv0.le] at he'
    exact ⟨huD,pmap v,hvD,fun h => hne (hPinj h),he'⟩
  · intro hCross
    let pmap := fun u : Euc2 => φ.toEquiv ((4/3 : ℝ) • u)
    have hPinj : Injective pmap := φ.toEquiv.injective.comp hScale_inj
    refine (hCross.preimage hPinj.injOn).subset ?_
    rintro u ⟨hu,hA⟩
    let u' : ClosedD2 := ⟨u,hu⟩
    have hA' : C.disc.core u' ∈ A := by rw [← C.zeroSheetPush_eq_core u']; exact hA
    obtain ⟨hu0,huD⟩ := hC_cross u' hA'
    rw [hC_deep u' hu0.le] at hA'
    exact ⟨huD,hA'⟩

end Ambient

#print axioms SmoothCap4D.exists_capToParentCore_preserving

end Poincare4DModern.Core
