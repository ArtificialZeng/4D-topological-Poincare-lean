import A9ZCollarTorusUnique

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped ContDiff Manifold

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Transversality and `TransverseSingle` of the torus–core meeting -/

private def unscaleCLM : FourSpace →L[ℝ] FourSpace :=
  ((8 : ℝ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod ((16 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℂ)

def collarCore_transverseSingle (C : OrientedCharts FourSpace (Handle Q))
    (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular) :
    TransverseSingle (joinedTorusImmersion S C hC hcover a) (P.collarCoreImmersion C hC hcover) := by
  let h := P.torus_contact_params
  set uStar := h.choose
  set τStar := h.choose_spec.choose
  have huStar : uStar ∈ Ioo (0 : ℝ) (7 / 8) := h.choose_spec.choose_spec.1
  have hτStar : τStar ∈ Ioo (5 / 16 : ℝ) (1 / 2 - 1 / 256) := h.choose_spec.choose_spec.2.1
  have hR1s : localArcR1 P.b P.r P.D₀ uStar τStar = Row34R3.witnessedRadius * normalRadius := h.choose_spec.choose_spec.2.2.1
  have hR2s : localArcR2 P.b P.r P.D₀ uStar τStar = ThreeStageMeridian.faceRadius := h.choose_spec.choose_spec.2.2.2
  have hu1 : uStar < 1 := huStar.2.trans (by norm_num)
  have hτ0 : 0 ≤ τStar := by linarith [hτStar.1]
  have hτh : τStar ≤ 1 / 2 := by linarith [hτStar.2]
  have hτlo_c : P.η_cone / 2 < τStar := by linarith [hτStar.1, P.η_cone_le]
  have hτhi_c : τStar < 1 / 2 - P.η_cone / 2 := by linarith [hτStar.2, P.η_cone_le]
  let θStar := localTheta P.b (collarDepthProf P.r P.D₀ uStar) τStar
  let pStar : S1 × S1 := (Circle.exp θStar, Circle.exp θStar)
  let zStar : Plane := polarCoreSource P.r 0 (2 * Real.pi) (uStar, τStar)
  let B : Plane →L[ℝ] (ℝ × ℝ) := Complex.reCLM.prod Complex.imCLM
  have hB_bij : Function.Bijective B :=
    ⟨fun _ _ e => Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e), fun ⟨x, y⟩ => ⟨⟨x, y⟩, rfl⟩⟩
  let yStar : Plane := ⟨uStar, τStar⟩
  let A : Plane → Plane := polarCoreSource P.r 0 (2 * Real.pi) ∘ B
  have hA_y : A yStar = zStar := rfl
  have hpol_reg := polarCoreSource_regular P.r 0 (2 * Real.pi) P.r_pos (by positivity) (uStar, τStar) huStar.1
  have hA_reg : DifferentiableAt ℝ A yStar ∧ Function.Surjective (fderiv ℝ A yStar) := by
    have hd : HasFDerivAt A ((fderiv ℝ (polarCoreSource P.r 0 (2 * Real.pi)) (uStar, τStar)).comp B) yStar :=
      (hpol_reg.1.differentiableAt (by simp)).hasFDerivAt.comp yStar B.hasFDerivAt
    exact ⟨hd.differentiableAt, hd.fderiv.symm ▸ hpol_reg.2.2.comp hB_bij.2⟩
  have hloc_read : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∈ Ioo (P.η_cone / 2) (1 / 2 - P.η_cone / 2) →
      ∃ hcr : localArcCoreMap P.b P.r P.D₀ p ∈ ClosedCoreCross,
        (P.collarCore (polarCoreSource P.r 0 (2 * Real.pi) p)).val = rawCoreStage a ⟨localArcCoreMap P.b P.r P.D₀ p, hcr⟩ := by
    intro p hp1 hp2
    obtain ⟨hnorm, hpeq⟩ := P.polar_norm_phase hp1.1
    have hrle : P.r ≤ ‖polarCoreSource P.r 0 (2 * Real.pi) p‖ := by rw [hnorm]; exact (le_div_iff₀ hp1.1).mpr (by nlinarith [P.r_pos, hp1.2])
    have hτI : p.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp2.1, P.η_cone_pos], by linarith [hp2.2, P.η_cone_pos]⟩
    have hloc_eq : localArcScaled P.b (P.s1Param 1 p.1 p.2) (P.s2Param 1 p.1 p.2) (P.dParam 1 p.1) p.2 = localArcCoreMap P.b P.r P.D₀ p := by
      unfold localArcCoreMap s1Param s2Param sParam dParam s1Prof s2Prof; simp
    refine ⟨hloc_eq ▸ P.local_cross_mem zero_le_one le_rfl hp1.1.le hp1.2.le ⟨hτI.1, by linarith [hp2.2, P.η_cone_pos]⟩, ?_⟩
    rw [P.collarCore_eq_cylRaw hrle ⟨p.2, hτI⟩ (by rw [hnorm]; exact hpeq)]
    have huI : (⟨P.r / ‖polarCoreSource P.r 0 (2 * Real.pi) p‖, div_nonneg P.r_pos.le (P.r_pos.trans_le hrle).le, (div_le_one (P.r_pos.trans_le hrle)).mpr hrle⟩ : unitInterval) = ⟨p.1, hp1.1.le, hp1.2.le⟩ :=
      Subtype.ext (by dsimp only; rw [hnorm]; field_simp [P.r_pos.ne', hp1.1.ne'])
    rw [huI, P.collarCylRaw_eq_local 1 ⟨p.1, hp1.1.le, hp1.2.le⟩ ⟨p.2, hτI⟩ hp2.1.le hp2.2.le]
    unfold localPiece rawCoreStage
    change blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2 ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm _)) =
      blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2 ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm _))
    congr 3; exact Subtype.ext (by change localArcScaled P.b (P.s1Param 1 p.1 p.2) (P.s2Param 1 p.1 p.2) (P.dParam 1 p.1) p.2 = _; exact hloc_eq)
  have hmeet : joinedTorus a pStar = P.collarCore zStar := by
    apply Subtype.ext
    obtain ⟨v, hv, hv1, hv2⟩ := inwardTorus_raw_read a Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds pStar
    have hv_eq : v.val = ((Row34R3.witnessedRadius * normalRadius) • (pStar.1 : ℂ), ThreeStageMeridian.faceRadius • (pStar.2 : ℂ)) := by
      have h1 := inwardTorus_raw_coordinates a Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds pStar
      have hstrict : unscaleGenerator v.val ∈ strictStrip := unscaleGenerator_strict v.val
        (by rw [hv1]; norm_num [Row34R3.witnessedRadius, normalRadius])
        (by rw [hv2]; norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius])
        (norm_pos_iff.mp (by rw [hv1]; norm_num [Row34R3.witnessedRadius, normalRadius]))
        (norm_pos_iff.mp (by rw [hv2]; norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]))
      rw [hv, rawCoreStage_strict a v hstrict, coreRawRead_native, stripScaling_unscaleGenerator] at h1; exact h1
    obtain ⟨hcr, hcor⟩ := hloc_read (uStar, τStar) ⟨huStar.1, hu1⟩ ⟨hτlo_c, hτhi_c⟩
    rw [hv, hcor]; congr 1; apply Subtype.ext; rw [hv_eq]
    unfold localArcCoreMap localArcScaled; exact Prod.ext (by rw [← hR1s]; rfl) (by rw [← hR2s]; rfl)
  -- Now prove `TransverseAt` at `(pStar, zStar)` via native radial determinant + compatible atlas transfer!
  let T := joinedTorus a
  let xStar := inwardTorusSource.chart pStar pStar
  let uVal := (T pStar).val
  let e := strictNativeChart a
  let F := sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) inwardTorusSource T pStar (T pStar)
  let G := fun w : Plane => C.chart uVal.val (P.collarCore w).val.val
  let F₀ : Plane → FourSpace := fun v => coreRawRead a (T ((inwardTorusSource.chart pStar).symm v)).val
  let G₀ : Plane → FourSpace := fun v => coreRawRead a (P.collarCore (A v)).val
  have hF₀_reg : DifferentiableAt ℝ F₀ xStar ∧ Function.Injective (fderiv ℝ F₀ xStar) := by
    let A₀ := complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 (nativePortAtlas a)
    let Z := sheetCoordinates A₀ inwardTorusSource T pStar (T pStar)
    let I := actualInwardTorusImmersion Q a a Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds
    have htgt := Row34R3.inwardTorus_in_nativeChart Q a Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds pStar
    have he : F₀ = stripScaling ∘ Z := funext fun v => by
      change stripScaling (e.symm (T _).val.val) = stripScaling ((nativePortAtlas a).chart (T pStar).val.val (T _).val.val)
      rw [nativePortAtlas_chart a htgt]
    have hd : DifferentiableAt ℝ Z xStar := (I.smooth pStar (mem_univ pStar)).differentiableAt (by simp)
    rw [he]; refine ⟨stripScaling.differentiableAt.comp xStar hd, ?_⟩
    rw [(stripScaling.hasFDerivAt.comp xStar hd.hasFDerivAt).fderiv]
    exact stripScaling_inj5.comp (I.rank_two pStar (mem_univ pStar))
  have hloc_cd := localArcCoreMap_contDiffAt P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) (τ := τStar) huStar.1 hu1
  have hnorm_s := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) huStar.1.le hu1.le hτ0 hτh
  have hstrict0 : unscaleGenerator (localArcCoreMap P.b P.r P.D₀ (uStar, τStar)) ∈ strictStrip :=
    unscaleGenerator_strict _
      (by rw [hnorm_s.1, hR1s]; norm_num [Row34R3.witnessedRadius, normalRadius])
      (by rw [hnorm_s.2, hR2s]; norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius])
      (norm_pos_iff.mp (by rw [hnorm_s.1, hR1s]; norm_num [Row34R3.witnessedRadius, normalRadius]))
      (norm_pos_iff.mp (by rw [hnorm_s.2, hR2s]; norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]))
  have hcore_strict_germ : ∀ᶠ v in 𝓝 yStar,
      ∃ hs : unscaleGenerator (localArcCoreMap P.b P.r P.D₀ (B v)) ∈ strictStrip,
        (P.collarCore (A v)).val = strictStageRead a ⟨_, hs⟩ := by
    have hcont : ContinuousAt (fun v : Plane => unscaleGenerator (localArcCoreMap P.b P.r P.D₀ (B v))) yStar := by
      have h1 : ContinuousAt (localArcCoreMap P.b P.r P.D₀ ∘ B) yStar :=
        hloc_cd.continuousAt.comp (f := B) B.continuous.continuousAt
      exact unscaleCLM.continuous.continuousAt.comp (f := localArcCoreMap P.b P.r P.D₀ ∘ B) h1
    have hbox_nhds : ∀ᶠ v : Plane in 𝓝 yStar, B v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (P.η_cone / 2) (1 / 2 - P.η_cone / 2) :=
      B.continuous.continuousAt.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨huStar.1, hu1⟩, ⟨hτlo_c, hτhi_c⟩⟩)
    filter_upwards [hbox_nhds, hcont.preimage_mem_nhds (strictStrip_open.mem_nhds hstrict0)] with v ⟨hp1, hp2⟩ hst
    obtain ⟨hcr, hcor⟩ := hloc_read (B v) hp1 hp2
    exact ⟨hst, hcor.trans (rawCoreStage_strict a ⟨localArcCoreMap P.b P.r P.D₀ (B v), hcr⟩ hst)⟩
  have hG₀_germ : G₀ =ᶠ[𝓝 yStar] localArcCoreMap P.b P.r P.D₀ ∘ B := by
    filter_upwards [hcore_strict_germ] with v ⟨hs, hev⟩
    dsimp [G₀]; rw [hev, coreRawRead_native]; exact stripScaling_unscaleGenerator _
  have hG₀_diff : DifferentiableAt ℝ G₀ yStar :=
    ((hloc_cd.differentiableAt (by simp)).comp yStar B.differentiableAt).congr_of_eventuallyEq hG₀_germ
  have hp_inv := (inwardTorusSource.chart pStar).left_inv (inwardTorusSource.mem_source pStar (mem_univ pStar))
  have hF₀x : F₀ xStar = coreRawRead a (T pStar).val := by
    dsimp [F₀]; rw [show (inwardTorusSource.chart pStar).symm xStar = pStar from hp_inv]
  have h0_eq : F₀ xStar = G₀ yStar := hF₀x.trans (congrArg (fun v : Complement Q => coreRawRead a v.val) hmeet)
  have hNative_det : LinearMap.det ((fderiv ℝ F₀ xStar).coprod (fderiv ℝ G₀ yStar)).toLinearMap ≠ 0 := by
    let H : FourSpace → ℝ × ℝ := fun v => (‖v.1‖, ‖v.2‖)
    have hF₀_val : F₀ xStar = ((Row34R3.witnessedRadius * normalRadius) • (pStar.1 : ℂ), ThreeStageMeridian.faceRadius • (pStar.2 : ℂ)) :=
      hF₀x.trans (inwardTorus_raw_coordinates a Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds pStar)
    have hH : DifferentiableAt ℝ H (F₀ xStar) :=
      (differentiableAt_fst.norm ℝ (by rw [hF₀_val]; exact smul_ne_zero (by norm_num [Row34R3.witnessedRadius, normalRadius]) (Circle.coe_ne_zero _))).prodMk
        (differentiableAt_snd.norm ℝ (by rw [hF₀_val]; exact smul_ne_zero (by norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]) (Circle.coe_ne_zero _)))
    have hFconst : H ∘ F₀ = fun _ => (Row34R3.witnessedRadius * normalRadius, ThreeStageMeridian.faceRadius) := funext fun w => by
      let t := (inwardTorusSource.chart pStar).symm w
      change H (coreRawRead a (T t).val) = _
      rw [inwardTorus_raw_coordinates a Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds t]
      dsimp only [H]
      rw [norm_smul, norm_smul,
        Real.norm_of_nonneg (by norm_num [Row34R3.witnessedRadius, normalRadius]),
        Real.norm_of_nonneg (by norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]),
        mem_sphere_zero_iff_norm.mp t.1.property, mem_sphere_zero_iff_norm.mp t.2.property, mul_one, mul_one]
    have hF₀_zero : fderiv ℝ (H ∘ F₀) xStar = 0 := by
      rw [hFconst]; exact congrFun (fderiv_const (𝕜 := ℝ) (E := Plane) _) xStar
    have hG₀_radii : H ∘ G₀ =ᶠ[𝓝 yStar] (fun p : ℝ × ℝ => (localArcR1 P.b P.r P.D₀ p.1 p.2, localArcR2 P.b P.r P.D₀ p.1 p.2)) ∘ B := by
      have hbox_nhds : ∀ᶠ v : Plane in 𝓝 yStar, B v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (1 / 2) :=
        B.continuous.continuousAt.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
          ⟨⟨huStar.1, hu1⟩, ⟨by change 0 < τStar; linarith [hτStar.1], by change τStar < 1 / 2; linarith [hτStar.2]⟩⟩)
      filter_upwards [hG₀_germ, hbox_nhds] with v hv ⟨hp1, hp2⟩
      change H (G₀ v) = _; rw [hv]
      have hns := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) hp1.1.le hp1.2.le hp2.1.le hp2.2.le
      exact Prod.ext hns.1 hns.2
    obtain ⟨hRcd, hRinj⟩ := localArcRadii_rank P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) huStar.1 hu1 hτ0 hτh
    have hG₀_inj : Function.Injective (fderiv ℝ (H ∘ G₀) yStar) := by
      rw [hG₀_radii.fderiv_eq, ((hRcd.differentiableAt (by simp)).hasFDerivAt.comp yStar B.hasFDerivAt).fderiv]
      exact hRinj.comp hB_bij.1
    exact coprod_det_of_radial_read F₀ G₀ H xStar yStar h0_eq hF₀_reg.1 hG₀_diff hH hF₀_reg.2 hF₀_zero hG₀_inj
  refine ⟨pStar, zStar, ⟨mem_univ _, mem_univ _, hmeet, ?_⟩,
    fun q w => ⟨fun he => P.collarCore_torus_unique he hmeet, fun ⟨hq, hw⟩ => hq.symm ▸ hw.symm ▸ hmeet⟩⟩
  -- Transfer native determinant to compatible root atlas `C`
  change LinearMap.det ((fderiv ℝ F xStar).coprod (fderiv ℝ G zStar)).toLinearMap ≠ 0
  have hu_tgt : uVal.val ∈ e.target := Row34R3.inwardTorus_in_nativeChart Q a _ _ pStar
  let w : strictStrip := ⟨e.symm uVal.val, strictNativeChart_source a ▸ e.map_target hu_tgt⟩
  have hw : strictNative a w = uVal.val := (strictNativeChart_apply a w).symm.trans (e.right_inv hu_tgt)
  let H₀ := C.chart uVal.val ∘ e
  let H := H₀ ∘ unscaleGenerator
  have hW : strictNative a w ∈ C.regular := hw ▸ hcover uVal (inwardTorus_off_boundary S a _ _ pStar)
  have hH₀ : DifferentiableAt ℝ H₀ w.val ∧ Function.Bijective (fderiv ℝ H₀ w.val) := by
    simpa only [hw] using normalize_to_compatible_rank S C hC a w hW
  have hscale : ∀ v : FourSpace, unscaleGenerator (stripScaling v) = v := fun v => stripScaling_inj5 (stripScaling_unscaleGenerator (stripScaling v))
  have hroot : F₀ xStar = stripScaling w.val := hF₀x
  have hc : unscaleGenerator (F₀ xStar) = w.val := hroot ▸ hscale w.val
  have hH' : HasFDerivAt H ((fderiv ℝ H₀ w.val).comp unscaleCLM) (F₀ xStar) := by
    have h₁ : HasFDerivAt H₀ (fderiv ℝ H₀ w.val) (unscaleGenerator (F₀ xStar)) := hc.symm ▸ hH₀.1.hasFDerivAt
    exact h₁.comp _ unscaleCLM.hasFDerivAt
  have hH_inj : Function.Injective (fderiv ℝ H (F₀ xStar)) := by
    rw [hH'.fderiv]; exact hH₀.2.1.comp fun v t he => by
      change unscaleGenerator v = unscaleGenerator t at he
      simpa only [stripScaling_unscaleGenerator] using congrArg stripScaling he
  have hread : ∀ v : Handle Q, v ∈ e.target → H (stripScaling (e.symm v)) = C.chart uVal.val v := fun v hv => by
    change C.chart uVal.val (e (unscaleGenerator (stripScaling (e.symm v)))) = _; rw [hscale, e.right_inv hv]
  have hF_eq : F = H ∘ F₀ := funext fun v => (hread _ (Row34R3.inwardTorus_in_nativeChart Q a _ _ ((inwardTorusSource.chart pStar).symm v))).symm
  have hG_eq : G ∘ A =ᶠ[𝓝 yStar] H ∘ G₀ := by
    filter_upwards [hcore_strict_germ] with v ⟨hs, hev⟩
    have hk : (P.collarCore (A v)).val.val ∈ e.target := by rw [hev, strictNativeChart_target]; exact ⟨⟨_, hs⟩, rfl⟩
    exact (hread _ hk).symm
  have hG_diff : DifferentiableAt ℝ G zStar := by
    have hsm := (P.collarCoreImmersion C hC hcover).smooth zStar (mem_univ zStar)
    rw [← hmeet] at hsm; exact hsm.differentiableAt (by simp)
  have hfderiv : fderiv ℝ F xStar = (fderiv ℝ H (F₀ xStar)).comp (fderiv ℝ F₀ xStar) := by
    rw [hF_eq, fderiv_comp xStar hH'.differentiableAt hF₀_reg.1]
  have hgderiv : (fderiv ℝ G zStar).comp (fderiv ℝ A yStar) = (fderiv ℝ H (F₀ xStar)).comp (fderiv ℝ G₀ yStar) := by
    have hdH : DifferentiableAt ℝ H (G₀ yStar) := h0_eq ▸ hH'.differentiableAt
    calc (fderiv ℝ G zStar).comp (fderiv ℝ A yStar) = fderiv ℝ (G ∘ A) yStar := (fderiv_comp yStar hG_diff hA_reg.1).symm
      _ = fderiv ℝ (H ∘ G₀) yStar := hG_eq.fderiv_eq
      _ = (fderiv ℝ H (F₀ xStar)).comp (fderiv ℝ G₀ yStar) := by rw [fderiv_comp yStar hdH hG₀_diff, h0_eq]
  have hN : Function.Injective ((fderiv ℝ F₀ xStar).coprod (fderiv ℝ G₀ yStar)) :=
    LinearMap.ker_eq_bot.mp (by by_contra ht; exact hNative_det (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ht))
  change LinearMap.det ((fderiv ℝ F xStar).coprod (fderiv ℝ G zStar)).toLinearMap ≠ 0
  intro hdet; apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet; apply LinearMap.ker_eq_bot.mpr
  rintro ⟨v, w₁⟩ ⟨v', w₂⟩ h
  obtain ⟨k, hk⟩ := hA_reg.2 w₁; obtain ⟨k', hk'⟩ := hA_reg.2 w₂
  have h1 := congrArg (fun D : Plane →L[ℝ] FourSpace => D k) hgderiv
  have h2 := congrArg (fun D : Plane →L[ℝ] FourSpace => D k') hgderiv
  simp only [ContinuousLinearMap.comp_apply, hk, hk'] at h1 h2
  change fderiv ℝ F xStar v + fderiv ℝ G zStar w₁ = fderiv ℝ F xStar v' + fderiv ℝ G zStar w₂ at h
  rw [h1, h2, hfderiv] at h; simp only [ContinuousLinearMap.comp_apply, ← map_add] at h
  have he1 : (v, k) = (v', k') := hN (hH_inj h)
  have hh : k = k' := congrArg Prod.snd he1
  rw [← hh] at hk'
  have hv : v = v' := congrArg Prod.fst he1
  exact Prod.ext hv (hk.symm.trans hk')

end CollarPortParams
end Poincare4D.A9Y
