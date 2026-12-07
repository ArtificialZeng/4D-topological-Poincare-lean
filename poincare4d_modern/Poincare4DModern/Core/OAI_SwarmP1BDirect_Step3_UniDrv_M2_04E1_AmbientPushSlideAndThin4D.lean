import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_04_NormalTubeObstacle4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_16_RichInactiveBase4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3A — Ambient Push-Down, Thinning, Gluing & Pasting (`M2_04E1`)
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_04E1_AmbientPushSlideAndThin4D`)

Five self-contained geometric engines feeding `M2_04E2` (`P1BStep3P181S3_S1_Piece2Rich` closure):
1. `p1bStep3_uniDrv_thin_patch_disj_base`: normal-thins an embedded planar patch `F_patch` on a
   Stage-3 surface `S` so its full framing meets `T6.Φ '' S.image` ONLY in `range F_patch.core`
   and avoids a closed set `Z_rest` disjoint from `range F_patch.core`, plus openness of its
   open-disc framing image.
2. `p1bStep3_uniDrv_guardBall_and_safePt_of_patch`: extracts a planar guard ball
   `closedBall (z_patch u₀) r_g ⊆ z_patch '' OpenD2` and safe point `x_safe ∈ OpenD2` outside it.
3. `p1bStep3_uniDrv_localized_ambient_cap_genPos_with_tower`: produces ONE ambient diffeomorphism
   `Φ_gp : SmoothDiffeo4D M` supported inside `Ω_inner \ Z_fix` (fixing `Z_fix` and all other
   disjoint caps pointwise) putting a globally embedded cap `C` into `P1BStep2GoodTowerHits`
   against an OAI tower `T`.
4. `p1bStep3_uniDrv_singleHandle_ambient_pushDown_and_slide`: produces ONE ambient diffeomorphism
   `Φ_h : SmoothDiffeo4D M` supported in `Ω_inner`, fixing `Z_prot` pointwise, pushing a finite
   family of embedded pairwise-disjoint caps down `h₂` onto `r₃` and sliding all hits transversely
   into `F_patch` avoiding `closedBall z_g r_g`.
5. `p1bStep3_uniDrv_glue_disjoint_diffeos` & `p1bStep3_uniDrv_paste_cap_inner_outer`: glues
   locally-finite disjointly-supported ambient diffeomorphisms into ONE global `SmoothDiffeo4D M`
   and smoothly pastes an inner pushed-down cap with its exact outer annulus.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private fplus06c1_subCap_zero_framing from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D
open private fplus06c2_local_curve_bad_shifts_null fplus06c2_transv_congr_left
  fplus06c2_genericCap_of_injective fplus06c2_goodTowerHits_of_transv
  fplus06c2_towerTransvAt_vac fplus06c2_regularInterior_disj_towerAboveRoot
  fplus06c2_mapDiffeoRel_injective fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart
  fplus06c2_slide_plane_avoiding_compact_and_balls
  fplus06c2_slide_torus_to_seam_avoiding_compact from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

/-! ## Section 1 — Normal Thinning of an Embedded Planar Patch (`Engine 1`) -/

section PatchThinning

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

omit [SecondCountableTopology M] in
private lemma m204e1_open_disj_bdy_of_inj
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (F : CInfFramedDisc b) (hF_inj : Function.Injective F.framing) :
    Disjoint (F.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b.map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
  have heq : F.framing p = F.framing q.1 := hq.symm.trans (F.agrees_boundary q).symm
  have hpq : p = q.1 := hF_inj heq
  have h1 : ‖(p.1 : Euc2)‖ = 1 := by rw [hpq]; exact mem_sphere_zero_iff_norm.mp q.2
  linarith [mem_ball_zero_iff.mp hp]

omit [SecondCountableTopology M] in
private lemma m204e1_subCap_zero_extMap
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) (z : Euc4) :
    (C.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2)) := by
  change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z).2 0, Real.sin 0 + ρ * (euc4ToEuc2Prod z).2 1])) = _
  congr 1; rw [Real.sin_zero, zero_add]
  apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
  ext i; fin_cases i <;> simp

set_option maxHeartbeats 2400000 in
/-- **Engine 1 (`p1bStep3_uniDrv_thin_patch_disj_base`)**:
Normal-thins an embedded planar patch `F_patch` on a framed surface `S` inside `T6.W` so that
`range F_patch'.framing` avoids a closed set `Z_rest` disjoint from `range F_patch.core`,
intersects `T6.Φ '' S.image` ONLY inside `range F_patch'.core`, preserves exact `core` and
`discCoreMap4D`, and has an open open-handle image intersecting `Z_rest ∪ T6.Φ '' S.image`
exactly in `F_patch'.core '' OpenD2`. -/
theorem p1bStep3_uniDrv_thin_patch_disj_base
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (S : FramedSurface) (hS : S.image ⊆ T6.W)
    {b_F : FramedDiskBoundary M OG.obstacleWExt}
    (F_patch : CInfFramedDisc b_F) (z_patch : ClosedD2 → ℂ)
    (hF_inj : Function.Injective F_patch.framing)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    (hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = T6.Φ (S.parametrization (S.sites.planeInclusion (z_patch x))))
    {Z_rest : Set M} (hZrest_cl : IsClosed Z_rest)
    (hFcore_disj_Zrest : Disjoint (range F_patch.core) Z_rest) :
    ∃ (ρ_F : ℝ) (hρ0 : 0 < ρ_F) (hρ32 : ρ_F ≤ 1 / 32)
      (F_patch' : CInfFramedDisc (b_F.subDisc (α := 0) (by norm_num) hρ0 hρ32)),
      Function.Injective F_patch'.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F_patch'.extMap (handleToEuc4 p)) ∘ F_patch'.extMap) (handleToEuc4 p))) ∧
      range F_patch'.framing ⊆ range F_patch.framing ∧
      (∀ u : ClosedD2, F_patch'.core u = F_patch.core u) ∧
      (∀ u : Euc2, F_patch'.extMap (euc2ProdToEuc4 (u, 0)) = F_patch.extMap (euc2ProdToEuc4 (u, 0))) ∧
      discCoreMap4D F_patch' = discCoreMap4D F_patch ∧
      Disjoint (range F_patch'.framing) Z_rest ∧
      range F_patch'.framing ∩ T6.Φ '' S.image ⊆ range F_patch'.core ∧
      IsOpen (F_patch'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) ∈ OpenD2}) ∧
      (F_patch'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) ∈ OpenD2}) ∩
        (Z_rest ∪ T6.Φ '' S.image) = F_patch'.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
  classical
  have hF_in_reg (u : ClosedD2) : F_patch.core u ∈ T6.Φ '' (S.parametrization '' S.sites.regularInterior) := by
    have hz := (hz_props u).1
    have hsrc := fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz.2)
    have hreg : S.sites.planeInclusion (z_patch u) ∈ S.sites.regularInterior :=
      (S.sites.planeInclusion_regularInterior hsrc).mpr (mem_ball_zero_iff.mp hz.1)
    exact ⟨S.parametrization (S.sites.planeInclusion (z_patch u)), ⟨_, hreg, rfl⟩, (hz_props u).2.symm⟩
  have hF_in_S (u : ClosedD2) : F_patch.core u ∈ T6.Φ '' S.image := by
    rcases hF_in_reg u with ⟨_, ⟨x, hx, rfl⟩, hEq⟩
    exact ⟨S.parametrization x, ⟨x, hx.1.1, rfl⟩, hEq⟩
  obtain ⟨V, ν, hVo, _, hVreg, _, hν0, hνcd, hνsurj⟩ :=
    cdxS1_exists_normalTube_obstacle T6 S hS isOpen_empty (by simp)
  have hν0V : ∀ x ∈ V, ν x = 0 ↔ x ∈ T6.Φ '' S.image := fun x hx => hν0 x (Or.inr hx)
  let K0 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hK0_cpt : IsCompact K0 :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  let U_V : Set Euc4 := F_patch.extMap ⁻¹' (V \ Z_rest)
  have hUV_open : IsOpen U_V := (hVo.sdiff hZrest_cl).preimage F_patch.contMDiff_extMap.continuous
  have hK0_UV : K0 ⊆ U_V := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hpt : F_patch.extMap (euc2ProdToEuc4 (u, 0)) = F_patch.core ⟨u, hu⟩ :=
      F_patch.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    change F_patch.extMap (euc2ProdToEuc4 (u, 0)) ∈ V \ Z_rest
    rw [hpt]
    exact ⟨hVreg (hF_in_reg ⟨u, hu⟩), fun hZ => disjoint_left.mp hFcore_disj_Zrest ⟨⟨u, hu⟩, rfl⟩ hZ⟩
  let H : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ν (F_patch.extMap z))
  have hνF_cd : ContDiffOn ℝ ∞ (ν ∘ F_patch.extMap) U_V :=
    contMDiffOn_iff_contDiffOn.mp <|
      (hνcd.comp F_patch.contMDiff_extMap.contMDiffOn (fun _ hz => hz.1))
  have hH_cd : ContDiffOn ℝ ∞ H U_V :=
    contDiff_euc2ProdToEuc4.comp_contDiffOn
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn.prodMk hνF_cd)
  have hH_K0 : ∀ z ∈ K0, H z = z := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hpt : F_patch.extMap (euc2ProdToEuc4 (u, 0)) = F_patch.core ⟨u, hu⟩ :=
      F_patch.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hVmem : F_patch.extMap (euc2ProdToEuc4 (u, 0)) ∈ V := by
      rw [hpt]; exact hVreg (hF_in_reg ⟨u, hu⟩)
    have hzero : ν (F_patch.extMap (euc2ProdToEuc4 (u, 0))) = 0 :=
      (hν0V _ hVmem).mpr (by rw [hpt]; exact hF_in_S ⟨u, hu⟩)
    dsimp only [H]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hzero]
  have hH_bij_K0 : ∀ z ∈ K0, Function.Bijective (fderiv ℝ H z) := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    let z0 : Euc4 := euc2ProdToEuc4 (u, 0)
    have hz0_UV : z0 ∈ U_V := hK0_UV ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩
    have hpt : F_patch.extMap z0 = F_patch.core ⟨u, hu⟩ :=
      F_patch.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let y0 : M := F_patch.extMap z0
    have hy0_V : y0 ∈ V := hz0_UV.1
    have hy0_S : y0 ∈ T6.Φ '' S.image := by change F_patch.extMap z0 ∈ _; rw [hpt]; exact hF_in_S ⟨u, hu⟩
    have hνF_diff : DifferentiableAt ℝ (ν ∘ F_patch.extMap) z0 :=
      (hνF_cd.contDiffAt (hUV_open.mem_nhds hz0_UV)).differentiableAt (by simp)
    have hνF_surj : Function.Surjective (fderiv ℝ (ν ∘ F_patch.extMap) z0) := by
      let ch := chartAt Euc4 y0
      have hch_ev : (ν ∘ F_patch.extMap) =ᶠ[𝓝 z0] (ν ∘ ch.symm) ∘ (ch ∘ F_patch.extMap) := by
        filter_upwards [(ch.open_source.preimage F_patch.contMDiff_extMap.continuous).mem_nhds
          (mem_chart_source Euc4 y0)] with z hz
        simp only [Function.comp_apply]
        rw [ch.left_inv hz]
      have hchF_diff : DifferentiableAt ℝ (ch ∘ F_patch.extMap) z0 := by
        have hch_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch y0 :=
          contMDiffOn_chart.contMDiffAt (ch.open_source.mem_nhds (mem_chart_source Euc4 y0))
        exact (contMDiffAt_iff_contDiffAt.mp (hch_cd.comp z0 F_patch.contMDiff_extMap.contMDiffAt)).differentiableAt
          (by simp)
      have hνch_diff : DifferentiableAt ℝ (ν ∘ ch.symm) (ch y0) := by
        have hsym_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch.symm (ch y0) :=
          contMDiffOn_chart_symm.contMDiffAt (ch.open_target.mem_nhds (mem_chart_target Euc4 y0))
        have hν_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc2)) ∞ ν (ch.symm (ch y0)) := by
          rw [ch.left_inv (mem_chart_source Euc4 y0)]
          exact hνcd.contMDiffAt (hVo.mem_nhds hy0_V)
        exact (contMDiffAt_iff_contDiffAt.mp (hν_at.comp (ch y0) hsym_cd)).differentiableAt (by simp)
      rw [hch_ev.fderiv_eq, fderiv_comp z0 hνch_diff hchF_diff]
      have hbijF := hF_bij (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact (hνsurj y0 hy0_V hy0_S).comp hbijF.2
    let ι₁ : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
    let ι₂ : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)
    have hvan1 : (fderiv ℝ (ν ∘ F_patch.extMap) z0).comp ι₁ = 0 := by
      have hιu : ι₁ u = z0 := rfl
      have hcomp_eq : fderiv ℝ ((ν ∘ F_patch.extMap) ∘ ι₁) u = (fderiv ℝ (ν ∘ F_patch.extMap) z0).comp ι₁ := by
        rw [fderiv_comp u (hιu.symm ▸ hνF_diff) ι₁.differentiableAt, ι₁.fderiv, hιu]
      rw [← hcomp_eq]
      have hconst : EqOn ((ν ∘ F_patch.extMap) ∘ ι₁) (fun _ => (0 : Euc2)) ClosedD2 := by
        intro u' hu'
        have hz' : euc2ProdToEuc4 (u', 0) ∈ U_V := hK0_UV ⟨(u', 0), ⟨hu', rfl⟩, rfl⟩
        have hpt' : F_patch.extMap (euc2ProdToEuc4 (u', 0)) = F_patch.core ⟨u', hu'⟩ :=
          F_patch.extMap_eq (⟨u', hu'⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact (hν0V _ hz'.1).mpr (hpt' ▸ hF_in_S ⟨u', hu'⟩)
      have hud : UniqueDiffWithinAt ℝ ClosedD2 u := by
        have hcl : closure OpenD2 = ClosedD2 := closure_ball (0 : Euc2) one_ne_zero
        exact (hcl ▸ isOpen_ball.uniqueDiffOn.closure) u hu
      have hdiff_at : DifferentiableAt ℝ ((ν ∘ F_patch.extMap) ∘ ι₁) u :=
        hνF_diff.comp u ι₁.differentiableAt
      have hfw : HasFDerivWithinAt ((ν ∘ F_patch.extMap) ∘ ι₁) 0 ClosedD2 u :=
        (hasFDerivWithinAt_const (0 : Euc2) u ClosedD2).congr hconst (hconst hu)
      exact hdiff_at.hasFDerivAt.hasFDerivWithinAt.unique hud hfw
    let L₂ : Euc2 →L[ℝ] Euc2 := (fderiv ℝ (ν ∘ F_patch.extMap) z0).comp ι₂
    have hL2_surj : Function.Surjective L₂ := by
      intro b
      obtain ⟨v, hv⟩ := hνF_surj b
      refine ⟨(euc4ToEuc2Prod v).2, ?_⟩
      have hdecomp : v = ι₁ (euc4ToEuc2Prod v).1 + ι₂ (euc4ToEuc2Prod v).2 := by
        change v = euc2ProdToEuc4CLM ((euc4ToEuc2Prod v).1, 0) + euc2ProdToEuc4CLM (0, (euc4ToEuc2Prod v).2)
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        exact (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
      calc L₂ (euc4ToEuc2Prod v).2
          = fderiv ℝ (ν ∘ F_patch.extMap) z0 (ι₂ (euc4ToEuc2Prod v).2) := rfl
        _ = fderiv ℝ (ν ∘ F_patch.extMap) z0 (ι₁ (euc4ToEuc2Prod v).1) +
            fderiv ℝ (ν ∘ F_patch.extMap) z0 (ι₂ (euc4ToEuc2Prod v).2) := by
              have h0 : fderiv ℝ (ν ∘ F_patch.extMap) z0 (ι₁ (euc4ToEuc2Prod v).1) = 0 :=
                congrArg (fun f : Euc2 →L[ℝ] Euc2 => f (euc4ToEuc2Prod v).1) hvan1
              rw [h0, zero_add]
        _ = fderiv ℝ (ν ∘ F_patch.extMap) z0 v := by rw [← map_add, ← hdecomp]
        _ = b := hv
    have hL2_inj : Function.Injective L₂ := LinearMap.injective_iff_surjective.mpr hL2_surj
    have hH_fderiv : fderiv ℝ H z0 =
        euc2ProdToEuc4CLM.toContinuousLinearMap.comp
          (euc4FstCLM.prod (fderiv ℝ (ν ∘ F_patch.extMap) z0)) :=
      (euc2ProdToEuc4CLM.hasFDerivAt.comp z0
        (euc4FstCLM.hasFDerivAt.prodMk hνF_diff.hasFDerivAt)).fderiv
    rw [hH_fderiv]
    have hprod_inj : Function.Injective (euc4FstCLM.prod (fderiv ℝ (ν ∘ F_patch.extMap) z0)) := by
      intro v₁ v₂ hEq
      have h1 : (euc4ToEuc2Prod v₁).1 = (euc4ToEuc2Prod v₂).1 := by
        have := congrArg Prod.fst hEq; simpa [euc4FstCLM] using this
      have h2 : fderiv ℝ (ν ∘ F_patch.extMap) z0 v₁ = fderiv ℝ (ν ∘ F_patch.extMap) z0 v₂ := congrArg Prod.snd hEq
      have hdiff_v : v₁ - v₂ = ι₂ ((euc4ToEuc2Prod v₁).2 - (euc4ToEuc2Prod v₂).2) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (v₁ - v₂)]
        have heq_sub : euc4ToEuc2Prod (v₁ - v₂) = (0, (euc4ToEuc2Prod v₁).2 - (euc4ToEuc2Prod v₂).2) := by
          have hlin : euc4ToEuc2Prod (v₁ - v₂) = (euc4ToEuc2Prod v₁ - euc4ToEuc2Prod v₂) :=
            Prod.ext (map_sub euc4FstCLM v₁ v₂) (map_sub euc4SndCLM v₁ v₂)
          rw [hlin]; exact Prod.ext (by simp [h1]) rfl
        rw [heq_sub]; rfl
      have hL2_0 : L₂ ((euc4ToEuc2Prod v₁).2 - (euc4ToEuc2Prod v₂).2) = 0 := by
        change fderiv ℝ (ν ∘ F_patch.extMap) z0 (ι₂ ((euc4ToEuc2Prod v₁).2 - (euc4ToEuc2Prod v₂).2)) = 0
        rw [← hdiff_v, map_sub, h2, sub_self]
      have h2eq : (euc4ToEuc2Prod v₁).2 = (euc4ToEuc2Prod v₂).2 :=
        sub_eq_zero.mp (hL2_inj (hL2_0.trans (map_zero L₂).symm))
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod v₁, ← euc2ProdToEuc4_euc4ToEuc2Prod v₂, Prod.ext h1 h2eq]
    have heuc24_inj : Function.Injective euc2ProdToEuc4CLM := fun a b h => by
      rw [← euc4ToEuc2Prod_euc2ProdToEuc4 a, ← euc4ToEuc2Prod_euc2ProdToEuc4 b]
      exact congrArg euc4ToEuc2Prod h
    have hcomp_inj : Function.Injective
        (euc2ProdToEuc4CLM.toContinuousLinearMap.comp (euc4FstCLM.prod (fderiv ℝ (ν ∘ F_patch.extMap) z0))) :=
      heuc24_inj.comp hprod_inj
    exact ⟨hcomp_inj, LinearMap.injective_iff_surjective.mp hcomp_inj⟩
  let U_bij : Set Euc4 := {z ∈ U_V | Function.Bijective (fderiv ℝ H z)}
  have hUbij_open : IsOpen U_bij := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hzB⟩
    have hcont : ContinuousAt (fderiv ℝ H) z :=
      (hH_cd.contDiffAt (hUV_open.mem_nhds hzU)).continuousAt_fderiv (by simp)
    let L_iso : Euc4 ≃L[ℝ] Euc4 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ H z)
        (LinearMap.ker_eq_bot.mpr hzB.1) (LinearMap.range_eq_top.mpr hzB.2)
    let diffN : Euc4 → ℝ := fun w => ‖L_iso.symm.toContinuousLinearMap.comp (fderiv ℝ H w - fderiv ℝ H z)‖
    have hdiff_cont : ContinuousAt diffN z := by
      have h1 : ContinuousAt (fun w => L_iso.symm.toContinuousLinearMap.comp (fderiv ℝ H w - fderiv ℝ H z)) z :=
        (ContinuousLinearMap.compL ℝ Euc4 Euc4 Euc4 L_iso.symm.toContinuousLinearMap).continuous.continuousAt.comp
          (hcont.sub continuousAt_const)
      exact h1.norm
    have hdiff_z : diffN z < 1 / 2 := by simp [diffN]
    filter_upwards [hUV_open.mem_nhds hzU, hdiff_cont.preimage_mem_nhds (Iio_mem_nhds hdiff_z)] with w hwU hwLt
    refine ⟨hwU, ?_⟩
    have hinj : Function.Injective (fderiv ℝ H w) := by
      intro v₁ v₂ hEq
      let v := v₁ - v₂
      have hv0 : fderiv ℝ H w v = 0 := by rw [map_sub, hEq, sub_self]
      have hId : v = - (L_iso.symm.toContinuousLinearMap.comp (fderiv ℝ H w - fderiv ℝ H z)) v := by
        simp only [ContinuousLinearMap.comp_apply, sub_apply, hv0, zero_sub, map_neg, neg_neg]
        exact (L_iso.symm_apply_apply v).symm
      have hnorm : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
        calc ‖v‖ = ‖- (L_iso.symm.toContinuousLinearMap.comp (fderiv ℝ H w - fderiv ℝ H z)) v‖ := congrArg norm hId
          _ = ‖(L_iso.symm.toContinuousLinearMap.comp (fderiv ℝ H w - fderiv ℝ H z)) v‖ := norm_neg _
          _ ≤ diffN w * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
          _ ≤ (1 / 2) * ‖v‖ := mul_le_mul_of_nonneg_right (le_of_lt hwLt) (norm_nonneg v)
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg v]))
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hK0_Ubij : K0 ⊆ U_bij := fun z hz => ⟨hK0_UV hz, hH_bij_K0 z hz⟩
  have hH_inj_K0 : InjOn H K0 := fun z₁ hz₁ z₂ hz₂ hEq => by
    rwa [hH_K0 z₁ hz₁, hH_K0 z₂ hz₂] at hEq
  obtain ⟨W₀, _, hW₀_open, hK0_W₀, hW₀_Ubij, hH_inj_W₀, -, -, -, -⟩ :=
    exists_open_diffeo_of_compact_injOn (M := Euc4) hUbij_open hK0_cpt hK0_Ubij
      (contMDiffOn_iff_contDiffOn.mpr (hH_cd.mono fun _ h => h.1))
      (fun z hz => by
        change Function.Bijective (fderiv ℝ (id ∘ H) z)
        simpa using hz.2)
      hH_inj_K0
  obtain ⟨δ, hδ0, hδW⟩ := hK0_cpt.exists_thickening_subset_open hW₀_open hK0_W₀
  let ρ_F : ℝ := min (1 / 32 : ℝ) (δ / 2)
  have hρ0 : 0 < ρ_F := lt_min (by norm_num) (half_pos hδ0)
  have hρ32 : ρ_F ≤ 1 / 32 := min_le_left _ _
  have hρδ : ρ_F < δ := (min_le_right _ _).trans_lt (half_lt_self hδ0)
  have hBox_W₀ : ∀ (u : ClosedD2) (v : ClosedD2), euc2ProdToEuc4 (u.1, ρ_F • v.1) ∈ W₀ := by
    intro u v
    apply hδW
    refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, 0), ⟨(u.1, 0), ⟨u.2, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le u.1 (ρ_F • v.1) u.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at hle
    exact hle.trans_lt (by nlinarith [mem_closedBall_zero_iff.mp v.2, hρ0, hρδ])
  let C_patch : SmoothCap4D b_F :=
    { disc := F_patch
      bij_fderiv := hF_bij
      open_disj_bdy := m204e1_open_disj_bdy_of_inj F_patch hF_inj }
  let C_patch' : SmoothCap4D (b_F.subDisc (α := 0) (by norm_num) hρ0 hρ32) :=
    C_patch.subCap (α := 0) (by norm_num) hρ0 hρ32
  let F_patch' := C_patch'.disc
  let shrinkH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨ρ_F • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, hρ0, hρ32])⟩)
  have hF'_fr (p : StandardHandle) : F_patch'.framing p = F_patch.framing (shrinkH p) := by
    rw [fplus06c1_subCap_zero_framing C_patch hρ0 hρ32, ← F_patch.extMap_eq]; rfl
  have hF'_inj : Function.Injective F_patch'.framing := fun p q hEq => by
    rw [hF'_fr p, hF'_fr q] at hEq
    have hs := hF_inj hEq
    have h1 : p.1 = q.1 := by simpa [shrinkH] using congrArg Prod.fst hs
    have h2 : ρ_F • p.2.1 = ρ_F • q.2.1 := by
      simpa [shrinkH] using congrArg (fun x : StandardHandle => x.2.1) hs
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hρ0.ne' h2))
  have hF'_core (u : ClosedD2) : F_patch'.core u = F_patch.core u :=
    step1_subCap_zero_core C_patch hρ0 hρ32 u
  have hF'_ext_core (u : Euc2) :
      F_patch'.extMap (euc2ProdToEuc4 (u, 0)) = F_patch.extMap (euc2ProdToEuc4 (u, 0)) := by
    rw [m204e1_subCap_zero_extMap C_patch hρ0 hρ32, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hF'_disj_Zrest : Disjoint (range F_patch'.framing) Z_rest := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hZ
    have hmem : euc2ProdToEuc4 (p.1.1, ρ_F • p.2.1) ∈ U_V := (hW₀_Ubij (hBox_W₀ p.1 p.2)).1
    rw [fplus06c1_subCap_zero_framing C_patch hρ0 hρ32] at hZ
    exact hmem.2 hZ
  have hF'_inter_S : range F_patch'.framing ∩ T6.Φ '' S.image ⊆ range F_patch'.core := by
    rintro _ ⟨⟨p, rfl⟩, hSmem⟩
    have hWmem : euc2ProdToEuc4 (p.1.1, ρ_F • p.2.1) ∈ W₀ := hBox_W₀ p.1 p.2
    have hVmem : F_patch.extMap (euc2ProdToEuc4 (p.1.1, ρ_F • p.2.1)) ∈ V := (hW₀_Ubij hWmem).1.1
    have hF_eq : F_patch'.framing p = F_patch.extMap (euc2ProdToEuc4 (p.1.1, ρ_F • p.2.1)) :=
      fplus06c1_subCap_zero_framing C_patch hρ0 hρ32 p
    have hνz : ν (F_patch.extMap (euc2ProdToEuc4 (p.1.1, ρ_F • p.2.1))) = 0 :=
      (hν0V _ hVmem).mpr (hF_eq ▸ hSmem)
    have hH_eq : H (euc2ProdToEuc4 (p.1.1, ρ_F • p.2.1)) = H (euc2ProdToEuc4 (p.1.1, 0)) := by
      rw [hH_K0 _ ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩]
      dsimp only [H]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hνz]
    have hzEq := hH_inj_W₀ hWmem (hK0_W₀ ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩) hH_eq
    have hv0 : ρ_F • p.2.1 = 0 := by
      have h := congrArg (fun z => (euc4ToEuc2Prod z).2) hzEq
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hp2 : p.2 = ⟨0, mem_closedBall_self zero_le_one⟩ :=
      Subtype.ext ((smul_eq_zero.mp hv0).resolve_left hρ0.ne')
    refine ⟨p.1, ?_⟩
    change F_patch'.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_patch'.framing p
    rw [← hp2]
  let U_open4 : Set Euc4 := euc2ProdToEuc4 '' (OpenD2 ×ˢ OpenD2)
  have hUopen4_open : IsOpen U_open4 := by
    have hEq : U_open4 = euc4ToEuc2Prod ⁻¹' (OpenD2 ×ˢ OpenD2) := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, huv, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using huv
      · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    rw [hEq]; exact (isOpen_ball.prod isOpen_ball).preimage continuous_euc4ToEuc2Prod
  have hImg_eq : F_patch'.extMap '' U_open4 =
      F_patch'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) ∈ OpenD2} := by
    ext y; constructor
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      let p : StandardHandle := (⟨u, ball_subset_closedBall hu⟩, ⟨v, ball_subset_closedBall hv⟩)
      exact ⟨p, ⟨hu, hv⟩, (F_patch'.extMap_eq p).symm⟩
    · rintro ⟨p, ⟨hu, hv⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨(p.1.1, p.2.1), ⟨hu, hv⟩, rfl⟩, F_patch'.extMap_eq p⟩
  have hOpen_img : IsOpen (F_patch'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) ∈ OpenD2}) := by
    rw [← hImg_eq]
    obtain ⟨_, hOpen, -, -, -, -⟩ := exists_smooth_inverse_of_injOn_immersion hUopen4_open
      F_patch'.contMDiff_extMap.contMDiffOn
      (fun z hz => by
        rcases hz with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        exact C_patch'.bij_fderiv (⟨u, ball_subset_closedBall hu⟩, ⟨v, ball_subset_closedBall hv⟩))
      (fun z₁ hz₁ z₂ hz₂ hEq => by
        rcases hz₁ with ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩
        rcases hz₂ with ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩
        let p₁ : StandardHandle := (⟨u₁, ball_subset_closedBall hu₁⟩, ⟨v₁, ball_subset_closedBall hv₁⟩)
        let p₂ : StandardHandle := (⟨u₂, ball_subset_closedBall hu₂⟩, ⟨v₂, ball_subset_closedBall hv₂⟩)
        have h1 : F_patch'.framing p₁ = F_patch'.framing p₂ := by
          rw [← F_patch'.extMap_eq p₁, ← F_patch'.extMap_eq p₂]; exact hEq
        exact congrArg handleToEuc4 (hF'_inj h1))
    exact hOpen
  have hOpen_inter :
      (F_patch'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) ∈ OpenD2}) ∩
        (Z_rest ∪ T6.Φ '' S.image) = F_patch'.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
    apply subset_antisymm
    · rintro y ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, hZ | hSm⟩
      · exact (disjoint_left.mp hF'_disj_Zrest ⟨p, rfl⟩ hZ).elim
      · obtain ⟨u, huEq⟩ := hF'_inter_S ⟨⟨p, rfl⟩, hSm⟩
        have hp_eq : (u, ⟨0, mem_closedBall_self zero_le_one⟩) = p := hF'_inj huEq
        exact ⟨u, by rw [show u = p.1 from congrArg Prod.fst hp_eq]; exact hp1, huEq⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hu, by simp [OpenD2]⟩, rfl⟩,
        Or.inr (hF'_core u ▸ hF_in_S u)⟩
  refine ⟨ρ_F, hρ0, hρ32, F_patch', hF'_inj, C_patch'.bij_fderiv,
    C_patch.subCap_range_subset (α := 0) (by norm_num) hρ0 hρ32,
    hF'_core, hF'_ext_core, funext hF'_ext_core, hF'_disj_Zrest, hF'_inter_S, hOpen_img, hOpen_inter⟩

end PatchThinning

/-! ## Section 2 — Planar Guard Ball & Safe Point Inside a Patch (`Engine 2`) -/

section GuardBall

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1800000 in
/-- **Engine 2 (`p1bStep3_uniDrv_guardBall_and_safePt_of_patch`)**:
At any interior point `u₀ ∈ OpenD2` of an embedded planar patch `(F_patch, z_patch)` on `S`,
`z_patch` is a local diffeomorphism, so there exist `r_g > 0` and `x_safe ∈ OpenD2` with
`closedBall (z_patch u₀) r_g ⊆ z_patch '' OpenD2 ⊆ ball 0 1 ∩ S.sites.remainingPlane (closedDisk 2)`
and `z_patch x_safe ∉ closedBall (z_patch u₀) r_g`. -/
theorem p1bStep3_uniDrv_guardBall_and_safePt_of_patch
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {K_obs : Set M} {b_F : FramedDiskBoundary M K_obs}
    (F_patch : CInfFramedDisc b_F) (z_patch : ClosedD2 → ℂ)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    (hz_cont : Continuous z_patch) (hz_inj : Function.Injective z_patch)
    (hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = Φ_emb (S.parametrization (S.sites.planeInclusion (z_patch x))))
    (u₀ : Euc2) (hu₀ : u₀ ∈ OpenD2) :
    let z₀ : ℂ := z_patch ⟨u₀, ball_subset_closedBall hu₀⟩
    ∃ (r_g : ℝ) (x_safe : Euc2) (hxsafe_open : x_safe ∈ OpenD2),
      0 < r_g ∧
      closedBall z₀ r_g ⊆ z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∧
      closedBall z₀ r_g ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) ∧
      z_patch ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ ∉ closedBall z₀ r_g := by
  classical
  intro z₀
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let K_pl : Set Euc2 := (complexToEuc2CLE_A8 ∘ z_patch) '' univ
  have hKpl_cpt : IsCompact K_pl :=
    isCompact_univ.image (complexToEuc2CLE_A8.continuous.comp hz_cont)
  have hKpl_src : ∀ u ∈ K_pl, complexToEuc2CLE_A8.symm u ∈ S.sites.planeChartSource := by
    rintro _ ⟨q, -, rfl⟩
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites (hz_props q).1.2)
  have hKpl_disk : ∀ u ∈ K_pl, ‖u‖ ≤ 1 := by
    rintro _ ⟨q, -, rfl⟩
    simp only [Function.comp_apply, complexToEuc2CLE_A8_norm]
    exact (mem_ball_zero_iff.mp (hz_props q).1.1).le
  obtain ⟨W_pl, inv_pl, r_norm, hr_pos, hWpl_o, hFWpl_o, hFpl_cd, hinv_cd, hleft, _, _, _, hBox⟩ :=
    p1bStep2_framedSurface_planeChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hKpl_cpt hKpl_src hKpl_disk
  let xC : ClosedD2 := ⟨u₀, ball_subset_closedBall hu₀⟩
  let w₀ : Euc2 := complexToEuc2CLE_A8 z₀
  have hEq_core : discCoreMap4D F_patch u₀ = p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (w₀, 0)) := by
    rw [discCoreMap4D_eq_core F_patch xC, (hz_props xC).2]
    unfold p1bStep2_planeChartMap FramedSurface.parametrization HandleSites.thickenedBase
    simp [w₀, z₀, xC]
  let φ : Euc2 → Euc2 := fun u => (euc4ToEuc2Prod (inv_pl (discCoreMap4D F_patch u))).1
  have hcm_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F_patch) :=
    F_patch.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hw0_W : euc2ProdToEuc4 (w₀, 0) ∈ W_pl := hBox w₀ ⟨xC, trivial, rfl⟩ 0 (by simpa using hr_pos)
  have hfx_FW : discCoreMap4D F_patch u₀ ∈ p1bStep2_planeChartMap S Φ_emb '' W_pl :=
    ⟨euc2ProdToEuc4 (w₀, 0), hw0_W, hEq_core.symm⟩
  have hφ_at : ContDiffAt ℝ ∞ φ u₀ := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_pl ∘ discCoreMap4D F_patch) u₀ :=
      (hinv_cd.contMDiffAt (hFWpl_o.mem_nhds hfx_FW)).comp u₀ hcm_cd.contMDiffAt
    exact euc4FstCLM.contDiff.contDiffAt.comp u₀ (contMDiffAt_iff_contDiffAt.mp h1)
  have hφ_u0 : φ u₀ = w₀ := by dsimp only [φ]; rw [hEq_core, hleft _ hw0_W, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hO_eq : ∀ u (hu : u ∈ OpenD2 ∩ discCoreMap4D F_patch ⁻¹' (p1bStep2_planeChartMap S Φ_emb '' W_pl)),
      φ u = complexToEuc2CLE_A8 (z_patch ⟨u, ball_subset_closedBall hu.1⟩) := by
    intro u hu
    let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu.1⟩
    let w_u : Euc2 := complexToEuc2CLE_A8 (z_patch uC)
    have hwu_W : euc2ProdToEuc4 (w_u, 0) ∈ W_pl := hBox w_u ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos)
    have heq_u : discCoreMap4D F_patch u = p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (w_u, 0)) := by
      rw [discCoreMap4D_eq_core F_patch uC, (hz_props uC).2]
      unfold p1bStep2_planeChartMap FramedSurface.parametrization HandleSites.thickenedBase
      simp [w_u]
    dsimp only [φ]; rw [heq_u, hleft _ hwu_W, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEv_eq : discCoreMap4D F_patch =ᶠ[𝓝 u₀]
      (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))) ∘ φ := by
    have hO : IsOpen (OpenD2 ∩ discCoreMap4D F_patch ⁻¹' (p1bStep2_planeChartMap S Φ_emb '' W_pl)) :=
      isOpen_ball.inter (hFWpl_o.preimage hcm_cd.continuous)
    filter_upwards [hO.mem_nhds ⟨hu₀, hfx_FW⟩] with u hu
    let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu.1⟩
    have hφu := hO_eq u hu
    change discCoreMap4D F_patch u = p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (φ u, 0))
    rw [hφu, discCoreMap4D_eq_core F_patch uC, (hz_props uC).2]
    unfold p1bStep2_planeChartMap FramedSurface.parametrization HandleSites.thickenedBase
    simp [uC]
  let y0 : M := discCoreMap4D F_patch u₀
  let ψ_pl : Euc2 → Euc4 := chartAt Euc4 y0 ∘ fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))
  have hψpl_diff : DifferentiableAt ℝ ψ_pl w₀ := by
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 y0)
        (p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (w₀, 0))) := by
      rw [← hEq_core]
      exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hpl : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))) w₀ := by
      change ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (p1bStep2_planeChartMap S Φ_emb ∘ fun u => euc2ProdToEuc4 (u, 0)) w₀
      exact (hFpl_cd.contMDiffAt (hWpl_o.mem_nhds hw0_W)).comp w₀
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp w₀ hpl)).differentiableAt (by simp)
  have hfderiv_eq : fderiv ℝ (chartAt Euc4 y0 ∘ discCoreMap4D F_patch) u₀ =
      (fderiv ℝ ψ_pl w₀).comp (fderiv ℝ φ u₀) := by
    have hev : (chartAt Euc4 y0 ∘ discCoreMap4D F_patch) =ᶠ[𝓝 u₀] (ψ_pl ∘ φ) :=
      hEv_eq.fun_comp (chartAt Euc4 y0)
    rw [hev.fderiv_eq, fderiv_comp u₀ (hφ_u0.symm ▸ hψpl_diff) (hφ_at.differentiableAt (by simp)), hφ_u0]
  have hcore_inj : Function.Injective (fderiv ℝ (chartAt Euc4 y0 ∘ discCoreMap4D F_patch) u₀) := by
    let p_x : StandardHandle := (xC, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hbij_ext := hF_bij p_x
    have hpt_eq : F_patch.extMap (handleToEuc4 p_x) = y0 := rfl
    rw [hpt_eq] at hbij_ext
    let ι : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
    have hι_inj : Function.Injective ι := fun a b h => by
      have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) h
      simpa [ι, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    have hF_ext_diff : DifferentiableAt ℝ (chartAt Euc4 y0 ∘ F_patch.extMap) (handleToEuc4 p_x) := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 y0) (F_patch.extMap (handleToEuc4 p_x)) := by
        rw [hpt_eq]
        exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ F_patch.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hcomp_eq : (chartAt Euc4 y0 ∘ discCoreMap4D F_patch) = (chartAt Euc4 y0 ∘ F_patch.extMap) ∘ ι := by
      funext u; rfl
    rw [hcomp_eq, fderiv_comp u₀ (show DifferentiableAt ℝ _ (ι u₀) from hF_ext_diff) ι.differentiableAt, ι.fderiv]
    exact hbij_ext.1.comp hι_inj
  have hφ_inj : Function.Injective (fderiv ℝ φ u₀) := fun v₁ v₂ h =>
    hcore_inj (by rw [hfderiv_eq]; exact congrArg (fderiv ℝ ψ_pl w₀) h)
  have hφ_surj : Function.Surjective (fderiv ℝ φ u₀) := LinearMap.injective_iff_surjective.mp hφ_inj
  let f'_iso : Euc2 ≃L[ℝ] Euc2 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ φ u₀)
      (LinearMap.ker_eq_bot.mpr hφ_inj) (LinearMap.range_eq_top.mpr hφ_surj)
  have hstrict : HasStrictFDerivAt φ (f'_iso : Euc2 →L[ℝ] Euc2) u₀ :=
    hφ_at.hasStrictFDerivAt (by simp)
  have hmap_nhds : φ '' (OpenD2 ∩ discCoreMap4D F_patch ⁻¹' (p1bStep2_planeChartMap S Φ_emb '' W_pl)) ∈ 𝓝 w₀ := by
    have hO : IsOpen (OpenD2 ∩ discCoreMap4D F_patch ⁻¹' (p1bStep2_planeChartMap S Φ_emb '' W_pl)) :=
      isOpen_ball.inter (hFWpl_o.preimage hcm_cd.continuous)
    rw [← hφ_u0]
    exact hstrict.map_nhds_eq_of_equiv.symm ▸ Filter.image_mem_map (hO.mem_nhds ⟨hu₀, hfx_FW⟩)
  obtain ⟨r₁, hr₁0, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hmap_nhds
  let v_dir : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hv_norm : ‖v_dir‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [v_dir]
  let δ_safe : ℝ := (1 - ‖u₀‖) / 2
  have hδs0 : 0 < δ_safe := by have := mem_ball_zero_iff.mp hu₀; dsimp [δ_safe]; linarith
  let x_safe : Euc2 := u₀ + δ_safe • v_dir
  have hxsafe_open : x_safe ∈ OpenD2 := by
    rw [mem_ball_zero_iff]
    calc ‖u₀ + δ_safe • v_dir‖ ≤ ‖u₀‖ + ‖δ_safe • v_dir‖ := norm_add_le _ _
      _ = ‖u₀‖ + δ_safe := by rw [norm_smul, Real.norm_of_nonneg hδs0.le, hv_norm, mul_one]
      _ < 1 := by have := mem_ball_zero_iff.mp hu₀; dsimp [δ_safe]; linarith
  have hxsafe_ne : x_safe ≠ u₀ := fun h => by
    have h0 : δ_safe • v_dir = 0 := by simpa [x_safe] using h
    have hv0 : v_dir = 0 := (smul_eq_zero.mp h0).resolve_left hδs0.ne'
    simp [hv0] at hv_norm
  let xsC : ClosedD2 := ⟨x_safe, ball_subset_closedBall hxsafe_open⟩
  have hzs_ne : z_patch xsC ≠ z₀ := fun h => hxsafe_ne (congrArg Subtype.val (hz_inj h))
  let r_g : ℝ := min (r₁ / 2) (dist (z_patch xsC) z₀ / 2)
  have hrg0 : 0 < r_g := lt_min (half_pos hr₁0) (half_pos (dist_pos.mpr hzs_ne))
  have hBg_patch : closedBall z₀ r_g ⊆ z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
    intro z hz
    have hdist_w : dist (complexToEuc2CLE_A8 z) w₀ < r₁ := by
      have h1 : dist (complexToEuc2CLE_A8 z) w₀ = dist z z₀ := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, complexToEuc2CLE_A8_norm]
      rw [h1]
      exact (mem_closedBall.mp hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁0))
    obtain ⟨u, huO, hφu⟩ := hr₁_sub (Metric.mem_ball.mpr hdist_w)
    refine ⟨⟨u, ball_subset_closedBall huO.1⟩, huO.1, ?_⟩
    exact complexToEuc2CLE_A8.injective ((hO_eq u huO).symm.trans hφu)
  refine ⟨r_g, x_safe, hxsafe_open, hrg0, hBg_patch, ?_, ?_⟩
  · intro z hz
    rcases hBg_patch hz with ⟨u, _, rfl⟩
    exact (hz_props u).1
  · intro hm
    have h1 : dist (z_patch xsC) z₀ ≤ r_g := mem_closedBall.mp hm
    have h2 : r_g ≤ dist (z_patch xsC) z₀ / 2 := min_le_right _ _
    linarith [dist_pos.mpr hzs_ne]

end GuardBall

/-! ## Section 3 — Localized Ambient Cap General Position (`Engine 3`) -/

section LocalizedAmbientGenPos

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth cutoff `χ : Euc2 → ℝ` equal to `1` on compact `K_in` and `0` outside open `U_out`. -/
private lemma m204e1_exists_smooth_cutoff_euc2 {K_in U_out : Set Euc2}
    (hK_cpt : IsCompact K_in) (hU_open : IsOpen U_out) (hKU : K_in ⊆ U_out) :
    ∃ χ : Euc2 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧
      (∀ u ∈ K_in, χ u = 1) ∧ (∀ u ∉ U_out, χ u = 0) := by
  classical
  have hloc : ∀ x ∈ K_in, ∃ r > 0, Metric.closedBall x (2 * r) ⊆ U_out := fun x hx => by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU_open x (hKU hx)
    exact ⟨r / 3, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr_pos hr_sub using hloc
  obtain ⟨s, hs_cov⟩ := hK_cpt.elim_finite_subcover
    (fun x : K_in => Metric.ball x.1 (r x.1 x.2))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩)
  let b (x : K_in) (u : Euc2) : ℝ :=
    Real.smoothTransition ((4 * (r x.1 x.2) ^ 2 - ‖u - x.1‖ ^ 2) / (3 * (r x.1 x.2) ^ 2))
  have hb_cd (x : K_in) : ContDiff ℝ ∞ (b x) := by
    have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u - x.1‖ ^ 2) := by
      have heq : (fun u : Euc2 => ‖u - x.1‖ ^ 2) = fun u => (u 0 - x.1 0) ^ 2 + (u 1 - x.1 1) ^ 2 := by
        funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsq).div_const _)
  have hb_bnd (x : K_in) (u : Euc2) : 0 ≤ b x u ∧ b x u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb_one (x : K_in) {u : Euc2} (hu : u ∈ Metric.ball x.1 (r x.1 x.2)) : b x u = 1 := by
    have hlt : ‖u - x.1‖ < r x.1 x.2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hr0 : 0 < r x.1 x.2 := hr_pos x.1 x.2
    have hpos : 0 < 3 * (r x.1 x.2) ^ 2 := by positivity
    exact Real.smoothTransition.one_of_one_le ((one_le_div hpos).mpr (by nlinarith [norm_nonneg (u - x.1)]))
  have hb_zero (x : K_in) {u : Euc2} (hu : u ∉ U_out) : b x u = 0 := by
    have hge : 2 * r x.1 x.2 ≤ ‖u - x.1‖ := by
      by_contra hlt; push Not at hlt
      exact hu (hr_sub x.1 x.2 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hlt.le))
    have hr0 : 0 < r x.1 x.2 := hr_pos x.1 x.2
    have hpos : 0 < 3 * (r x.1 x.2) ^ 2 := by positivity
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hr0]) hpos.le)
  let χ : Euc2 → ℝ := fun u => 1 - ∏ x ∈ s, (1 - b x u)
  have hprod_all : ∀ t : Finset K_in, ContDiff ℝ ∞ (fun u => ∏ x ∈ t, (1 - b x u)) ∧
      ∀ u, 0 ≤ ∏ x ∈ t, (1 - b x u) ∧ ∏ x ∈ t, (1 - b x u) ≤ 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using contDiff_const, fun _ => by simp⟩
    | @insert a t ha ih =>
      refine ⟨?_, fun u => ?_⟩
      · have hEq : (fun u => ∏ x ∈ insert a t, (1 - b x u)) = fun u => (1 - b a u) * ∏ x ∈ t, (1 - b x u) := by
          funext u; exact Finset.prod_insert ha
        rw [hEq]
        exact (contDiff_const.sub (hb_cd a)).mul ih.1
      · rw [Finset.prod_insert ha]
        have ha0 : 0 ≤ 1 - b a u := by linarith [(hb_bnd a u).2]
        have ha1 : 1 - b a u ≤ 1 := by linarith [(hb_bnd a u).1]
        exact ⟨mul_nonneg ha0 (ih.2 u).1, by nlinarith [(ih.2 u).1, (ih.2 u).2]⟩
  have hprod_props := hprod_all s
  refine ⟨χ, contDiff_const.sub hprod_props.1, fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · dsimp only [χ]; constructor <;> linarith [(hprod_props.2 u).1, (hprod_props.2 u).2]
  · obtain ⟨x, hx_s, hx_b⟩ := mem_iUnion₂.mp (hs_cov hu)
    dsimp only [χ]
    rw [Finset.prod_eq_zero hx_s (by rw [hb_one x hx_b, sub_self]), sub_zero]
  · dsimp only [χ]
    rw [Finset.prod_eq_one fun x _ => by rw [hb_zero x hu, sub_zero], sub_self]

set_option maxHeartbeats 2800000 in
/-- **Engine 3 (`p1bStep3_uniDrv_localized_ambient_cap_genPos_with_tower`)**:
Given a globally embedded cap `C : SmoothCap4D b`, an OAI tower `(T, Φ_emb)`, and an open
localization room `U_loc ⊆ M` containing the compact intersection `range C.disc.core ∩ Φ_emb '' T.support`
(and disjoint from `range b.map`, hence strictly inside `OpenD2`), produces ONE global ambient
diffeomorphism `Φ_gp : SmoothDiffeo4D M` supported inside `U_loc ∩ (C.disc.framing '' (OpenD2 × OpenD2))`
(so `Φ_gp = id` outside `U_loc`, on `range b.map`, and on EVERY set disjoint from `range C.disc.framing`!)
such that pushing `C` forward by `Φ_gp` satisfies `P1BStep2GenericCap` and `P1BStep2GoodTowerHits`
against `T`! -/
theorem p1bStep3_uniDrv_localized_ambient_cap_genPos_with_tower
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hC_inj : Function.Injective C.disc.framing)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (T : Tower) (hT_sub : T.support ⊆ W_amb)
    (hBdy_disj : Disjoint (Set.range b.map) (Φ_emb '' T.support))
    {U_loc : Set M} (hUloc_open : IsOpen U_loc)
    (hHit_Uloc : Set.range C.disc.core ∩ Φ_emb '' T.support ⊆ U_loc) :
    ∃ (Φ_gp : SmoothDiffeo4D M)
      (hΦ_out : ∀ x ∉ U_loc, Φ_gp x = x)
      (hΦ_fr : ∀ x ∉ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) ∈ OpenD2},
        Φ_gp x = x)
      (hΦ_K : Disjoint (Φ_gp '' Set.range C.disc.framing) K_obs)
      (hΦ_fix : ∀ p : attachingRegion, Φ_gp (b.map p) = b.map p),
      let C' : SmoothCap4D b := C.mapDiffeoRel Φ_gp hΦ_K hΦ_fix
      Set.range C'.disc.framing = Set.range C.disc.framing ∧
      P1BStep2GenericCap orient C' ∧
      P1BStep2GoodTowerHits orient C' T Φ_emb := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hT_cpt : IsCompact (Φ_emb '' T.support) :=
    T.compact_support.image_of_continuousOn (hΦ_cd.continuousOn.mono hT_sub)
  have hT_cl : IsClosed (Φ_emb '' T.support) := hT_cpt.isClosed
  have hCore_cont : Continuous (discCoreMap4D C.disc) :=
    C.disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  -- Open handle coordinates `U_open4 = OpenD2 × OpenD2` embedded smoothly via `C.disc.extMap`:
  let U_open4 : Set Euc4 := euc2ProdToEuc4 '' (OpenD2 ×ˢ OpenD2)
  have hUopen4_open : IsOpen U_open4 := by
    have hEq : U_open4 = euc4ToEuc2Prod ⁻¹' (OpenD2 ×ˢ OpenD2) := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, huv, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using huv
      · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    rw [hEq]; exact (isOpen_ball.prod isOpen_ball).preimage continuous_euc4ToEuc2Prod
  have hImg_eq : C.disc.extMap '' U_open4 =
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) ∈ OpenD2} := by
    ext y; constructor
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      let p : StandardHandle := (⟨u, ball_subset_closedBall hu⟩, ⟨v, ball_subset_closedBall hv⟩)
      exact ⟨p, ⟨hu, hv⟩, (C.disc.extMap_eq p).symm⟩
    · rintro ⟨p, ⟨hu, hv⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨(p.1.1, p.2.1), ⟨hu, hv⟩, rfl⟩, C.disc.extMap_eq p⟩
  obtain ⟨inv_C, hFimg_open, hinvC_cd, hinvC_left, hinvC_right, hinvC_mem⟩ :=
    exists_smooth_inverse_of_injOn_immersion hUopen4_open C.disc.contMDiff_extMap.contMDiffOn
      (fun z hz => by
        rcases hz with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        exact C.bij_fderiv (⟨u, ball_subset_closedBall hu⟩, ⟨v, ball_subset_closedBall hv⟩))
      (fun z₁ hz₁ z₂ hz₂ hEq => by
        rcases hz₁ with ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩
        rcases hz₂ with ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩
        let p₁ : StandardHandle := (⟨u₁, ball_subset_closedBall hu₁⟩, ⟨v₁, ball_subset_closedBall hv₁⟩)
        let p₂ : StandardHandle := (⟨u₂, ball_subset_closedBall hu₂⟩, ⟨v₂, ball_subset_closedBall hv₂⟩)
        have h1 : C.disc.framing p₁ = C.disc.framing p₂ := by
          rw [← C.disc.extMap_eq p₁, ← C.disc.extMap_eq p₂]; exact hEq
        exact congrArg handleToEuc4 (hC_inj h1))
  -- Compact hit locus `K_u ⊆ U_u ⊆ OpenD2`!
  let K_u : Set Euc2 := {u ∈ ClosedD2 | discCoreMap4D C.disc u ∈ Φ_emb '' T.support}
  have hKu_cpt : IsCompact K_u :=
    (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_closedBall).inter (hT_cl.preimage hCore_cont)) (fun _ h => h.1)
  let U_u : Set Euc2 := OpenD2 ∩ (discCoreMap4D C.disc ⁻¹' U_loc)
  have hUu_open : IsOpen U_u := isOpen_ball.inter (hUloc_open.preimage hCore_cont)
  have hKu_Uu : K_u ⊆ U_u := by
    intro u ⟨huC, huT⟩
    refine ⟨?_, hHit_Uloc ⟨⟨⟨u, huC⟩, (discCoreMap4D_eq_core C.disc ⟨u, huC⟩).symm⟩, huT⟩⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp huC) ?_
    intro h1
    let p : attachingRegion := ⟨(⟨u, huC⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    exact disjoint_left.mp hBdy_disj ⟨p, ((discCoreMap4D_eq_core C.disc ⟨u, huC⟩).trans (C.disc.agrees_boundary p)).symm⟩ huT
  -- If `K_u = ∅`, `C` already avoids `Φ_emb '' T.support` so `Φ_gp = refl M` works immediately!
  by_cases hKu_emp : K_u = ∅
  · have hDisj_T : Disjoint (Set.range C.disc.core) (Φ_emb '' T.support) := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huT
      have hm : u.1 ∈ K_u := ⟨u.2, by rwa [discCoreMap4D_eq_core]⟩
      rw [hKu_emp] at hm; exact hm
    have hRefl_img : ∀ S : Set M, (SmoothDiffeo4D.refl M) '' S = S := fun S => Set.image_id' S
    have hK_id : Disjoint (SmoothDiffeo4D.refl M '' Set.range C.disc.framing) K_obs := by
      rw [hRefl_img]; exact C.disc.disjoint_K
    refine ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl, hK_id, fun _ => rfl,
      ((C.mapDiffeoRel_image_eq (SmoothDiffeo4D.refl M) hK_id (fun _ => rfl)).1).trans (hRefl_img _),
      fplus06c2_genericCap_of_injective orient _ (fplus06c2_mapDiffeoRel_injective C hC_inj _ _ _),
      p1bStep2_goodTowerHits_of_disjoint orient (by
        rw [(C.mapDiffeoRel_image_eq (SmoothDiffeo4D.refl M) hK_id (fun _ => rfl)).2, hRefl_img]
        exact hDisj_T)⟩
  -- Otherwise `K_u` is nonempty compact inside open `U_u`: choose `K_u ⊆ V_u ⊆ K_1 ⊆ W_u ⊆ closure W_u ⊆ U_u`!
  have hKu_ne : K_u.Nonempty := Set.nonempty_iff_ne_empty.mpr hKu_emp
  obtain ⟨δ_u, hδu0, hδu_sub⟩ := hKu_cpt.exists_thickening_subset_open hUu_open hKu_Uu
  let W_u : Set Euc2 := {u : Euc2 | Metric.infDist u K_u < δ_u / 2}
  have hWu_open : IsOpen W_u := isOpen_lt (Metric.continuous_infDist_pt K_u) continuous_const
  have hWu_cl_sub : closure W_u ⊆ U_u := by
    have hcl : closure W_u ⊆ {u : Euc2 | Metric.infDist u K_u ≤ δ_u / 2} :=
      closure_minimal (fun _ (hu : Metric.infDist _ K_u < δ_u / 2) => le_of_lt hu)
        (isClosed_le (Metric.continuous_infDist_pt K_u) continuous_const)
    intro u hu
    apply hδu_sub
    rw [Metric.mem_thickening_iff_infDist_lt hKu_ne]
    exact (hcl hu).trans_lt (by linarith)
  have hWu_cl_cpt : IsCompact (closure W_u) :=
    (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset isClosed_closure
      (hWu_cl_sub.trans (inter_subset_left.trans ball_subset_closedBall))
  let K_1 : Set Euc2 := {u : Euc2 | Metric.infDist u K_u ≤ δ_u / 4}
  have hK1_cl : IsClosed K_1 := isClosed_le (Metric.continuous_infDist_pt K_u) continuous_const
  have hK1_Wu : K_1 ⊆ W_u := fun _ (hu : Metric.infDist _ K_u ≤ δ_u / 4) => lt_of_le_of_lt hu (by linarith)
  have hK1_cpt : IsCompact K_1 := hWu_cl_cpt.of_isClosed_subset hK1_cl (hK1_Wu.trans subset_closure)
  let V_u : Set Euc2 := {u : Euc2 | Metric.infDist u K_u < δ_u / 8}
  have hVu_open : IsOpen V_u := isOpen_lt (Metric.continuous_infDist_pt K_u) continuous_const
  have hKu_Vu : K_u ⊆ V_u := fun u hu => by
    change Metric.infDist u K_u < δ_u / 8
    rw [Metric.infDist_zero_of_mem hu]; positivity
  have hVu_K1 : V_u ⊆ K_1 := fun u (hu : Metric.infDist u K_u < δ_u / 8) =>
    (le_of_lt hu).trans (by linarith [hδu0])
  -- Cutoff `ψ : Euc2 → ℝ` equal to `1` on `K_1` and `0` outside `W_u`.
  obtain ⟨ψ, hψ_cd, hψ_bnd, hψ_one, hψ_zero⟩ := m204e1_exists_smooth_cutoff_euc2 hK1_cpt hWu_open hK1_Wu
  -- Pick `ε_v ∈ (0, 1 / 4)` so `closure W_u × closedBall 0 (2 * ε_v)` maps into `U_loc` AND `ClosedD2 \ V_u × closedBall 0 ε_v` avoids `Φ_emb '' T.support`!
  let K_w0 : Set Euc4 := euc2ProdToEuc4 '' (closure W_u ×ˢ {(0 : Euc2)})
  have hKw0_cpt : IsCompact K_w0 := (hWu_cl_cpt.prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hKw0_pre : K_w0 ⊆ C.disc.extMap ⁻¹' U_loc := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact (hWu_cl_sub hu).2
  obtain ⟨ε_1, hε1_0, hε1_sub⟩ := hKw0_cpt.exists_thickening_subset_open
    (hUloc_open.preimage C.disc.contMDiff_extMap.continuous) hKw0_pre
  let K_out_u : Set Euc2 := ClosedD2 \ V_u
  have hKoutu_cpt : IsCompact K_out_u := (isCompact_closedBall (0 : Euc2) 1).diff hVu_open
  let K_out4 : Set Euc4 := euc2ProdToEuc4 '' (K_out_u ×ˢ {(0 : Euc2)})
  have hKout4_cpt : IsCompact K_out4 := (hKoutu_cpt.prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hKout4_pre : K_out4 ⊆ C.disc.extMap ⁻¹' (Φ_emb '' T.support)ᶜ := by
    rintro _ ⟨⟨u, w⟩, ⟨⟨huC, huV⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    intro huT; exact huV (hKu_Vu ⟨huC, huT⟩)
  obtain ⟨ε_2, hε2_0, hε2_sub⟩ := hKout4_cpt.exists_thickening_subset_open
    (hT_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hKout4_pre
  let ε_v : ℝ := min (1 / 4 : ℝ) (min (ε_1 / 4) (ε_2 / 2))
  have hεv0 : 0 < ε_v := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hεv_q : ε_v ≤ 1 / 4 := min_le_left _ _
  have hεv_1 : 2 * ε_v < ε_1 := by
    have h := (min_le_right _ _).trans (min_le_left _ _)
    change ε_v ≤ ε_1 / 4 at h; linarith
  have hεv_2 : ε_v < ε_2 := by
    have h := (min_le_right _ _).trans (min_le_right _ _)
    change ε_v ≤ ε_2 / 2 at h; linarith
  have hBox_Uloc : ∀ u ∈ closure W_u, ∀ v : Euc2, ‖v‖ ≤ 2 * ε_v → C.disc.extMap (euc2ProdToEuc4 (u, v)) ∈ U_loc := by
    intro u hu v hv
    apply hε1_sub
    refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le u v u 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at hle
    exact hle.trans_lt (hv.trans_lt hεv_1)
  have hOut_avoid : ∀ u ∈ K_out_u, ∀ v : Euc2, ‖v‖ ≤ ε_v → C.disc.extMap (euc2ProdToEuc4 (u, v)) ∉ Φ_emb '' T.support := by
    intro u hu v hv
    apply hε2_sub
    refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le u v u 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at hle
    exact hle.trans_lt (hv.trans_lt hεv_2)
  -- Radial bump `η : Euc2 → ℝ` equal to `1` on `closedBall 0 (ε_v / 2)` and `0` outside `ball 0 ε_v`.
  let η : Euc2 → ℝ := fun v =>
    1 - Real.smoothTransition ((‖v‖ ^ 2 - (ε_v / 2) ^ 2) / (ε_v ^ 2 - (ε_v / 2) ^ 2))
  have hden_η : 0 < ε_v ^ 2 - (ε_v / 2) ^ 2 := by nlinarith
  have hη_cd : ContDiff ℝ ∞ η :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))
  have hη_bnd (v : Euc2) : 0 ≤ η v ∧ η v ≤ 1 := by
    dsimp only [η]; constructor <;> linarith [Real.smoothTransition.nonneg ((‖v‖ ^ 2 - (ε_v / 2) ^ 2) / (ε_v ^ 2 - (ε_v / 2) ^ 2)),
      Real.smoothTransition.le_one ((‖v‖ ^ 2 - (ε_v / 2) ^ 2) / (ε_v ^ 2 - (ε_v / 2) ^ 2))]
  have hη_one {v : Euc2} (hv : ‖v‖ ≤ ε_v / 2) : η v = 1 := by
    dsimp only [η]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg v]) hden_η.le), sub_zero]
  have hη_zero {v : Euc2} (hv : ε_v ≤ ‖v‖) : η v = 0 := by
    dsimp only [η]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden_η).mpr (by nlinarith [norm_nonneg v])), sub_self]
  -- Global derivative bound `M_η ≥ 1` on `fderiv ℝ η`:
  have hMη_ex : ∃ M_η : ℝ, 1 ≤ M_η ∧ ∀ v : Euc2, ‖fderiv ℝ η v‖ ≤ M_η := by
    have hcont_d : Continuous (fun v : Euc2 => ‖fderiv ℝ η v‖) :=
      (hη_cd.continuous_fderiv (by simp)).norm
    obtain ⟨v_max, -, hv_max⟩ := (isCompact_closedBall (0 : Euc2) (2 * ε_v)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by positivity)⟩ hcont_d.continuousOn
    refine ⟨max 1 ‖fderiv ℝ η v_max‖, le_max_left _ _, fun v => ?_⟩
    by_cases hv : ‖v‖ ≤ 2 * ε_v
    · exact (hv_max (mem_closedBall_zero_iff.mpr hv)).trans (le_max_right _ _)
    · have hev0 : η =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : ε_v < ‖v‖)] with w hw
        exact hη_zero hw.le
      rw [hev0.fderiv_eq, fderiv_const_apply, norm_zero]
      exact (zero_le_one).trans (le_max_left _ _)
  obtain ⟨M_η, hMη_ge1, hMη_bnd⟩ := hMη_ex
  have hMη_pos : 0 < M_η := zero_lt_one.trans_le hMη_ge1
  have hη_lip : ∀ v₁ v₂ : Euc2, |η v₁ - η v₂| ≤ M_η * ‖v₁ - v₂‖ := by
    intro v₁ v₂
    have hlip := convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le (f := η) (C := ⟨M_η, hMη_pos.le⟩)
      (fun x _ => hη_cd.contDiffAt.differentiableAt (by simp))
      (fun x _ => NNReal.coe_le_coe.mp (hMη_bnd x))
    have h1 := hlip.dist_le_mul v₁ (mem_univ _) v₂ (mem_univ _)
    simpa [Real.dist_eq, dist_eq_norm] using h1
  -- Sard ball cover over compact `K_1` (just like `fplus_embeddedCap_genPos_with_tower`)!
  obtain ⟨B, surf, C_c, K_c, curve, hsurf_sm, _hKc_cpt, hcurve_sm, hCov_spec⟩ :=
    p1bStep2_tower_cover_smooth T hW_open hΦ_cd hΦ_inj hΦ_reg hT_sub
  have hLoc : ∀ u₀ ∈ K_1,
      ∃ (ru ηu : ℝ) (Bu : Set Euc2),
        0 < ru ∧ 0 < ηu ∧ MeasureTheory.volume Bu = 0 ∧
        (∀ c ∈ Metric.ball (0 : Euc2) ηu, c ∉ Bu →
          ∀ u ∈ Metric.ball u₀ ru,
            (∀ idx : Fin C_c, ∀ t ∈ K_c idx, C.disc.extMap (euc2ProdToEuc4 (u, c)) ≠ curve idx t) ∧
            (∀ j : Fin B, ∀ y ∈ ClosedD2,
              IsManifoldTransverseAt 4 (fun w => C.disc.extMap (euc2ProdToEuc4 (w, c))) (surf j) u y)) := by
    intro u₀ hu₀
    have hu₀_in : u₀ ∈ OpenD2 := (hWu_cl_sub (subset_closure (hK1_Wu hu₀))).1
    have hbij₀ := C.bij_fderiv (⟨u₀, ball_subset_closedBall hu₀_in⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    choose r_s η_s hr_s hη_s hvol_s using fun j : Fin B =>
      measure_zero_bad_normal_shift_local C.disc.contMDiff_extMap u₀ hbij₀ isOpen_univ (hsurf_sm j).contMDiffOn
    obtain ⟨δ_c, ρ_c, hδc0, hρc0, Bc, hBc_vol, hBc_spec⟩ :=
      fplus06c2_local_curve_bad_shifts_null C.disc hbij₀ curve hcurve_sm
    let r_set : Finset ℝ := insert δ_c (Finset.univ.image r_s)
    let η_set : Finset ℝ := insert ρ_c (Finset.univ.image η_s)
    let ru : ℝ := r_set.min' (Finset.insert_nonempty _ _)
    let ηu : ℝ := η_set.min' (Finset.insert_nonempty _ _)
    have hru0 : 0 < ru := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hδc0
      · rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩; exact hr_s j
    have hηu0 : 0 < ηu := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hρc0
      · rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩; exact hη_s j
    let Bu : Set Euc2 := Bc ∪ ⋃ j : Fin B,
      {c : Euc2 | c ∈ Metric.ball (0 : Euc2) (η_s j) ∧
        ∃ u ∈ Metric.ball u₀ (r_s j), ∃ y ∈ Set.univ,
          C.disc.extMap (euc2ProdToEuc4 (u, c)) = surf j y ∧
          ¬ IsManifoldTransverseAt 4 (fun w => C.disc.extMap (euc2ProdToEuc4 (w, c))) (surf j) u y}
    have hBu_vol : MeasureTheory.volume Bu = 0 :=
      MeasureTheory.measure_union_null hBc_vol (MeasureTheory.measure_iUnion_null hvol_s)
    refine ⟨ru, ηu, Bu, hru0, hηu0, hBu_vol, fun c hc hc_nB u hu => ⟨fun idx t _ hEq => ?_, fun j y _ => ?_⟩⟩
    · have hru_le : ru ≤ δ_c := Finset.min'_le r_set δ_c (Finset.mem_insert_self _ _)
      have hηu_le : ηu ≤ ρ_c := Finset.min'_le η_set ρ_c (Finset.mem_insert_self _ _)
      exact hc_nB (Or.inl (hBc_spec u c ((Metric.mem_ball.mp hu).trans_le hru_le)
        ((mem_ball_zero_iff.mp hc).trans_le hηu_le) ⟨idx, t, hEq⟩))
    · by_contra hnot
      have hEq : C.disc.extMap (euc2ProdToEuc4 (u, c)) = surf j y := by
        by_contra hne; exact hnot fun h => (hne h).elim
      have hru_le : ru ≤ r_s j :=
        Finset.min'_le r_set _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      have hηu_le : ηu ≤ η_s j :=
        Finset.min'_le η_set _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      exact hc_nB (Or.inr (Set.mem_iUnion.mpr ⟨j, Metric.ball_subset_ball hηu_le hc,
        u, Metric.ball_subset_ball hru_le hu, y, trivial, hEq, hnot⟩))
  choose ru ηu Bu hru0 hηu0 hBu_vol hLoc_spec using hLoc
  obtain ⟨F_cov, hF_cov⟩ := hK1_cpt.elim_finite_subcover
    (fun a : K_1 => Metric.ball a.1 (ru a.1 a.2)) (fun _ => isOpen_ball)
    (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hru0 u hu)⟩)
  let c_cap : ℝ := min (ε_v / 2) (1 / (4 * M_η))
  have hccap0 : 0 < c_cap := lt_min (by positivity) (by positivity)
  let η_fin : Finset ℝ := insert c_cap (F_cov.image fun a => ηu a.1 a.2)
  let η_all : ℝ := η_fin.min' (Finset.insert_nonempty _ _)
  have hηall0 : 0 < η_all := by
    rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hccap0
    · rcases Finset.mem_image.mp hx' with ⟨a, _, rfl⟩; exact hηu0 a.1 a.2
  have hηall_cap : η_all ≤ c_cap := Finset.min'_le η_fin _ (Finset.mem_insert_self _ _)
  let Bad : Set Euc2 := ⋃ a ∈ F_cov, Bu a.1 a.2
  have hBad_vol : MeasureTheory.volume Bad = 0 := by
    dsimp only [Bad]
    have hEq : (⋃ a ∈ F_cov, Bu a.1 a.2) = ⋃ a : {x // x ∈ F_cov}, Bu a.1.1 a.1.2 := by
      ext x; simp only [Set.mem_iUnion, Subtype.exists]
    rw [hEq]; exact MeasureTheory.measure_iUnion_null fun a => hBu_vol a.1.1 a.1.2
  have hNonempty : (Metric.ball (0 : Euc2) η_all \ Bad).Nonempty := by
    by_contra hEmp
    have hsub : Metric.ball (0 : Euc2) η_all ⊆ Bad := fun x hx => by
      by_contra hnB; exact hEmp ⟨x, hx, hnB⟩
    exact (Metric.measure_ball_pos MeasureTheory.volume (0 : Euc2) hηall0).ne'
      (MeasureTheory.measure_mono_null hsub hBad_vol)
  obtain ⟨c, hc_ball, hc_nBad⟩ := hNonempty
  have hc_lt_eps : ‖c‖ < ε_v / 2 := (mem_ball_zero_iff.mp hc_ball).trans_le (hηall_cap.trans (min_le_left _ _))
  have hc_lip : M_η * ‖c‖ ≤ 1 / 4 := by
    have h1 : ‖c‖ ≤ 1 / (4 * M_η) := (mem_ball_zero_iff.mp hc_ball).le.trans (hηall_cap.trans (min_le_right _ _))
    have h2 : M_η * (1 / (4 * M_η)) = 1 / 4 := by field_simp [hMη_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left h1 hMη_pos.le]
  -- Build the global `C^∞` diffeomorphism `G_c : Euc4 → Euc4` supported inside `closure W_u × closedBall 0 ε_v`!
  let G_c : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (p.1, p.2 + (ψ p.1 * η p.2) • c)
  have hGc_cd : ContDiff ℝ ∞ G_c :=
    contDiff_euc2ProdToEuc4.comp ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
      ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).add
        (((hψ_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).mul
          (hη_cd.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod))).smul contDiff_const)))
  have hGc_fix_out : ∀ z : Euc4, ((euc4ToEuc2Prod z).1 ∉ W_u ∨ ε_v ≤ ‖(euc4ToEuc2Prod z).2‖) → G_c z = z := by
    intro z hz
    dsimp only [G_c]
    have h0 : ψ (euc4ToEuc2Prod z).1 * η (euc4ToEuc2Prod z).2 = 0 := by
      rcases hz with h1 | h2
      · rw [hψ_zero _ h1, zero_mul]
      · rw [hη_zero h2, mul_zero]
    rw [h0, zero_smul, add_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hGc_inj : Function.Injective G_c := by
    intro z₁ z₂ hEq
    have hp := congrArg euc4ToEuc2Prod hEq
    have hp' : ((euc4ToEuc2Prod z₁).1, (euc4ToEuc2Prod z₁).2 + (ψ (euc4ToEuc2Prod z₁).1 * η (euc4ToEuc2Prod z₁).2) • c) =
        ((euc4ToEuc2Prod z₂).1, (euc4ToEuc2Prod z₂).2 + (ψ (euc4ToEuc2Prod z₂).1 * η (euc4ToEuc2Prod z₂).2) • c) := by
      simpa [G_c, euc4ToEuc2Prod_euc2ProdToEuc4] using hp
    have hu : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := congrArg Prod.fst hp'
    have hv : (euc4ToEuc2Prod z₁).2 + (ψ (euc4ToEuc2Prod z₁).1 * η (euc4ToEuc2Prod z₁).2) • c =
        (euc4ToEuc2Prod z₂).2 + (ψ (euc4ToEuc2Prod z₂).1 * η (euc4ToEuc2Prod z₂).2) • c := congrArg Prod.snd hp'
    rw [← hu] at hv
    have hsub : (euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2 =
        (ψ (euc4ToEuc2Prod z₁).1 * (η (euc4ToEuc2Prod z₂).2 - η (euc4ToEuc2Prod z₁).2)) • c := by
      have h1 : (euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2 =
          (ψ (euc4ToEuc2Prod z₁).1 * η (euc4ToEuc2Prod z₂).2) • c -
          (ψ (euc4ToEuc2Prod z₁).1 * η (euc4ToEuc2Prod z₁).2) • c := by
        rw [sub_eq_sub_iff_add_eq_add]; exact hv.trans (add_comm _ _)
      rw [h1, ← sub_smul, ← mul_sub]
    have hnorm : ‖(euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2‖ ≤
        (1 / 4) * ‖(euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2‖ := by
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_bnd _).1]
      have hηd : |η (euc4ToEuc2Prod z₂).2 - η (euc4ToEuc2Prod z₁).2| ≤
          M_η * ‖(euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2‖ := by
        rw [norm_sub_rev]; exact hη_lip (euc4ToEuc2Prod z₂).2 (euc4ToEuc2Prod z₁).2
      have hψ1 : ψ (euc4ToEuc2Prod z₁).1 ≤ 1 := (hψ_bnd _).2
      have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
      have hmul1 : ψ (euc4ToEuc2Prod z₁).1 * |η (euc4ToEuc2Prod z₂).2 - η (euc4ToEuc2Prod z₁).2| ≤
          1 * (M_η * ‖(euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2‖) :=
        mul_le_mul hψ1 hηd (abs_nonneg _) zero_le_one
      calc ψ (euc4ToEuc2Prod z₁).1 * |η (euc4ToEuc2Prod z₂).2 - η (euc4ToEuc2Prod z₁).2| * ‖c‖
          ≤ 1 * (M_η * ‖(euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2‖) * ‖c‖ :=
            mul_le_mul_of_nonneg_right hmul1 hc0
        _ = (M_η * ‖c‖) * ‖(euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2‖ := by ring
        _ ≤ (1 / 4) * ‖(euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2‖ :=
            mul_le_mul_of_nonneg_right hc_lip (norm_nonneg _)
    have hv_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
      sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg ((euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2)]))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu hv_eq]
  have hGc_surj : Function.Surjective G_c := by
    intro w
    let u := (euc4ToEuc2Prod w).1
    let y := (euc4ToEuc2Prod w).2
    let T_fix : Euc2 → Euc2 := fun v => y - (ψ u * η v) • c
    have hContr : ContractingWith (⟨1 / 4, by norm_num⟩ : NNReal) T_fix := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_⟩
      change ‖(y - (ψ u * η v₁) • c) - (y - (ψ u * η v₂) • c)‖ ≤ (1 / 4 : ℝ) * ‖v₁ - v₂‖
      have h1 : (y - (ψ u * η v₁) • c) - (y - (ψ u * η v₂) • c) = (ψ u * (η v₂ - η v₁)) • c := by
        rw [sub_sub_sub_cancel_left, ← sub_smul, ← mul_sub]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_bnd u).1]
      have hηd : |η v₂ - η v₁| ≤ M_η * ‖v₁ - v₂‖ := by
        rw [norm_sub_rev]; exact hη_lip v₂ v₁
      have hmul1 : ψ u * |η v₂ - η v₁| ≤ 1 * (M_η * ‖v₁ - v₂‖) :=
        mul_le_mul (hψ_bnd u).2 hηd (abs_nonneg _) zero_le_one
      calc ψ u * |η v₂ - η v₁| * ‖c‖
          ≤ 1 * (M_η * ‖v₁ - v₂‖) * ‖c‖ := mul_le_mul_of_nonneg_right hmul1 (norm_nonneg c)
        _ = (M_η * ‖c‖) * ‖v₁ - v₂‖ := by ring
        _ ≤ (1 / 4) * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hc_lip (norm_nonneg _)
    let v_fix := hContr.fixedPoint T_fix
    have hv_fix : T_fix v_fix = v_fix := hContr.fixedPoint_isFixedPt
    refine ⟨euc2ProdToEuc4 (u, v_fix), ?_⟩
    dsimp only [G_c]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsum : v_fix + (ψ u * η v_fix) • c = y := by
      have hEq_fix : y - (ψ u * η v_fix) • c = v_fix := hv_fix
      exact add_eq_of_eq_sub hEq_fix.symm
    rw [hsum, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hGc_bij_fderiv : ∀ z : Euc4, Function.Bijective (fderiv ℝ G_c z) := by
    intro z
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    let ι₂ : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)
    have hinj : Function.Injective (fderiv ℝ G_c z) := by
      intro h₁ h₂ hEq
      have hsub0 : fderiv ℝ G_c z (h₁ - h₂) = 0 := by rw [map_sub, hEq, sub_self]
      let dh := h₁ - h₂
      let du := (euc4ToEuc2Prod dh).1
      let dv := (euc4ToEuc2Prod dh).2
      have hfst : du = 0 := by
        have hcomp : euc4FstCLM ∘ G_c = euc4FstCLM := funext fun w => by
          simp [G_c, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hf1 : fderiv ℝ (euc4FstCLM ∘ G_c) z = euc4FstCLM.comp (fderiv ℝ G_c z) := by
          rw [fderiv_comp z euc4FstCLM.differentiableAt (hGc_cd.contDiffAt.differentiableAt (by simp)), euc4FstCLM.fderiv]
        have hf2 : fderiv ℝ (euc4FstCLM ∘ G_c) z = euc4FstCLM := by rw [hcomp, euc4FstCLM.fderiv]
        have hval := congrArg (fun L : Euc4 →L[ℝ] Euc2 => L dh) (hf2.symm.trans hf1)
        simpa [euc4FstCLM, du, dh, hsub0] using hval
      have hdh_eq : dh = ι₂ dv := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod dh]
        change euc2ProdToEuc4 (du, dv) = euc2ProdToEuc4 (0, dv)
        rw [hfst]
      let g_u : Euc2 → Euc2 := fun w => w + (ψ u * η w) • c
      have hg_eq : (euc4SndCLM ∘ G_c) ∘ (fun w => euc2ProdToEuc4 (u, w)) = g_u := by
        funext w; simp [g_u, G_c, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hshift_cd : HasFDerivAt (fun w : Euc2 => euc2ProdToEuc4 (u, w)) ι₂ v := by
        have h1 : (fun w : Euc2 => euc2ProdToEuc4 (u, w)) = fun w => euc2ProdToEuc4 (u, 0) + ι₂ w := by
          funext w; change euc2ProdToEuc4CLM (u, w) = euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (0, w)
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        rw [h1]
        have h2 := (hasFDerivAt_const (euc2ProdToEuc4 (u, 0)) v).add ι₂.hasFDerivAt
        simpa only [zero_add] using h2
      have hg_fderiv : fderiv ℝ g_u v dv = 0 := by
        have hz_eq : euc2ProdToEuc4 (u, v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
        have hG_at : HasFDerivAt (euc4SndCLM ∘ G_c) (euc4SndCLM.comp (fderiv ℝ G_c z)) (euc2ProdToEuc4 (u, v)) := by
          rw [hz_eq]
          exact euc4SndCLM.hasFDerivAt.comp z (hGc_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        have h1 : HasFDerivAt ((euc4SndCLM ∘ G_c) ∘ (fun w => euc2ProdToEuc4 (u, w)))
            ((euc4SndCLM.comp (fderiv ℝ G_c z)).comp ι₂) v := hG_at.comp v hshift_cd
        rw [hg_eq] at h1
        rw [h1.fderiv]; simp only [ContinuousLinearMap.comp_apply, ← hdh_eq, hsub0, map_zero]
      have hg_formula : fderiv ℝ g_u v dv = dv + (ψ u * fderiv ℝ η v dv) • c := by
        have hηd : HasFDerivAt η (fderiv ℝ η v) v := (hη_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        have hsc : HasFDerivAt (fun w => (ψ u * η w) • c) (((ψ u • fderiv ℝ η v).smulRight c)) v :=
          (hηd.const_mul (ψ u)).smul_const c
        have htot : HasFDerivAt g_u (ContinuousLinearMap.id ℝ Euc2 + ((ψ u • fderiv ℝ η v).smulRight c)) v :=
          (hasFDerivAt_id v).add hsc
        rw [htot.fderiv]; simp
      rw [hg_formula] at hg_fderiv
      have hdv_eq : dv = -((ψ u * fderiv ℝ η v dv) • c) := eq_neg_of_add_eq_zero_left hg_fderiv
      have hdv_norm : ‖dv‖ ≤ (1 / 4) * ‖dv‖ := by
        rw [hdv_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_bnd u).1]
        have hd_le : |fderiv ℝ η v dv| ≤ M_η * ‖dv‖ :=
          ((fderiv ℝ η v).le_opNorm dv).trans (mul_le_mul_of_nonneg_right (hMη_bnd v) (norm_nonneg dv))
        have hmul1 : ψ u * |fderiv ℝ η v dv| ≤ 1 * (M_η * ‖dv‖) :=
          mul_le_mul (hψ_bnd u).2 hd_le (abs_nonneg _) zero_le_one
        calc ψ u * |fderiv ℝ η v dv| * ‖c‖
            ≤ 1 * (M_η * ‖dv‖) * ‖c‖ := mul_le_mul_of_nonneg_right hmul1 (norm_nonneg c)
          _ = (M_η * ‖c‖) * ‖dv‖ := by ring
          _ ≤ (1 / 4) * ‖dv‖ := mul_le_mul_of_nonneg_right hc_lip (norm_nonneg _)
      have hdv0 : dv = 0 := norm_eq_zero.mp (by linarith [norm_nonneg dv])
      have hdh0 : dh = 0 := by rw [hdh_eq, hdv0, map_zero]
      exact sub_eq_zero.mp hdh0
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨G_inv, _, hGinv_cd, hGinv_left, hGinv_right, _⟩ :=
    exists_smooth_inverse_of_injOn_immersion (M := Euc4) isOpen_univ hGc_cd.contMDiff.contMDiffOn
      (fun z _ => by change Function.Bijective (fderiv ℝ (id ∘ G_c) z); simpa using hGc_bij_fderiv z)
      hGc_inj.injOn
  have hGc_univ : G_c '' univ = univ := image_univ.trans hGc_surj.range_eq
  have hGinv_cd' : ContDiff ℝ ∞ G_inv := contMDiff_iff_contDiff.mp <|
    (contMDiffOn_univ.mp (hGc_univ ▸ hGinv_cd))
  have hGinv_L (z : Euc4) : G_inv (G_c z) = z := hGinv_left z (mem_univ _)
  have hGinv_R (w : Euc4) : G_c (G_inv w) = w := hGinv_right w (by rw [hGc_univ]; exact mem_univ w)
  -- Compact support `K_supp = closure W_u × closedBall 0 ε_v ⊆ U_open4`:
  let K_supp : Set Euc4 := euc2ProdToEuc4 '' (closure W_u ×ˢ closedBall (0 : Euc2) ε_v)
  have hKsupp_cpt : IsCompact K_supp :=
    (hWu_cl_cpt.prod (isCompact_closedBall 0 ε_v)).image continuous_euc2ProdToEuc4
  have hKsupp_Uopen4 : K_supp ⊆ U_open4 := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨(u, v), ⟨(hWu_cl_sub hu).1, mem_ball_zero_iff.mpr ?_⟩, rfl⟩
    exact (mem_closedBall_zero_iff.mp hv).trans_lt (hεv_q.trans_lt (by norm_num))
  have hGc_id_out_supp : ∀ z ∉ K_supp, G_c z = z := by
    intro z hz
    apply hGc_fix_out z
    by_contra h
    push Not at h
    exact hz ⟨euc4ToEuc2Prod z, ⟨subset_closure h.1, mem_closedBall_zero_iff.mpr h.2.le⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hGinv_id_out_supp : ∀ z ∉ K_supp, G_inv z = z := by
    intro z hz
    exact hGc_inj ((hGinv_R z).trans (hGc_id_out_supp z hz).symm)
  have hGc_maps_Uopen4 : ∀ z ∈ U_open4, G_c z ∈ U_open4 := by
    intro z hz
    by_cases hK : z ∈ K_supp
    · rcases hK with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      refine ⟨(u, v + (ψ u * η v) • c), ⟨(hWu_cl_sub hu).1, mem_ball_zero_iff.mpr ?_⟩, by
        simp [G_c, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      have h1 : ‖(ψ u * η v) • c‖ ≤ ‖c‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_bnd u).1, abs_of_nonneg (hη_bnd v).1]
        have hle : ψ u * η v ≤ 1 := by nlinarith [(hψ_bnd u).1, (hψ_bnd u).2, (hη_bnd v).1, (hη_bnd v).2]
        nlinarith [norm_nonneg c]
      calc ‖v + (ψ u * η v) • c‖ ≤ ‖v‖ + ‖(ψ u * η v) • c‖ := norm_add_le _ _
        _ ≤ ε_v + ‖c‖ := add_le_add (mem_closedBall_zero_iff.mp hv) h1
        _ < 1 := by linarith [hεv_q, hc_lt_eps]
    · rwa [hGc_id_out_supp z hK]
  have hGinv_maps_Uopen4 : ∀ z ∈ U_open4, G_inv z ∈ U_open4 := by
    intro z hz
    by_cases hK : G_inv z ∈ K_supp
    · exact hKsupp_Uopen4 hK
    · have hEq : G_c (G_inv z) = G_inv z := hGc_id_out_supp _ hK
      rwa [hGinv_R z] at hEq
  -- Push `G_c` to global `SmoothDiffeo4D M` `Φ_gp`!
  let F_img : Set M := C.disc.extMap '' U_open4
  let K_img : Set M := C.disc.extMap '' K_supp
  have hKimg_cpt : IsCompact K_img := hKsupp_cpt.image C.disc.contMDiff_extMap.continuous
  have hKimg_cl : IsClosed K_img := hKimg_cpt.isClosed
  have hKimg_F : K_img ⊆ F_img := image_mono hKsupp_Uopen4
  have hKimg_Uloc : K_img ⊆ U_loc := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact hBox_Uloc u hu v ((mem_closedBall_zero_iff.mp hv).trans (by linarith))
  have hGc_Ksupp_sub : G_c '' K_supp ⊆ K_supp := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hnot
    have h1 := hGinv_id_out_supp (G_c z) hnot
    rw [hGinv_L z] at h1
    exact hnot (h1 ▸ hz)
  let fwd : M → M := fun x => if x ∈ F_img then C.disc.extMap (G_c (inv_C x)) else x
  let bwd : M → M := fun x => if x ∈ F_img then C.disc.extMap (G_inv (inv_C x)) else x
  have hfwd_out_K : ∀ x ∉ K_img, fwd x = x := by
    intro x hx
    dsimp only [fwd]
    split_ifs with hF
    · have hnotK : inv_C x ∉ K_supp := fun h => hx ⟨inv_C x, h, hinvC_right x hF⟩
      rw [hGc_id_out_supp _ hnotK, hinvC_right x hF]
    · rfl
  have hbwd_out_K : ∀ x ∉ K_img, bwd x = x := by
    intro x hx
    dsimp only [bwd]
    split_ifs with hF
    · have hnotK : inv_C x ∉ K_supp := fun h => hx ⟨inv_C x, h, hinvC_right x hF⟩
      rw [hGinv_id_out_supp _ hnotK, hinvC_right x hF]
    · rfl
  have hfwd_F : ∀ x ∈ F_img, fwd x ∈ F_img := fun x hx => by
    dsimp only [fwd]; rw [if_pos hx]
    exact ⟨G_c (inv_C x), hGc_maps_Uopen4 _ (hinvC_mem x hx), rfl⟩
  have hbwd_F : ∀ x ∈ F_img, bwd x ∈ F_img := fun x hx => by
    dsimp only [bwd]; rw [if_pos hx]
    exact ⟨G_inv (inv_C x), hGinv_maps_Uopen4 _ (hinvC_mem x hx), rfl⟩
  have hLR : ∀ x : M, bwd (fwd x) = x := by
    intro x
    by_cases hx : x ∈ F_img
    · have hf : fwd x ∈ F_img := hfwd_F x hx
      dsimp only [bwd, fwd] at hf ⊢
      rw [if_pos hx] at hf ⊢; rw [if_pos hf]
      rw [hinvC_left _ (hGc_maps_Uopen4 _ (hinvC_mem x hx)), hGinv_L, hinvC_right x hx]
    · have hnotK : x ∉ K_img := fun h => hx (hKimg_F h)
      rw [hfwd_out_K x hnotK, hbwd_out_K x hnotK]
  have hRL : ∀ x : M, fwd (bwd x) = x := by
    intro x
    by_cases hx : x ∈ F_img
    · have hb : bwd x ∈ F_img := hbwd_F x hx
      dsimp only [fwd, bwd] at hb ⊢
      rw [if_pos hx] at hb ⊢; rw [if_pos hb]
      rw [hinvC_left _ (hGinv_maps_Uopen4 _ (hinvC_mem x hx)), hGinv_R, hinvC_right x hx]
    · have hnotK : x ∉ K_img := fun h => hx (hKimg_F h)
      rw [hbwd_out_K x hnotK, hfwd_out_K x hnotK]
  have hfwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := by
    intro x
    by_cases hx : x ∈ F_img
    · have hev : fwd =ᶠ[𝓝 x] fun y => C.disc.extMap (G_c (inv_C y)) := by
        filter_upwards [hFimg_open.mem_nhds hx] with y hy; simp [fwd, hy]
      exact ((C.disc.contMDiff_extMap.contMDiffAt.comp _
        (hGc_cd.contMDiff.contMDiffAt.comp _ (hinvC_cd.contMDiffAt (hFimg_open.mem_nhds hx))))).congr_of_eventuallyEq hev
    · have hnotK : x ∉ K_img := fun h => hx (hKimg_F h)
      have hev : fwd =ᶠ[𝓝 x] id := by
        filter_upwards [hKimg_cl.isOpen_compl.mem_nhds hnotK] with y hy; exact hfwd_out_K y hy
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hbwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := by
    intro x
    by_cases hx : x ∈ F_img
    · have hev : bwd =ᶠ[𝓝 x] fun y => C.disc.extMap (G_inv (inv_C y)) := by
        filter_upwards [hFimg_open.mem_nhds hx] with y hy; simp [bwd, hy]
      exact ((C.disc.contMDiff_extMap.contMDiffAt.comp _
        (hGinv_cd'.contMDiff.contMDiffAt.comp _ (hinvC_cd.contMDiffAt (hFimg_open.mem_nhds hx))))).congr_of_eventuallyEq hev
    · have hnotK : x ∉ K_img := fun h => hx (hKimg_F h)
      have hev : bwd =ᶠ[𝓝 x] id := by
        filter_upwards [hKimg_cl.isOpen_compl.mem_nhds hnotK] with y hy; exact hbwd_out_K y hy
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let Φ_gp : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := fwd
          invFun := bwd
          left_inv := hLR
          right_inv := hRL
          continuous_toFun := hfwd_cd.continuous
          continuous_invFun := hbwd_cd.continuous }
      contMDiff_fwd := hfwd_cd
      contMDiff_bwd := hbwd_cd }
  have hΦ_out : ∀ x ∉ U_loc, Φ_gp x = x := fun x hx => hfwd_out_K x fun h => hx (hKimg_Uloc h)
  have hΦ_fr : ∀ x ∉ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) ∈ OpenD2},
      Φ_gp x = x := fun x hx => hfwd_out_K x fun h => hx (hImg_eq ▸ hKimg_F h)
  have hΦ_range_fr : Φ_gp '' Set.range C.disc.framing = Set.range C.disc.framing := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hF : x ∈ F_img
      · exact (hImg_eq ▸ hfwd_F x hF).elim fun p ⟨_, hpEq⟩ => ⟨p, hpEq⟩
      · rw [hfwd_out_K x fun h => hF (hKimg_F h)]; exact hx
    · intro x hx
      refine ⟨bwd x, ?_, hRL x⟩
      by_cases hF : x ∈ F_img
      · exact (hImg_eq ▸ hbwd_F x hF).elim fun p ⟨_, hpEq⟩ => ⟨p, hpEq⟩
      · rw [hbwd_out_K x fun h => hF (hKimg_F h)]; exact hx
  have hΦ_K : Disjoint (Φ_gp '' Set.range C.disc.framing) K_obs := by
    rw [hΦ_range_fr]; exact C.disc.disjoint_K
  have hΦ_fix : ∀ p : attachingRegion, Φ_gp (b.map p) = b.map p := fun p =>
    hΦ_fr (b.map p) fun h => disjoint_left.mp C.open_disj_bdy (by
      rcases h with ⟨q, ⟨hq1, _⟩, hqEq⟩; exact ⟨q, hq1, hqEq⟩) ⟨p, rfl⟩
  let C' : SmoothCap4D b := C.mapDiffeoRel Φ_gp hΦ_K hΦ_fix
  have hC'_inj : Function.Injective C'.disc.framing :=
    fplus06c2_mapDiffeoRel_injective C hC_inj Φ_gp hΦ_K hΦ_fix
  have hC'_core_inj : Function.Injective C'.disc.core := fun u v hEq => congrArg Prod.fst (hC'_inj hEq)
  have hC'_core_on_Open : ∀ u ∈ OpenD2, discCoreMap4D C'.disc u =
      C.disc.extMap (euc2ProdToEuc4 (u, (ψ u * η 0) • c)) := by
    intro u hu
    have hz : euc2ProdToEuc4 (u, 0) ∈ U_open4 := ⟨(u, 0), ⟨hu, by simp [OpenD2]⟩, rfl⟩
    have hF : C.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ F_img := ⟨_, hz, rfl⟩
    change Φ_gp (C.disc.extMap (euc2ProdToEuc4 (u, 0))) = _
    change fwd (C.disc.extMap (euc2ProdToEuc4 (u, 0))) = _
    dsimp only [fwd]
    rw [if_pos hF, hinvC_left _ hz]
    simp [G_c, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hη0_one : η 0 = 1 := hη_one (by rw [norm_zero]; positivity)
  -- Verify `P1BStep2TowerTransvAt` at EVERY `u : ClosedD2`!
  have hC'_transv : ∀ u : ClosedD2, P1BStep2TowerTransvAt orient (discCoreMap4D C'.disc) u.1 T Φ_emb := by
    intro u
    by_cases hu : u.1 ∈ V_u
    · have hu_K1 : u.1 ∈ K_1 := hVu_K1 hu
      obtain ⟨a, haF, hua⟩ := Set.mem_iUnion₂.mp (hF_cov hu_K1)
      have hc_a : c ∈ Metric.ball (0 : Euc2) (ηu a.1 a.2) :=
        Metric.ball_subset_ball
          (Finset.min'_le η_fin _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ haF))) hc_ball
      have hc_nBa : c ∉ Bu a.1 a.2 := fun h => hc_nBad (Set.mem_biUnion haF h)
      have hspec := hLoc_spec a.1 a.2 c hc_a hc_nBa u.1 hua
      have hev : discCoreMap4D C'.disc =ᶠ[𝓝 u.1] fun w => C.disc.extMap (euc2ProdToEuc4 (w, c)) := by
        filter_upwards [hVu_open.mem_nhds hu] with w hw
        have hw_K1 : w ∈ K_1 := hVu_K1 hw
        have hw_open : w ∈ OpenD2 := (hWu_cl_sub (subset_closure (hK1_Wu hw_K1))).1
        rw [hC'_core_on_Open w hw_open, hψ_one w hw_K1, hη0_one, mul_one, one_smul]
      refine hCov_spec orient (discCoreMap4D C'.disc) u.1 (fun idx t ht => ?_) (fun j y hy => ?_)
      · rw [hev.eq_of_nhds]; exact hspec.1 idx t ht
      · exact fplus06c2_transv_congr_left hev (hspec.2 j y hy)
    · refine fplus06c2_towerTransvAt_vac orient T (discCoreMap4D C'.disc) u.1 ?_
      by_cases huO : u.1 ∈ OpenD2
      · rw [hC'_core_on_Open u.1 huO, hη0_one, mul_one]
        have hnorm_sc : ‖ψ u.1 • c‖ ≤ ε_v := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_bnd u.1).1]
          calc ψ u.1 * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right (hψ_bnd u.1).2 (norm_nonneg c)
            _ = ‖c‖ := one_mul _
            _ ≤ ε_v := by linarith [hc_lt_eps, hεv0]
        exact hOut_avoid u.1 ⟨u.2, hu⟩ (ψ u.1 • c) hnorm_sc
      · have h1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp (by simpa [OpenD2] using huO))
        let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
        have hpt : discCoreMap4D C'.disc u.1 = b.map pa := by
          rw [discCoreMap4D_eq_core C'.disc u]; exact C'.disc.agrees_boundary pa
        rw [hpt]; exact fun hm => disjoint_left.mp hBdy_disj ⟨pa, rfl⟩ hm
  refine ⟨Φ_gp, hΦ_out, hΦ_fr, hΦ_K, hΦ_fix,
    ((C.mapDiffeoRel_image_eq Φ_gp hΦ_K hΦ_fix).1).trans hΦ_range_fr,
    fplus06c2_genericCap_of_injective orient C' hC'_inj,
    fplus06c2_goodTowerHits_of_transv orient hK_obs C' hC'_core_inj hW_open hΦ_cd hΦ_inj hΦ_reg T hT_sub hBdy_disj hC'_transv⟩

end LocalizedAmbientGenPos

/-! ## Section 4 — Single-Handle Ambient Push-Down & Patch Slide (`Engine 4`) -/

section SingleHandleAmbient

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 3600000 in
/-- **Engine 4 (`p1bStep3_uniDrv_singleHandle_ambient_pushDown_and_slide`)**:
Given ONE handle `(T = Tower.attach r₃ h₃, F_patch, z_patch)` and a finite family of globally
embedded, pairwise framing-disjoint caps `C : Fin n → SmoothCap4D (b_C i)` whose cores avoid
`Z_prot` on `T.support` (i.e. `range (C i).disc.core ∩ Φ_emb '' T.support` is disjoint from
`closure Z_prot ∪ K_Bg`), produces ONE ambient diffeomorphism `Φ_h : SmoothDiffeo4D M` supported
in `Ω_inner` and fixing `Z_prot` pointwise, such that pushing `C i` forward by `Φ_h` clears
`towerAboveRoot T` completely and lands ALL hits on `r₃` transversely inside `F_patch.core '' OpenD2`
avoiding `closedBall z_g r_g`! -/
theorem p1bStep3_uniDrv_singleHandle_ambient_pushDown_and_slide
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (T : Tower) (r₃ : TowerStage .uncapped) (h₃ : r₃.Outlet → Tower)
    (hT_eq : T = Tower.attach r₃ h₃) (hT_adm : T.Admissible) (hT_sub : T.support ⊆ W_amb)
    {b_F : FramedDiskBoundary M K_obs} (F_patch : CInfFramedDisc b_F) (z_patch : ClosedD2 → ℂ)
    (hF_inj : Function.Injective F_patch.framing)
    (hz_cont : Continuous z_patch)
    (hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = Φ_emb (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch x))))
    (hF_transv_of_plane : ∀ (α : Euc2 → M) (y x : Euc2) (hx : x ∈ OpenD2),
      α y = discCoreMap4D F_patch x →
      manifoldTransverseSign4D orient α
        (fun u => p1bStep2_planeChartMap r₃.surface Φ_emb (euc2ProdToEuc4 (u, 0)))
        y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
      manifoldTransverseSign4D orient α (discCoreMap4D F_patch) y x ≠ 0)
    (z_g : ℂ) {r_g : ℝ} (hrg_pos : 0 < r_g)
    (hBg_sub : closedBall z_g r_g ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2))
    (x_safe : Euc2) (hxsafe_open : x_safe ∈ OpenD2)
    (hxsafe_nBg : z_patch ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ ∉ closedBall z_g r_g)
    {n : ℕ} {b_C : Fin n → FramedDiskBoundary M K_obs}
    (C : ∀ i : Fin n, SmoothCap4D (b_C i))
    (hC_inj : ∀ i, Function.Injective (C i).disc.framing)
    (hC_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C i₁).disc.framing) (Set.range (C i₂).disc.framing))
    (hBdy_disj_T : ∀ i, Disjoint (Set.range (b_C i).map) (Φ_emb '' T.support))
    (hC_disj_Bg : ∀ i, Disjoint (Set.range (C i).disc.core)
      (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' closedBall z_g r_g))))
    {Ω_inner Z_prot O_bdy : Set M}
    (hΩ_open : IsOpen Ω_inner) (hT_Ω : Φ_emb '' T.support ⊆ Ω_inner)
    (hObdy_open : IsOpen O_bdy) (hObdy_sub : ∀ i, Set.range (b_C i).map ⊆ O_bdy)
    (hObdy_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hC_hit_disj_clZ : ∀ i, Disjoint (Set.range (C i).disc.core ∩ Φ_emb '' T.support) (closure Z_prot))
    (hZ_disj_act : Disjoint (closure Z_prot) (Φ_emb '' p1bStep2_towerActiveAboveRoot T))
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) \ closedBall z_g r_g)))))
    (hZ_disj_tor : ∀ p ∈ r₃.surface.sites.sites, Disjoint (closure Z_prot)
      (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))))) :
    ∃ (Φ_h : SmoothDiffeo4D M)
      (_hΦ_out : ∀ x ∉ Ω_inner, Φ_h x = x)
      (_hΦ_Z : ∀ x ∈ Z_prot, Φ_h x = x)
      (hΦ_K : ∀ i, Disjoint (Φ_h '' Set.range (C i).disc.framing) K_obs)
      (hΦ_fix : ∀ i (p : attachingRegion), Φ_h ((b_C i).map p) = (b_C i).map p)
      (m : ℕ) (own : Fin m → Fin n) (x_s : Fin m → ClosedD2) (u_s : Fin m → Euc2) (r_0 : Fin m → ℝ)
      (hus_open : ∀ k, u_s k ∈ OpenD2),
      let C' : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i => (C i).mapDiffeoRel Φ_h (hΦ_K i) (hΦ_fix i)
      (∀ i, Disjoint (Set.range (C' i).disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T)) ∧
      (∀ k, 0 < r_0 k) ∧
      (∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → own k₁ = own k₂ → 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖) ∧
      Function.Injective u_s ∧
      (∀ k, z_patch ⟨u_s k, ball_subset_closedBall (hus_open k)⟩ ∉ closedBall z_g r_g) ∧
      (∀ k, (C' (own k)).disc.core (x_s k) = F_patch.extMap (euc2ProdToEuc4 (u_s k, 0))) ∧
      (∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (C' (own k)).disc)
        (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (x_s k).1 (u_s k)) ∧
      (∀ (i : Fin n) (x : ClosedD2), (C' i).disc.core x ∈ Φ_emb '' r₃.surface.image →
        ∃ k : Fin m, own k = i ∧ x = x_s k) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hImg_sub : r₃.surface.image ⊆ W_amb :=
    (hT_eq ▸ r₃.body.trans (Tower.stage h₃)).trans hT_sub
  have hImg_Ω : Φ_emb '' r₃.surface.image ⊆ Ω_inner :=
    (image_mono (hT_eq ▸ r₃.body.trans (Tower.stage h₃))).trans hT_Ω
  have hAct_sub : p1bStep2_towerActiveAboveRoot T ⊆ p1bStep2_towerAboveRoot T :=
    p1bStep2_towerActiveAboveRoot_sub_aboveRoot hT_adm
  have hReg_disj_above : Disjoint (Φ_emb '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior))
      (Φ_emb '' p1bStep2_towerAboveRoot T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    have hy₁W : y₁ ∈ W_amb := by rcases hy₁ with ⟨x, hx, rfl⟩; exact hImg_sub ⟨x, hx.1.1, rfl⟩
    have hy₂W : y₂ ∈ W_amb := by
      have hs : p1bStep2_towerAboveRoot T ⊆ T.support := by
        rw [hT_eq, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
      exact hT_sub (hs hy₂)
    have h12 : y₁ = y₂ := hΦ_inj hy₁W hy₂W hEq.symm
    exact Set.disjoint_left.mp (fplus06c2_regularInterior_disj_towerAboveRoot r₃ h₃ (hT_eq ▸ hT_adm))
      hy₁ (h12 ▸ (hT_eq ▸ hy₂))
  let K_Bg : Set M := Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' closedBall z_g r_g))
  have hBg_cpt : IsCompact K_Bg := by
    let K_bgE : Set Euc2 := complexToEuc2CLE_A8 '' closedBall z_g r_g
    have hKbgE_cpt : IsCompact K_bgE := (isCompact_closedBall z_g r_g).image complexToEuc2CLE_A8.continuous
    have hKbgE_src : ∀ u ∈ K_bgE, complexToEuc2CLE_A8.symm u ∈ r₃.surface.sites.planeChartSource := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      exact fplus06c2_rem34_sub_chart r₃.surface.sites (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hBg_sub hz).2)
    have hKbgE_disk : ∀ u ∈ K_bgE, ‖u‖ ≤ 1 := by
      rintro _ ⟨z, hz, rfl⟩
      rw [complexToEuc2CLE_A8_norm]; exact (mem_ball_zero_iff.mp (hBg_sub hz).1).le
    obtain ⟨W_bg, _, _, hrb0, _, _, hFbg_cd, _, _, _, _, _, hBox_bg⟩ :=
      p1bStep2_framedSurface_planeChart r₃.surface hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hKbgE_cpt hKbgE_src hKbgE_disk
    let K_bg4 : Set Euc4 := euc2ProdToEuc4 '' (K_bgE ×ˢ {(0 : Euc2)})
    have hKbg4_cpt : IsCompact K_bg4 := (hKbgE_cpt.prod isCompact_singleton).image continuous_euc2ProdToEuc4
    have hKbg4_W : K_bg4 ⊆ W_bg := by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      exact hBox_bg u hu 0 (by simpa using hrb0)
    have hEq_bg : K_Bg = p1bStep2_planeChartMap r₃.surface Φ_emb '' K_bg4 := by
      ext y; constructor
      · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        refine ⟨euc2ProdToEuc4 (complexToEuc2CLE_A8 z, 0), ⟨(complexToEuc2CLE_A8 z, 0), ⟨⟨z, hz, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        unfold p1bStep2_planeChartMap FramedSurface.parametrization HandleSites.thickenedBase
        simp
      · rintro ⟨_, ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        refine ⟨r₃.surface.parametrization (r₃.surface.sites.planeInclusion z), ⟨_, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
        unfold p1bStep2_planeChartMap FramedSurface.parametrization HandleSites.thickenedBase
        simp
    rw [hEq_bg]; exact hKbg4_cpt.image_of_continuousOn (hFbg_cd.continuousOn.mono hKbg4_W)
  have hBg_disj_act : Disjoint K_Bg (Φ_emb '' p1bStep2_towerActiveAboveRoot T) := by
    refine (hReg_disj_above.mono_right (image_mono hAct_sub)).mono_left (image_mono (image_mono ?_))
    rintro _ ⟨z, hz, rfl⟩
    have hsrc := fplus06c2_rem34_sub_chart r₃.surface.sites (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hBg_sub hz).2)
    exact (r₃.surface.sites.planeInclusion_regularInterior hsrc).mpr (mem_ball_zero_iff.mp (hBg_sub hz).1)
  have mkK (Φ : SmoothDiffeo4D M) (hZ : ∀ x ∈ Z_prot, Φ x = x) (i : Fin n) :
      Disjoint (Φ '' Set.range (C i).disc.framing) K_obs := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
    have hEq : Φ x = x := Φ.injective (hZ (Φ x) (hK_Z hK))
    exact Set.disjoint_left.mp (C i).disc.disjoint_K hx (hEq ▸ hK)
  have mkFix (Φ : SmoothDiffeo4D M) (hZ : ∀ x ∈ Z_prot, Φ x = x) (i : Fin n) (p : attachingRegion) :
      Φ ((b_C i).map p) = (b_C i).map p := hZ _ (hObdy_Z (hObdy_sub i ⟨p, rfl⟩))
  -- Phase A: Inductive ambient push-down for `k = 0 .. n` fixing `Ω_innerᶜ`, `closure Z_prot`, and `K_Bg`!
  have hPhaseA : ∀ k : ℕ, k ≤ n →
      ∃ (Φ : SmoothDiffeo4D M)
        (hΦ_out : ∀ x ∉ Ω_inner, Φ x = x)
        (hΦ_clZ : ∀ x ∈ closure Z_prot, Φ x = x)
        (hΦ_Bg : ∀ x ∈ K_Bg, Φ x = x),
        let hΦ_Z : ∀ x ∈ Z_prot, Φ x = x := fun x hx => hΦ_clZ x (subset_closure hx)
        let C_k : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i => (C i).mapDiffeoRel Φ (mkK Φ hΦ_Z i) (mkFix Φ hΦ_Z i)
        (∀ i : Fin n, i.1 < k →
          Disjoint (Set.range (C_k i).disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T) ∧
          P1BStep2GoodSurfaceHits orient (C_k i) r₃.surface Φ_emb) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hkle
      obtain ⟨Φ_k, hΦk_out, hΦk_clZ, hΦk_Bg, hCk_done⟩ := ih (Nat.le_of_succ_le hkle)
      have hΦk_Z : ∀ x ∈ Z_prot, Φ_k x = x := fun x hx => hΦk_clZ x (subset_closure hx)
      let C_k : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
        (C i).mapDiffeoRel Φ_k (mkK Φ_k hΦk_Z i) (mkFix Φ_k hΦk_Z i)
      have hCk_inj (i : Fin n) : Function.Injective (C_k i).disc.framing :=
        fplus06c2_mapDiffeoRel_injective (C i) (hC_inj i) Φ_k _ _
      have hCk_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C_k i₁).disc.framing) (Set.range (C_k i₂).disc.framing) := by
        intro i₁ i₂ hne
        rw [(C i₁).mapDiffeoRel_image_eq Φ_k _ _ |>.1, (C i₂).mapDiffeoRel_image_eq Φ_k _ _ |>.1, Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
        exact Set.disjoint_left.mp (hC_pw hne) ha (Φ_k.injective hEq ▸ hb)
      let i₀ : Fin n := ⟨k, hkle⟩
      -- Substep A1: Localized ambient general position `Φ_gp` on `C_k i₀` fixing `Ω_innerᶜ ∪ closure Z_prot ∪ K_Bg` and all other `C_k j`!
      let U_loc : Set M := Ω_inner \ (closure Z_prot ∪ K_Bg)
      have hUloc_open : IsOpen U_loc := hΩ_open.sdiff (isClosed_closure.union hBg_cpt.isClosed)
      have hHit_Uloc : Set.range (C_k i₀).disc.core ∩ Φ_emb '' T.support ⊆ U_loc := by
        rintro y ⟨hyC, hyT⟩
        refine ⟨hT_Ω hyT, fun hBad => ?_⟩
        rw [(C i₀).mapDiffeoRel_image_eq Φ_k _ _ |>.2] at hyC
        rcases hyC with ⟨x, hxC, rfl⟩
        rcases hBad with hZ | hB
        · have hxEq : Φ_k x = x := Φ_k.injective (hΦk_clZ (Φ_k x) hZ)
          exact Set.disjoint_left.mp (hC_hit_disj_clZ i₀) ⟨hxC, hxEq.symm ▸ hyT⟩ (hxEq ▸ hZ)
        · have hxEq : Φ_k x = x := Φ_k.injective (hΦk_Bg (Φ_k x) hB)
          exact Set.disjoint_left.mp (hC_disj_Bg i₀) hxC (hxEq ▸ hB)
      obtain ⟨Φ_gp, hΦgp_out, hΦgp_fr, hΦgp_K0, hΦgp_fix0, hCgp_rng, hCgp_gen, hCgp_good⟩ :=
        p1bStep3_uniDrv_localized_ambient_cap_genPos_with_tower orient hK_obs (C_k i₀) (hCk_inj i₀)
          hW_open hΦ_cd hΦ_inj hΦ_reg T hT_sub (hBdy_disj_T i₀) hUloc_open hHit_Uloc
      have hΦgp_Ω : ∀ x ∉ Ω_inner, Φ_gp x = x := fun x hx => hΦgp_out x fun h => hx h.1
      have hΦgp_clZ : ∀ x ∈ closure Z_prot, Φ_gp x = x := fun x hx => hΦgp_out x fun h => h.2 (Or.inl hx)
      have hΦgp_Bg : ∀ x ∈ K_Bg, Φ_gp x = x := fun x hx => hΦgp_out x fun h => h.2 (Or.inr hx)
      have hΦgp_other (j : Fin n) (hne : j ≠ i₀) (x : M) (hx : x ∈ Set.range (C_k j).disc.framing) : Φ_gp x = x :=
        hΦgp_fr x fun h => Set.disjoint_left.mp (hCk_pw hne) hx (image_subset_range _ _ h)
      let C_gp : SmoothCap4D (b_C i₀) := (C_k i₀).mapDiffeoRel Φ_gp hΦgp_K0 hΦgp_fix0
      -- Substep A2: Push `C_gp` down `T` onto `r₃.surface` fixing `closure Z_prot ∪ K_Bg ∪ ⋃_{j < k} range (C_k j).core`!
      let K_prev : Set M := ⋃ j : {j : Fin n // j.1 < k}, Set.range (C_k j.1).disc.core
      have hKprev_cpt : IsCompact K_prev :=
        isCompact_iUnion fun j => isCompact_range (C_k j.1).disc.core.continuous
      let Z_ext : Set M := closure Z_prot ∪ K_Bg ∪ K_prev
      have hZext_cl : IsClosed Z_ext := (isClosed_closure.union hBg_cpt.isClosed).union hKprev_cpt.isClosed
      have hZext_disj_act : Disjoint (closure Z_ext) (Φ_emb '' p1bStep2_towerActiveAboveRoot T) := by
        rw [hZext_cl.closure_eq, disjoint_union_left, disjoint_union_left]
        refine ⟨⟨hZ_disj_act, hBg_disj_act⟩, disjoint_iUnion_left.mpr fun j =>
          (hCk_done j.1 j.2).1.mono_right (image_mono hAct_sub)⟩
      let X_ext : Set M := ⋃ j : {j : Fin n // j.1 < k}, (Set.range (C_k j.1).disc.core ∩ Φ_emb '' r₃.surface.image)
      have hXext_fin : X_ext.Finite :=
        Set.finite_iUnion fun j => ((hCk_done j.1 j.2).2.1.image (C_k j.1).disc.core).subset (by
          rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)
      have hXext_disj_above : Disjoint X_ext (Φ_emb '' p1bStep2_towerAboveRoot T) :=
        disjoint_iUnion_left.mpr fun j => hReg_disj_above.mono_left (by
          rintro _ ⟨⟨u, rfl⟩, huS⟩
          obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := (hCk_done j.1 j.2).2.2 u huS
          exact ⟨r₃.surface.parametrization x, ⟨x, hx_reg, rfl⟩, hx_eq⟩)
      obtain ⟨Φ_pd, C_pd, O_keep, _, hOk_open, hOk_sub, hΦpd_out, hΦpd_Zext, hΦpd_Ok, _, _, _, hCpd_pt,
          _, _, _, hCpd_disjAbove, hCpd_goodS, _, _, _, _⟩ :=
        p1bStep2_pushDown_tower_to_root orient hW_open hΦ_cd hΦ_inj hΦ_reg T r₃ h₃ hT_eq hT_adm hT_sub
          C_gp hΩ_open hT_Ω hObdy_open (hObdy_sub i₀)
          (hObdy_Z.trans (subset_closure.trans (subset_union_left.trans subset_union_left)))
          (hK_Z.trans (subset_closure.trans (subset_union_left.trans subset_union_left)))
          hZext_disj_act hXext_fin hXext_disj_above hCgp_gen hCgp_good
      -- Compose `Φ_next := Φ_k.trans (Φ_gp.trans Φ_pd)`!
      let Φ_step : SmoothDiffeo4D M := Φ_gp.trans Φ_pd
      let Φ_next : SmoothDiffeo4D M := Φ_k.trans Φ_step
      have hΦnext_out : ∀ x ∉ Ω_inner, Φ_next x = x := fun x hx => by
        change Φ_pd (Φ_gp (Φ_k x)) = x; rw [hΦk_out x hx, hΦgp_Ω x hx, hΦpd_out x hx]
      have hΦnext_clZ : ∀ x ∈ closure Z_prot, Φ_next x = x := fun x hx => by
        change Φ_pd (Φ_gp (Φ_k x)) = x
        rw [hΦk_clZ x hx, hΦgp_clZ x hx, hΦpd_Zext x (Or.inl (Or.inl hx))]
      have hΦnext_Bg : ∀ x ∈ K_Bg, Φ_next x = x := fun x hx => by
        change Φ_pd (Φ_gp (Φ_k x)) = x
        rw [hΦk_Bg x hx, hΦgp_Bg x hx, hΦpd_Zext x (Or.inl (Or.inr hx))]
      refine ⟨Φ_next, hΦnext_out, hΦnext_clZ, hΦnext_Bg, fun i hi => ?_⟩
      dsimp only
      let hΦn_Z : ∀ x ∈ Z_prot, Φ_next x = x := fun x hx => hΦnext_clZ x (subset_closure hx)
      let C_next : ∀ j : Fin n, SmoothCap4D (b_C j) := fun j =>
        (C j).mapDiffeoRel Φ_next (mkK Φ_next hΦn_Z j) (mkFix Φ_next hΦn_Z j)
      have hCn_core_pt (j : Fin n) (u : ClosedD2) : (C_next j).disc.core u = Φ_pd (Φ_gp ((C_k j).disc.core u)) := rfl
      have hCn_coreMap (j : Fin n) (u : Euc2) :
          discCoreMap4D (C_next j).disc u = Φ_pd (Φ_gp (discCoreMap4D (C_k j).disc u)) := rfl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i ≠ i₀ := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
        have hFix_core (u : ClosedD2) : (C_next i).disc.core u = (C_k i).disc.core u := by
          rw [hCn_core_pt i u, hΦgp_other i hne _ ((C_k i).disc.range_core_subset ⟨u, rfl⟩)]
          exact hΦpd_Zext _ (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, ⟨u, rfl⟩⟩))
        have hRange_core : Set.range (C_next i).disc.core = Set.range (C_k i).disc.core := by
          ext y; simp [hFix_core]
        refine ⟨hRange_core ▸ (hCk_done i hlt).1, ?_, fun u hu => ?_⟩
        · have hSetEq : {u : ClosedD2 | (C_next i).disc.core u ∈ Φ_emb '' r₃.surface.image} =
              {u : ClosedD2 | (C_k i).disc.core u ∈ Φ_emb '' r₃.surface.image} := by
            ext u; simp [hFix_core]
          rw [hSetEq]; exact (hCk_done i hlt).2.1
        · rw [hFix_core u] at hu
          obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sgn⟩ := (hCk_done i hlt).2.2 u hu
          have hu_Ok : (C_k i).disc.core u ∈ O_keep :=
            hOk_sub (Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, ⟨u, rfl⟩, hu⟩))
          have hStep_fix : ∀ z ∈ O_keep ∩ (Set.range (C_k i₀).disc.framing)ᶜ, Φ_step z = z := fun z ⟨hz1, hz2⟩ => by
            change Φ_pd (Φ_gp z) = z
            rw [hΦgp_fr z fun h => hz2 (image_subset_range _ _ h), hΦpd_Ok z hz1]
          have hOpen_keep : IsOpen (O_keep ∩ (Set.range (C_k i₀).disc.framing)ᶜ) :=
            hOk_open.inter (isCompact_range (C_k i₀).disc.framing.continuous).isClosed.isOpen_compl
          have hu_in : (C_k i).disc.core u ∈ O_keep ∩ (Set.range (C_k i₀).disc.framing)ᶜ :=
            ⟨hu_Ok, fun h => Set.disjoint_left.mp (hCk_pw hne) ((C_k i).disc.range_core_subset ⟨u, rfl⟩) h⟩
          have hev : discCoreMap4D (C_next i).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_k i).disc := by
            have h1 : discCoreMap4D (C_next i).disc = fun w => Φ_step (discCoreMap4D (C_k i).disc w) := by
              funext w; exact hCn_coreMap i w
            rw [h1]
            exact p1bStep2_diffeo_ev_eq_at (C_k i) Φ_step hOpen_keep hStep_fix hu_in
          refine ⟨huO, fun v hv => huniq v (by rwa [hFix_core v, hFix_core u] at hv),
            x, hx_reg, hx_eq.trans (hFix_core u).symm, ?_⟩
          rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient r₃.surface Φ_emb x hev]
      · have hi_eq : i = i₀ := Fin.ext heq; subst hi_eq
        have hCoreEq : discCoreMap4D (C_next i₀).disc = discCoreMap4D C_pd.disc := by
          funext u; rw [hCn_coreMap i₀ u, hCpd_pt u]; rfl
        have hCorePt (u : ClosedD2) : (C_next i₀).disc.core u = C_pd.disc.core u := by
          rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCoreEq]
        have hRangeEq : Set.range (C_next i₀).disc.core = Set.range C_pd.disc.core := by
          ext y; simp [hCorePt]
        refine ⟨hRangeEq ▸ hCpd_disjAbove, ?_, fun u hu => ?_⟩
        · have hSetEq : {u : ClosedD2 | (C_next i₀).disc.core u ∈ Φ_emb '' r₃.surface.image} =
              {u : ClosedD2 | C_pd.disc.core u ∈ Φ_emb '' r₃.surface.image} := by
            ext u; simp [hCorePt]
          rw [hSetEq]; exact hCpd_goodS.1
        · rw [hCorePt u] at hu
          obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sgn⟩ := hCpd_goodS.2 u hu
          refine ⟨huO, fun v hv => huniq v (by rwa [hCorePt v, hCorePt u] at hv),
            x, hx_reg, hx_eq.trans (hCorePt u).symm, ?_⟩
          rwa [hCoreEq]
  -- Extract Phase A output `Φ_A`, `C_A`!
  obtain ⟨Φ_A, hΦA_out, hΦA_clZ, hΦA_Bg, hCA_done⟩ := hPhaseA n le_rfl
  have hΦA_Z : ∀ x ∈ Z_prot, Φ_A x = x := fun x hx => hΦA_clZ x (subset_closure hx)
  let C_A : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
    (C i).mapDiffeoRel Φ_A (mkK Φ_A hΦA_Z i) (mkFix Φ_A hΦA_Z i)
  have hCA_inj (i : Fin n) : Function.Injective (C_A i).disc.framing :=
    fplus06c2_mapDiffeoRel_injective (C i) (hC_inj i) Φ_A _ _
  have hCA_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C_A i₁).disc.framing) (Set.range (C_A i₂).disc.framing) := by
    intro i₁ i₂ hne
    rw [(C i₁).mapDiffeoRel_image_eq Φ_A _ _ |>.1, (C i₂).mapDiffeoRel_image_eq Φ_A _ _ |>.1, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
    exact Set.disjoint_left.mp (hC_pw hne) ha (Φ_A.injective hEq ▸ hb)
  have hCA_disj_Bg (i : Fin n) : Disjoint (Set.range (C_A i).disc.core) K_Bg := by
    rw [(C i).mapDiffeoRel_image_eq Φ_A _ _ |>.2, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hB
    have hxEq : Φ_A x = x := Φ_A.injective (hΦA_Bg (Φ_A x) hB)
    exact Set.disjoint_left.mp (hC_disj_Bg i) hx (hxEq ▸ hB)
  -- Phase B: Ambient hit-by-hit slide of ALL finitely many `r₃`-hits of `C_A` into `F_patch` avoiding `K_Bg`!
  -- Protect `Z_prot` AND `Φ_emb '' p1bStep2_towerAboveRoot T`? Wait: `Φ_emb '' p1bStep2_towerAboveRoot T` is
  -- compact and DISJOINT from `r₃_reg` (`hReg_disj_above`!), so adding `Φ_emb '' p1bStep2_towerAboveRoot T`
  -- to `Z_slide` keeps `Disjoint (range (C_s i).disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T)` AUTOMATICALLY!
  let K_above : Set M := Φ_emb '' p1bStep2_towerAboveRoot T
  have hKabove_cpt : IsCompact K_above :=
    (p1bStep2_towerAboveRoot_compact T).image_of_continuousOn
      (hΦ_cd.continuousOn.mono ((by rw [hT_eq, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right :
        p1bStep2_towerAboveRoot T ⊆ T.support).trans hT_sub))
  let Z_slide : Set M := Z_prot ∪ K_above
  have hZslide_disj_pl : Disjoint (closure Z_slide)
      (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) \ closedBall z_g r_g)))) := by
    rw [closure_union, hKabove_cpt.isClosed.closure_eq, disjoint_union_left]
    refine ⟨hZ_disj_pl, hReg_disj_above.symm.mono_right (image_mono (image_mono ?_))⟩
    rintro _ ⟨z, ⟨⟨hzb, hzr⟩, _⟩, rfl⟩
    exact (r₃.surface.sites.planeInclusion_regularInterior (fplus06c2_rem34_sub_chart r₃.surface.sites hzr)).mpr
      (mem_ball_zero_iff.mp hzb)
  have hZslide_disj_tor (p : ScaledDisk) (hp : p ∈ r₃.surface.sites.sites) :
      Disjoint (closure Z_slide)
        (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.torusInclusion p ''
          (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
    rw [closure_union, hKabove_cpt.isClosed.closure_eq, disjoint_union_left]
    refine ⟨hZ_disj_tor p hp, hReg_disj_above.symm.mono_right (image_mono (image_mono ?_))⟩
    rintro _ ⟨t, ⟨w, ⟨hw1, hw2⟩, rfl⟩, rfl⟩
    have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
      hw2 ⟨a, ha, torusParam_eq_of_interior
        (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
        hw1 haEq⟩
    have hax : torusParam w ∉ axes := by
      have hav := torusParam_avoids_axes hw1
      rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
    exact (r₃.surface.sites.torusInclusion_regularInterior hp htor_src).mpr hax
  have hBg_rem34 : closedBall z_g r_g ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)) :=
    hBg_sub.trans (inter_subset_inter_right _ (fplus06c2_rem2_sub_rem34 r₃.surface.sites))
  have hF_in_S (x : ClosedD2) : F_patch.core x ∈ Φ_emb '' r₃.surface.image := by
    rw [(hz_props x).2]; have hz := (hz_props x).1
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((r₃.surface.sites.planeInclusion_mem_surface_iff
        (fplus06c2_rem34_sub_chart r₃.surface.sites (fplus06c2_rem2_sub_rem34 r₃.surface.sites hz.2))).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
  let AllHits : Set (Fin n × ClosedD2) := {p | (C_A p.1).disc.core p.2 ∈ Φ_emb '' r₃.surface.image}
  have hAllHits_fin : AllHits.Finite := by
    have hEq : AllHits = ⋃ i : Fin n, (fun u : ClosedD2 => (i, u)) '' {u : ClosedD2 | (C_A i).disc.core u ∈ Φ_emb '' r₃.surface.image} := by
      ext ⟨i, u⟩; simp [AllHits]
    rw [hEq]; exact Set.finite_iUnion fun i => (hCA_done i i.2).2.1.image _
  let m : ℕ := hAllHits_fin.toFinset.card
  let eHits : Fin m ≃ hAllHits_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let own : Fin m → Fin n := fun k => (eHits k).1.1
  let x_s : Fin m → ClosedD2 := fun k => (eHits k).1.2
  have hHit_inj : Function.Injective (fun k : Fin m => (own k, x_s k)) := fun k₁ k₂ hEq =>
    eHits.injective (Subtype.ext hEq)
  -- Pick `m` distinct clean target points `x_t k ∈ OpenD2` on `F_patch` outside `closedBall z_g r_g` and existing `C_A i` hits!
  have hxt_ex : ∃ x_t : Fin m → ClosedD2,
      Function.Injective x_t ∧
      (∀ k : Fin m, (x_t k : Euc2) ∈ OpenD2) ∧
      (∀ k : Fin m, z_patch (x_t k) ∉ closedBall z_g r_g) ∧
      (∀ k : Fin m, ∀ i : Fin n, F_patch.core (x_t k) ∉ Set.range (C_A i).disc.core) := by
    have hxs_in : (⟨x_safe, ball_subset_closedBall hxsafe_open⟩ : ClosedD2) ∈
        {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∩ z_patch ⁻¹' (closedBall z_g r_g)ᶜ :=
      ⟨hxsafe_open, hxsafe_nBg⟩
    have hO_xs : IsOpen ({u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∩ z_patch ⁻¹' (closedBall z_g r_g)ᶜ) :=
      (isOpen_ball.preimage continuous_subtype_val).inter (isClosed_closedBall.isOpen_compl.preimage hz_cont)
    obtain ⟨δ_s, hδs_pos, hBδs⟩ := Metric.isOpen_iff.mp hO_xs ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ hxs_in
    let S_pts : Set ClosedD2 := {u : ClosedD2 | dist u.1 x_safe < δ_s}
    have hSpts_inf : S_pts.Infinite := by
      let r_l : ℝ := min (δ_s / 2) ((1 - ‖x_safe‖) / 2)
      have hrl_pos : 0 < r_l := lt_min (by positivity) (by have := mem_ball_zero_iff.mp hxsafe_open; linarith)
      let e_dir : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
      have he_norm : ‖e_dir‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e_dir]
      let g : ℕ → ClosedD2 := fun j =>
        ⟨x_safe + (r_l / ((j : ℝ) + 2)) • e_dir, mem_closedBall_zero_iff.mpr (by
          have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
          have hle1 : r_l / ((j : ℝ) + 2) ≤ r_l := div_le_self hrl_pos.le (by linarith)
          calc ‖x_safe + (r_l / ((j : ℝ) + 2)) • e_dir‖
              ≤ ‖x_safe‖ + ‖(r_l / ((j : ℝ) + 2)) • e_dir‖ := norm_add_le _ _
            _ = ‖x_safe‖ + r_l / ((j : ℝ) + 2) := by
                rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrl_pos.le hpos.le), he_norm, mul_one]
            _ ≤ ‖x_safe‖ + (1 - ‖x_safe‖) / 2 := by linarith [min_le_right (δ_s / 2) ((1 - ‖x_safe‖) / 2)]
            _ ≤ 1 := by linarith [mem_ball_zero_iff.mp hxsafe_open])⟩
      have hg_inj : Function.Injective g := fun j₁ j₂ hEq => by
        have h1 : (r_l / ((j₁ : ℝ) + 2)) • e_dir = (r_l / ((j₂ : ℝ) + 2)) • e_dir := by
          have := congrArg Subtype.val hEq; dsimp [g] at this; exact add_left_cancel this
        have h2 : r_l / ((j₁ : ℝ) + 2) = r_l / ((j₂ : ℝ) + 2) := by
          have := congrArg (fun v : Euc2 => v 0) h1; simpa [e_dir] using this
        have h3 : (j₁ : ℝ) + 2 = (j₂ : ℝ) + 2 := by
          have hpos1 : (0 : ℝ) < (j₁ : ℝ) + 2 := by positivity
          have hpos2 : (0 : ℝ) < (j₂ : ℝ) + 2 := by positivity
          field_simp [hpos1.ne', hpos2.ne', hrl_pos.ne'] at h2
          linarith
        exact Nat.cast_injective (by linarith : (j₁ : ℝ) = (j₂ : ℝ))
      refine (Set.infinite_range_of_injective hg_inj).mono ?_
      rintro _ ⟨j, rfl⟩
      change dist (x_safe + (r_l / ((j : ℝ) + 2)) • e_dir) x_safe < δ_s
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), he_norm, mul_one]
      calc r_l / ((j : ℝ) + 2) ≤ r_l := div_le_self hrl_pos.le (by linarith)
        _ ≤ δ_s / 2 := min_le_left _ _
        _ < δ_s := half_lt_self hδs_pos
    let BadPts : Set ClosedD2 := F_patch.core ⁻¹' (⋃ i : Fin n, Set.range (C_A i).disc.core ∩ Φ_emb '' r₃.surface.image)
    have hBad_fin : BadPts.Finite := by
      have hInjCore : Function.Injective F_patch.core := fun u v hEq => congrArg Prod.fst (hF_inj hEq)
      refine (Set.finite_iUnion fun i => ((hCA_done i i.2).2.1.image (C_A i).disc.core).subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).preimage (hInjCore.injOn)
    obtain ⟨T_set, hTsub, hTcard⟩ := (hSpts_inf.sdiff hBad_fin).exists_subset_card_eq m
    let eT : Fin m ≃ T_set := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    refine ⟨fun k => (eT k).1, fun k₁ k₂ h => eT.injective (Subtype.ext h),
      fun k => (hBδs (hTsub (eT k).2).1).1,
      fun k => (hBδs (hTsub (eT k).2).1).2,
      fun k i hmem => (hTsub (eT k).2).2 (Set.mem_iUnion.mpr ⟨i, hmem, hF_in_S (eT k).1⟩)⟩
  obtain ⟨x_t, hxt_inj, hxt_open, hxt_nBg, hxt_free⟩ := hxt_ex
  -- Slide loop `s = 0 .. m`, threading ONE composed ambient diffeomorphism `Φ_s` fixing `Ω_innerᶜ` and `Z_slide`!
  have hSlideLoop : ∀ s : ℕ, s ≤ m →
      ∃ (Φ_s : SmoothDiffeo4D M)
        (hΦs_out : ∀ x ∉ Ω_inner, Φ_s x = x)
        (hΦs_Z : ∀ x ∈ Z_slide, Φ_s x = x),
        let hΦs_Zp : ∀ x ∈ Z_prot, Φ_s x = x := fun x hx => hΦs_Z x (Or.inl hx)
        let C_s : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
          (C_A i).mapDiffeoRel Φ_s
            (by rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
                have hxEq : Φ_s x = x := Φ_s.injective (hΦs_Zp (Φ_s x) (hK_Z hK))
                exact Set.disjoint_left.mp (C_A i).disc.disjoint_K hx (hxEq ▸ hK))
            (fun p => hΦs_Zp _ (hObdy_Z (hObdy_sub i ⟨p, rfl⟩)))
        (∀ i, P1BStep2GoodSurfaceHits orient (C_s i) r₃.surface Φ_emb) ∧
        (∀ i, Disjoint (Set.range (C_s i).disc.core) K_Bg) ∧
        (∀ i (u : ClosedD2), (C_s i).disc.core u ∈ Φ_emb '' r₃.surface.image ↔ ∃ k : Fin m, own k = i ∧ u = x_s k) ∧
        (∀ k : Fin m, k.1 < s →
          (C_s (own k)).disc.core (x_s k) = F_patch.core (x_t k) ∧
          manifoldTransverseSign4D orient (discCoreMap4D (C_s (own k)).disc) (discCoreMap4D F_patch) (x_s k).1 (x_t k).1 ≠ 0) ∧
        (∀ k : Fin m, s ≤ k.1 → ∀ i : Fin n, F_patch.core (x_t k) ∉ Set.range (C_s i).disc.core) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl,
        fun i => (hCA_done i i.2).2,
        fun i => hCA_disj_Bg i,
        fun i u => by
          change (C_A i).disc.core u ∈ Φ_emb '' r₃.surface.image ↔ _
          constructor
          · intro hu
            let k : Fin m := eHits.symm ⟨(i, u), hAllHits_fin.mem_toFinset.mpr hu⟩
            exact ⟨k, by simp [own, k], by simp [x_s, k]⟩
          · rintro ⟨k, rfl, rfl⟩; exact hAllHits_fin.mem_toFinset.mp (eHits k).2,
        fun _ hk => (Nat.not_lt_zero _ hk).elim,
        fun k _ i => hxt_free k i⟩
    | succ s ih =>
      intro hsle
      obtain ⟨Φ_s, hΦs_out, hΦs_Z, hCs_good, hCs_Bg, hCs_hits, hCs_done, hCs_free⟩ := ih (Nat.le_of_succ_le hsle)
      have hΦs_Zp : ∀ x ∈ Z_prot, Φ_s x = x := fun x hx => hΦs_Z x (Or.inl hx)
      let C_s : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
        (C_A i).mapDiffeoRel Φ_s
          (by rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
              have hxEq : Φ_s x = x := Φ_s.injective (hΦs_Zp (Φ_s x) (hK_Z hK))
              exact Set.disjoint_left.mp (C_A i).disc.disjoint_K hx (hxEq ▸ hK))
          (fun p => hΦs_Zp _ (hObdy_Z (hObdy_sub i ⟨p, rfl⟩)))
      have hCs_inj (i : Fin n) : Function.Injective (C_s i).disc.framing :=
        fplus06c2_mapDiffeoRel_injective (C_A i) (hCA_inj i) Φ_s _ _
      have hCs_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C_s i₁).disc.framing) (Set.range (C_s i₂).disc.framing) := by
        intro i₁ i₂ hne
        rw [(C_A i₁).mapDiffeoRel_image_eq Φ_s _ _ |>.1, (C_A i₂).mapDiffeoRel_image_eq Φ_s _ _ |>.1, Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
        exact Set.disjoint_left.mp (hCA_pw hne) ha (Φ_s.injective hEq ▸ hb)
      let k₀ : Fin m := ⟨s, hsle⟩
      let i₀ : Fin n := own k₀
      let p_pt : M := (C_s i₀).disc.core (x_s k₀)
      let q_pt : M := F_patch.core (x_t k₀)
      have hp_S : p_pt ∈ Φ_emb '' r₃.surface.image := (hCs_hits i₀ (x_s k₀)).mpr ⟨k₀, rfl, rfl⟩
      obtain ⟨_, _, x₀, hx₀_reg, hx₀_eq, hx₀_sgn⟩ := (hCs_good i₀).2 (x_s k₀) hp_S
      let K_other : Set M := ⋃ j : {j : Fin n // j ≠ i₀}, Set.range (C_s j.1).disc.core
      have hKoth_cpt : IsCompact K_other :=
        isCompact_iUnion fun j => isCompact_range (C_s j.1).disc.core.continuous
      let X_forb : Set M := (Set.range (C_s i₀).disc.core ∩ Φ_emb '' r₃.surface.image) \ {p_pt} ∪
        (K_other ∩ Φ_emb '' r₃.surface.image)
      have hXforb_fin : X_forb.Finite := by
        have hf1 : (Set.range (C_s i₀).disc.core ∩ Φ_emb '' r₃.surface.image).Finite :=
          ((hCs_good i₀).1.image (C_s i₀).disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)
        have hf2 : (K_other ∩ Φ_emb '' r₃.surface.image).Finite := by
          have hEq : K_other ∩ Φ_emb '' r₃.surface.image =
              ⋃ j : {j : Fin n // j ≠ i₀}, (Set.range (C_s j.1).disc.core ∩ Φ_emb '' r₃.surface.image) := by
            ext y; simp [K_other]
          rw [hEq]; exact Set.finite_iUnion fun j =>
            ((hCs_good j.1).1.image (C_s j.1).disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)
        exact (hf1.subset sdiff_subset).union hf2
      have hOther_X : (Set.range (C_s i₀).disc.core ∩ Φ_emb '' r₃.surface.image) \ {p_pt} ⊆ X_forb := subset_union_left
      have hKoth_S : K_other ∩ Φ_emb '' r₃.surface.image ⊆ X_forb := subset_union_right
      have hp_nX : p_pt ∉ X_forb := by
        rintro (⟨_, hne⟩ | ⟨hK, _⟩)
        · exact hne rfl
        · rcases mem_iUnion.mp hK with ⟨⟨j, hjne⟩, hj⟩
          exact Set.disjoint_left.mp (hCs_pw hjne) ((C_s j).disc.range_core_subset hj)
            ((C_s i₀).disc.range_core_subset ⟨x_s k₀, rfl⟩)
      have hq_nX : q_pt ∉ X_forb := by
        rintro (⟨⟨hC, _⟩, _⟩ | ⟨hK, _⟩)
        · exact hCs_free k₀ le_rfl i₀ hC
        · rcases mem_iUnion.mp hK with ⟨⟨j, _⟩, hj⟩; exact hCs_free k₀ le_rfl j hj
      have hq_eq : Φ_emb (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch (x_t k₀)))) = q_pt :=
        (hz_props (x_t k₀)).2.symm
      -- Build single-hit slide diffeomorphism `Φ_hit` fixing `Ω_innerᶜ`, `Z_slide`, `O_X ⊇ X_forb`, `O_other ⊇ K_other`!
      let z_g1 : Fin 1 → ℂ := fun _ => z_g
      have hBg1_sub : ∀ q : Fin 1, closedBall (z_g1 q) r_g ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)) :=
        fun _ => hBg_rem34
      have hBg1_pw : Pairwise fun q₁ q₂ : Fin 1 => Disjoint (closedBall (z_g1 q₁) r_g) (closedBall (z_g1 q₂) r_g) :=
        fun q₁ q₂ hne => (hne (Subsingleton.elim q₁ q₂)).elim
      have hZslide_pl1 : Disjoint (closure Z_slide)
          (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion ''
            ((ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) \
              ⋃ q : Fin 1, closedBall (z_g1 q) r_g)))) := by
        have hEq : (⋃ q : Fin 1, closedBall (z_g1 q) r_g) = closedBall z_g r_g := by
          ext z; simp [z_g1]
        rw [hEq]; exact hZslide_disj_pl
      have hStep_ex : ∃ (Φ : SmoothDiffeo4D M) (O_X O_other : Set M),
          IsOpen O_X ∧ X_forb ⊆ O_X ∧ IsOpen O_other ∧ K_other ⊆ O_other ∧
          (∀ x ∉ Ω_inner, Φ x = x) ∧ (∀ x ∈ Z_slide, Φ x = x) ∧
          (∀ x ∈ O_X, Φ x = x) ∧ (∀ x ∈ O_other, Φ x = x) ∧
          Φ p_pt = q_pt ∧
          (Φ '' Set.range (C_s i₀).disc.core) ∩ Φ_emb '' r₃.surface.image =
            ((Set.range (C_s i₀).disc.core ∩ Φ_emb '' r₃.surface.image) \ {p_pt}) ∪ {q_pt} ∧
          p1bStep2_surfaceOrientedSign4D orient r₃.surface Φ_emb (fun u => Φ (discCoreMap4D (C_s i₀).disc u))
            (x_s k₀).1 (r₃.surface.sites.planeInclusion (z_patch (x_t k₀))) ≠ 0 := by
        have hGen_i0 : P1BStep2GenericCap orient (C_s i₀) := fplus06c2_genericCap_of_injective orient (C_s i₀) (hCs_inj i₀)
        have hC_pt : discCoreMap4D (C_s i₀).disc (x_s k₀).1 = p_pt := discCoreMap4D_eq_core _ _
        by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)),
            r₃.surface.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, hz₀_eq⟩ := hpl
          have hz₀_nBg : ∀ q : Fin 1, z₀ ∉ closedBall (z_g1 q) r_g := fun _ hm =>
            Set.disjoint_left.mp (hCs_Bg i₀) ⟨x_s k₀, rfl⟩
              ⟨r₃.surface.parametrization x₀, ⟨r₃.surface.sites.planeInclusion z₀, ⟨z₀, hm, rfl⟩, hz₀_eq.symm ▸ rfl⟩, hx₀_eq⟩
          have hp_z0 : Φ_emb (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z₀)) = p_pt := by
            rw [hz₀_eq, hx₀_eq]
          obtain ⟨Φ, C_1, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
              hΦp, hCo_eq, hCo_pt, hHit, hsign⟩ :=
            fplus06c2_slide_plane_avoiding_compact_and_balls orient (C_s i₀) r₃.surface
              hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub z_g1 hrg_pos hBg1_sub hBg1_pw
              hz₀_b (hz_props (x_t k₀)).1.1 hz₀_r
              (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hz_props (x_t k₀)).1.2) hz₀_nBg (fun _ => hxt_nBg k₀)
              hΩ_open hImg_Ω hObdy_open (hObdy_sub i₀) (hObdy_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
              hXforb_fin hKoth_cpt hKoth_S hZslide_pl1
              (hp_z0.symm ▸ ⟨⟨x_s k₀, rfl⟩, hp_S⟩) (hp_z0.symm ▸ hOther_X)
              (hp_z0.symm ▸ hp_nX) (hq_eq ▸ hq_nX) hGen_i0
          refine ⟨Φ, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
            by rwa [hp_z0, hq_eq] at hΦp, by rw [← hCo_eq, hHit, hp_z0, hq_eq], ?_⟩
          have hs := hsign (x_s k₀).1 (x_s k₀).2 (hC_pt.trans hp_z0.symm)
          rw [show (fun u => Φ (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C_1.disc from (funext hCo_pt).symm,
            hs, hz₀_eq]
          exact hx₀_sgn
        · have htor : ∃ p ∈ r₃.surface.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
              r₃.surface.sites.torusInclusion p (torusParam w₀) = x₀ := by
            rcases r₃.surface.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
            · exfalso
              have hz_lt : ‖z‖ < 1 := (r₃.surface.sites.planeInclusion_mem_interior_iff
                (r₃.surface.sites.puncturedDisk_subset_chart hz)).mp hx₀_reg.1
              have hz_rem : z ∈ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
                rw [r₃.surface.sites.remainingPlane_iff]; intro q hq hm
                linarith [r₃.surface.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
              exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, rfl⟩
            · have ht_nax : t ∉ axes :=
                (r₃.surface.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp hx₀_reg.2
              have ht_mem : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
                rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
              obtain ⟨w₀, hw₀, rfl⟩ := ht_mem
              exact ⟨p, hp, w₀, hw₀, rfl⟩
          obtain ⟨p, hp, w₀, hw₀, hw₀_eq⟩ := htor
          have hp_w0 : Φ_emb (r₃.surface.parametrization (r₃.surface.sites.torusInclusion p (torusParam w₀))) = p_pt := by
            rw [hw₀_eq, hx₀_eq]
          have hpq_ne : p_pt ≠ q_pt := fun hEq => hCs_free k₀ le_rfl i₀ (by change q_pt ∈ _; rw [← hEq]; exact ⟨x_s k₀, rfl⟩)
          obtain ⟨θ₀, Φ₁, C₁, O_X1, O_o1, hθ₀_u, hmid_nX1, hOX1_o, hX1_OX1, hOo1_o, hKo1_O,
              hΦ₁_out, hΦ₁_Z, hΦ₁_OX1, hΦ₁_Oo1, hΦ₁p, hCo₁, hCo₁_pt, hHit₁, hsign₁⟩ :=
            fplus06c2_slide_torus_to_seam_avoiding_compact orient (C_s i₀) r₃.surface
              hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp hw₀.1 hw₀.2 hΩ_open hImg_Ω hObdy_open (hObdy_sub i₀)
              (hObdy_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
              (hXforb_fin.union (finite_singleton q_pt)) hKoth_cpt (hKoth_S.trans subset_union_left)
              (hZslide_disj_tor p hp) (hp_w0.symm ▸ ⟨⟨x_s k₀, rfl⟩, hp_S⟩)
              (hp_w0.symm ▸ hOther_X.trans subset_union_left)
              (hp_w0.symm ▸ fun h => h.elim hp_nX hpq_ne) hGen_i0
          let z_mid : ℂ := p.parametrize θ₀
          let mid_pt : M := Φ_emb (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_mid))
          have hzmid_b : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
            (r₃.surface.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ₀_u)))
          have hzmid_r : z_mid ∈ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
            have hpd := r₃.surface.sites.circle_mem_puncturedDisk hp hθ₀_u
            rw [r₃.surface.sites.remainingPlane_iff]; intro q hq hm
            linarith [r₃.surface.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
          have hzmid_nBg : ∀ q : Fin 1, z_mid ∉ closedBall (z_g1 q) r_g := fun _ hm =>
            r₃.surface.sites.remainingPlane_iff.mp (hBg_sub hm).2 p hp (by
              rw [ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (by rw [mem_unitCircleSet.mp hθ₀_u]; norm_num))
          have hOther₁ : (Set.range C₁.disc.core ∩ Φ_emb '' r₃.surface.image) \ {mid_pt} ⊆ X_forb := by
            rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩
            · exact hOther_X (hp_w0 ▸ hy)
            · exact (hne rfl).elim
          have hGen₁ : P1BStep2GenericCap orient C₁ := by
            have hC1_core_inj : Function.Injective C₁.disc.core := fun u v hEq => by
              have hpt (a : ClosedD2) : C₁.disc.core a = Φ₁ ((C_s i₀).disc.core a) := by
                rw [← discCoreMap4D_eq_core C₁.disc a, hCo₁_pt a.1, discCoreMap4D_eq_core]
              have h1 : Φ₁ ((C_s i₀).disc.core u) = Φ₁ ((C_s i₀).disc.core v) :=
                (hpt u).symm.trans (hEq.trans (hpt v))
              exact congrArg Prod.fst (hCs_inj i₀ (Φ₁.injective h1))
            refine ⟨fun u hu v hv hne hEq => ?_, fun u hu v hv hne hEq => ?_, fun u hu v hv _ _ h12 _ => ?_, ?_⟩
            · exfalso
              have h1 : C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ :=
                (discCoreMap4D_eq_core C₁.disc ⟨u, hu⟩).symm.trans (hEq.trans (discCoreMap4D_eq_core C₁.disc ⟨v, hv⟩))
              exact hne (congrArg Subtype.val (hC1_core_inj h1))
            · exfalso
              have h1 : C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ :=
                (discCoreMap4D_eq_core C₁.disc ⟨u, hu⟩).symm.trans (hEq.trans (discCoreMap4D_eq_core C₁.disc ⟨v, hv⟩))
              exact hne (congrArg Subtype.val (hC1_core_inj h1))
            · left
              have h1 : C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ :=
                (discCoreMap4D_eq_core C₁.disc ⟨u, hu⟩).symm.trans (h12.trans (discCoreMap4D_eq_core C₁.disc ⟨v, hv⟩))
              exact congrArg Subtype.val (hC1_core_inj h1)
            · suffices hE : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C₁.disc.core q.1 = C₁.disc.core q.2} = ∅ by
                rw [hE]; exact finite_empty
              ext q; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
              intro hne hEq; exact hne (hC1_core_inj hEq)
          obtain ⟨Φ₂, C₂, O_X2, O_o2, hOX2_o, hX2_OX2, hOo2_o, hKo2_O,
              hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂_Oo2, hΦ₂p, hCo₂, hCo₂_pt, hHit₂, hsign₂⟩ :=
            fplus06c2_slide_plane_avoiding_compact_and_balls orient C₁ r₃.surface
              hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub z_g1 hrg_pos hBg1_sub hBg1_pw
              hzmid_b (hz_props (x_t k₀)).1.1 hzmid_r
              (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hz_props (x_t k₀)).1.2) hzmid_nBg (fun _ => hxt_nBg k₀)
              hΩ_open hImg_Ω hObdy_open (hObdy_sub i₀) (hObdy_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
              hXforb_fin hKoth_cpt hKoth_S hZslide_pl1
              (by rw [hHit₁]; exact Or.inr rfl) hOther₁
              (fun h => hmid_nX1 (Or.inl h)) (hq_eq ▸ hq_nX) hGen₁
          refine ⟨Φ₁.trans Φ₂, O_X1 ∩ O_X2, O_o1 ∩ O_o2, hOX1_o.inter hOX2_o,
            subset_inter (subset_union_left.trans hX1_OX1) hX2_OX2,
            hOo1_o.inter hOo2_o, subset_inter hKo1_O hKo2_O,
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Oo1 x hx.1, hΦ₂_Oo2 x hx.2],
            by change Φ₂ (Φ₁ p_pt) = q_pt; rw [← hp_w0, hΦ₁p, hΦ₂p, ← hq_eq], ?_, ?_⟩
          · have hIm : (Φ₁.trans Φ₂) '' Set.range (C_s i₀).disc.core = Set.range C₂.disc.core := by
              rw [hCo₂, hCo₁, ← image_comp]; rfl
            rw [hIm, hHit₂, hHit₁, hp_w0, ← hq_eq]
            ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
              · exact Or.inl ⟨hy, hnp⟩
              · exact (hnm rfl).elim
              · exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · exact Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (h ▸ hOther_X ⟨hy, hnp⟩))⟩
              · exact Or.inr rfl
          · have hC2_eq : (fun u => (Φ₁.trans Φ₂) (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C₂.disc := by
              funext u; change Φ₂ (Φ₁ (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C₂.disc u
              rw [hCo₂_pt u, hCo₁_pt u]
            have hC1_pt : discCoreMap4D C₁.disc (x_s k₀).1 = mid_pt := by
              rw [hCo₁_pt, hC_pt, ← hp_w0, hΦ₁p]
            rw [hC2_eq, hsign₂ (x_s k₀).1 (x_s k₀).2 hC1_pt,
              hsign₁ (x_s k₀).1 (x_s k₀).2 (hC_pt.trans hp_w0.symm), hw₀_eq]
            exact hx₀_sgn
      obtain ⟨Φ, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
          hΦp, hHit_i0, hSgn_i0⟩ := hStep_ex
      let Φ_next : SmoothDiffeo4D M := Φ_s.trans Φ
      have hΦn_out : ∀ x ∉ Ω_inner, Φ_next x = x := fun x hx => by
        change Φ (Φ_s x) = x; rw [hΦs_out x hx, hΦ_out x hx]
      have hΦn_Z : ∀ x ∈ Z_slide, Φ_next x = x := fun x hx => by
        change Φ (Φ_s x) = x; rw [hΦs_Z x hx, hΦ_Z x hx]
      refine ⟨Φ_next, hΦn_out, hΦn_Z, ?_⟩
      dsimp only
      let hΦn_Zp : ∀ x ∈ Z_prot, Φ_next x = x := fun x hx => hΦn_Z x (Or.inl hx)
      let C_next : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
        (C_A i).mapDiffeoRel Φ_next
          (by rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
              have hxEq : Φ_next x = x := Φ_next.injective (hΦn_Zp (Φ_next x) (hK_Z hK))
              exact Set.disjoint_left.mp (C_A i).disc.disjoint_K hx (hxEq ▸ hK))
          (fun p => hΦn_Zp _ (hObdy_Z (hObdy_sub i ⟨p, rfl⟩)))
      have hCnext_core (i : Fin n) : Set.range (C_next i).disc.core = Φ '' Set.range (C_s i).disc.core := by
        ext y; constructor
        · rintro ⟨u, rfl⟩; exact ⟨(C_s i).disc.core u, ⟨u, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
      have hCnext_core_pt (i : Fin n) (u : ClosedD2) : (C_next i).disc.core u = Φ ((C_s i).disc.core u) := rfl
      have hCnext_other_core (i : Fin n) (hne : i ≠ i₀) (u : ClosedD2) :
          (C_next i).disc.core u = (C_s i).disc.core u :=
        hΦ_Ooth _ (hKoth_O (Set.mem_iUnion.mpr ⟨⟨i, hne⟩, ⟨u, rfl⟩⟩))
      have hCnext_other_ev (i : Fin n) (hne : i ≠ i₀) (u : ClosedD2) :
          discCoreMap4D (C_next i).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_s i).disc :=
        p1bStep2_diffeo_ev_eq_at (C_s i) Φ hOoth_o hΦ_Ooth (hKoth_O (Set.mem_iUnion.mpr ⟨⟨i, hne⟩, ⟨u, rfl⟩⟩))
      have hCnext_i0_other_pt (u : ClosedD2) (hu_ne : u ≠ x_s k₀) (huS : (C_s i₀).disc.core u ∈ Φ_emb '' r₃.surface.image) :
          (C_next i₀).disc.core u = (C_s i₀).disc.core u ∧
          discCoreMap4D (C_next i₀).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_s i₀).disc := by
        have hne_pt : (C_s i₀).disc.core u ≠ p_pt := fun hEq => hu_ne (congrArg Prod.fst (hCs_inj i₀ hEq))
        have hmemX : (C_s i₀).disc.core u ∈ O_X := hX_OX (hOther_X ⟨⟨⟨u, rfl⟩, huS⟩, hne_pt⟩)
        exact ⟨hΦ_OX _ hmemX, p1bStep2_diffeo_ev_eq_at (C_s i₀) Φ hOX_o hΦ_OX hmemX⟩
      have hCnext_hits : ∀ (i : Fin n) (u : ClosedD2),
          (C_next i).disc.core u ∈ Φ_emb '' r₃.surface.image ↔ ∃ k : Fin m, own k = i ∧ u = x_s k := by
        intro i u
        by_cases hi : i = i₀
        · subst hi
          constructor
          · intro huS
            have hm : (C_next i₀).disc.core u ∈ ((Set.range (C_s i₀).disc.core ∩ Φ_emb '' r₃.surface.image) \ {p_pt}) ∪ {q_pt} := by
              rw [← hHit_i0, ← hCnext_core i₀]; exact ⟨⟨u, rfl⟩, huS⟩
            rcases hm with ⟨⟨⟨v, hvEq⟩, hvS⟩, hv_ne⟩ | hEq_q
            · have hvS' : (C_s i₀).disc.core v ∈ Φ_emb '' r₃.surface.image := hvEq.symm ▸ hvS
              have hv_eq : Φ ((C_s i₀).disc.core v) = (C_s i₀).disc.core v :=
                hΦ_OX _ (hX_OX (hOther_X ⟨⟨⟨v, rfl⟩, hvS'⟩, hvEq.symm ▸ hv_ne⟩))
              have huv : u = v := congrArg Prod.fst (hCs_inj i₀ (Φ.injective (hvEq.symm.trans hv_eq.symm)))
              exact (hCs_hits i₀ u).mp (huv ▸ hvS')
            · have hu0 : u = x_s k₀ := congrArg Prod.fst (hCs_inj i₀ (Φ.injective (hEq_q.trans hΦp.symm)))
              exact ⟨k₀, rfl, hu0⟩
          · rintro ⟨k, hk_own, rfl⟩
            by_cases hk : k = k₀
            · subst hk; rw [hCnext_core_pt i₀ (x_s k₀), hΦp]; exact hF_in_S (x_t k₀)
            · have hu_ne : x_s k ≠ x_s k₀ := fun h => hk (hHit_inj (Prod.ext hk_own h))
              have huS : (C_s i₀).disc.core (x_s k) ∈ Φ_emb '' r₃.surface.image := (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
              rw [(hCnext_i0_other_pt (x_s k) hu_ne huS).1]; exact huS
        · rw [hCnext_other_core i hi u]; exact hCs_hits i u
      refine ⟨fun i => ?_, fun i => ?_, hCnext_hits, fun k hk => ?_, fun k hk i hmem => ?_⟩
      · have hFin : {u : ClosedD2 | (C_next i).disc.core u ∈ Φ_emb '' r₃.surface.image}.Finite :=
          (Set.finite_range x_s).subset fun u hu => by rcases (hCnext_hits i u).mp hu with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
        refine ⟨hFin, fun u hu => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          by_cases hu0 : u = x_s k₀
          · subst hu0
            have hzt_reg : r₃.surface.sites.planeInclusion (z_patch (x_t k₀)) ∈ r₃.surface.sites.regularInterior := by
              have hz := (hz_props (x_t k₀)).1
              exact (r₃.surface.sites.planeInclusion_regularInterior
                (fplus06c2_rem34_sub_chart r₃.surface.sites (fplus06c2_rem2_sub_rem34 r₃.surface.sites hz.2))).mpr
                (mem_ball_zero_iff.mp hz.1)
            refine ⟨((hCs_good i₀).2 (x_s k₀) hp_S).1,
              fun v hv => congrArg Prod.fst (hCs_inj i₀ (Φ.injective hv)),
              r₃.surface.sites.planeInclusion (z_patch (x_t k₀)), hzt_reg,
              hq_eq.trans hΦp.symm, hSgn_i0⟩
          · have huS : (C_s i₀).disc.core u ∈ Φ_emb '' r₃.surface.image := by
              rcases (hCnext_hits i₀ u).mp hu with ⟨k, hk_own, rfl⟩
              exact (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
            obtain ⟨huO, _, x, hx_reg, hx_eq, hx_sgn⟩ := (hCs_good i₀).2 u huS
            have hloc := hCnext_i0_other_pt u hu0 huS
            refine ⟨huO, fun v hv => congrArg Prod.fst (hCs_inj i₀ (Φ.injective hv)),
              x, hx_reg, hx_eq.trans hloc.1.symm, ?_⟩
            rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient r₃.surface Φ_emb x hloc.2]
        · have huS : (C_s i).disc.core u ∈ Φ_emb '' r₃.surface.image := by rwa [← hCnext_other_core i hi u]
          obtain ⟨huO, _, x, hx_reg, hx_eq, hx_sgn⟩ := (hCs_good i).2 u huS
          refine ⟨huO, fun v hv => congrArg Prod.fst (hCs_inj i (Φ.injective hv)),
            x, hx_reg, hx_eq.trans (hCnext_other_core i hi u).symm, ?_⟩
          rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient r₃.surface Φ_emb x (hCnext_other_ev i hi u)]
      · rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨_, ⟨_, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
        by_cases hi : i = i₀
        · subst hi
          have hz_surf : r₃.surface.sites.planeInclusion z ∈ r₃.surface.sites.surface :=
            (r₃.surface.sites.planeInclusion_mem_surface_iff
              (fplus06c2_rem34_sub_chart r₃.surface.sites (hBg_rem34 hzB).2)).mpr
              (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub hzB).1).le)
          have huS : (C_next i₀).disc.core u ∈ Φ_emb '' r₃.surface.image :=
            hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ hz_surf)
          by_cases hu0 : u = x_s k₀
          · subst hu0
            rw [hCnext_core_pt i₀ (x_s k₀), hΦp, ← hq_eq] at hEq
            have hz_t := (hz_props (x_t k₀)).1
            have hzt_s : r₃.surface.sites.planeInclusion (z_patch (x_t k₀)) ∈ r₃.surface.sites.surface :=
              (r₃.surface.sites.planeInclusion_mem_surface_iff
                (fplus06c2_rem34_sub_chart r₃.surface.sites (fplus06c2_rem2_sub_rem34 r₃.surface.sites hz_t.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz_t.1).le)
            have hzz := r₃.surface.sites.diffeoOn_planeInclusion.injOn
              (fplus06c2_rem34_sub_chart r₃.surface.sites (hBg_rem34 hzB).2)
              (fplus06c2_rem34_sub_chart r₃.surface.sites (fplus06c2_rem2_sub_rem34 r₃.surface.sites hz_t.2))
              (r₃.surface.embeddingOn_parametrization.injOn hz_surf hzt_s
                (hΦ_inj (hImg_sub (mem_image_of_mem _ hz_surf)) (hImg_sub (mem_image_of_mem _ hzt_s)) hEq))
            exact hxt_nBg k₀ (hzz ▸ hzB)
          · have huS_old : (C_s i₀).disc.core u ∈ Φ_emb '' r₃.surface.image := by
              rcases (hCnext_hits i₀ u).mp huS with ⟨k, hk_own, rfl⟩
              exact (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
            rw [(hCnext_i0_other_pt u hu0 huS_old).1] at hEq
            exact Set.disjoint_left.mp (hCs_Bg i₀) ⟨u, rfl⟩
              ⟨r₃.surface.parametrization (r₃.surface.sites.planeInclusion z), ⟨_, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
        · rw [hCnext_other_core i hi u] at hEq
          exact Set.disjoint_left.mp (hCs_Bg i) ⟨u, rfl⟩
            ⟨r₃.surface.parametrization (r₃.surface.sites.planeInclusion z), ⟨_, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · have hk_ne : k ≠ k₀ := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
          obtain ⟨hOld_eq, hOld_sgn⟩ := hCs_done k hlt
          by_cases hown : own k = i₀
          · have hxs_ne : x_s k ≠ x_s k₀ := fun h => hk_ne (hHit_inj (Prod.ext hown h))
            have hloc := hCnext_i0_other_pt (x_s k) hxs_ne
              (by rw [← hown]; exact (hCs_hits (own k) (x_s k)).mpr ⟨k, rfl, rfl⟩)
            have hEq_k : (C_next (own k)).disc.core (x_s k) = F_patch.core (x_t k) := by
              rw [hown, hloc.1, ← hown]; exact hOld_eq
            have hev_k : discCoreMap4D (C_next (own k)).disc =ᶠ[𝓝 (x_s k).1] discCoreMap4D (C_s (own k)).disc := by
              rw [hown]; exact hloc.2
            refine ⟨hEq_k, ?_⟩
            rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient hev_k EventuallyEq.rfl]; exact hOld_sgn
          · refine ⟨by rw [hCnext_other_core (own k) hown (x_s k)]; exact hOld_eq, ?_⟩
            rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient (hCnext_other_ev (own k) hown (x_s k)) EventuallyEq.rfl]
            exact hOld_sgn
        · have hk_eq : k = k₀ := Fin.ext heq; subst hk_eq
          have hEq_k0 : (C_next i₀).disc.core (x_s k₀) = q_pt := hΦp
          have hEq_map : discCoreMap4D (C_next i₀).disc (x_s k₀).1 = discCoreMap4D F_patch (x_t k₀).1 := by
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq_k0
          refine ⟨hEq_k0, hF_transv_of_plane (discCoreMap4D (C_next i₀).disc) (x_s k₀).1 (x_t k₀).1 (hxt_open k₀) hEq_map ?_⟩
          have hsrc := fplus06c2_rem34_sub_chart r₃.surface.sites (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hz_props (x_t k₀)).1.2)
          rw [← p1bStep2_surfaceOrientedSign4D_plane orient r₃.surface Φ_emb (discCoreMap4D (C_next i₀).disc) (x_s k₀).1 hsrc]
          exact hSgn_i0
      · have hk_ne : k ≠ k₀ := fun h => (Nat.ne_of_lt hk) (congrArg Fin.val h.symm)
        rcases hmem with ⟨u, huEq⟩
        by_cases hi : i = i₀
        · subst hi
          have huS : (C_next i₀).disc.core u ∈ Φ_emb '' r₃.surface.image := huEq.symm ▸ hF_in_S (x_t k)
          by_cases hu0 : u = x_s k₀
          · subst hu0
            rw [hCnext_core_pt i₀ (x_s k₀), hΦp] at huEq
            exact hk_ne (hxt_inj (congrArg Prod.fst (hF_inj huEq.symm)))
          · have huS_old : (C_s i₀).disc.core u ∈ Φ_emb '' r₃.surface.image := by
              rcases (hCnext_hits i₀ u).mp huS with ⟨k', hk'_own, rfl⟩
              exact (hCs_hits i₀ (x_s k')).mpr ⟨k', hk'_own, rfl⟩
            rw [(hCnext_i0_other_pt u hu0 huS_old).1] at huEq
            exact hCs_free k (Nat.le_of_succ_le hk) i₀ ⟨u, huEq⟩
        · rw [hCnext_other_core i hi u] at huEq
          exact hCs_free k (Nat.le_of_succ_le hk) i ⟨u, huEq⟩
  -- Assemble final composed `Φ_h := Φ_A.trans Φ_B`!
  obtain ⟨Φ_B, hΦB_out, hΦB_Z, hCB_good, _, hCB_hits, hCB_done, _⟩ := hSlideLoop m le_rfl
  let Φ_h : SmoothDiffeo4D M := Φ_A.trans Φ_B
  have hΦh_out : ∀ x ∉ Ω_inner, Φ_h x = x := fun x hx => by
    change Φ_B (Φ_A x) = x; rw [hΦA_out x hx, hΦB_out x hx]
  have hΦh_Z : ∀ x ∈ Z_prot, Φ_h x = x := fun x hx => by
    change Φ_B (Φ_A x) = x; rw [hΦA_Z x hx, hΦB_Z x (Or.inl hx)]
  have hΦh_K : ∀ i, Disjoint (Φ_h '' Set.range (C i).disc.framing) K_obs := mkK Φ_h hΦh_Z
  have hΦh_fix : ∀ i (p : attachingRegion), Φ_h ((b_C i).map p) = (b_C i).map p := mkFix Φ_h hΦh_Z
  have hr0_ex : ∀ k : Fin m, ∃ r : ℝ, 0 < r ∧ ‖(x_s k : Euc2)‖ + 6 * r < 1 ∧
      ∀ k' : Fin m, k' ≠ k → own k' = own k → 12 * r < ‖(x_s k : Euc2) - (x_s k' : Euc2)‖ := by
    intro k
    have hlt1 : ‖(x_s k : Euc2)‖ < 1 :=
      mem_ball_zero_iff.mp ((hCB_good (own k)).2 (x_s k) ((hCB_hits (own k) (x_s k)).mpr ⟨k, rfl, rfl⟩)).1
    let d_fn : {k' : Fin m // k' ≠ k ∧ own k' = own k} → ℝ := fun q => ‖(x_s k : Euc2) - (x_s q.1 : Euc2)‖ / 24
    let rads : Finset ℝ := insert ((1 - ‖(x_s k : Euc2)‖) / 12) (Finset.univ.image d_fn)
    let r : ℝ := rads.min' (Finset.insert_nonempty _ _)
    have hr0 : 0 < r := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · linarith
      · rcases Finset.mem_image.mp hx' with ⟨⟨k', hne, hown⟩, _, rfl⟩
        have hxne : (x_s k : Euc2) ≠ (x_s k' : Euc2) := fun h => hne (hHit_inj (Prod.ext hown (Subtype.ext h.symm)))
        exact div_pos (norm_sub_pos_iff.mpr hxne) (by norm_num)
    refine ⟨r, hr0, ?_, fun k' hne hown => ?_⟩
    · have hle : r ≤ (1 - ‖(x_s k : Euc2)‖) / 12 := Finset.min'_le rads _ (Finset.mem_insert_self _ _)
      linarith
    · have hle : r ≤ d_fn ⟨k', hne, hown⟩ :=
        Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k', hne, hown⟩, Finset.mem_univ _, rfl⟩))
      have hpos : 0 < ‖(x_s k : Euc2) - (x_s k' : Euc2)‖ :=
        norm_sub_pos_iff.mpr fun h => hne (hHit_inj (Prod.ext hown (Subtype.ext h.symm)))
      dsimp only [d_fn] at hle; linarith
  choose r_0 hr0_pos hx_in hx_sep using hr0_ex
  let r_min : ℝ := if hne : (Finset.univ : Finset (Fin m)).Nonempty then (Finset.univ : Finset (Fin m)).inf' hne r_0 else 1
  have hrmin0 : 0 < r_min := by
    dsimp only [r_min]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun k _ => hr0_pos k
    · exact zero_lt_one
  have hrmin_le (k : Fin m) : r_min ≤ r_0 k := by
    dsimp only [r_min]; have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨k, Finset.mem_univ k⟩
    split_ifs; exact Finset.inf'_le (f := r_0) (Finset.mem_univ k)
  refine ⟨Φ_h, hΦh_out, hΦh_Z, hΦh_K, hΦh_fix, m, own, x_s, fun k => (x_t k).1, fun _ => r_min, hxt_open,
    fun i => ?_, fun _ => hrmin0, fun k => by linarith [hx_in k, hrmin_le k],
    fun k₁ k₂ hne hown => by linarith [hx_sep k₁ k₂ hne.symm hown.symm, hrmin_le k₁],
    fun k₁ k₂ hEq => hxt_inj (Subtype.ext hEq),
    fun k => by simpa [Subtype.eta] using hxt_nBg k,
    fun k => (hCB_done k k.2).1.trans (discCoreMap4D_eq_core F_patch (x_t k)).symm,
    fun k => ?_,
    fun i x hx => (hCB_hits i x).mp hx⟩
  · -- `Disjoint (range ((C i).mapDiffeoRel Φ_h ...).disc.core) K_above`:
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hAb
    change Φ_B ((C_A i).disc.core u) ∈ K_above at hAb
    have hEq : Φ_B ((C_A i).disc.core u) = (C_A i).disc.core u :=
      Φ_B.injective (hΦB_Z _ (Or.inr hAb))
    exact Set.disjoint_left.mp (hCA_done i i.2).1 ⟨u, rfl⟩ (hEq ▸ hAb)
  · have hEq_map : discCoreMap4D ((C (own k)).mapDiffeoRel Φ_h (hΦh_K (own k)) (hΦh_fix (own k))).disc (x_s k).1 =
        discCoreMap4D F_patch (x_t k).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hCB_done k k.2).1
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_map).mp (hCB_done k k.2).2

end SingleHandleAmbient

/-! ## Section 5 — Disjoint Ambient Diffeomorphism Gluing & Smooth Cap Pasting (`Engine 5`) -/

section GlueAndPaste

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Engine 5A (`p1bStep3_uniDrv_glue_disjoint_diffeos`)**:
Glues a family of global diffeomorphisms `Φ : ∀ h : H, SmoothDiffeo4D M` supported inside
`Ω_in h` with `closure (Ω_in h) ⊆ Ω_out h`, where `{Ω_out h}` are open, pairwise disjoint,
and locally finite, into ONE global `SmoothDiffeo4D M` `Φ_glob` matching `Φ h` on `Ω_out h`
and `id` outside `⋃ h, Ω_in h`! -/
theorem p1bStep3_uniDrv_glue_disjoint_diffeos
    {H : Type*} (Ω_in Ω_out : H → Set M)
    (hΩout_open : ∀ h, IsOpen (Ω_out h))
    (hΩin_cl : ∀ h, closure (Ω_in h) ⊆ Ω_out h)
    (hΩout_pw : Pairwise fun h₁ h₂ => Disjoint (Ω_out h₁) (Ω_out h₂))
    (hΩout_lf : LocallyFinite Ω_out)
    (Φ : H → SmoothDiffeo4D M)
    (hΦ_out : ∀ h x, x ∉ Ω_in h → Φ h x = x) :
    ∃ Φ_glob : SmoothDiffeo4D M,
      (∀ h x, x ∈ Ω_out h → Φ_glob x = Φ h x) ∧
      (∀ x, (∀ h, x ∉ Ω_in h) → Φ_glob x = x) ∧
      (∀ x, Φ_glob x ∈ ({x} : Set M) ∪ ⋃ (h : H) (_ : x ∈ Ω_in h), Ω_in h) := by
  classical
  have hΩin_sub (h : H) : Ω_in h ⊆ Ω_out h := subset_closure.trans (hΩin_cl h)
  have hΦ_mem (h : H) (x : M) : Φ h x ∈ Ω_in h ↔ x ∈ Ω_in h := by
    constructor
    · intro h1; by_contra hx; rw [hΦ_out h x hx] at h1; exact hx h1
    · intro hx; by_contra h1
      have hEq : Φ h x = x := (Φ h).injective (hΦ_out h (Φ h x) h1)
      exact h1 (hEq.symm ▸ hx)
  have hΦsym_out (h : H) (x : M) (hx : x ∉ Ω_in h) : (Φ h).symm x = x :=
    (Φ h).injective (by simp [SmoothDiffeo4D.symm, hΦ_out h x hx])
  have hΦsym_mem (h : H) (x : M) : (Φ h).symm x ∈ Ω_in h ↔ x ∈ Ω_in h := by
    constructor
    · intro h1; by_contra hx; rw [hΦsym_out h x hx] at h1; exact hx h1
    · intro hx; by_contra h1
      have hEq : (Φ h).symm x = x := (Φ h).symm.injective (hΦsym_out h ((Φ h).symm x) h1)
      exact h1 (hEq.symm ▸ hx)
  let fwd : M → M := fun x => if hx : ∃ h : H, x ∈ Ω_in h then Φ (Classical.choose hx) x else x
  let bwd : M → M := fun x => if hx : ∃ h : H, x ∈ Ω_in h then (Φ (Classical.choose hx)).symm x else x
  have hfwd_on (h : H) (x : M) (hx : x ∈ Ω_out h) : fwd x = Φ h x := by
    dsimp only [fwd]
    split_ifs with hex
    · have hj := Classical.choose_spec hex
      have heq : Classical.choose hex = h := by
        by_contra hne
        exact Set.disjoint_left.mp (hΩout_pw hne) (hΩin_sub _ hj) hx
      rw [heq]
    · have hnot : x ∉ Ω_in h := fun h1 => hex ⟨h, h1⟩
      exact (hΦ_out h x hnot).symm
  have hbwd_on (h : H) (x : M) (hx : x ∈ Ω_out h) : bwd x = (Φ h).symm x := by
    dsimp only [bwd]
    split_ifs with hex
    · have hj := Classical.choose_spec hex
      have heq : Classical.choose hex = h := by
        by_contra hne
        exact Set.disjoint_left.mp (hΩout_pw hne) (hΩin_sub _ hj) hx
      rw [heq]
    · have hnot : x ∉ Ω_in h := fun h1 => hex ⟨h, h1⟩
      exact (hΦsym_out h x hnot).symm
  have hfwd_none (x : M) (hx : ∀ h, x ∉ Ω_in h) : fwd x = x := by
    dsimp only [fwd]; rw [dite_eq_right (by push Not; exact hx)]
  have hbwd_none (x : M) (hx : ∀ h, x ∉ Ω_in h) : bwd x = x := by
    dsimp only [bwd]; rw [dite_eq_right (by push Not; exact hx)]
  have hLR : ∀ x : M, bwd (fwd x) = x := by
    intro x
    by_cases hex : ∃ h : H, x ∈ Ω_in h
    · rcases hex with ⟨h, hh⟩
      rw [hfwd_on h x (hΩin_sub h hh), hbwd_on h (Φ h x) (hΩin_sub h ((hΦ_mem h x).mpr hh))]
      exact (Φ h).toHomeomorph.left_inv x
    · push Not at hex
      rw [hfwd_none x hex, hbwd_none x hex]
  have hRL : ∀ x : M, fwd (bwd x) = x := by
    intro x
    by_cases hex : ∃ h : H, x ∈ Ω_in h
    · rcases hex with ⟨h, hh⟩
      rw [hbwd_on h x (hΩin_sub h hh), hfwd_on h ((Φ h).symm x) (hΩin_sub h ((hΦsym_mem h x).mpr hh))]
      exact (Φ h).toHomeomorph.right_inv x
    · push Not at hex
      rw [hbwd_none x hex, hfwd_none x hex]
  have hcl_closed : IsClosed (⋃ h : H, closure (Ω_in h)) :=
    (hΩout_lf.subset hΩin_cl).isClosed_iUnion fun _ => isClosed_closure
  have hfwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := by
    intro x
    by_cases hex : ∃ h : H, x ∈ Ω_out h
    · rcases hex with ⟨h, hh⟩
      have hev : fwd =ᶠ[𝓝 x] Φ h := by
        filter_upwards [(hΩout_open h).mem_nhds hh] with y hy; exact hfwd_on h y hy
      exact (Φ h).contMDiff_fwd.contMDiffAt.congr_of_eventuallyEq hev
    · push Not at hex
      have hnot : x ∉ ⋃ h : H, closure (Ω_in h) := by
        rintro h; rcases mem_iUnion.mp h with ⟨h, hh⟩; exact hex h (hΩin_cl h hh)
      have hev : fwd =ᶠ[𝓝 x] id := by
        filter_upwards [hcl_closed.isOpen_compl.mem_nhds hnot] with y hy
        exact hfwd_none y fun h h1 => hy (mem_iUnion.mpr ⟨h, subset_closure h1⟩)
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hbwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := by
    intro x
    by_cases hex : ∃ h : H, x ∈ Ω_out h
    · rcases hex with ⟨h, hh⟩
      have hev : bwd =ᶠ[𝓝 x] (Φ h).symm := by
        filter_upwards [(hΩout_open h).mem_nhds hh] with y hy; exact hbwd_on h y hy
      exact (Φ h).contMDiff_bwd.contMDiffAt.congr_of_eventuallyEq hev
    · push Not at hex
      have hnot : x ∉ ⋃ h : H, closure (Ω_in h) := by
        rintro h; rcases mem_iUnion.mp h with ⟨h, hh⟩; exact hex h (hΩin_cl h hh)
      have hev : bwd =ᶠ[𝓝 x] id := by
        filter_upwards [hcl_closed.isOpen_compl.mem_nhds hnot] with y hy
        exact hbwd_none y fun h h1 => hy (mem_iUnion.mpr ⟨h, subset_closure h1⟩)
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let Φ_glob : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := fwd
          invFun := bwd
          left_inv := hLR
          right_inv := hRL
          continuous_toFun := hfwd_cd.continuous
          continuous_invFun := hbwd_cd.continuous }
      contMDiff_fwd := hfwd_cd
      contMDiff_bwd := hbwd_cd }
  refine ⟨Φ_glob, hfwd_on, hfwd_none, fun x => ?_⟩
  by_cases hex : ∃ h : H, x ∈ Ω_in h
  · rcases hex with ⟨h, hh⟩
    right
    refine mem_iUnion₂.mpr ⟨h, hh, ?_⟩
    change fwd x ∈ Ω_in h
    rw [hfwd_on h x (hΩin_sub h hh)]
    exact (hΦ_mem h x).mpr hh
  · push Not at hex
    left; exact hfwd_none x hex

set_option maxHeartbeats 2000000 in
/-- **Engine 5B (`p1bStep3_uniDrv_paste_cap_inner_outer`)**:
Smoothly pastes an inner pushed-down cap `C_in2` (equal to `C_in0.mapDiffeoRel Φ_glob`, where
`C_in0` is the restriction of `C_pre` to `{‖u‖ ≤ r_gl}` and `Φ_glob = id` on an open `O_seam`
containing `range b_in.map`) with the outer annulus `{r_gl ≤ ‖u‖ ≤ 1}` of `C_pre`, producing
a genuine `SmoothCap4D (b_pre.subDisc (α := 0) hρ0 hρ32)` with exact inner and outer framing! -/
theorem p1bStep3_uniDrv_paste_cap_inner_outer
    {K_obs : Set M} {b_pre : FramedDiskBoundary M K_obs}
    (C_pre : SmoothCap4D b_pre) (hCpre_inj : Function.Injective C_pre.disc.framing)
    {r_gl : ℝ} (hrgl_lo : 1 / 2 < r_gl) (hrgl_hi : r_gl < 1)
    {b_in : FramedDiskBoundary M K_obs} (C_in0 C_in2 : SmoothCap4D b_in)
    (hCin0_ext : ∀ z : Euc4, C_in0.disc.extMap z = C_pre.disc.extMap (affDisc4D 0 r_gl z))
    (hCin2_inj : Function.Injective C_in2.disc.framing)
    (Φ_glob : SmoothDiffeo4D M)
    (hCin2_ext : ∀ z : Euc4, C_in2.disc.extMap z = Φ_glob (C_in0.disc.extMap z))
    {O_seam : Set M} (hOseam_open : IsOpen O_seam)
    (hBin_Oseam : Set.range b_in.map ⊆ O_seam)
    (hΦ_Oseam : ∀ x ∈ O_seam, Φ_glob x = x)
    (hCore_disj_bdy : Disjoint (Set.range C_in2.disc.core)
      (C_pre.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1})) :
    ∃ (ρ_p : ℝ) (hρ0 : 0 < ρ_p) (hρ32 : ρ_p ≤ 1 / 32)
      (C_pasted : SmoothCap4D (b_pre.subDisc (α := 0) (by norm_num) hρ0 hρ32)),
      (∀ p : StandardHandle, r_gl ≤ ‖(p.1 : Euc2)‖ →
        C_pasted.disc.framing p = C_pre.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_p • p.2.1))) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ r_gl →
        C_pasted.disc.framing p = C_in2.disc.extMap (euc2ProdToEuc4 (r_gl⁻¹ • p.1.1, ρ_p • p.2.1))) ∧
      (∀ (u : ClosedD2) (hu : ‖(u : Euc2)‖ ≤ r_gl),
        C_pasted.disc.core u = C_in2.disc.core ⟨r_gl⁻¹ • u.1, mem_closedBall_zero_iff.mpr (by
          have h0 : 0 < r_gl := by linarith
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h0.le)]
          exact (inv_mul_le_iff₀ h0).mpr (by simpa using hu))⟩) ∧
      (∀ u : ClosedD2, r_gl ≤ ‖(u : Euc2)‖ → C_pasted.disc.core u = C_pre.disc.core u) ∧
      Set.range C_pasted.disc.framing ⊆
        Set.range C_in2.disc.framing ∪ (C_pre.disc.framing '' {p : StandardHandle | r_gl ≤ ‖(p.1 : Euc2)‖}) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hrgl_pos : 0 < r_gl := by linarith
  -- Find `δ_r > 0` so `|‖u‖ - r_gl| < δ_r ∧ ‖v‖ ≤ 1 → C_pre.disc.extMap (u, v) ∈ O_seam`!
  let K_seam : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) r_gl ×ˢ ClosedD2)
  have hKseam_cpt : IsCompact K_seam :=
    ((isCompact_sphere (0 : Euc2) r_gl).prod (isCompact_closedBall (0 : Euc2) 1)).image continuous_euc2ProdToEuc4
  have hKseam_pre : K_seam ⊆ C_pre.disc.extMap ⁻¹' O_seam := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu_n : ‖u‖ = r_gl := mem_sphere_zero_iff_norm.mp hu
    let u1 : ClosedD2 := ⟨r_gl⁻¹ • u, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrgl_pos.le), hu_n, inv_mul_cancel₀ hrgl_pos.ne'])⟩
    have hu1_sph : u1.1 ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrgl_pos.le),
        hu_n, inv_mul_cancel₀ hrgl_pos.ne']
    let p_att : attachingRegion := ⟨(u1, ⟨v, hv⟩), hu1_sph⟩
    have hEq : C_pre.disc.extMap (euc2ProdToEuc4 (u, v)) = b_in.map p_att := by
      have h1 := C_in0.disc.agrees_boundary p_att
      rw [← C_in0.disc.extMap_eq p_att.1, hCin0_ext] at h1
      have haff : affDisc4D 0 r_gl (handleToEuc4 p_att.1) = euc2ProdToEuc4 (u, v) := by
        simp [affDisc4D, handleToEuc4, p_att, u1, smul_smul, mul_inv_cancel₀ hrgl_pos.ne']
      rwa [haff] at h1
    change C_pre.disc.extMap (euc2ProdToEuc4 (u, v)) ∈ O_seam
    rw [hEq]; exact hBin_Oseam ⟨p_att, rfl⟩
  obtain ⟨δ_r, hδr0, hδr_sub⟩ := hKseam_cpt.exists_thickening_subset_open
    (hOseam_open.preimage C_pre.disc.contMDiff_extMap.continuous) hKseam_pre
  let r_strip : ℝ := max (r_gl / 2) (r_gl - δ_r / 2)
  have hrstrip_lt : r_strip < r_gl := max_lt (by linarith) (by linarith)
  have hrstrip_pos : 0 < r_strip := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hStrip_Oseam : ∀ u v : Euc2, r_strip < ‖u‖ → ‖u‖ ≤ r_gl → ‖v‖ ≤ 1 →
      C_pre.disc.extMap (euc2ProdToEuc4 (u, v)) ∈ O_seam := by
    intro u v hlo hhi hv
    have hu_pos : 0 < ‖u‖ := hrstrip_pos.trans hlo
    let u0 : Euc2 := (r_gl / ‖u‖) • u
    have hu0_sph : u0 ∈ Metric.sphere (0 : Euc2) r_gl := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hu_pos.ne']
    apply hδr_sub
    refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u0, v), ⟨(u0, v), ⟨hu0_sph, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le u v u0 v
    rw [sub_self, norm_zero, add_zero] at hle
    have hdiff : u - u0 = (1 - r_gl / ‖u‖) • u := by dsimp [u0]; rw [sub_smul, one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
      have : 1 ≤ r_gl / ‖u‖ := (one_le_div hu_pos).mpr hhi; linarith)] at hle
    have hval : -(1 - r_gl / ‖u‖) * ‖u‖ = r_gl - ‖u‖ := by field_simp [hu_pos.ne']; ring
    rw [hval] at hle
    have hge : r_gl - δ_r / 2 < ‖u‖ := (le_max_right _ _).trans_lt hlo
    linarith
  -- Choose `0 < ρ_p ≤ 1 / 32` so `C_in2.extMap '' (ClosedD2 × closedBall 0 ρ_p)` is disjoint from `range (b_pre.subDisc ρ_p).map`!
  let K_bdy_core : Set M := C_pre.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1}
  have hKbdy_cpt : IsCompact K_bdy_core :=
    (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image C_pre.disc.core.continuous
  have hCin2core_cpt : IsCompact (Set.range C_in2.disc.core) := isCompact_range C_in2.disc.core.continuous
  obtain ⟨ε_sep, hεsep0, hεsep_sub⟩ := hCin2core_cpt.exists_thickening_subset_open
    hKbdy_cpt.isClosed.isOpen_compl hCore_disj_bdy.subset_compl_right
  let U_c : Set M := Metric.thickening (ε_sep / 2) (Set.range C_in2.disc.core)
  let U_b : Set M := Metric.thickening (ε_sep / 2) K_bdy_core
  have hUc_o : IsOpen U_c := Metric.isOpen_thickening
  have hUb_o : IsOpen U_b := Metric.isOpen_thickening
  have hUc_sub : Set.range C_in2.disc.core ⊆ U_c := Metric.self_subset_thickening (half_pos hεsep0) _
  have hUb_sub : K_bdy_core ⊆ U_b := Metric.self_subset_thickening (half_pos hεsep0) _
  have hUc_disj : Disjoint U_c U_b := by
    rw [Set.disjoint_left]
    intro y hyc hyb
    obtain ⟨xc, hxc, hdc⟩ := Metric.mem_thickening_iff.mp hyc
    obtain ⟨xb, hxb, hdb⟩ := Metric.mem_thickening_iff.mp hyb
    have hmem : xb ∈ Metric.thickening ε_sep (Set.range C_in2.disc.core) :=
      Metric.mem_thickening_iff.mpr ⟨xc, hxc, (dist_triangle xb y xc).trans_lt (by rw [dist_comm xb y]; linarith)⟩
    exact hεsep_sub hmem hxb
  let K0_4 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hK04_cpt : IsCompact K0_4 :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hK04_Uc : K0_4 ⊆ C_in2.disc.extMap ⁻¹' U_c := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUc_sub ⟨⟨u, hu⟩, (C_in2.disc.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  obtain ⟨ρ_c, hρc0, hρc_sub⟩ := hK04_cpt.exists_thickening_subset_open
    (hUc_o.preimage C_in2.disc.contMDiff_extMap.continuous) hK04_Uc
  let K1_4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hK14_cpt : IsCompact K1_4 :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hK14_Ub : K1_4 ⊆ C_pre.disc.extMap ⁻¹' U_b := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    let uC : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hu).le⟩
    exact hUb_sub ⟨uC, mem_sphere_zero_iff_norm.mp hu,
      (C_pre.disc.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  obtain ⟨ρ_b, hρb0, hρb_sub⟩ := hK14_cpt.exists_thickening_subset_open
    (hUb_o.preimage C_pre.disc.contMDiff_extMap.continuous) hK14_Ub
  let ρ_p : ℝ := min (1 / 32 : ℝ) (min (ρ_c / 2) (ρ_b / 2))
  have hρ0 : 0 < ρ_p := lt_min (by norm_num) (lt_min (half_pos hρc0) (half_pos hρb0))
  have hρ32 : ρ_p ≤ 1 / 32 := min_le_left _ _
  have hρ_lt_c : ρ_p < ρ_c := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρc0)
  have hρ_lt_b : ρ_p < ρ_b := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρb0)
  -- Smooth bounded radial normal cutoff `σ : Euc2 → Euc2` equal to `id` on `‖v‖ ≤ 5 / 4` and bounded by `3 / 2` everywhere!
  let χ_v : Euc2 → ℝ := fun v =>
    1 - Real.smoothTransition ((‖v‖ ^ 2 - (5 / 4 : ℝ) ^ 2) / ((3 / 2 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2))
  have hden_v : 0 < (3 / 2 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2 := by norm_num
  have hχv_cd : ContDiff ℝ ∞ χ_v :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))
  let σ : Euc2 → Euc2 := fun v => χ_v v • v
  have hσ_cd : ContDiff ℝ ∞ σ := hχv_cd.smul contDiff_id
  have hσ_eq : ∀ v : Euc2, ‖v‖ ≤ 5 / 4 → σ v = v := fun v hv => by
    dsimp only [σ, χ_v]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg v]) hden_v.le),
      sub_zero, one_smul]
  have hσ_bnd : ∀ v : Euc2, ‖ρ_p • σ v‖ ≤ 1 := by
    intro v
    by_cases hv : ‖v‖ ≤ 3 / 2
    · rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      have h0 : 0 ≤ χ_v v := by dsimp [χ_v]; linarith [Real.smoothTransition.le_one ((‖v‖ ^ 2 - (5 / 4 : ℝ) ^ 2) / ((3 / 2 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2))]
      have h1 : χ_v v ≤ 1 := by dsimp [χ_v]; linarith [Real.smoothTransition.nonneg ((‖v‖ ^ 2 - (5 / 4 : ℝ) ^ 2) / ((3 / 2 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2))]
      have hσle : ‖σ v‖ ≤ 3 / 2 := by
        dsimp only [σ]; rw [norm_smul, Real.norm_of_nonneg h0]; nlinarith [norm_nonneg v]
      nlinarith [hρ32, hρ0]
    · push Not at hv
      have h0 : χ_v v = 0 := by
        dsimp only [χ_v]
        rw [Real.smoothTransition.one_of_one_le ((one_le_div hden_v).mpr (by nlinarith [norm_nonneg v])), sub_self]
      simp [σ, h0]
  -- Define `ext_pasted : Euc4 → M`:
  let ext_L : Euc4 → M := fun z =>
    let p := euc4ToEuc2Prod z
    C_in2.disc.extMap (euc2ProdToEuc4 (r_gl⁻¹ • p.1, ρ_p • σ p.2))
  let ext_R : Euc4 → M := fun z =>
    let p := euc4ToEuc2Prod z
    C_pre.disc.extMap (euc2ProdToEuc4 (p.1, ρ_p • σ p.2))
  let ext_pasted : Euc4 → M := fun z => if ‖(euc4ToEuc2Prod z).1‖ < r_gl then ext_L z else ext_R z
  have hL_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_L :=
    C_in2.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp
      (((contDiff_fst.comp contDiff_euc4ToEuc2Prod).const_smul r_gl⁻¹).prodMk
        ((hσ_cd.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)).const_smul ρ_p))).contMDiff
  have hR_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_R :=
    C_pre.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
        ((hσ_cd.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)).const_smul ρ_p))).contMDiff
  have hAgree_strip : ∀ z : Euc4, r_strip < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ r_gl →
      ext_L z = ext_R z := by
    intro z hlo hhi
    dsimp only [ext_L, ext_R]
    rw [hCin2_ext, hCin0_ext]
    have haff : affDisc4D 0 r_gl (euc2ProdToEuc4 (r_gl⁻¹ • (euc4ToEuc2Prod z).1, ρ_p • σ (euc4ToEuc2Prod z).2)) =
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_p • σ (euc4ToEuc2Prod z).2) := by
      simp [affDisc4D, smul_smul, mul_inv_cancel₀ hrgl_pos.ne']
    rw [haff]
    exact hΦ_Oseam _ (hStrip_Oseam _ _ hlo hhi (hσ_bnd _))
  have hext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_pasted := by
    intro z
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r_gl
    · have hev : ext_pasted =ᶠ[𝓝 z] ext_L := by
        filter_upwards [(isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).mem_nhds hlt] with w hw
        have hw' : ‖(euc4ToEuc2Prod w).1‖ < r_gl := hw
        simp only [ext_pasted, hw', ↓reduceIte]
      exact hL_cd.contMDiffAt.congr_of_eventuallyEq hev
    · push Not at hlt
      have hgt : r_strip < ‖(euc4ToEuc2Prod z).1‖ := lt_of_lt_of_le hrstrip_lt hlt
      have hev : ext_pasted =ᶠ[𝓝 z] ext_R := by
        filter_upwards [(isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).mem_nhds hgt] with w hw
        dsimp only [ext_pasted]
        split_ifs with hw_lt
        · exact hAgree_strip w hw hw_lt.le
        · rfl
      exact hR_cd.contMDiffAt.congr_of_eventuallyEq hev
  -- Exact bijective `fderiv` on `StandardHandle`!
  let L_in : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.toContinuousLinearMap.comp
    ((r_gl⁻¹ • euc4FstCLM).prod (ρ_p • euc4SndCLM))
  let L_out : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.toContinuousLinearMap.comp
    (euc4FstCLM.prod (ρ_p • euc4SndCLM))
  have hLin_bij : Function.Bijective L_in := by
    let L_in_inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.toContinuousLinearMap.comp
      ((r_gl • euc4FstCLM).prod (ρ_p⁻¹ • euc4SndCLM))
    refine ⟨Function.LeftInverse.injective fun z => ?_, Function.RightInverse.surjective fun z => ?_⟩
    · simp [L_in_inv, L_in, euc4FstCLM, euc4SndCLM, smul_smul, mul_inv_cancel₀ hrgl_pos.ne', inv_mul_cancel₀ hρ0.ne',
        euc2ProdToEuc4_euc4ToEuc2Prod]
    · simp [L_in_inv, L_in, euc4FstCLM, euc4SndCLM, smul_smul, inv_mul_cancel₀ hrgl_pos.ne', mul_inv_cancel₀ hρ0.ne',
        euc2ProdToEuc4_euc4ToEuc2Prod]
  have hLout_bij : Function.Bijective L_out := by
    let L_out_inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.toContinuousLinearMap.comp
      (euc4FstCLM.prod (ρ_p⁻¹ • euc4SndCLM))
    refine ⟨Function.LeftInverse.injective fun z => ?_, Function.RightInverse.surjective fun z => ?_⟩
    · simp [L_out_inv, L_out, euc4FstCLM, euc4SndCLM, smul_smul, inv_mul_cancel₀ hρ0.ne', euc2ProdToEuc4_euc4ToEuc2Prod]
    · simp [L_out_inv, L_out, euc4FstCLM, euc4SndCLM, smul_smul, mul_inv_cancel₀ hρ0.ne', euc2ProdToEuc4_euc4ToEuc2Prod]
  have hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (ext_pasted (handleToEuc4 p)) ∘ ext_pasted) (handleToEuc4 p)) := by
    intro p
    have hp2_lt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 5 / 4 := by
      rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (mem_closedBall_zero_iff.mp p.2.2).trans_lt (by norm_num)
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_gl
    · have hlt' : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < r_gl := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt
      have hev : ext_pasted =ᶠ[𝓝 (handleToEuc4 p)] (C_in2.disc.extMap ∘ ⇑L_in) := by
        filter_upwards [((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)).mem_nhds ⟨hlt', hp2_lt⟩] with w hw
        change (if ‖(euc4ToEuc2Prod w).1‖ < r_gl then ext_L w else ext_R w) = C_in2.disc.extMap (L_in w)
        have hw1 : ‖(euc4ToEuc2Prod w).1‖ < r_gl := hw.1
        have hw2 : ‖(euc4ToEuc2Prod w).2‖ ≤ 5 / 4 := le_of_lt hw.2
        simp only [hw1, ↓reduceIte, ext_L, hσ_eq _ hw2]
        rfl
      let q : StandardHandle :=
        (⟨r_gl⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrgl_pos.le)]
          exact (inv_mul_le_iff₀ hrgl_pos).mpr (by linarith))⟩,
         ⟨ρ_p • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, hρ0, hρ32])⟩)
      have hLq : L_in (handleToEuc4 p) = handleToEuc4 q := by
        simp [L_in, handleToEuc4, q, euc4FstCLM, euc4SndCLM]; rfl
      have hpt : ext_pasted (handleToEuc4 p) = C_in2.disc.extMap (handleToEuc4 q) := by
        rw [hev.eq_of_nhds, Function.comp_apply, hLq]
      have hch_ev : (chartAt Euc4 (ext_pasted (handleToEuc4 p)) ∘ ext_pasted) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 (C_in2.disc.extMap (handleToEuc4 q)) ∘ C_in2.disc.extMap) ∘ ⇑L_in := by
        rw [hpt]; exact hev.fun_comp _
      have hdiff_in : DifferentiableAt ℝ (chartAt Euc4 (C_in2.disc.extMap (handleToEuc4 q)) ∘ C_in2.disc.extMap)
          (handleToEuc4 q) := by
        have hch_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 _) (C_in2.disc.extMap (handleToEuc4 q)) :=
          contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        exact (contMDiffAt_iff_contDiffAt.mp (hch_cd.comp _ C_in2.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [hch_ev.fderiv_eq, fderiv_comp _ (hLq.symm ▸ hdiff_in) L_in.differentiableAt, L_in.fderiv, hLq]
      exact (C_in2.bij_fderiv q).comp hLin_bij
    · push Not at hlt
      have hgt' : r_strip < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using lt_of_lt_of_le hrstrip_lt hlt
      have hev : ext_pasted =ᶠ[𝓝 (handleToEuc4 p)] (C_pre.disc.extMap ∘ ⇑L_out) := by
        filter_upwards [((isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)).mem_nhds ⟨hgt', hp2_lt⟩] with w hw
        change (if ‖(euc4ToEuc2Prod w).1‖ < r_gl then ext_L w else ext_R w) = C_pre.disc.extMap (L_out w)
        have hw1 : r_strip < ‖(euc4ToEuc2Prod w).1‖ := hw.1
        have hw2 : ‖(euc4ToEuc2Prod w).2‖ ≤ 5 / 4 := le_of_lt hw.2
        split_ifs with hw_lt
        · rw [hAgree_strip w hw1 hw_lt.le]; dsimp only [ext_R]; rw [hσ_eq _ hw2]; rfl
        · dsimp only [ext_R]; rw [hσ_eq _ hw2]; rfl
      let q : StandardHandle :=
        (p.1, ⟨ρ_p • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, hρ0, hρ32])⟩)
      have hLq : L_out (handleToEuc4 p) = handleToEuc4 q := by
        simp [L_out, handleToEuc4, q, euc4FstCLM, euc4SndCLM]; rfl
      have hpt : ext_pasted (handleToEuc4 p) = C_pre.disc.extMap (handleToEuc4 q) := by
        rw [hev.eq_of_nhds, Function.comp_apply, hLq]
      have hch_ev : (chartAt Euc4 (ext_pasted (handleToEuc4 p)) ∘ ext_pasted) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 (C_pre.disc.extMap (handleToEuc4 q)) ∘ C_pre.disc.extMap) ∘ ⇑L_out := by
        rw [hpt]; exact hev.fun_comp _
      have hdiff_out : DifferentiableAt ℝ (chartAt Euc4 (C_pre.disc.extMap (handleToEuc4 q)) ∘ C_pre.disc.extMap)
          (handleToEuc4 q) := by
        have hch_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 _) (C_pre.disc.extMap (handleToEuc4 q)) :=
          contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        exact (contMDiffAt_iff_contDiffAt.mp (hch_cd.comp _ C_pre.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [hch_ev.fderiv_eq, fderiv_comp _ (hLq.symm ▸ hdiff_out) L_out.differentiableAt, L_out.fderiv, hLq]
      exact (C_pre.bij_fderiv q).comp hLout_bij
  -- Framing values on `StandardHandle`:
  have hfr_ge (p : StandardHandle) (hp : r_gl ≤ ‖(p.1 : Euc2)‖) :
      ext_pasted (handleToEuc4 p) = C_pre.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_p • p.2.1)) := by
    have hnot : ¬ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < r_gl := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using not_lt.mpr hp
    simp only [ext_pasted, hnot, ↓reduceIte, ext_R]
    rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hσ_eq p.2.1 ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))]
  have hfr_le (p : StandardHandle) (hp : ‖(p.1 : Euc2)‖ ≤ r_gl) :
      ext_pasted (handleToEuc4 p) = C_in2.disc.extMap (euc2ProdToEuc4 (r_gl⁻¹ • p.1.1, ρ_p • p.2.1)) := by
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_gl
    · have hlt' : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < r_gl := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt
      simp only [ext_pasted, hlt', ↓reduceIte, ext_L]
      rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hσ_eq p.2.1 ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))]
    · have heq : ‖(p.1 : Euc2)‖ = r_gl := le_antisymm hp (not_lt.mp hlt)
      rw [hfr_ge p heq.ge]
      have hlo : r_strip < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, heq] using hrstrip_lt
      have hhi : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ r_gl := by
        simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, heq]
      have hA := (hAgree_strip (handleToEuc4 p) hlo hhi).symm
      dsimp only [ext_L, ext_R] at hA
      rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        hσ_eq p.2.1 ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))] at hA
      exact hA
  let b_out := b_pre.subDisc (α := 0) (by norm_num) hρ0 hρ32
  have hb_map (pa : attachingRegion) : b_out.map pa = C_pre.disc.extMap (euc2ProdToEuc4 (pa.1.1.1, ρ_p • pa.1.2.1)) := by
    have h1 := (C_pre.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.agrees_boundary pa
    rw [← h1, fplus06c1_subCap_zero_framing C_pre hρ0 hρ32 pa.1]
  have hloc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => ext_pasted (handleToEuc4 q)) U := by
    intro p
    let ch := chartAt Euc4 (ext_pasted (handleToEuc4 p))
    have hcd : ContDiffAt ℝ ∞ (ch ∘ ext_pasted) (handleToEuc4 p) := by
      have hch_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (ext_pasted (handleToEuc4 p)) :=
        contMDiffOn_chart.contMDiffAt (ch.open_source.mem_nhds (mem_chart_source Euc4 _))
      exact contMDiffAt_iff_contDiffAt.mp (hch_cd.comp _ hext_cd.contMDiffAt)
    let L_iso : Euc4 ≃L[ℝ] Euc4 :=
      ContinuousLinearEquiv.ofBijective _
        (LinearMap.ker_eq_bot.mpr (hbij p).1) (LinearMap.range_eq_top.mpr (hbij p).2)
    have hstr : HasStrictFDerivAt (ch ∘ ext_pasted) (L_iso : Euc4 →L[ℝ] Euc4) (handleToEuc4 p) :=
      hcd.hasStrictFDerivAt (by simp)
    let e := hstr.toOpenPartialHomeomorph (ch ∘ ext_pasted)
    have hmem : handleToEuc4 p ∈ e.source := hstr.mem_toOpenPartialHomeomorph_source
    refine ⟨handleToEuc4 ⁻¹' e.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hmem), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (e.injOn hq₁ hq₂ (congrArg ch hEq))
  have hRng_sub : Set.range (fun p : StandardHandle => ext_pasted (handleToEuc4 p)) ⊆
      Set.range C_in2.disc.framing ∪ (C_pre.disc.framing '' {p : StandardHandle | r_gl ≤ ‖(p.1 : Euc2)‖}) := by
    rintro _ ⟨p, rfl⟩
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_gl
    · left
      dsimp only
      rw [hfr_le p hle]
      let q : StandardHandle :=
        (⟨r_gl⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrgl_pos.le)]
          exact (inv_mul_le_iff₀ hrgl_pos).mpr (by simpa using hle))⟩,
         ⟨ρ_p • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, hρ0, hρ32])⟩)
      exact ⟨q, C_in2.disc.extMap_eq q⟩
    · right
      dsimp only
      have hge : r_gl ≤ ‖(p.1 : Euc2)‖ := (not_le.mp hle).le
      rw [hfr_ge p hge]
      let q : StandardHandle :=
        (p.1, ⟨ρ_p • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, hρ0, hρ32])⟩)
      exact ⟨q, hge, C_pre.disc.extMap_eq q⟩
  let D_pasted : CInfFramedDisc b_out :=
    { framing := ⟨fun p => ext_pasted (handleToEuc4 p), hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      extMap := ext_pasted
      contMDiff_extMap := hext_cd
      extMap_eq := fun _ => rfl
      agrees_boundary := fun pa => by
        change ext_pasted (handleToEuc4 pa.1) = b_out.map pa
        rw [hfr_ge pa.1 (by rw [mem_sphere_zero_iff_norm.mp pa.2]; exact hrgl_hi.le), hb_map pa]
      locally_injective := hloc_inj
      disjoint_K := by
        refine Disjoint.mono_left hRng_sub (Disjoint.union_left C_in2.disc.disjoint_K
          (C_pre.disc.disjoint_K.mono_left (image_subset_range _ _))) }
  have hOpen_disj_bdy : Disjoint (D_pasted.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b_out.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpO, rfl⟩ ⟨pa, hpa⟩
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_gl
    · have h1 : D_pasted.framing p ∈ U_c := by
        change ext_pasted (handleToEuc4 p) ∈ U_c
        rw [hfr_le p hle]
        apply hρc_sub
        let u_in : Euc2 := r_gl⁻¹ • p.1.1
        have hu_in : u_in ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrgl_pos.le)]
          exact (inv_mul_le_iff₀ hrgl_pos).mpr (by simpa using hle))
        refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_in, 0), ⟨(u_in, 0), ⟨hu_in, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hle_n := norm_euc2ProdToEuc4_sub_le u_in (ρ_p • p.2.1) u_in 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at hle_n
        exact hle_n.trans_lt (by nlinarith [mem_closedBall_zero_iff.mp p.2.2, hρ0, hρ_lt_c])
      have h2 : b_out.map pa ∈ U_b := by
        rw [hb_map pa]; apply hρb_sub
        refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (pa.1.1.1, 0), ⟨(pa.1.1.1, 0), ⟨pa.2, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hle_n := norm_euc2ProdToEuc4_sub_le pa.1.1.1 (ρ_p • pa.1.2.1) pa.1.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at hle_n
        exact hle_n.trans_lt (by nlinarith [mem_closedBall_zero_iff.mp pa.1.2.2, hρ0, hρ_lt_b])
      exact Set.disjoint_left.mp hUc_disj h1 (hpa ▸ h2)
    · have hge : r_gl ≤ ‖(p.1 : Euc2)‖ := (not_le.mp hle).le
      have heq1 : D_pasted.framing p = C_pre.disc.framing (p.1, ⟨ρ_p • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, hρ0, hρ32])⟩) := by
        change ext_pasted (handleToEuc4 p) = _; rw [hfr_ge p hge, ← C_pre.disc.extMap_eq]; rfl
      have heq2 : b_out.map pa = C_pre.disc.framing (pa.1.1, ⟨ρ_p • pa.1.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]
          nlinarith [mem_closedBall_zero_iff.mp pa.1.2.2, hρ0, hρ32])⟩) := by
        rw [hb_map pa, ← C_pre.disc.extMap_eq]; rfl
      have hq := hCpre_inj (heq1.symm.trans (hpa.symm.trans heq2))
      have hfst : (p.1 : Euc2) = pa.1.1.1 := by
        simpa using congrArg (fun q : StandardHandle => q.1.1) hq
      have h1 : ‖(p.1 : Euc2)‖ = 1 := by rw [hfst]; exact mem_sphere_zero_iff_norm.mp pa.2
      linarith [mem_ball_zero_iff.mp hpO]
  let C_pasted : SmoothCap4D b_out :=
    { disc := D_pasted
      bij_fderiv := hbij
      open_disj_bdy := hOpen_disj_bdy }
  refine ⟨ρ_p, hρ0, hρ32, C_pasted, hfr_ge, hfr_le, fun u hu => ?_, fun u hu => ?_, hRng_sub⟩
  · have h1 : C_pasted.disc.core u = ext_pasted (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) := rfl
    rw [h1, hfr_le _ hu, smul_zero]
    exact (C_in2.disc.extMap_eq (⟨r_gl⁻¹ • u.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrgl_pos.le)]
      exact (inv_mul_le_iff₀ hrgl_pos).mpr (by simpa using hu))⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  · have h1 : C_pasted.disc.core u = ext_pasted (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) := rfl
    rw [h1, hfr_ge _ hu, smul_zero]
    exact (C_pre.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm

end GlueAndPaste

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_thin_patch_disj_base
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_guardBall_and_safePt_of_patch
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_localized_ambient_cap_genPos_with_tower
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_singleHandle_ambient_pushDown_and_slide
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_glue_disjoint_diffeos
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_paste_cap_inner_outer
