import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_48_TorusCorridorReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02B_ReservedWidePlanAndGN4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1_MerTubeV2InterfaceAndSeam4D

/-! Joint reservation of BOTH ChildA corridor/slab sets (`Sub25ChildAGlue_02B`)
and ChildB vertical-descent / horizontal / far-torus corridor sets (`Cdx25B2_48`)
inside a single `Sub25ChildAGlueReservedPlanGNData` before constructing `GN`
and the wide body `B`. Built strictly on already-compiled modules. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every `S2BParTorusVoronoiData` open neighborhood family `V.U_tor` is locally finite. -/
theorem cdx25B_voronoi_Utor_lf
    {η η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1) :
    LocallyFinite V.U_tor := by
  refine s2b_lf_of_finite_fiber_and_control P.continuous_r P.proper_r
    (fun t : SwarmV5.SwarmStage1ParPunctureIdx S1 => t.1)
    (fun k => by
      let f : {j : Fin (S1.C k).g // S1.isParTorus k j} → SwarmV5.SwarmStage1ParPunctureIdx S1 :=
        fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩)
    (s2b_stage1_thickening_lf S1)
    (fun t => ⟨(S1.t t.1).torusMap t.2.1 (torusBasisAMap extra05E_baseAttPt),
      V.hUtor_sub t ⟨torusBasisAMap extra05E_baseAttPt, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩,
      S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr
        ⟨t.2.1, torusBasisAMap extra05E_baseAttPt, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩)⟩)
    V.hUtor_small

/-- Monotonicity of `S31CSub25PuncturedDualSphereV2` in the avoided body obstacle `Z_body`,
keeping the sphere cap, boundary, and straightening chart identically unchanged. -/
def cdx25B_sphereV2_mono_body
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {Z₁ Z₂ : Set M} {k : Qv.Q.S.κ} (hSub : Z₁ ⊆ Z₂)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z₂ k) :
    S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z₁ k where
  toS31CSub25PuncturedDualSphere := {
    Sph.toS31CSub25PuncturedDualSphere with
    hFraming_disj_body := Sph.hFraming_disj_body.mono_right hSub }
  hCollar_inj := Sph.hCollar_inj
  hCore_half_disj := Sph.hCore_half_disj
  hArr_sub_cball := Sph.hArr_sub_cball
  hArr_disj_obs := Sph.hArr_disj_obs.mono_right
    (union_subset_union_left _ (union_subset_union_left _
      (union_subset_union_left _ (union_subset_union_left _
        (union_subset_union_right _ hSub)))))
  hNeck_avoid_x_hit := Sph.hNeck_avoid_x_hit

/-- Extra ChildB torus-corridor reservation data carried alongside a
`Sub25ChildAGlueReservedPlanGNData`. -/
structure Cdx25BChildBReserves
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext) where
  Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M
  hRoom_open : ∀ t, IsOpen (Room t)
  hRoom_sub : ∀ t, (S1.T t.1).stage.toThickened.thickening ⊆ Room t
  hRoom_small : ∀ t, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (Room t)
  hεt1_64 : ∀ p : S2BPuncIdx Sel,
    R.W.old.ε_t1 p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64
  hεs_32 : ∀ p : S2BPuncIdx Sel, R.W.old.ε_s p < 1 / 32
  hVert_Vinj : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := R.W.old.ε_min_tor t
    cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
      cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p)
        (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64)
        (1 + μ / 4) (1 + R.W.old.ε_s p - R.W.old.ε_t0 p) ⊆ R.V.V_inj t
  hHoriz_Vinj : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_torusBox4D (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2) (1 / 2) (1 / 8)
      (1 + R.W.old.ε_min_tor t / 8) (1 + R.W.old.ε_min_tor t / 4) ⊆ R.V.V_inj t
  hFar_Vinj : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + R.W.old.ε_min_tor t / 4) ⊆ R.V.V_inj t
  hVert_sub_Zobs : ∀ p : S2BPuncIdx Sel,
    cdxUltra25_selectedDescentReserve R.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ⊆ R.Z_obs
  hHoriz_sub_Zobs : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (R.W.old.ε_min_tor t) ⊆ R.Z_obs
  hFar_sub_Zobs : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (R.W.old.ε_min_tor t) ⊆ R.Z_obs
  hVert_cpt : ∀ p : S2BPuncIdx Sel,
    IsCompact (cdxUltra25_selectedDescentReserve R.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
  hHoriz_cpt : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    IsCompact (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (R.W.old.ε_min_tor t))
  hFar_cpt : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    IsCompact (cdx25B2_farReserve S1 t (R.W.old.ε_min_tor t))
  hVert_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdxUltra25_selectedDescentReserve R.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ⊆ R.V.U_tor t
  hHoriz_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (R.W.old.ε_min_tor t) ⊆ R.V.U_tor t
  hFar_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (R.W.old.ε_min_tor t) ⊆ R.V.U_tor t
  hVert_sub_Room : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdxUltra25_selectedDescentReserve R.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ⊆ Room t
  hHoriz_sub_Room : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (R.W.old.ε_min_tor t) ⊆ Room t
  hFar_sub_Room : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (R.W.old.ε_min_tor t) ⊆ Room t
  hVert_fix : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdxUltra25_selectedDescentReserve R.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hHoriz_fix : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (R.W.old.ε_min_tor t)) (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hFar_fix : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (R.W.old.ε_min_tor t))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hVert_stage : ∀ p : S2BPuncIdx Sel,
    Disjoint (cdxUltra25_selectedDescentReserve R.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (⋃ l, (S1.T l).stage.toThickened.thickening)
  hHoriz_stage : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (R.W.old.ε_min_tor t)) (⋃ l, (S1.T l).stage.toThickened.thickening)
  hFar_ret : ∀ p : S2BPuncIdx Sel, ∀ l : Qv.Q.S.κ,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (R.W.old.ε_min_tor t)) (S1.B.swarmRetainedBase S1.ρ l)
  hVert_exact : ∀ p : S2BPuncIdx Sel, ∀ m : Qv.Q.S.κ,
    Disjoint (cdxUltra25_selectedDescentReserve R.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hHoriz_exact : ∀ p : S2BPuncIdx Sel, ∀ m : Qv.Q.S.κ,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (R.W.old.ε_min_tor t)) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hFar_exact : ∀ p : S2BPuncIdx Sel, ∀ m : Qv.Q.S.κ,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (R.W.old.ε_min_tor t))
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))

/-- Constructs a single `Sub25ChildAGlueReservedPlanGNData` whose `Z_obs` and `W.Z` reserve
BOTH all ChildA corridor/slab sets AND all ChildB vertical/horizontal/far-torus corridor sets. -/
theorem cdx25B_exists_joint_reserved_plan_and_GN
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb_ext : ∀ t, 0 < b_ext t) :
    ∃ R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext,
      Nonempty (Cdx25BChildBReserves R) := by
  classical
  have hCr : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    subset_union_right
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B, _, hρB_cl, hρB_disj⟩ := s2b_exists_bB_thin_rho Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hS1_clear
  let TIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  have hRoom_ex (t : TIdx) : ∃ U : Set M, IsOpen U ∧
      (S1.T t.1).stage.toThickened.thickening ⊆ U ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) U := by
    have hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill)
        (S1.T t.1).stage.toThickened.thickening :=
      fun a ha b hb => (S1.stage1_small_capSep t.1 a ha b hb).trans_le
        ((stage4CapSepRadius_le_target_A3 _ _).trans (stage4TargetRadius_lt_etaFill_A3 _ _).le)
    exact s2b_exists_open_nhd_controlDiam P.continuous_r
      (S1.T t.1).stage.toThickened.isCompact_thickening hSmall
  choose Room hRoom_open hRoom_sub hRoom_small using hRoom_ex
  have hTG_ex (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false) :=
    sub25ChildAGlue_exists_caseATargetGeom Qv hLift hFull outCaps probe S1 hS1_clear sep G Sel V y hyA
  let TG (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false) :=
    Classical.choice (hTG_ex y hyA)
  let S_res (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : Set M :=
    (TG y.1 y.2).KC_res ∪ (TG y.1 y.2).KSlab (1 - (TG y.1 y.2).c_Lam / 64)
  have hSres_props (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :
      IsCompact (S_res y) ∧
      S_res y ⊆ Set.range (sep.M_B1 (r2bChildATargetLabel sep y.1)).disc.framing ∧
      (∀ z, Disjoint (S_res y) (Set.range (G.C z).disc.core)) ∧
      (∀ k, Disjoint (S_res y) (S1.T k).stage.toThickened.thickening) := by
    have h1 := sub25ChildAGlue_KC_res_props hS1_clear (TG y.1 y.2)
    have h2 := sub25ChildAGlue_KSlab_props hS1_clear (TG y.1 y.2)
      (by linarith [(TG y.1 y.2).hcLam0] : 1 - (TG y.1 y.2).c_Lam / 64 < 1)
    exact ⟨h1.1.union h2.1, union_subset h1.2.1 h2.2.1,
      fun z => Disjoint.union_left (h1.2.2.1 z) (h2.2.2.1 z),
      fun k => Disjoint.union_left (h1.2.2.2 k) (h2.2.2.2 k)⟩
  let Z_res : Set M := ⋃ y, S_res y
  have hZres_all := sub25ChildAGlue_caseA_union_closed_and_clear S_res
    (fun y => (hSres_props y).1) (fun y => (hSres_props y).2.1)
    (fun y z => (hSres_props y).2.2.1 z) (fun y k => (hSres_props y).2.2.2 k)
  choose a_res ha_res hAvoid_res using
    fun t : TIdx => cdx25p1_wide_shell_reserve_closed_off_stage1 Z_res hZres_all.1 hZres_all.2.1 t
  choose a_V ha_V hWide_V using
    fun t : TIdx => cdx25p1_wide_shell_ceiling_in_open (V.V_inj t) (V.hVinj_open t) (V.hMod_Vinj t)
  let yOfTor (t : TIdx) := s2bBranchOfTor sep.hG_eq t false
  have hyOfTor_A (t : TIdx) : (yOfTor t).2.1.isRight = false := s2bBranchOfTor_isRight sep.hG_eq t false
  let τmTor (t : TIdx) : ℝ := sub25ChildAGlue_tauMin Sel (yOfTor t)
  have hτmTor (t : TIdx) : 0 < τmTor t ∧ τmTor t ≤ 1 / 64 := sub25ChildAGlue_tauMin_bounds Sel (yOfTor t)
  choose a_vert ha_vert hVertMargin using fun t : TIdx =>
    cdxUltra25_exists_descent_reserve_margin G hFull hCr hS1_clear V t
      (thetaMin := τmTor t / 2) (half_pos (hτmTor t).1) (by linarith [(hτmTor t).2])
  choose a_cor ha_cor hCorMargin hVertRoom using fun t : TIdx =>
    cdx25B2_exists_torus_corridor_margins G hFull hCr hS1_clear V t
      (hRoom_open t) (hRoom_sub t) (hτmTor t).1 (hτmTor t).2
  let b_childB (t : TIdx) : ℝ := min (min (a_vert t) (a_cor t)) (min (τmTor t / 4) (1 / 32))
  have hb_childB (t : TIdx) : 0 < b_childB t :=
    lt_min (lt_min (ha_vert t) (ha_cor t)) (lt_min (by linarith [(hτmTor t).1]) (by norm_num))
  let b_all (t : TIdx) : ℝ :=
    min (min (a_res t) (a_V t))
      (min (min ((16 / 19 : ℝ) * (TG (yOfTor t) (hyOfTor_A t)).δ_entry)
        (τmTor t / 2)) (min (b_ext t) (b_childB t)))
  have hb_all_pos (t : TIdx) : 0 < b_all t :=
    lt_min (lt_min (ha_res t) (ha_V t))
      (lt_min (lt_min (mul_pos (by norm_num) (TG (yOfTor t) (hyOfTor_A t)).hδent0)
        (half_pos (hτmTor t).1)) (lt_min (hb_ext t) (hb_childB t)))
  obtain ⟨W0, hW0_small, hSlab⟩ := sub25ChildAGlue_exists_wideGlobalPlan_slabSep Qv hLift hFull hCr
    outCaps S1 hS1_clear hExt sep G Sel V hρB_cl hρB_disj hCaseA b_all hb_all_pos
  have hy_eq_tor (p : S2BPuncIdx Sel) :
      (Sel.partner p.1 p.2).1 = yOfTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
    have h1 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p.1 p.2).1) rfl
    rw [hCaseA p] at h1; exact h1
  have hτm_eq (p : S2BPuncIdx Sel) :
      sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 =
        τmTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    congrArg (sub25ChildAGlue_tauMin Sel) (hy_eq_tor p)
  have hEps_entry (p : S2BPuncIdx Sel) :
      W0.old.ε_s p + 3 * W0.old.ε_t0 p < (TG (Sel.partner p.1 p.2).1 (hCaseA p)).δ_entry := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have h1 : W0.old.ε_s p < (16 / 19 : ℝ) * (TG (yOfTor t) (hyOfTor_A t)).δ_entry :=
      (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : W0.old.ε_t0 p ≤ W0.old.ε_s p / 16 := (W0.old.hp_params p).hεt0_le.trans (W0.old.hp_params p).hεt1_le
    have hEq_δ : (TG (yOfTor t) (hyOfTor_A t)).δ_entry = (TG (Sel.partner p.1 p.2).1 (hCaseA p)).δ_entry := by
      have hcongr : ∀ {a b : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
          (ha : a.2.1.isRight = false) (hb : b.2.1.isRight = false), a = b →
          (TG a ha).δ_entry = (TG b hb).δ_entry := by rintro a _ ha hb rfl; rfl
      exact hcongr _ _ (hy_eq_tor p).symm
    rw [hEq_δ] at h1; linarith
  have hEps_tau (p : S2BPuncIdx Sel) : W0.old.ε_s p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2 := by
    rw [hτm_eq p]
    exact (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hEps_cb (p : S2BPuncIdx Sel) : W0.old.ε_s p < b_childB (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hEps_vert (p : S2BPuncIdx Sel) : W0.old.ε_s p < a_vert (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hEps_cb p).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hEps_cor (p : S2BPuncIdx Sel) : W0.old.ε_s p < a_cor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hEps_cb p).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hEps_t1_64 (p : S2BPuncIdx Sel) :
      W0.old.ε_t1 p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64 := by
    have h1 : W0.old.ε_s p < τmTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) / 4 :=
      (hEps_cb p).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [hτm_eq p]; linarith [(W0.old.hp_params p).hεt1_le]
  have hEps_32 (p : S2BPuncIdx Sel) : W0.old.ε_s p < 1 / 32 :=
    (hEps_cb p).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- ChildA post-`W0` entry slabs `Z_slabW`:
  have hEnt_both (p : S2BPuncIdx Sel) (sgn : Bool) :=
    (TG (Sel.partner p.1 p.2).1 (hCaseA p)).hEntry_inst
      (W0.old.hp_params p) (hSlab.hτ_tight p) (hSlab.hφ_tight p) (hSlab.hs_tight p) (hEps_entry p) sgn
  choose B_both hBboth_cLam using hEnt_both
  let K_ent_dom : Set Euc4 := {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKent_cpt : IsCompact K_ent_dom := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))) (fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    have hsq := v0_euc4_norm_sq_split z
    nlinarith [hsq, hz.2.1, hz.2.2, norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  have hKent_ne : K_ent_dom.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
    refine ⟨?_, ?_, ?_⟩
    · change (29 / 32 : ℝ) ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]; norm_num
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩
  have hrMax_ex (p : S2BPuncIdx Sel) (sgn : Bool) :
      ∃ r_m : ℝ, r_m < 1 ∧ ∀ z ∈ K_ent_dom,
        ‖euc4FstCLM (r2b_09b_straightEntryMap (isB := false) (TG (Sel.partner p.1 p.2).1 (hCaseA p)).tr_opp
          (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
          (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn (B_both p sgn).c_Lam z)‖ ≤ r_m := by
    let Q := r2b_09b_straightEntryMap (isB := false) (TG (Sel.partner p.1 p.2).1 (hCaseA p)).tr_opp
      (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
      (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn (B_both p sgn).c_Lam
    have hcont : ContinuousOn (fun z => ‖euc4FstCLM (Q z)‖) K_ent_dom :=
      euc4FstCLM.continuous.norm.comp_continuousOn ((B_both p sgn).hQ_cd.continuousOn.mono (B_both p sgn).hKent_UQ)
    obtain ⟨z₀, hz₀, hmax⟩ := hKent_cpt.exists_isMaxOn hKent_ne hcont
    exact ⟨‖euc4FstCLM (Q z₀)‖, ((B_both p sgn).hQ_bounds z₀ hz₀.1 hz₀.2.1 hz₀.2.2).2.1, fun z hz => hmax hz⟩
  choose r_max hrMax_lt1 hrMax_le using hrMax_ex
  let r_hi_W (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : ℝ :=
    let F := (s2b_inPunc_finite Sel y.1).toFinset
    if hne : F.Nonempty then max ((TG y.1 y.2).r_cor_hi) (F.sup' hne fun p => max (r_max p false) (r_max p true))
    else (TG y.1 y.2).r_cor_hi
  have hrhiW_lt1 (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :
      r_hi_W y < 1 := by
    dsimp only [r_hi_W]; split_ifs with hne
    · exact max_lt (TG y.1 y.2).hrcor_lt1 ((Finset.sup'_lt_iff hne).mpr fun p _ => max_lt (hrMax_lt1 p false) (hrMax_lt1 p true))
    · exact (TG y.1 y.2).hrcor_lt1
  let S_slabW (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : Set M :=
    (TG y.1 y.2).KSlab (r_hi_W y)
  have hSslabW_props (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :=
    sub25ChildAGlue_KSlab_props hS1_clear (TG y.1 y.2) (hrhiW_lt1 y)
  let Z_slabW : Set M := ⋃ y, S_slabW y
  have hZslabW_all := sub25ChildAGlue_caseA_union_closed_and_clear S_slabW
    (fun y => (hSslabW_props y).1) (fun y => (hSslabW_props y).2.1)
    (fun y z => (hSslabW_props y).2.2.1 z) (fun y k => (hSslabW_props y).2.2.2 k)
  -- ChildB closed corridor reserve `Z_childB`:
  let L_vert (p : S2BPuncIdx Sel) : Set M :=
    cdxUltra25_selectedDescentReserve W0 p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
  let L_horiz (p : S2BPuncIdx Sel) : Set M :=
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W0.old.ε_min_tor t)
  let L_far (p : S2BPuncIdx Sel) : Set M :=
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (W0.old.ε_min_tor t)
  have hVertProps (p : S2BPuncIdx Sel) :
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      let μ := W0.old.ε_min_tor t
      (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
        cdxUltra25_radialDescentBand (W0.old.τ_star p) (W0.old.φ_star p)
          (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64)
          (1 + μ / 4) (1 + W0.old.ε_s p - W0.old.ε_t0 p) ⊆ V.V_inj t) ∧
      L_vert p ⊆ V.U_tor t ∧ L_vert p ⊆ Room t ∧ IsCompact (L_vert p) ∧
      Disjoint (L_vert p) (cdxUltra25_genericCoreSeamUnion G) ∧
      Disjoint (L_vert p) (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
      Disjoint (L_vert p) (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    intro t μ
    have hμ0 : 0 < μ := W0.old.hεmin_pos t
    have hτm_b := hτmTor t
    have hlow : τmTor t / 2 ≤ W0.old.τ_star p - τmTor t / 64 := by
      have hlo := hSlab.hτ_lower p; rw [hτm_eq p] at hlo; linarith [hτm_b.1]
    have hhigh : |W0.old.τ_star p| + τmTor t / 64 ≤ 1 / 16 := by linarith [hSlab.hτ_tight p, hτm_b.2]
    have hpHi : |W0.old.φ_star p| + τmTor t / 64 ≤ 1 / 8 := by linarith [hSlab.hφ_tight p, hτm_b.2]
    have hb : 1 + W0.old.ε_s p - W0.old.ε_t0 p ≤ 1 + 2 * W0.old.ε_s p := by
      linarith [(W0.old.hp_params p).hεs0, (W0.old.hp_params p).hεt0_pos]
    obtain ⟨hEV, hU, hCpt, hGCS, hFix, hSt, _⟩ :=
      hVertMargin t (τ := W0.old.τ_star p) (φ := W0.old.φ_star p) (δ := τmTor t / 64)
        (a := 1 + μ / 4) (b := 1 + W0.old.ε_s p - W0.old.ε_t0 p)
        (lo := 1 + μ / 4) (hi := 1 + μ / 2) (e := W0.old.ε_s p)
        hlow hhigh hpHi (by linarith) le_rfl (by linarith) (by linarith)
        hb (W0.old.hp_params p).hεs0.le (hEps_vert p)
    have hRm := hVertRoom t (τ := W0.old.τ_star p) (φ := W0.old.φ_star p) (δ := τmTor t / 64)
      (a := 1 + μ / 4) (b := 1 + W0.old.ε_s p - W0.old.ε_t0 p)
      (lo := 1 + μ / 4) (hi := 1 + μ / 2) (e := W0.old.ε_s p)
      hhigh (by linarith) hb (W0.old.hp_params p).hεs0.le (hEps_cor p)
    have hEq : L_vert p = (S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
          cdxUltra25_radialDescentBand (W0.old.τ_star p) (W0.old.φ_star p) (τmTor t / 64)
            (1 + μ / 4) (1 + W0.old.ε_s p - W0.old.ε_t0 p)) := by
      unfold L_vert cdxUltra25_selectedDescentReserve; rw [hτm_eq p]
    rw [hEq, hτm_eq p]; exact ⟨hEV, hU, hRm, hCpt, hGCS, hFix, hSt⟩
  have hHFProps (p : S2BPuncIdx Sel) := by
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hμ_lt : W0.old.ε_min_tor t < 2 * a_cor t := by
      linarith [W0.old.hεmin_le p, (W0.old.hp_params p).hεt0_pos, hEps_cor p]
    have h := hCorMargin t (W0.old.hεmin_pos t) hμ_lt
    rw [← hτm_eq p] at h
    exact h
  let S_B (p : S2BPuncIdx Sel) : Set M := L_vert p ∪ L_horiz p ∪ L_far p
  have hSB_sub (p : S2BPuncIdx Sel) : S_B p ⊆ V.U_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    union_subset (union_subset (hVertProps p).2.1 (hHFProps p).2.2.2.2.1) (hHFProps p).2.2.2.2.2.1
  have hSB_lf : LocallyFinite S_B := fun pt => by
    obtain ⟨U, hUpt, hUfin⟩ := cdx25B_voronoi_Utor_lf V pt
    refine ⟨U, hUpt, (hUfin.biUnion fun t _ => s2b_inTor_finite Sel t).subset ?_⟩
    rintro p ⟨w, hwS, hwU⟩
    exact mem_biUnion ⟨w, hSB_sub p hwS, hwU⟩ rfl
  let Z_childB : Set M := ⋃ p, S_B p
  have hZchildB_cl : IsClosed Z_childB :=
    hSB_lf.isClosed_iUnion fun p =>
      (((hVertProps p).2.2.2.1.union (hHFProps p).2.2.1).union (hHFProps p).2.2.2.1).isClosed
  have hZchildB_core : Disjoint Z_childB (cdxUltra25_genericCoreSeamUnion G) :=
    disjoint_iUnion_left.mpr fun p =>
      Disjoint.union_left (Disjoint.union_left (hVertProps p).2.2.2.2.1 (hHFProps p).2.2.2.2.2.2.2.2.1)
        (hHFProps p).2.2.2.2.2.2.2.2.2.1
  let Z_obs : Set M := (Z_res ∪ Z_slabW) ∪ Z_childB
  have hZobs_cl : IsClosed Z_obs := (hZres_all.1.union hZslabW_all.1).union hZchildB_cl
  have hZobs_core : Disjoint Z_obs (cdxUltra25_genericCoreSeamUnion G) :=
    Disjoint.union_left (Disjoint.union_left hZres_all.2.2 hZslabW_all.2.2) hZchildB_core
  let W : CdxUltra25WideGlobalPlan Sel V ρ_B := cdx25p1_widePlan_reserve W0 Z_obs hZobs_cl hZobs_core
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  let R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext := {
    V := V, ρ_B := ρ_B, hρB_cl := hρB_cl, hρB_disj := hρB_disj, TG := TG, W := W
    hSlab := hSlab
    hSmall_ext := fun p => (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hEps_tau := hEps_tau
    hWideV := fun p sgn =>
      hWide_V (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W0.old.hp_params p) (W0.tilt p)
        ((hW0_small p).trans_le ((min_le_left _ _).trans (min_le_right _ _))) sgn
    GN := GN, Z_res := Z_res, Z_obs := Z_obs
    hZobs_cl := hZobs_cl, hZobs_core := hZobs_core
    hZres_sub_Zobs := subset_union_left.trans subset_union_left
    hZobs_sub_WZ := subset_union_right
    hKC_sub_Zres := fun y hyA => subset_union_left.trans (Set.subset_iUnion S_res ⟨y, hyA⟩)
    hKSlabIn_sub_Zres := fun y hyA => subset_union_right.trans (Set.subset_iUnion S_res ⟨y, hyA⟩)
    hRaw_disj_Zres := fun p s =>
      hAvoid_res (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W0.old.hp_params p) s (W0.tilt p)
        ((hW0_small p).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    entryB := fun p => B_both p (GN.glued p).sgnV1
    hEntry_cLam := fun p => hBboth_cLam p (GN.glued p).sgnV1
    hEntry_sub_Zobs := fun p z hz1 hz2 hz3 => by
      set y := (Sel.partner p.1 p.2).1
      set sgn := (GN.glued p).sgnV1
      set B := B_both p sgn
      set Q := r2b_09b_straightEntryMap (isB := false) (TG y (hCaseA p)).tr_opp
        (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
        (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn B.c_Lam
      have hQb := B.hQ_bounds z hz1 hz2 hz3
      have hr_le : ‖euc4FstCLM (Q z)‖ ≤ r_hi_W ⟨y, hCaseA p⟩ := by
        have h1 : ‖euc4FstCLM (Q z)‖ ≤ r_max p sgn := hrMax_le p sgn z ⟨hz1, hz2, hz3⟩
        have hp_in : p ∈ (s2b_inPunc_finite Sel y).toFinset := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
        have h2 : r_max p sgn ≤ r_hi_W ⟨y, hCaseA p⟩ := by
          dsimp only [r_hi_W]; rw [dite_eq_left ⟨p, hp_in⟩]
          refine le_trans ?_ (le_max_right _ _)
          refine le_trans ?_ (Finset.le_sup' (fun q => max (r_max q false) (r_max q true)) hp_in)
          cases sgn <;> [exact le_max_left _ _; exact le_max_right _ _]
        exact h1.trans h2
      have hsnd0_ge : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM (Q z)) 0 := by
        have hdiff1 : |(euc4SndCLM (Q z)) 0 - (childA_wIn (W0.old.τ_star p) (W0.old.s_star p)
            (W0.old.ε_t1 p) sgn (euc4SndCLM z)) 0| < sub25ChildAGlue_tauMin Sel y / 4 := by
          have hnorm : ‖euc4SndCLM (Q z) - childA_wIn (W0.old.τ_star p) (W0.old.s_star p)
              (W0.old.ε_t1 p) sgn (euc4SndCLM z)‖ < sub25ChildAGlue_tauMin Sel y / 4 := by
            have h3 : ‖euc4SndCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z)‖ ≤
                ‖Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z‖ := by
              have hsq := v0_euc4_norm_sq_split (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z)
              nlinarith [hsq, norm_nonneg (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z),
                norm_nonneg (euc4SndCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z)),
                sq_nonneg ‖euc4FstCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z)‖]
            rw [map_sub] at h3
            have hPs : euc4SndCLM (r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z) =
                childA_wIn (W0.old.τ_star p) (W0.old.s_star p) (W0.old.ε_t1 p) sgn (euc4SndCLM z) := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hPs] at h3; exact h3.trans_lt hQb.2.2.2.1
          exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans_lt hnorm
        have hdiff2 : |(childA_wIn (W0.old.τ_star p) (W0.old.s_star p) (W0.old.ε_t1 p) sgn (euc4SndCLM z)) 0 -
            8 * W0.old.τ_star p| ≤ 8 * W0.old.ε_t1 p := by
          rw [childA_wIn_apply0]
          have heq : 8 * (W0.old.τ_star p + W0.old.ε_t1 p * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
              else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1))) - 8 * W0.old.τ_star p =
              8 * W0.old.ε_t1 p * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
                else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)) := by ring
          rw [heq, abs_mul, abs_of_pos (by have := (W0.old.hp_params p).hεt1_pos; positivity)]
          have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
              else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)| ≤ 1 := by
            split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one _
          nlinarith [h1, (W0.old.hp_params p).hεt1_pos]
        have hεt1_lt : 8 * W0.old.ε_t1 p < sub25ChildAGlue_tauMin Sel y / 4 := by
          linarith [(W0.old.hp_params p).hεt1_le, hEps_tau p]
        have hτ_lo : 6 * sub25ChildAGlue_tauMin Sel y < 8 * W0.old.τ_star p := by
          have := hSlab.hτ_lower p; linarith
        linarith [(abs_lt.mp hdiff1).1, (abs_le.mp hdiff2).1, hεt1_lt, hτ_lo,
          (sub25ChildAGlue_tauMin_bounds Sel y).1]
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨y, hCaseA p⟩, Q z, ⟨hQb.1.le, hr_le, hQb.2.2.1.le, hsnd0_ge⟩, rfl⟩)) }
  refine ⟨R, ⟨{
    Room := Room, hRoom_open := hRoom_open, hRoom_sub := hRoom_sub, hRoom_small := hRoom_small
    hεt1_64 := hEps_t1_64, hεs_32 := hEps_32
    hVert_Vinj := fun p => (hVertProps p).1
    hHoriz_Vinj := fun p => (hHFProps p).1
    hFar_Vinj := fun p => (hHFProps p).2.1
    hVert_sub_Zobs := fun p => (subset_union_left.trans subset_union_left).trans
      ((Set.subset_iUnion S_B p).trans subset_union_right)
    hHoriz_sub_Zobs := fun p => (subset_union_right.trans subset_union_left).trans
      ((Set.subset_iUnion S_B p).trans subset_union_right)
    hFar_sub_Zobs := fun p => subset_union_right.trans ((Set.subset_iUnion S_B p).trans subset_union_right)
    hVert_cpt := fun p => (hVertProps p).2.2.2.1
    hHoriz_cpt := fun p => (hHFProps p).2.2.1
    hFar_cpt := fun p => (hHFProps p).2.2.2.1
    hVert_sub_Utor := fun p => (hVertProps p).2.1
    hHoriz_sub_Utor := fun p => (hHFProps p).2.2.2.2.1
    hFar_sub_Utor := fun p => (hHFProps p).2.2.2.2.2.1
    hVert_sub_Room := fun p => (hVertProps p).2.2.1
    hHoriz_sub_Room := fun p => (hHFProps p).2.2.2.2.2.2.1
    hFar_sub_Room := fun p => (hHFProps p).2.2.2.2.2.2.2.1
    hVert_fix := fun p => (hVertProps p).2.2.2.2.2.1
    hHoriz_fix := fun p => (hHFProps p).2.2.2.2.2.2.2.2.2.2.1
    hFar_fix := fun p => (hHFProps p).2.2.2.2.2.2.2.2.2.2.2.1
    hVert_stage := fun p => (hVertProps p).2.2.2.2.2.2
    hHoriz_stage := fun p => (hHFProps p).2.2.2.2.2.2.2.2.2.2.2.2.1
    hFar_ret := fun p => (hHFProps p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hVert_exact := fun p m => (hVertProps p).2.2.2.2.2.1.mono_right
      (fun _ hx => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hx⟩)))
    hHoriz_exact := fun p => (hHFProps p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hFar_exact := fun p => (hHFProps p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }⟩⟩

#print axioms cdx25B_voronoi_Utor_lf
#print axioms cdx25B_sphereV2_mono_body
#print axioms cdx25B_exists_joint_reserved_plan_and_GN
end Poincare4DModern.Core
