import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_03B_PathSpecV3AndClose_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_04A_QOutFullBlendShellDisj4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02B_ReservedWidePlanAndGN4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_03B_WideBodyReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_26_LiteralBodyReservedCorridor4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 04B1: Pre/Post-Plan Corridor & Collar Reservation Setup
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_04B1_ReservedTapPlanSetup4D`)

Performs Steps 1–5 of the `ChildATapBumpedPathSpecV3` inhabitation in pure `s2bParBdry`/`s2bInitCap`
types (matching `Sub25ChildAGlue_02B` & `03B` for zero `whnf` overhead), exporting
`ChildATapReservedTapPlanSetup` and `childATap_exists_reservedTapPlanSetup`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ReservedTapPlanSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compactness, `sep.M_B1` containment, generic-core disjointness, and Stage-1 disjointness
for the widened 3-leg `C`-curve corridor up to any `r_hi < 1`. -/
lemma childATap_04b1_KC_tap_props
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} {hyA : y.2.1.isRight = false}
    (T : Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA)
    {r_hi : ℝ} (hrhi_lt1 : r_hi < 1) :
    let t_y := s2bParBranchTorusIdx y
    let l_y := r2bChildATargetLabel sep y
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let S_tap : Set M := (sep.M_B1 l_y).disc.framing '' {p : StandardHandle |
      T.r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_hi ∧
      (p.2 : Euc 2) ∈ sub25ChildAGlue_wideCCurveRegion
        (ρ_y * (4 * sub25ChildAGlue_tauMin Sel y)) (-(8 * α_y) - ρ_y / 8) (-(8 * α_y) + ρ_y / 8)
        (3 / 8) T.δ_t_max}
    IsCompact S_tap ∧
    S_tap ⊆ Set.range (sep.M_B1 l_y).disc.framing ∧
    (∀ z, Disjoint S_tap (Set.range (G.C z).disc.core)) ∧
    (∀ k, Disjoint S_tap (S1.T k).stage.toThickened.thickening) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let t_y := s2bParBranchTorusIdx y
  let l_y := r2bChildATargetLabel sep y
  let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  have hS1_ty := hS1_clear.1 t_y
  have hαy0 : 0 < α_y := hS1_ty.1
  have hαy200 : α_y ≤ 1 / 200 := hS1_ty.2.1
  have hρy8 : ρ_y ≤ α_y / 8 := hS1_ty.2.2.1
  have hρy0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
  have hv0_pos : 0 < ρ_y * (4 * sub25ChildAGlue_tauMin Sel y) :=
    mul_pos hρy0 (by have := (sub25ChildAGlue_tauMin_bounds Sel y).1; positivity)
  let R := sub25ChildAGlue_wideCCurveRegion (ρ_y * (4 * sub25ChildAGlue_tauMin Sel y))
    (-(8 * α_y) - ρ_y / 8) (-(8 * α_y) + ρ_y / 8) (3 / 8) T.δ_t_max
  have hR_cpt : IsCompact R := sub25ChildAGlue_wideCCurveRegion_isCompact _ _ _ _ _
  have hR_norm : ∀ v ∈ R, ‖v‖ ≤ 3 / 4 :=
    sub25ChildAGlue_wideCCurveRegion_norm_le hv0_pos (by linarith) (by linarith) T.hδtmax0 T.hδtmax4
  have hdom_cpt : IsCompact {p : StandardHandle | T.r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_hi ∧
      (p.2 : Euc 2) ∈ R} := by
    have hEq : {p : StandardHandle | T.r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_hi ∧
        (p.2 : Euc 2) ∈ R} =
        {u : ClosedD2 | T.r_near ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r_hi} ×ˢ
        {w : ClosedD2 | (w : Euc 2) ∈ R} := by ext ⟨u, w⟩; simp [and_assoc]
    rw [hEq]
    exact ((isClosed_le continuous_const continuous_subtype_val.norm).inter
      (isClosed_le continuous_subtype_val.norm continuous_const)).isCompact.prod
      (hR_cpt.isClosed.preimage continuous_subtype_val).isCompact
  refine ⟨hdom_cpt.image (sep.M_B1 l_y).disc.framing.continuous, Set.image_subset_range _ _, fun z => ?_, fun k => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp1, _, hpR⟩, rfl⟩ hz
    have hcond : 0 < (p.2 : Euc 2) 0 ∨ -T.δ_t_max ≤ (p.2 : Euc 2) 1 ∧ (p.2 : Euc 2) 1 ≤ 0 := by
      rcases hpR with (⟨h0, _⟩ | ⟨h0, _⟩) | ⟨_, h1⟩
      · exact Or.inl (lt_of_lt_of_le hv0_pos h0.1)
      · exact Or.inl (by linarith [h0])
      · exact Or.inr h1
    exact T.hCores_clear_posV0 p hp1 (hR_norm _ hpR) hcond z hz
  · rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp1, hp_hi, _⟩, rfl⟩ hk
    have hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by linarith [(le_max_right _ _).trans T.hrn_ge]
    have hp_open : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (lt_of_le_of_lt hp_hi hrhi_lt1)
    exact (r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hS1_clear sep l_y false p hp_half hp_open).1 k hk

/-- Reserved wide-plan + wide-body setup package in generic `ControlRadius` & pure `s2bParBdry`
types (avoiding concrete `ControlRadius` unfolding during `structure` elaboration), carrying all
pre-`W0` collar/radial-growth bounds and post-`W0` obstacle clearances. -/
structure ChildATapReservedTapPlanSetupGen
    {η η_cap η_pre2 η_sep : ControlRadius} (η_tor η_branch η_arm η_body : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) where
  V : S2BParTorusVoronoiData η_tor Qv hLift S1
  ρ_B : Qv.Q.S.κ → ℝ
  hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B)
  hρB_disj : ∀ k j, S1.isParTorus k j →
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B)
  W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B
  hSlab : Sub25ChildAGlueSlabSepProps W.old
  hSmall_ext : ∀ p : S2BPuncIdx Sel, W.old.ε_s p < b_ext (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
  GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W
  B : CdxUltra25WideBodyDataGen η_body GN
  TG : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA
  cb_A : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    ChildATapCollarBounds (isB := false) (cdx25p1_fixedBandTransition (TG y hyA).tr_opp)
  rg_A : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    ChildATapRadGrowBounds (isB := false) (cdx25p1_fixedBandTransition (TG y hyA).tr_opp)
  c_Lam_tap : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), y.2.1.isRight = false → ℝ
  hcLam_pos : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    0 < c_Lam_tap y hyA
  hcLam_inj : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    c_Lam_tap y hyA ≤ 1 / (16 * (1 + (cb_A y hyA).M_H / (cb_A y hyA).a_min) ^ 2)
  hcLam_rn : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    c_Lam_tap y hyA ≤ 1 - (TG y hyA).r_near
  hcLam_rad : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    c_Lam_tap y hyA ≤ (rg_A y hyA).δ_rad
  hcLam_half : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    c_Lam_tap y hyA ≤ 1 / 2
  r_cor_tap : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), y.2.1.isRight = false → ℝ
  hrcor_ge : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    1 - c_Lam_tap y hyA / 32 ≤ r_cor_tap y hyA
  hrcor_lt1 : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    r_cor_tap y hyA < 1
  r_hi_W : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), y.2.1.isRight = false → ℝ
  hrMax_le : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1; let hy := hCaseA p
    max (1 - ((cb_A y hy).a_min / 2) * ((15 / 16 : ℝ) * W.old.ε_s p)) (1 - c_Lam_tap y hy / 32) ≤
      r_hi_W y hy
  Z_obs : Set M
  hZobs_sub_WZ : Z_obs ⊆ W.Z
  hBase_obs : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Disjoint
    ((B.branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (B.branch x).g,
      (GN.glued ⟨x, (B.branch x).puncEquiv j⟩).r ≤
        ‖(p.1 : Euc 2) - (((B.branch x).puncEquiv j).1 : Euc 2)‖})
    Z_obs
  hKSlab_sub_Zobs : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    (TG y hyA).KSlab (r_hi_W y hyA) ⊆ Z_obs
  hKC_disj_body : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false),
    let t_y := s2bParBranchTorusIdx y
    let l_y := r2bChildATargetLabel sep y
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    Disjoint
      ((sep.M_B1 l_y).disc.framing '' {p : StandardHandle |
        (TG y hyA).r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_tap y hyA ∧
        (p.2 : Euc 2) ∈ sub25ChildAGlue_wideCCurveRegion
          (ρ_y * (4 * sub25ChildAGlue_tauMin Sel y)) (-(8 * α_y) - ρ_y / 8) (-(8 * α_y) + ρ_y / 8)
          (3 / 8) (TG y hyA).δ_t_max})
      (⋃ w, (B.branch w).bodyEnv)
  hEps_tap : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1; let hy := hCaseA p
    let cb := cb_A y hy; let rg := rg_A y hy; let cL := c_Lam_tap y hy
    W.old.ε_s p + 4 * W.old.ε_t0 p ≤ cb.δ_H ∧
    cb.M_H * (W.old.ε_s p + 4 * W.old.ε_t0 p) ≤ cL / 64 ∧
    cb.M_H * (W.old.ε_s p + 4 * W.old.ε_t0 p) ≤ rg.δ_rad ∧
    rg.L_rad * (cb.M_H * (W.old.ε_s p + 4 * W.old.ε_t0 p)) ≤ rg.c_rad * (cL / 32) ∧
    cb.M_H * (W.old.ε_s p + 4 * W.old.ε_t0 p) < sub25ChildAGlue_tauMin Sel y / 4
  hEps_tau : ∀ p : S2BPuncIdx Sel, W.old.ε_s p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2
  hWideV : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
    cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
      (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
      V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)

abbrev ChildATapReservedTapPlanSetup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) :=
  ChildATapReservedTapPlanSetupGen (stage4TwoRoundEta_v4 η_fill)
    (SwarmV5.swarmGuidePieceRadius η_fill) (extra05_r1WhitRadius η_fill) (extra05E_r1BodyRadius η_fill)
    Qv hLift S1 sep G Sel hCaseA b_ext

/-- Unconditionally builds `ChildATapReservedTapPlanSetup` for ANY positive external ceiling `b_ext`. -/
theorem childATap_exists_reservedTapPlanSetup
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
    Nonempty (ChildATapReservedTapPlanSetup Qv hLift S1 sep G Sel hCaseA b_ext) := by
  classical
  have hCr : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    subset_union_right
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B, _, hρB_cl, hρB_disj⟩ := s2b_exists_bB_thin_rho Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hS1_clear
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let TIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  let TG (y : Idx) (hyA : y.2.1.isRight = false) :=
    Classical.choice (sub25ChildAGlue_exists_caseATargetGeom Qv hLift hFull outCaps probe S1
      hS1_clear sep G Sel V y hyA)
  let cb_A (y : Idx) (hyA : y.2.1.isRight = false) :
      ChildATapCollarBounds (isB := false) (cdx25p1_fixedBandTransition (TG y hyA).tr_opp) :=
    Classical.choice (childATap_exists_collar_bounds (isB := false) (cdx25p1_fixedBandTransition (TG y hyA).tr_opp))
  let rg_A (y : Idx) (hyA : y.2.1.isRight = false) :
      ChildATapRadGrowBounds (isB := false) (cdx25p1_fixedBandTransition (TG y hyA).tr_opp) :=
    Classical.choice (childATap_exists_radGrow_bounds (isB := false) (cdx25p1_fixedBandTransition (TG y hyA).tr_opp))
  let c_Lam_tap (y : Idx) (hyA : y.2.1.isRight = false) : ℝ :=
    min (min (1 / (16 * (1 + (cb_A y hyA).M_H / (cb_A y hyA).a_min) ^ 2)) (1 - (TG y hyA).r_near))
      (min (rg_A y hyA).δ_rad (1 / 2))
  have hcLam_pos (y : Idx) (hyA : y.2.1.isRight = false) : 0 < c_Lam_tap y hyA := by
    set hT := TG y hyA; set hcb := cb_A y hyA; set hrg := rg_A y hyA
    have hrn1 : hT.r_near < 1 := hT.hrn_lt_cor.trans hT.hrcor_lt1
    have hden : 0 < 16 * (1 + hcb.M_H / hcb.a_min) ^ 2 := by
      have : 0 ≤ hcb.M_H / hcb.a_min := div_nonneg (by linarith [hcb.hM_ge1]) hcb.ha_pos.le
      positivity
    exact lt_min (lt_min (div_pos zero_lt_one hden) (by linarith)) (lt_min hrg.hδ_pos (by norm_num))
  let r_cor_tap (y : Idx) (hyA : y.2.1.isRight = false) : ℝ :=
    max (TG y hyA).r_cor_hi (1 - c_Lam_tap y hyA / 32)
  have hrcor_lt1 (y : Idx) (hyA : y.2.1.isRight = false) : r_cor_tap y hyA < 1 :=
    max_lt (TG y hyA).hrcor_lt1 (by linarith [hcLam_pos y hyA])
  let KC_tap (y : {y : Idx // y.2.1.isRight = false}) : Set M :=
    let t_y := s2bParBranchTorusIdx y.1
    let l_y := r2bChildATargetLabel sep y.1
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    (sep.M_B1 l_y).disc.framing '' {p : StandardHandle |
      (TG y.1 y.2).r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_tap y.1 y.2 ∧
      (p.2 : Euc 2) ∈ sub25ChildAGlue_wideCCurveRegion
        (ρ_y * (4 * sub25ChildAGlue_tauMin Sel y.1)) (-(8 * α_y) - ρ_y / 8) (-(8 * α_y) + ρ_y / 8)
        (3 / 8) (TG y.1 y.2).δ_t_max}
  have hKC_props (y : {y : Idx // y.2.1.isRight = false}) :=
    childATap_04b1_KC_tap_props hS1_clear (TG y.1 y.2) (hrcor_lt1 y.1 y.2)
  let Z_res : Set M := ⋃ y, KC_tap y
  have hZres_all := sub25ChildAGlue_caseA_union_closed_and_clear KC_tap
    (fun y => (hKC_props y).1) (fun y => (hKC_props y).2.1)
    (fun y z => (hKC_props y).2.2.1 z) (fun y k => (hKC_props y).2.2.2 k)
  choose a_res ha_res hAvoid_res using
    fun t : TIdx => cdx25p1_wide_shell_reserve_closed_off_stage1 Z_res hZres_all.1 hZres_all.2.1 t
  choose a_V ha_V hWide_V using
    fun t : TIdx => cdx25p1_wide_shell_ceiling_in_open (V.V_inj t) (V.hVinj_open t) (V.hMod_Vinj t)
  let yOfTor (t : TIdx) : Idx := s2bBranchOfTor sep.hG_eq t false
  have hyOfTor_A (t : TIdx) : (yOfTor t).2.1.isRight = false := s2bBranchOfTor_isRight sep.hG_eq t false
  let a_tap (t : TIdx) : ℝ :=
    let y := yOfTor t; let hy := hyOfTor_A t
    let cb := cb_A y hy; let rg := rg_A y hy; let cL := c_Lam_tap y hy
    (4 / 5 : ℝ) *
      min (min cb.δ_H (cL / (64 * cb.M_H)))
        (min (rg.δ_rad / cb.M_H)
          (min ((rg.c_rad * (cL / 32)) / (rg.L_rad * cb.M_H))
            (sub25ChildAGlue_tauMin Sel y / (4 * cb.M_H))))
  have ha_tap0 (t : TIdx) : 0 < a_tap t := by
    dsimp only [a_tap]
    set y := yOfTor t; set hy := hyOfTor_A t
    have hM0 : 0 < (cb_A y hy).M_H := by linarith [(cb_A y hy).hM_ge1]
    have hL0 : 0 < (rg_A y hy).L_rad := by linarith [(rg_A y hy).hL_ge1]
    have hcL0 : 0 < c_Lam_tap y hy := hcLam_pos y hy
    have hτ0 : 0 < sub25ChildAGlue_tauMin Sel y := (sub25ChildAGlue_tauMin_bounds Sel y).1
    refine mul_pos (by norm_num)
      (lt_min (lt_min (cb_A y hy).hδ_pos (div_pos hcL0 (by positivity)))
        (lt_min (div_pos (rg_A y hy).hδ_pos hM0)
          (lt_min (div_pos (mul_pos (rg_A y hy).hc_pos (by linarith)) (mul_pos hL0 hM0))
            (div_pos hτ0 (by positivity)))))
  let b_all (t : TIdx) : ℝ :=
    min (min (a_res t) (a_V t))
      (min (min (a_tap t) (sub25ChildAGlue_tauMin Sel (yOfTor t) / 2)) (b_ext t))
  have hb_all_pos (t : TIdx) : 0 < b_all t :=
    lt_min (lt_min (ha_res t) (ha_V t))
      (lt_min (lt_min (ha_tap0 t) (half_pos (sub25ChildAGlue_tauMin_bounds Sel (yOfTor t)).1)) (hb_ext t))
  obtain ⟨W0, hW0_small, hSlab⟩ := sub25ChildAGlue_exists_wideGlobalPlan_slabSep Qv hLift hFull hCr
    outCaps S1 hS1_clear hExt sep G Sel V hρB_cl hρB_disj hCaseA b_all hb_all_pos
  have hy_eq_tor (p : S2BPuncIdx Sel) :
      (Sel.partner p.1 p.2).1 = yOfTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
    have h1 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p.1 p.2).1) rfl
    rw [hCaseA p] at h1; exact h1
  let r_max (p : S2BPuncIdx Sel) : ℝ :=
    let y := (Sel.partner p.1 p.2).1; let hy := hCaseA p
    max (1 - ((cb_A y hy).a_min / 2) * ((15 / 16 : ℝ) * W0.old.ε_s p)) (1 - c_Lam_tap y hy / 32)
  have hrMax_lt1 (p : S2BPuncIdx Sel) : r_max p < 1 := by
    dsimp only [r_max]
    exact max_lt (by nlinarith [(cb_A _ (hCaseA p)).ha_pos, (W0.old.hp_params p).hεs0])
      (by linarith [hcLam_pos _ (hCaseA p)])
  let r_hi_W (y : Idx) (hyA : y.2.1.isRight = false) : ℝ :=
    let F := (s2b_inPunc_finite Sel y).toFinset
    if hne : F.Nonempty then max (r_cor_tap y hyA) (F.sup' hne r_max) else r_cor_tap y hyA
  have hrhiW_lt1 (y : Idx) (hyA : y.2.1.isRight = false) : r_hi_W y hyA < 1 := by
    dsimp only [r_hi_W]; split_ifs with hne
    · exact max_lt (hrcor_lt1 y hyA) ((Finset.sup'_lt_iff hne).mpr fun p _ => hrMax_lt1 p)
    · exact hrcor_lt1 y hyA
  let S_slabW (y : {y : Idx // y.2.1.isRight = false}) : Set M := (TG y.1 y.2).KSlab (r_hi_W y.1 y.2)
  have hSslabW_props (y : {y : Idx // y.2.1.isRight = false}) :=
    sub25ChildAGlue_KSlab_props hS1_clear (TG y.1 y.2) (hrhiW_lt1 y.1 y.2)
  let Z_slabW : Set M := ⋃ y, S_slabW y
  have hZslabW_all := sub25ChildAGlue_caseA_union_closed_and_clear S_slabW
    (fun y => (hSslabW_props y).1) (fun y => (hSslabW_props y).2.1)
    (fun y z => (hSslabW_props y).2.2.1 z) (fun y k => (hSslabW_props y).2.2.2 k)
  let Z_obs : Set M := Z_res ∪ Z_slabW
  have hZobs_cl : IsClosed Z_obs := hZres_all.1.union hZslabW_all.1
  have hZobs_core : Disjoint Z_obs (cdxUltra25_genericCoreSeamUnion G) :=
    Disjoint.union_left hZres_all.2.2 hZslabW_all.2.2
  let W : CdxUltra25WideGlobalPlan Sel V ρ_B := cdx25p1_widePlan_reserve W0 Z_obs hZobs_cl hZobs_core
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨B, hBase_obs⟩ := sub25ChildAGlue_exists_wideBodyData_clear_obs Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr outCaps S1 hS1_clear hExt
    sep G Sel V hρB_cl hρB_disj W GN hCaseA Z_obs hZobs_cl hZobs_core
  have hRaw_disj_Zres (p : S2BPuncIdx Sel) (s : Bool) :
      Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom) Z_res :=
    hAvoid_res (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W0.old.hp_params p) s (W0.tilt p)
      ((hW0_small p).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hZres_disj_body : Disjoint Z_res (⋃ w : Idx, (B.branch w).bodyEnv) :=
    sub25ChildAGlue_wideBody_disj_Zres B subset_union_left subset_union_right hRaw_disj_Zres hBase_obs
  refine ⟨{
    V := V, ρ_B := ρ_B, hρB_cl := hρB_cl, hρB_disj := hρB_disj, W := W, hSlab := hSlab
    hSmall_ext := fun p => (hW0_small p).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    GN := GN, B := B, TG := TG, cb_A := cb_A, rg_A := rg_A
    c_Lam_tap := c_Lam_tap, hcLam_pos := hcLam_pos
    hcLam_inj := fun y hyA => (min_le_left _ _).trans (min_le_left _ _)
    hcLam_rn := fun y hyA => (min_le_left _ _).trans (min_le_right _ _)
    hcLam_rad := fun y hyA => (min_le_right _ _).trans (min_le_left _ _)
    hcLam_half := fun y hyA => (min_le_right _ _).trans (min_le_right _ _)
    r_cor_tap := r_cor_tap, hrcor_ge := fun y hyA => le_max_right _ _, hrcor_lt1 := hrcor_lt1
    r_hi_W := r_hi_W
    hrMax_le := fun p => by
      dsimp only [r_hi_W]
      have hp_in : p ∈ (s2b_inPunc_finite Sel (Sel.partner p.1 p.2).1).toFinset :=
        (s2b_inPunc_finite Sel _).mem_toFinset.mpr rfl
      rw [dite_eq_left ⟨p, hp_in⟩]
      exact (Finset.le_sup' r_max hp_in).trans (le_max_right _ _)
    Z_obs := Z_obs, hZobs_sub_WZ := subset_union_right, hBase_obs := hBase_obs
    hKSlab_sub_Zobs := fun y hyA => (Set.subset_iUnion S_slabW ⟨y, hyA⟩).trans subset_union_right
    hKC_disj_body := fun y hyA => hZres_disj_body.mono_left (Set.subset_iUnion KC_tap ⟨y, hyA⟩)
    hEps_tap := fun p => by
      dsimp only
      set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      have h1 : W0.old.ε_s p < a_tap t :=
        (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      have h2 : W0.old.ε_t0 p ≤ W0.old.ε_s p / 16 := (W0.old.hp_params p).hεt0_le.trans (W0.old.hp_params p).hεt1_le
      have h54 : W0.old.ε_s p + 4 * W0.old.ε_t0 p ≤ (5 / 4 : ℝ) * W0.old.ε_s p := by linarith
      have hcongr : ∀ {a b : Idx} (ha : a.2.1.isRight = false) (hb : b.2.1.isRight = false), a = b →
          (5 / 4 : ℝ) * W0.old.ε_s p <
            min (min (cb_A a ha).δ_H (c_Lam_tap a ha / (64 * (cb_A a ha).M_H)))
              (min ((rg_A a ha).δ_rad / (cb_A a ha).M_H)
                (min (((rg_A a ha).c_rad * (c_Lam_tap a ha / 32)) / ((rg_A a ha).L_rad * (cb_A a ha).M_H))
                  (sub25ChildAGlue_tauMin Sel a / (4 * (cb_A a ha).M_H)))) →
          (5 / 4 : ℝ) * W0.old.ε_s p <
            min (min (cb_A b hb).δ_H (c_Lam_tap b hb / (64 * (cb_A b hb).M_H)))
              (min ((rg_A b hb).δ_rad / (cb_A b hb).M_H)
                (min (((rg_A b hb).c_rad * (c_Lam_tap b hb / 32)) / ((rg_A b hb).L_rad * (cb_A b hb).M_H))
                  (sub25ChildAGlue_tauMin Sel b / (4 * (cb_A b hb).M_H)))) := by
        rintro a _ ha hb rfl h; exact h
      have hlt := hcongr (hyOfTor_A t) (hCaseA p) (hy_eq_tor p).symm (by dsimp only [a_tap] at h1; linarith)
      let y := (Sel.partner p.1 p.2).1; let hy := hCaseA p
      change W0.old.ε_s p + 4 * W0.old.ε_t0 p ≤ (cb_A y hy).δ_H ∧
        (cb_A y hy).M_H * (W0.old.ε_s p + 4 * W0.old.ε_t0 p) ≤ c_Lam_tap y hy / 64 ∧
        (cb_A y hy).M_H * (W0.old.ε_s p + 4 * W0.old.ε_t0 p) ≤ (rg_A y hy).δ_rad ∧
        (rg_A y hy).L_rad * ((cb_A y hy).M_H * (W0.old.ε_s p + 4 * W0.old.ε_t0 p)) ≤
          (rg_A y hy).c_rad * (c_Lam_tap y hy / 32) ∧
        (cb_A y hy).M_H * (W0.old.ε_s p + 4 * W0.old.ε_t0 p) < sub25ChildAGlue_tauMin Sel y / 4
      have hM0 : 0 < (cb_A y hy).M_H := by linarith [(cb_A y hy).hM_ge1]
      have hL0 : 0 < (rg_A y hy).L_rad := by linarith [(rg_A y hy).hL_ge1]
      have hlt1 : (5 / 4 : ℝ) * W0.old.ε_s p < (cb_A y hy).δ_H :=
        hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hlt2 : (5 / 4 : ℝ) * W0.old.ε_s p < c_Lam_tap y hy / (64 * (cb_A y hy).M_H) :=
        hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hlt3 : (5 / 4 : ℝ) * W0.old.ε_s p < (rg_A y hy).δ_rad / (cb_A y hy).M_H :=
        hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hlt4 : (5 / 4 : ℝ) * W0.old.ε_s p <
          ((rg_A y hy).c_rad * (c_Lam_tap y hy / 32)) / ((rg_A y hy).L_rad * (cb_A y hy).M_H) :=
        hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hlt5 : (5 / 4 : ℝ) * W0.old.ε_s p < sub25ChildAGlue_tauMin Sel y / (4 * (cb_A y hy).M_H) :=
        hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
      · have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 64 * (cb_A y hy).M_H)).mp hlt2; nlinarith
      · have h := (lt_div_iff₀ hM0).mp hlt3; nlinarith
      · have h := (lt_div_iff₀ (mul_pos hL0 hM0)).mp hlt4
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_left h54 (mul_pos hL0 hM0).le).trans (by rw [mul_comm]; exact h.le)
      · have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (cb_A y hy).M_H)).mp hlt5; nlinarith
    hEps_tau := fun p => by
      set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      have h1 : W0.old.ε_s p < sub25ChildAGlue_tauMin Sel (yOfTor t) / 2 :=
        (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      rwa [← hy_eq_tor p] at h1
    hWideV := fun p sgn =>
      hWide_V (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W0.old.hp_params p) (W0.tilt p)
        ((hW0_small p).trans_le ((min_le_left _ _).trans (min_le_right _ _))) sgn }⟩

end ReservedTapPlanSetup

#print axioms Poincare4DModern.Core.childATap_04b1_KC_tap_props
#print axioms Poincare4DModern.Core.childATap_exists_reservedTapPlanSetup

end Poincare4DModern.Core
