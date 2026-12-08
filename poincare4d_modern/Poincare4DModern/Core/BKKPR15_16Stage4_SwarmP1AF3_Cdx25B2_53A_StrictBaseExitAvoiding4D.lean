import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_52_SphereClearExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_74_NativeRadialExitPieces4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_75_JoinNativeRadialExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_79_ExitTurnModelLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_88_BudgetedNativeTurnChart4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_64A_RelativeMeridianThinning4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49A_JointReservedPlanAndGN4D

/-! Strict-base radial exit base annulus and thinned sphere-clear wide shell departure
(`Cdx25B2_53A_StrictBaseExitAvoiding4D`):
1. `cdx25B2_strict_radial_exit_base_annulus`: builds the budgeted sphere-to-base annulus `A_base`
   avoiding BOTH `cdxUltra25_directChildCarrierObs B x` AND an extra closed corridor reserve
   `Z_extra` (disjoint from all retained bases and exact dual cores), while retaining STRICT
   `cdx25B_strictBase S1 t.1` containment (`(S1.δ t.1).1 i < ‖p.1 - (S1.C t.1).u i‖`) alongside
   `R_out < ‖p.2‖` / `R_out ≤ ‖p.2‖` in `U_nat`.
2. `cdx25B2_thinned_sphereClear_exit`: wraps `cdx25B_wide_exit_clear_sphere`,
   `cdxUltra25_wide_framed_exit_shrink_closed`, `cdx25B_exit_image_mono`,
   `cdxUltra25_actual_wide_meridianExitAnnulus`, and `cdxUltra25_relative_regularMeridianThin`
   to deliver `d' ≤ min (1/16) d_cap` and (for any `0 < σ' ≤ 1`) the thinned `E_exit'` avoiding
   both `Sph'` and an arbitrary closed `K_avoid` disjoint from `Set.range (bB j)`. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- **Strict-Base Budgeted Radial Exit Annulus (`cdx25B2_strict_radial_exit_base_annulus`)**:
retains BOTH strict `cdx25B_strictBase S1 t.1` containment (separating `A_base` from Region 2
in 1 line!) AND disjointness from `Z_extra` (separating `A_base` from Region 3 + upper torus
in 1 line!). -/
theorem cdx25B2_strict_radial_exit_base_annulus
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {Z_extra : Set M} (hZex_cl : IsClosed Z_extra)
    (hZex_ret : Disjoint Z_extra (S1.B.swarmRetainedBase S1.ρ
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1))
    (Sph_big : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      ((⋃ y, (B.branch y).bodyEnv) ∪ Z_extra)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    (z : BoundaryS1) {T g_ratio : ℝ} (hT : 0 < T) (hg_ratio : 0 < g_ratio)
    (budget : ℝ → ℝ) (hBudget : ∀ s > 0, 0 < budget s)
    {Room : Set M} (hRoom : IsOpen Room)
    (hRoomSub : (S1.T (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).stage.toThickened.thickening ⊆ Room)
    (hRoomSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room)
    {U_nat : Set Euc4} (hU_nat : IsOpen U_nat)
    (hU_sub : cdx25B_nativeRetProduct (S1 := S1)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1 (1 + 2 * Sph_big.ε_punc) ⊆ U_nat)
    (hU_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)) U_nat)
    (hU_bij : ∀ p ∈ U_nat, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
          (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) p) ∘
        (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
          (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)) p)) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z.1
    ∃ (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) t.1)
      (t_src : ℝ) (a_exit : Euc 2) (δ_out R_out : ℝ) (A_base : Cdx25B2RegularAnnulus M),
      Set.range Sph'.D_sph.disc.framing ⊆ Set.range Sph_big.D_sph.disc.framing ∧
      0 < t_src ∧ t_src < T ∧ 0 < δ_out ∧ 1 < R_out ∧ R_out < 1 + budget t_src ∧
      ‖a_exit - (a + t_src • z.1)‖ < g_ratio * t_src ∧
      (∀ q : attachingRegion, A_base.F (handleToEuc4 q.1) = Sph'.b_punc.map q) ∧
      (∀ q : attachingRegion, A_base.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1))) ∧
      A_base.F '' cdx25B_openAnnulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
        (U_nat ∩ {p | (euc4ToEuc2Prod p).1 ∈ cdx25B_strictBase S1 t.1 ∧ R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      A_base.F '' cdx25B_annulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
        (U_nat ∩ {p | (euc4ToEuc2Prod p).1 ∈ cdx25B_strictBase S1 t.1 ∧ R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
      A_base.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart t.1).chart.imgBall ∧
      (Room ∩ (Qv.Q.cornerChart t.1).chart.imgBall).Nonempty ∧
      Disjoint (A_base.F '' cdx25B_annulus) Z_extra ∧
      Disjoint (A_base.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A_base.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A_base.F '' cdx25B_annulus)
        (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A_base.F '' cdx25B_annulus) := by
  intro t a
  let Z_big : Set M := (⋃ y, (B.branch y).bodyEnv) ∪ Z_extra
  obtain ⟨own, hOwn⟩ := hClear.2.2.2
  have hNS (m : Qv.Q.S.κ) (hm : m ≠ t.1) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ t.1) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m t.1 hm
  have hRet : S1.B.swarmRetainedBase S1.ρ t.1 ⊆ Room :=
    (show S1.B.swarmRetainedBase S1.ρ t.1 ⊆ (S1.T t.1).stage.toThickened.thickening from
      by rw [S1.stage1_thickening_eq]; exact subset_union_left).trans hRoomSub
  have hSeg : Cdx25BCarrierBudgetedBaseSegment Z_big t.1 Sph_big t.2.1 z T Room budget :=
    cdx25B_carrier_base_annulus_radius_budget Z_big t.1 Sph_big
      (B.hBody_union_cl.union hZex_cl)
      (Disjoint.union_right (cdx25B_wide_body_clear_retained B t.1).symm hZex_ret.symm)
      hFull own hOwn hNS t.2.1 z hT budget hBudget
      (cdx25B_carrierLocalAndCollar_closed S1 t.1)
      (cdx25B_straight_carrier_patch_clear Sph_big.toS31CSub25PuncturedDualSphere)
      hRoom hRet hRoomSmall
  obtain ⟨Sph_big', _, _, hε_eq, hRangeSub, A, hA, hAbud, hHsnd, hHfix, hNative⟩ :=
    cdx25B_carrier_turn_ready_budgeted_native Z_big t.1 Sph_big t.2.1 z T Room budget hSeg
  -- Build pieces `C` and `E` retaining strict `cdx25B_strictBase S1 t.1` containment:
  obtain ⟨Ψ_adj, δ, Φ, C, hδ, hδ_le, ha_eq, hdet, hCeq, hΦ, hΦSup, hRad, hCin, hCout, hNear, hFar,
      hCW, hMeet, hCSphere, hCObs, hCExt⟩ :=
    cdx25B_carrier_narrow_base_turn_radial A hA
  have ht0 : 0 < A.t := hA.2.1
  have htT : A.t < T := hA.2.2.1
  obtain ⟨d_exit, ρ_max, R_out, hd_exit, hρmax, hRout, hRgap, hRsep, hRlow, hRhi, hMargin, hPos, hRaw⟩ :=
    cdx25B_exit_model_radial_parameters A hA Ψ_adj hδ hδ_le ha_eq (mul_pos hg_ratio ht0) Φ hCout
      (fun p hp hr => (hFar p hp hr).1)
  obtain ⟨p_turn, δ_out, V_Ξ, Ξ, hpt, hpty, hδout, hδout_le, hV_Ξ, hVsub, hVcd, hVbij, hVinj,
      hXin, hXout, hRange⟩ :=
    cdx25B_exit_turn_model4D Ψ_adj A.y hd_exit hδ hRout hRgap hρmax hdet
  have hBand : Ξ '' cdx25B_annulus ⊆ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := hRange p hp
    refine ⟨euc4ToEuc2Prod (Ξ p), ⟨?_, ⟨hRlow.trans h₄, h₅.trans hRhi⟩⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    simpa only [Equiv.apply_symm_apply] using
      hMargin (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Ξ p)).1) h₁ h₂ h₃
  obtain ⟨E, hEeq, hEW, hEObs, hEExt, hESphere⟩ :=
    cdx25B_exit_model_carrier_lift A hA hV_Ξ hVsub hVcd hVbij hVinj hBand
  have hA' := hA
  obtain ⟨hFrel, _, _, _, _, _, _, _, _, _, _, _, hDom, _, _, hAinj, _, _, _, _⟩ := hA'
  have hΞ : Ξ '' cdx25B_annulus ⊆ A.U := hBand.trans (subset_union_left.trans hDom)
  have hSep : Disjoint (C.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) := by
    rw [hCeq, hEeq]
    exact cdx25B_turn_exit_separated A.Frel hAinj Ψ_adj A.R δ hΦ hΞ hNear
      (fun p hp hr => (hFar p hp hr).2) (fun p hp => (hRange p hp).2.2.2.2.1)
      (fun p hp => (hRange p hp).2.1) hδ
  have hRefl (v : Euc 2) : tgReflY2D true v = v := by ext i; fin_cases i <;> simp [tgReflY2D]
  have hU_small : cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + Sph_big'.ε_punc) ⊆ U_nat :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by rw [hε_eq]; linarith [Sph_big.hε_pos])))).trans hU_sub
  have hPresStrict (p : Euc4) (hp : p ∈ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ∪ cdx25B_turnArrival Sph_big') :
      A.H.toEquiv p ∈ U_nat ∧ (euc4ToEuc2Prod (A.H.toEquiv p)).1 ∈ cdx25B_strictBase S1 t.1 := by
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hNative hp
    have h := cdx25B_fixed_compl_preserves A.H (cdx25B_strictBase S1 t.1) hHsnd hHfix u v hu
    have hProd : A.H.toEquiv (euc2ProdToEuc4 (u, v)) ∈ cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + Sph_big'.ε_punc) :=
      ⟨(euc4FstCLM (A.H.toEquiv (euc2ProdToEuc4 (u, v))), v),
        ⟨⟨h.1.le, fun i => (h.2 i).le⟩, hv⟩, (cdx25B_normal_preserving_apply A.H hHsnd u v).symm⟩
    exact ⟨hU_small hProd, h⟩
  have hNorm (p : Euc4) : ‖(euc4ToEuc2Prod (A.H.toEquiv p)).2‖ = ‖(euc4ToEuc2Prod p).2‖ :=
    congrArg norm (hHsnd p)
  -- Strict open upper set `Hi_str` and closed upper set `Lo_str` in `U_nat`:
  let U_str : Set Euc4 := U_nat ∩ {p | (euc4ToEuc2Prod p).1 ∈ cdx25B_strictBase S1 t.1}
  have hUstr_open : IsOpen U_str :=
    hU_nat.inter ((cdx25B_strictBase_open S1 t.1).preimage euc4FstCLM.continuous)
  let Hi_str : Set M := (S1.B.base t.1).F (S1.ρ t.1) '' (U_str ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖})
  let Lo_str : Set M := (S1.B.base t.1).F (S1.ρ t.1) '' (U_str ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖})
  have hHi_open : IsOpen Hi_str :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU_nat hU_cd hU_bij
      (hUstr_open.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm))
      (inter_subset_left.trans inter_subset_left)
  have hHiLo : Hi_str ⊆ Lo_str :=
    Set.image_mono (fun p hp => ⟨hp.1, (show R_out < ‖(euc4ToEuc2Prod p).2‖ from hp.2).le⟩)
  have hC_above : C.F '' cdx25B_annulus ⊆ Hi_str := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hCeq, Function.comp_apply, hFrel, Function.comp_apply]
    have hP := hPresStrict (Φ p) (hΦSup ⟨p, hp, rfl⟩)
    exact ⟨A.H.toEquiv (Φ p), ⟨hP, by
      change R_out < ‖(euc4ToEuc2Prod (A.H.toEquiv (Φ p))).2‖
      rw [hNorm]; exact hRsep.trans_le (hRad p hp)⟩, rfl⟩
  have hE_above : E.F '' cdx25B_openAnnulus ⊆ Hi_str := by
    rintro _ ⟨p, hp, rfl⟩
    have hp' : p ∈ cdx25B_annulus := ⟨hp.1, hp.2.1.le, hp.2.2⟩
    rw [hEeq, Function.comp_apply, hFrel, Function.comp_apply]
    have hP := hPresStrict (Ξ p) (Or.inl (hBand ⟨p, hp', rfl⟩))
    exact ⟨A.H.toEquiv (Ξ p), ⟨hP, by
      change R_out < ‖(euc4ToEuc2Prod (A.H.toEquiv (Ξ p))).2‖
      rw [hNorm]; exact (hRange p hp').2.2.2.2.2 hp.2.1⟩, rfl⟩
  have hE_closed : E.F '' cdx25B_annulus ⊆ Lo_str := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hEeq, Function.comp_apply, hFrel, Function.comp_apply]
    have hP := hPresStrict (Ξ p) (Or.inl (hBand ⟨p, hp, rfl⟩))
    exact ⟨A.H.toEquiv (Ξ p), ⟨hP, by
      change R_out ≤ ‖(euc4ToEuc2Prod (A.H.toEquiv (Ξ p))).2‖
      rw [hNorm]; exact (hRange p hp).2.2.2.1⟩, rfl⟩
  have hSeam : ∀ q : attachingRegion,
      C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E.F (handleToEuc4 q.1) :=
    fun q => by rw [hCeq, hEeq, Function.comp_apply, Function.comp_apply, hCout q, hXin q]
  have hEout : ∀ q : attachingRegion,
      E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base t.1).F (S1.ρ t.1)
          (euc2ProdToEuc4 (Ψ_adj.toEquiv p_turn + δ_out • q.1.2.1, R_out • q.1.1.1)) :=
    fun q => by
      rw [hEeq, Function.comp_apply, hXout q, hRefl]
      exact hRaw p_turn hpt hpty δ_out hδout (hδout_le.trans (min_le_right _ _)) q
  -- Join `C` and `E` inside `V_join` avoiding `Z_car ∪ Z_extra ∪ Kex ∪ Sq` and staying in `Hi_str`:
  let Sph' := cdx25B2_sphereV2_mono_body subset_union_left Sph_big'
  let Z_car := cdxUltra25_directChildCarrierObs B x
  let Kex := stage3WhitneyObstacle P Qv.Q.S.F' ∪
    ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Sq := Set.range Sph_big'.D_sph.disc.framing
  have hKex_cl : IsClosed Kex := by
    apply Qv.Q.S.isClosed_obstacleW.union
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hSq_cl : IsClosed Sq := (isCompact_range Sph_big'.D_sph.disc.framing.continuous).isClosed
  have hObs := hCObs.union_left hEObs
  have hExt := hCExt.union_left hEExt
  have hCE_Zex : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Z_extra :=
    hObs.mono_right (subset_union_right.trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  have hCE_Car : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Z_car := by
    unfold Z_car cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (hObs.mono_right (subset_union_left.trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left))))
      (hObs.mono_right (subset_union_right.trans subset_union_left)))
      (hExt.mono_right subset_union_left)) (hExt.mono_right ?_)) (hExt.mono_right ?_)
    · intro p hp; exact Or.inr (mem_iUnion.mpr ⟨x.1, Set.image_subset_range _ _ hp⟩)
    · rintro p hp; obtain ⟨l, hl⟩ := mem_iUnion.mp hp; exact Or.inr (mem_iUnion.mpr ⟨l.1, hl⟩)
  have hCE_Kex : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Kex :=
    Disjoint.union_right (hObs.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (hObs.mono_right subset_union_right)
  let Z_avoid : Set M := ((Z_car ∪ Z_extra) ∪ Kex) ∪ Sq
  have hZavoid_cl : IsClosed Z_avoid :=
    (((cdxUltra25_directChildCarrierObs_isClosed B x).union hZex_cl).union hKex_cl).union hSq_cl
  let V_join : Set M := (Room ∩ Z_avoidᶜ) ∩ Hi_str
  have hVjoin_open : IsOpen V_join := (hRoom.inter hZavoid_cl.isOpen_compl).inter hHi_open
  have hVclear : Disjoint V_join Z_avoid := Set.disjoint_left.mpr fun _ hp => hp.1.2
  have hSeamV (q : attachingRegion) : E.F (handleToEuc4 q.1) ∈ V_join := by
    have he : E.F (handleToEuc4 q.1) ∈ E.F '' cdx25B_annulus :=
      ⟨_, by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q, rfl⟩
    refine ⟨⟨hEW he, ?_⟩, hC_above ⟨_, cdx25B2_param_mem (by norm_num) le_rfl q, hSeam q⟩⟩
    rintro (((hc | hz) | hk) | hs)
    · exact Set.disjoint_left.mp hCE_Car (Or.inr he) hc
    · exact Set.disjoint_left.mp hCE_Zex (Or.inr he) hz
    · exact Set.disjoint_left.mp hCE_Kex (Or.inr he) hk
    · exact Set.disjoint_left.mp hESphere he hs
  obtain ⟨A_base, hAin, hAout, hASub, hAOpenSub⟩ :=
    cdx25B2_join_annuli C E hVjoin_open hSeam hSep hSeamV
  have hAW : A_base.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart t.1).chart.imgBall :=
    hASub.trans (union_subset (union_subset hCW ((inter_subset_left.trans inter_subset_left).trans subset_union_left))
      (hEW.trans subset_union_left))
  have hSplit {S : Set M}
      (h₁ : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) S)
      (h₂ : Disjoint V_join S) : Disjoint (A_base.F '' cdx25B_annulus) S :=
    (Disjoint.union_left (Disjoint.union_left (h₁.mono_left subset_union_left) h₂)
      (h₁.mono_left subset_union_right)).mono_left hASub
  have hPos' : ‖Ψ_adj.toEquiv p_turn - (a + A.t • z.1)‖ < g_ratio * A.t := by
    have h1 := hPos p_turn hpt hpty
    rw [dist_eq_norm, add_smul, ← add_assoc] at h1
    exact h1
  refine ⟨Sph', A.t, Ψ_adj.toEquiv p_turn, δ_out, R_out, A_base,
    hRangeSub, ht0, htT, hδout, hRout, by linarith [hA.2.2.2.2.1], hPos',
    fun q => (hAin q).trans (hCin q), fun q => (hAout q).trans (hEout q), ?_, ?_, hAW, hMeet,
    hSplit hCE_Zex (hVclear.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))),
    hSplit hCE_Car (hVclear.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))),
    hSplit hCE_Kex (hVclear.mono_right (subset_union_right.trans subset_union_left)),
    hSplit (hCSphere.union_left (hESphere.mono_right (Set.image_subset_range _ _)))
      (hVclear.mono_right ((Set.image_subset_range _ _).trans subset_union_right)),
    (cdx25B_two_native_segments_small η_fill hRoomSmall (s31c_sub25_cball_props Qv sep t.1).1 hMeet).mono hAW⟩
  · refine (hAOpenSub.trans (union_subset (union_subset hC_above inter_subset_right) hE_above)).trans ?_
    exact Set.image_mono (fun p ⟨⟨hpU, hpS⟩, hpR⟩ => ⟨hpU, hpS, hpR⟩)
  · refine (hASub.trans (union_subset (union_subset (hC_above.trans hHiLo) (inter_subset_right.trans hHiLo)) hE_closed)).trans ?_
    exact Set.image_mono (fun p ⟨⟨hpU, hpS⟩, hpR⟩ => ⟨hpU, hpS, hpR⟩)

/-- **Thinned Sphere-Clear & Obstacle-Avoiding Wide Departure (`cdx25B2_thinned_sphereClear_exit`)**:
produces `d' ≤ min (1/16) d_cap` and, for any `0 < σ' ≤ 1`, the thinned wide meridian departure
`E_exit'` avoiding `Sph'`, `K_avoid`, exact dual cores, and `cdxUltra25_directChildCarrierObs B x`. -/
theorem cdx25B2_thinned_sphereClear_exit
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj : Disjoint (Set.range ((B.branch x).bB j).map) K_avoid)
    {d_cap : ℝ} (hd_cap : 0 < d_cap) :
    let p : S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv j⟩
    let F_end := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ d' : ℝ, 0 < d' ∧ d' ≤ min (1 / 16) d_cap ∧
      ∀ {σ' : ℝ}, 0 < σ' → σ' ≤ 1 →
        ∃ E_exit' : Cdx25B2RegularAnnulus M,
          (∀ q : attachingRegion, E_exit'.F (handleToEuc4 q.1) =
            F_end (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 0) torusAntiE0)
              q.1.1.1 ((1 + d') • rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 1) torusAntiE0))) ∧
          (∀ q : attachingRegion, E_exit'.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            ((B.branch x).bB j).map q) ∧
          E_exit'.F '' cdx25B_annulus ⊆
            F_end '' (swarmParTorusOpenDom ∩ {y : Euc4 | ‖torusThickInvV y‖ ≤ 1 + d'}) ∧
          Disjoint (E_exit'.F '' cdx25B_annulus) K_avoid ∧
          Disjoint (E_exit'.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x) ∧
          Disjoint (E_exit'.F '' cdx25B_annulus)
            (stage3WhitneyObstacle P Qv.Q.S.F' ∪
              ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
          Disjoint (E_exit'.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
          HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E_exit'.F '' cdx25B_annulus) := by
  intro p F_end
  obtain ⟨d₀, hd0, hd0_le, hOpen0, hExact0, hSph0, hSmall0⟩ :=
    cdx25B_wide_exit_clear_sphere B x j Sph
  have hSeam (q : attachingRegion) : F_end (torusBasisBMap q) = ((B.branch x).bB j).map q := by
    rw [(B.branch x).hbB_eq j q]
    exact ((GN.glued p).hbasisB_eq (B.branch x).hρx0
      (((B.branch x).hρx_le j).trans (GN.hρcap_le_max p)) q).symm
  have hBdy_K : Disjoint (Set.range (F_end ∘ torusBasisBMap)) K_avoid := by
    have hEq : Set.range (F_end ∘ torusBasisBMap) = Set.range ((B.branch x).bB j).map := by
      ext y; simp [Function.comp_apply, hSeam]
    rwa [hEq]
  obtain ⟨d₁, hd1, _, hAvoid1⟩ :=
    cdxUltra25_wide_framed_exit_shrink_closed F_end (W.regular p (GN.glued p).sgnV1).1.continuousOn
      K_avoid hK_cl hBdy_K
  let d' : ℝ := min d₀ (min d₁ d_cap)
  have hd'0 : 0 < d' := lt_min hd0 (lt_min hd1 hd_cap)
  have hd'_d0 : d' ≤ d₀ := min_le_left _ _
  have hd'_d1 : d' ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd'_cap : d' ≤ d_cap := (min_le_right _ _).trans (min_le_right _ _)
  have hd'_16 : d' ≤ 1 / 16 := hd'_d0.trans hd0_le
  obtain ⟨hMono, hMonoOpen⟩ := cdx25B_exit_image_mono hd0 hd0_le hd'0 hd'_d0
  have hSub0 : (F_end ∘ cdxUltra25_meridianExitAnnulusModel d') '' cdx25B_annulus ⊆
      (F_end ∘ cdxUltra25_meridianExitAnnulusModel d₀) '' cdx25B_annulus := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, hEq⟩ := hMono ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F_end hEq⟩
  have hSub0Open : (F_end ∘ cdxUltra25_meridianExitAnnulusModel d') '' cdx25B_openAnnulus ⊆
      (F_end ∘ cdxUltra25_meridianExitAnnulusModel d₀) '' cdx25B_openAnnulus := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, hEq⟩ := hMonoOpen ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F_end hEq⟩
  obtain ⟨hU, hAnnSub, hcd, hbij, hinj, hOut, hIn, _, _, _, _⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd'0 hd'_16
  let E_raw : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F_end ∘ cdxUltra25_meridianExitAnnulusModel d'
    hU := hU
    hSub := hAnnSub
    hcd := hcd
    hbij := hbij
    hinj := hinj.mono hAnnSub }
  have hRaw_K : Disjoint (E_raw.F '' cdx25B_annulus) K_avoid := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    obtain ⟨u, _, hu⟩ := cdx25B_exit_annulus_param hd'0 hd'_16 z hz
    obtain ⟨v, _, hv⟩ := cdxUltra25_direct_exit_rescale hd1 hd'0 hd'_d1 u
    apply hAvoid1 v
    change F_end (cdxUltra25_meridianExitAnnulusModel d' z) ∈ K_avoid at hmem
    rwa [← hv, ← hu]
  have hRaw_dom : E_raw.F '' cdx25B_annulus ⊆
      F_end '' (swarmParTorusOpenDom ∩ {y : Euc4 | ‖torusThickInvV y‖ ≤ 1 + d'}) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, _, hu⟩ := cdx25B_exit_annulus_param hd'0 hd'_16 z hz
    have hr := cdxUltra25_wideExitRawFramed_radial_project hd'0.le hd'_16 u
    refine ⟨cdxUltra25_wideExitRawFramed d' u, ⟨hr.1, ?_⟩, congrArg F_end hu.symm⟩
    change ‖torusThickInvV (cdxUltra25_wideExitRawFramed d' u)‖ ≤ 1 + d'
    rw [hr.2.1]; nlinarith [u.1.2.2]
  refine ⟨d', hd'0, le_min hd'_16 hd'_cap, fun {σ'} hσ'0 hσ'1 => ?_⟩
  obtain ⟨E_exit', hEsub, hEopen, hEout, hEin⟩ :=
    cdxUltra25_relative_regularMeridianThin E_raw hσ'0 hσ'1
  refine ⟨E_exit', ?_, fun q => (hEout q).trans (hOut q),
    hEsub.trans hRaw_dom, hRaw_K.mono_left hEsub,
    (hOpen0.mono_left hSub0Open).mono_left hEopen,
    (hExact0.mono_left hSub0).mono_left hEsub,
    (hSph0.mono_left hSub0).mono_left hEsub,
    (hSmall0.mono hSub0).mono hEsub⟩
  intro q
  have hq_norm : ‖σ' • q.1.2.1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hσ'0.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ'1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  let q' : attachingRegion :=
    ⟨(q.1.1, ⟨σ' • q.1.2.1, mem_closedBall_zero_iff.mpr hq_norm⟩), q.2⟩
  have hEq := (hEin q).trans (hIn q')
  simpa [cdxUltra25_wideExitRawFramed, q'] using hEq

end Pointwise

#print axioms cdx25B2_strict_radial_exit_base_annulus
#print axioms cdx25B2_thinned_sphereClear_exit

end Poincare4DModern.Core
