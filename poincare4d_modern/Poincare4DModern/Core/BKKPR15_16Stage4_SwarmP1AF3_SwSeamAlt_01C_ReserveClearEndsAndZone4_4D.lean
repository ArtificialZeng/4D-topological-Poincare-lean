import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_34_DualSphereClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_40_NativeSeamBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_45_FarTorusBodyClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49A_JointReservedPlanAndGN4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_84_FullBaseExitFace4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_89_WideBudgetedNativeExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_92_SphereClearDescentEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_02_SeamAndSweepObstacle4D

/-!
# Slot 3 Orthogonal Seam Route — Module 01C: Reserve-Clear Sphere/Base Exit, Narrow Exit, & Zone-4 Arc Margin
(`BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_01C_ReserveClearEndsAndZone4_4D`)

Strictly compiled `.olean` imports only. Exports:
1. `swSeamAlt_reserveClear_sphere_and_box`: builds `Sph_plus` avoiding `(⋃ y, bodyEnv) ∪ Z_cor`,
   native chart `U_nat`, and seam product box `D_box` avoiding `cdx25B2_seamFixedObs ∪ Z_cor`.
2. `swSeamAlt_reserveClear_baseExit_of_sphere`: given `(Sph_plus, U_nat, T_max, budget)` builds
   `Sph_plus'` + regular base-exit annulus `A` avoiding `Z_cor` with `closedBall a_exit δ_out ⊆ ball (a + t_src • z) (t_src / 5)`.
3. `swSeamAlt_reserveClear_narrowExit`: given any closed `Z_exit_avoid` disjoint from `⋃ y, bodyEnv`,
   builds `(d, σ, E)` avoiding `Z_exit_avoid` and satisfying all `SwSeamAlt_02` top-adapter bounds
   (`hAng`, `hPhi`, `hCos`).
4. `swSeamAlt_arc4_clear_margin`: compactness margin `e_arc > 0` keeping the entire Zone-4 torus tube
   `2 ≤ α ≤ α_seam + δ`, `|ψ| ≤ 2 * δ`, `1 + e/2 ≤ ‖v‖ ≤ 1 + e` inside `V.V_inj t` and `Room_t`,
   disjoint from `⋃ y, bodyEnv`, all non-base `fixedShellObs`, `Sph'`, `A`, `E`, AND (on `α ≤ α_seam - δ_z4`)
   disjoint from `S1.B.swarmRetainedBase S1.ρ t.1`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ReserveClearEndpoints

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

/-- Builds a `Z_cor`-avoiding punctured dual sphere `Sph_plus`, its injective native chart `U_nat`,
and a seam product box `D_box` avoiding `cdx25B2_seamFixedObs ∪ Z_cor` inside `Room_t`. -/
theorem swSeamAlt_reserveClear_sphere_and_box
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {Z_cor : Set M} (hZcor_cl : IsClosed Z_cor)
    (hZcor_ret : ∀ l : Qv.Q.S.κ, Disjoint Z_cor (S1.B.swarmRetainedBase S1.ρ l))
    (hZcor_ex : ∀ m : Qv.Q.S.κ, Disjoint Z_cor (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    {Room_t : Set M} (hRoom_open : IsOpen Room_t)
    (hRoom_sub : let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
      (S1.T t.1).stage.toThickened.thickening ⊆ Room_t) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z.1
    let Z_plus := (⋃ y, (B.branch y).bodyEnv) ∪ Z_cor
    ∃ (Sph_plus : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_plus t.1)
      (U_nat : Set Euc4) (d_box : ℝ),
      IsOpen U_nat ∧
      cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + 2 * Sph_plus.ε_punc) ⊆ U_nat ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base t.1).F (S1.ρ t.1)) U_nat ∧
      (∀ p ∈ U_nat, Bijective (fderiv ℝ
        (chartAt Euc4 ((S1.B.base t.1).F (S1.ρ t.1) p) ∘ (S1.B.base t.1).F (S1.ρ t.1)) p)) ∧
      InjOn ((S1.B.base t.1).F (S1.ρ t.1)) U_nat ∧
      0 < d_box ∧
      childBAnnProdBox a d_box (1 + d_box) ⊆ U_nat ∧
      (S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox a d_box (1 + d_box) ⊆ Room_t ∧
      Disjoint ((S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox a d_box (1 + d_box))
        (cdx25B2_seamFixedObs B t.1 (cdx25B2_sphereV2_mono_body subset_union_left Sph_plus) ∪ Z_cor) := by
  intro t z a Z_plus
  obtain ⟨own, hOwn⟩ := hClear.2.2.2
  have hNS (m l : Qv.Q.S.κ) (hml : m ≠ l) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m l hml
  have hBodyExact (m : Qv.Q.S.κ) : Disjoint (⋃ y, (B.branch y).bodyEnv)
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    disjoint_iUnion_left.mpr fun y => ((B.branch y).hBody_clear_MA1_exact m).mono_right subset_union_right
  obtain ⟨Sph_plus⟩ := cdx25B2_dualSpherePieceV2 η_fill Qv hLift hFull outCaps own S1 hOwn hNS sep Z_plus
    (B.hBody_union_cl.union hZcor_cl)
    (fun m => Disjoint.union_left (hBodyExact m) (hZcor_ex m))
    (fun l => Disjoint.union_left (cdx25B_wide_body_clear_retained B l) (hZcor_ret l)) t.1
  obtain ⟨U_nat, hU_open, hU_sub, hU_cd, hU_bij, hU_inj⟩ := cdx25B_native_chart_of_sphere Sph_plus
  have hRet : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U_nat :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_plus.hε_pos])))).trans hU_sub
  let Sph := cdx25B2_sphereV2_mono_body subset_union_left Sph_plus
  let F := (S1.B.base t.1).F (S1.ρ t.1)
  let Z_box := cdx25B2_seamFixedObs B t.1 Sph ∪ Z_cor
  let V_box := U_nat ∩ F ⁻¹' (Room_t ∩ Z_boxᶜ)
  have hVbox_open : IsOpen V_box := hU_cd.continuousOn.isOpen_inter_preimage hU_open
    (hRoom_open.inter ((cdx25B2_seamFixedObs_closed B t.1 Sph hFull).union hZcor_cl).isOpen_compl)
  have hDisc_sub : euc2ProdToEuc4 '' ({a} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ V_box := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    change u = a at hu; subst u
    have hmem := cdx25B_native_seam_retProduct (S1 := S1) t.1 t.2.1 z (mem_closedBall_zero_iff.mp hv)
    rcases hmem with ⟨⟨_, _⟩, ⟨⟨ha1, haRet⟩, _⟩, hEq⟩
    have hFeq : euc2ProdToEuc4 (a, v) ∈ cdx25B_nativeRetProduct (S1 := S1) t.1 1 :=
      cdx25B_native_seam_retProduct (S1 := S1) t.1 t.2.1 z (mem_closedBall_zero_iff.mp hv)
    have hFret : F (euc2ProdToEuc4 (a, v)) ∈ S1.B.swarmRetainedBase S1.ρ t.1 := by
      rcases hFeq with ⟨⟨u', v'⟩, ⟨⟨hu1, huRet⟩, hv'⟩, hEq'⟩
      let p : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu1⟩, ⟨v', hv'⟩)
      exact ⟨handleToEuc4 p, ⟨p, huRet, rfl⟩, congrArg F hEq'⟩
    refine ⟨hRet hFeq, hRoom_sub (S1.stage1_thickening_eq t.1 ▸ Or.inl hFret), ?_⟩
    rintro (h1 | h2)
    · exact cdx25B2_native_seam_disk_clear B t.1 Sph probe hClear t.2.1 z v
        (mem_closedBall_zero_iff.mp hv) h1
    · exact Set.disjoint_left.mp (hZcor_ret t.1) h2 hFret
  obtain ⟨d_box, hdbox0, hDbox⟩ := cdx25B2_prod_box_subset_open a hVbox_open hDisc_sub
  refine ⟨Sph_plus, U_nat, d_box, hU_open, hU_sub, hU_cd, hU_bij, hU_inj, hdbox0,
    hDbox.trans inter_subset_left, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact (hDbox hp).2.1
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hZ; exact (hDbox hp).2.2 hZ

/-- Given `(Sph_plus, U_nat)` on `Z_plus := (⋃ y, bodyEnv) ∪ Z_cor` and ANY `(T_max, budget)`,
constructs the `Z_cor`-avoiding budgeted regular base exit `A` with `closedBall a_exit δ_out ⊆ ball (a + t_src • z) (t_src / 5)`. -/
theorem swSeamAlt_reserveClear_baseExit_of_sphere
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {Z_cor : Set M} (hZcor_cl : IsClosed Z_cor)
    (hZcor_ret : Disjoint Z_cor (S1.B.swarmRetainedBase S1.ρ
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1))
    (Sph_plus : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      ((⋃ y, (B.branch y).bodyEnv) ∪ Z_cor)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    {Room_t : Set M} (hRoom_open : IsOpen Room_t)
    (hRoom_sub : let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
      (S1.T t.1).stage.toThickened.thickening ⊆ Room_t)
    (hRoom_small : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room_t)
    {U_nat : Set Euc4} (hU_open : IsOpen U_nat)
    (hU_sub : cdx25B_nativeRetProduct (S1 := S1)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1
      (1 + 2 * Sph_plus.ε_punc) ⊆ U_nat)
    (hU_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)) U_nat)
    (hU_bij : let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
      ∀ p ∈ U_nat, Bijective (fderiv ℝ
        (chartAt Euc4 ((S1.B.base t.1).F (S1.ρ t.1) p) ∘ (S1.B.base t.1).F (S1.ρ t.1)) p))
    {T_max : ℝ} (hTmax0 : 0 < T_max)
    (budget : ℝ → ℝ) (hBudget : ∀ s > 0, 0 < budget s) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z.1
    let Z_plus := (⋃ y, (B.branch y).bodyEnv) ∪ Z_cor
    ∃ (Sph_plus' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_plus t.1)
      (t_src : ℝ) (a_exit : Euc 2) (δ_out R_out : ℝ) (A : Cdx25B2RegularAnnulus M),
      Sph_plus'.ε_punc = Sph_plus.ε_punc ∧
      Set.range Sph_plus'.D_sph.disc.framing ⊆ Set.range Sph_plus.D_sph.disc.framing ∧
      0 < t_src ∧ t_src < T_max ∧ 0 < δ_out ∧ 1 < R_out ∧ R_out < 1 + budget t_src ∧
      Metric.closedBall a_exit δ_out ⊆ Metric.ball (a + t_src • z.1) (t_src / 5) ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph_plus'.b_punc.map q) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1))) ∧
      A.F '' cdx25B_openAnnulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
        (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
        (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
      Disjoint (A.F '' cdx25B_annulus) Z_cor ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph_plus'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) := by
  intro t z a Z_plus
  obtain ⟨own, hOwn⟩ := hClear.2.2.2
  have hNS (m : Qv.Q.S.κ) (hm : m ≠ t.1) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ t.1) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m t.1 hm
  have hRet : S1.B.swarmRetainedBase S1.ρ t.1 ⊆ Room_t :=
    (show S1.B.swarmRetainedBase S1.ρ t.1 ⊆ (S1.T t.1).stage.toThickened.thickening from
      by rw [S1.stage1_thickening_eq]; exact subset_union_left).trans hRoom_sub
  have hSeg : Cdx25BCarrierBudgetedBaseSegment Z_plus t.1 Sph_plus t.2.1 z T_max Room_t budget :=
    cdx25B_carrier_base_annulus_radius_budget Z_plus t.1 Sph_plus
      (B.hBody_union_cl.union hZcor_cl)
      (Disjoint.union_right (cdx25B_wide_body_clear_retained B t.1).symm hZcor_ret.symm)
      hFull own hOwn hNS t.2.1 z hTmax0 budget hBudget
      (cdx25B_carrierLocalAndCollar_closed S1 t.1)
      (cdx25B_straight_carrier_patch_clear Sph_plus.toS31CSub25PuncturedDualSphere)
      hRoom_open hRet hRoom_small
  obtain ⟨Sph_plus', _, _, hε, hRange, A_tr, hAtr, hBound, hHsnd, hHfix, hNative⟩ :=
    cdx25B_carrier_turn_ready_budgeted_native Z_plus t.1 Sph_plus t.2.1 z T_max Room_t budget hSeg
  have hU_small : cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + Sph_plus'.ε_punc) ⊆ U_nat := by
    rw [hε]
    exact (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_plus.hε_pos])))).trans hU_sub
  have ht0 : 0 < A_tr.t := hAtr.2.1
  have ht_lt : A_tr.t < T_max := hAtr.2.2.1
  obtain ⟨a_exit, δ_raw, R_out, C, E_turn, hδraw, hRout1, hRout_lt, hPos,
    hC_above, hE_above, hE_closed, hCin, hSeam, hEout, hSep, hCW, hEW, hMeet,
    hCSphere, hESphere, hObs, hExt⟩ :=
    cdx25B_carrier_radial_exit_pieces_of_model cdx25B_exit_turn_model4D A_tr hAtr hHsnd hHfix hNative
      (show 0 < A_tr.t / 16 by positivity)
  -- Join `C` and `E_turn` while also avoiding `Z_cor`:
  let Zcar := cdxUltra25_directChildCarrierObs B x
  let Kex := stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Sq := Set.range Sph_plus'.D_sph.disc.framing
  have hKex_cl : IsClosed Kex := by
    apply Qv.Q.S.isClosed_obstacleW.union
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hSq_cl : IsClosed Sq := (isCompact_range Sph_plus'.D_sph.disc.framing.continuous).isClosed
  have hCE_Zcor : Disjoint ((C.F '' cdx25B_annulus) ∪ (E_turn.F '' cdx25B_annulus)) Z_cor :=
    hObs.mono_right (subset_union_right.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  have hCE_Car : Disjoint ((C.F '' cdx25B_annulus) ∪ (E_turn.F '' cdx25B_annulus)) Zcar := by
    unfold Zcar cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (hObs.mono_right (subset_union_left.trans (subset_union_right.trans (subset_union_left.trans subset_union_left))))
      (hObs.mono_right (subset_union_right.trans subset_union_left))) (hExt.mono_right subset_union_left))
      (hExt.mono_right fun _ hp => Or.inr (mem_iUnion.mpr ⟨x.1, Set.image_subset_range _ _ hp⟩)))
      (hExt.mono_right fun _ hp => by obtain ⟨l, hl⟩ := mem_iUnion.mp hp; exact Or.inr (mem_iUnion.mpr ⟨l.1, hl⟩))
  have hCE_Ex : Disjoint ((C.F '' cdx25B_annulus) ∪ (E_turn.F '' cdx25B_annulus)) Kex :=
    Disjoint.union_right (hObs.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (hObs.mono_right subset_union_right)
  let Hi := (S1.B.base t.1).F (S1.ρ t.1) '' (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖})
  have hHi_open : IsOpen Hi :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU_open hU_cd hU_bij
      (hU_open.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)) inter_subset_left
  let V_j := (Room_t ∩ (((Zcar ∪ Kex) ∪ Sq) ∪ Z_cor)ᶜ) ∩ Hi
  have hVj_open : IsOpen V_j :=
    (hRoom_open.inter ((((cdxUltra25_directChildCarrierObs_isClosed B x).union hKex_cl).union hSq_cl).union hZcor_cl).isOpen_compl).inter hHi_open
  have hVj_clear : Disjoint V_j (((Zcar ∪ Kex) ∪ Sq) ∪ Z_cor) := Set.disjoint_left.mpr fun _ hp => hp.1.2
  have hC_above' : C.F '' cdx25B_annulus ⊆ Hi :=
    hC_above.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl))
  have hE_above' : E_turn.F '' cdx25B_openAnnulus ⊆ Hi :=
    hE_above.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl))
  have hE_closed' : E_turn.F '' cdx25B_annulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) '' (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) :=
    hE_closed.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl))
  have hSeamV (q : attachingRegion) : E_turn.F (handleToEuc4 q.1) ∈ V_j := by
    have he : E_turn.F (handleToEuc4 q.1) ∈ E_turn.F '' cdx25B_annulus :=
      ⟨_, by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q, rfl⟩
    refine ⟨⟨hEW he, ?_⟩, hC_above' ⟨_, cdx25B2_param_mem (by norm_num) le_rfl q, hSeam q⟩⟩
    rintro (((hz | hk) | hs) | hc)
    · exact Set.disjoint_left.mp hCE_Car (Or.inr he) hz
    · exact Set.disjoint_left.mp hCE_Ex (Or.inr he) hk
    · exact Set.disjoint_left.mp hESphere he hs
    · exact Set.disjoint_left.mp hCE_Zcor (Or.inr he) hc
  obtain ⟨A_raw, hAin, hAout, hAsub, hAopen⟩ := cdx25B2_join_annuli C E_turn hVj_open hSeam hSep hSeamV
  have hAW : A_raw.F '' cdx25B_annulus ⊆ Room_t ∪ (Qv.Q.cornerChart t.1).chart.imgBall :=
    hAsub.trans (union_subset (union_subset hCW ((inter_subset_left.trans inter_subset_left).trans subset_union_left))
      (hEW.trans subset_union_left))
  have split {S : Set M} (h₁ : Disjoint ((C.F '' cdx25B_annulus) ∪ (E_turn.F '' cdx25B_annulus)) S)
      (h₂ : Disjoint V_j S) : Disjoint (A_raw.F '' cdx25B_annulus) S :=
    (Disjoint.union_left (Disjoint.union_left (h₁.mono_left subset_union_left) h₂)
      (h₁.mono_left subset_union_right)).mono_left hAsub
  let Lo := (S1.B.base t.1).F (S1.ρ t.1) '' (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖})
  have hHiLo : Hi ⊆ Lo := Set.image_mono fun _ hp => ⟨hp.1, show R_out ≤ _ from le_of_lt hp.2⟩
  have hAraw_open : A_raw.F '' cdx25B_openAnnulus ⊆ Hi :=
    hAopen.trans (union_subset (union_subset hC_above' inter_subset_right) hE_above')
  have hAraw_closed : A_raw.F '' cdx25B_annulus ⊆ Lo :=
    hAsub.trans (union_subset (union_subset (hC_above'.trans hHiLo) (inter_subset_right.trans hHiLo)) hE_closed')
  have hAraw_small : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A_raw.F '' cdx25B_annulus) :=
    (cdx25B_two_native_segments_small η_fill hRoom_small (s31c_sub25_cball_props Qv sep t.1).1 hMeet).mono hAW
  -- Shrink the exit face into `ball (a + A_tr.t • z.1) (A_tr.t / 5)`:
  let b := a + A_tr.t • z.1
  have hb : b = (S1.C t.1).u t.2.1 + ((S1.δ t.1).1 t.2.1 + A_tr.t) • z.1 := by dsimp [b, a]; rw [add_smul]; abel
  have hPos' : dist a_exit b < (A_tr.t / 5) / 2 := by rw [hb]; linarith
  obtain ⟨δ_out, A, hδout0, _, _, hcl, hop, hA_in, hA_out, hFace⟩ :=
    cdx25B_full_base_exit_face_in_ball A_raw ((S1.B.base t.1).F (S1.ρ t.1)) a_exit b
      hδraw (show 0 < A_tr.t / 5 by positivity) hPos' (fun q => (hAout q).trans (hEout q))
  have hFaceBall : Metric.closedBall a_exit δ_out ⊆ Metric.ball (a + A_tr.t • z.1) (A_tr.t / 5) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    let w : Euc 2 := δ_out⁻¹ • (u - a_exit)
    have hw : ‖w‖ ≤ 1 := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδout0.le)]
      exact (inv_mul_le_iff₀ hδout0).mpr (by simpa using hu)
    have hu_eq : u = a_exit + δ_out • w := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hδout0.ne', one_smul, add_sub_cancel]
    rw [hu_eq]; exact hFace w hw
  have hRout_bd : R_out < 1 + budget A_tr.t := by
    have he0 : 0 < A_tr.e_band := hAtr.2.2.2.2.1
    linarith
  refine ⟨Sph_plus', A_tr.t, a_exit, δ_out, R_out, A, hε, hRange, ht0, ht_lt, hδout0, hRout1, hRout_bd,
    hFaceBall, fun q => (hA_in q).trans ((hAin q).trans (hCin q)), hA_out,
    hop.trans hAraw_open, hcl.trans hAraw_closed,
    (split hCE_Zcor (hVj_clear.mono_right subset_union_right)).mono_left hcl,
    (split hCE_Car (hVj_clear.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))).mono_left hcl,
    (split hCE_Ex (hVj_clear.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)))).mono_left hcl,
    (split (hCSphere.union_left (hESphere.mono_right (Set.image_subset_range _ _)))
      (hVj_clear.mono_right ((Set.image_subset_range _ _).trans (subset_union_right.trans subset_union_left)))).mono_left hcl,
    hAraw_small.mono hcl⟩

/-- Builds a narrowed regular departure `E` avoiding ANY closed `Z_exit_avoid` disjoint from
`⋃ y, (B.branch y).bodyEnv` (e.g., `Set.range Sph'.D_sph.disc.framing ∪ A '' ann ∪ F_base '' D_box`),
and simultaneously satisfying ALL `SwSeamAlt_02` top-adapter bounds (`hAng, hPhi, hCos`). -/
theorem swSeamAlt_reserveClear_narrowExit
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    {Z_exit_avoid : Set M} (hZ_cl : IsClosed Z_exit_avoid)
    (hZ_body : Disjoint Z_exit_avoid (⋃ y, (B.branch y).bodyEnv))
    {δ_desc : ℝ} (hδdesc0 : 0 < δ_desc) :
    let p : S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv j⟩
    ∃ (d σ : ℝ) (E : Cdx25B2RegularAnnulus M),
      0 < d ∧ d ≤ 1 / 16 ∧ 0 < σ ∧ σ ≤ 1 ∧
      W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc ∧
      σ / 8 < δ_desc ∧
      (σ / 8) ^ 2 / 2 < d / 16 ∧
      (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((B.branch x).bB j).map q) ∧
      (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
        cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
          (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
            q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      Disjoint (E.F '' cdx25B_annulus) Z_exit_avoid ∧
      E.F '' cdx25B_annulus ⊆
        (cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1 ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ∧
      Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (E.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus) := by
  intro p
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  obtain ⟨d₀, hd0, hd0_16, hOpen0, hExact0, hSph0, hSmall0⟩ := cdx25B_wide_exit_clear_sphere B x j Sph
  have hSeam (q : attachingRegion) : F (torusBasisBMap q) = ((B.branch x).bB j).map q := by
    rw [(B.branch x).hbB_eq j q]
    exact ((GN.glued p).hbasisB_eq (B.branch x).hρx0
      (((B.branch x).hρx_le j).trans (GN.hρcap_le_max p)) q).symm
  have hSeamBody : Set.range (F ∘ torusBasisBMap) ⊆ ⋃ y, (B.branch y).bodyEnv := by
    rintro _ ⟨q, rfl⟩
    change F (torusBasisBMap q) ∈ _
    rw [hSeam q]
    refine mem_iUnion.mpr ⟨x, ?_⟩
    rw [(B.branch x).hBody_eq, (B.branch x).hbB_eq j q]
    exact Or.inr (mem_iUnion.mpr ⟨j, _, s2bCollarOutPt_mem_model true q, rfl⟩)
  obtain ⟨e, he0, _, hAvoid⟩ := cdxUltra25_wide_framed_exit_shrink_closed F
    (W.regular p (GN.glued p).sgnV1).1.continuousOn Z_exit_avoid hZ_cl (hZ_body.symm.mono_left hSeamBody)
  let d := min d₀ e
  have hd : 0 < d := lt_min hd0 he0
  have hd16 : d ≤ 1 / 16 := (min_le_left _ _).trans hd0_16
  obtain ⟨hMono, hMonoOpen⟩ := cdx25B_exit_image_mono hd0 hd0_16 hd (min_le_left _ _)
  have hSub : (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ⊆
      (F ∘ cdxUltra25_meridianExitAnnulusModel d₀) '' cdx25B_annulus := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, heq⟩ := hMono ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F heq⟩
  have hSubOpen : (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_openAnnulus ⊆
      (F ∘ cdxUltra25_meridianExitAnnulusModel d₀) '' cdx25B_openAnnulus := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, heq⟩ := hMonoOpen ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F heq⟩
  have hDisjZ : Disjoint ((F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus) Z_exit_avoid := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ h
    obtain ⟨u, _, hu⟩ := cdx25B_exit_annulus_param hd hd16 z hz
    obtain ⟨v, _, hv⟩ := cdxUltra25_direct_exit_rescale he0 hd (min_le_right _ _) u
    exact hAvoid v (by change F (cdxUltra25_meridianExitAnnulusModel d z) ∈ Z_exit_avoid at h; rwa [← hv, ← hu])
  obtain ⟨hU, hSubU, hcd, hbij, hinj, hOut, hIn, _, _, _, _⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd hd16
  let E_raw : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU, hSub := hSubU, hcd := hcd, hbij := hbij, hinj := hinj.mono hSubU }
  have hεt1_pos : 0 < W.old.ε_t1 p := (W.old.hp_params p).hεt1_pos
  have hεt1_le : W.old.ε_t1 p ≤ 1 / 4 := by linarith [(W.old.hp_params p).hεt1_le, (W.old.hp_params p).hεs_le]
  let σ := min (1 : ℝ) (min (4 * δ_desc) (d / 4))
  have hσ0 : 0 < σ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσ_desc : σ ≤ 4 * δ_desc := (min_le_right _ _).trans (min_le_left _ _)
  have hσ_d : σ ≤ d / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨E, hFullE, hOpenE, hOuterE, hInnerE⟩ := cdxUltra25_relative_regularMeridianThin E_raw hσ0 hσ1
  have hInnerEq (q : attachingRegion) : E.F (handleToEuc4 q.1) =
      F (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
        q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)) := by
    let q' : attachingRegion := ⟨(q.1.1, ⟨σ • q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hσ0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ1).trans (mem_closedBall_zero_iff.mp q.1.2.2))⟩), q.2⟩
    rw [hInnerE]; change E_raw.F (handleToEuc4 q'.1) = _; change (F ∘ cdxUltra25_meridianExitAnnulusModel d) (handleToEuc4 q'.1) = _
    rw [hIn q']; apply congrArg F
    unfold cdxUltra25_wideExitRawFramed; dsimp only [q']
    rw [show ((1 : unitInterval) : ℝ) * d = d by change (1 : ℝ) * d = d; ring]
  refine ⟨d, σ, E, hd, hd16, hσ0, hσ1, ?_, by linarith, ?_,
    fun q => (hOuterE q).trans (hOut q), hInnerEq,
    hDisjZ.mono_left hFullE,
    hFullE,
    (hOpen0.mono_left hSubOpen).mono_left hOpenE,
    (hExact0.mono_left hSub).mono_left hFullE,
    (hSph0.mono_left hSub).mono_left hFullE,
    (hSmall0.mono hSub).mono hFullE⟩
  · have h1 : W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) ≤ 1 := by nlinarith
    have h2 : W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) * (σ / 8) ≤ 1 * (σ / 8) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  · have h1 : σ / 8 ≤ d / 32 := by linarith
    have h2 : (σ / 8) ^ 2 ≤ (d / 32) ^ 2 := by nlinarith
    nlinarith

/-- Compactness margin `e_arc > 0` for the Zone-4 torus tube `[2, α_seam + δ] × [-2 δ, 2 δ] × [1 + e/2, 1 + e]`:
clears `⋃ y, bodyEnv`, all non-base `fixedShellObs`, `Sph'`, `A`, `E`, stays in `V.V_inj t` and `Room_t`,
AND on `[2, α_seam - δ_z4]` also clears `S1.B.swarmRetainedBase S1.ρ t.1`. -/
theorem swSeamAlt_arc4_clear_margin
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hS1_clear : P1AStage4Stage1Clear ε Z_extra S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    (A E : Cdx25B2RegularAnnulus M)
    (hACar : Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x))
    (hEOpen : Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x))
    (hEOut : ∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      ((B.branch x).bB j).map q)
    {Room_t : Set M} (hRoom_open : IsOpen Room_t)
    (hRoom_sub : let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
      (S1.T t.1).stage.toThickened.thickening ⊆ Room_t)
    (hArc_foot : cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha 0 0 1 ⊆
      cdxUltra25_lowDescentFoot s31cMerTubeSeamAngle)
    (hSin_gt : (1 / 8 : ℝ) < Real.sin s31cMerTubeSeamAngle)
    {δ_z4 : ℝ} (hδz4_0 : 0 < δ_z4) (hδz4_le : δ_z4 ≤ 1 / 4)
    (hFar_strictQ : ∀ α : ℝ, 2 ≤ α → α ≤ s31cMerTubeSeamAlpha - δ_z4 →
      (1 / 16 : ℝ) < ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D 0 torusBaseE0 - torusBaseE0‖ ^ 2) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    let Z_noBase : Set M :=
      (⋃ y, (B.branch y).bodyEnv) ∪
      v0Stage4Obs_noCapBdy Qv ∪
      (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) ∪
      (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
      (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) ∪
      s2bLocalFillGropeUnion S1 ∪
      (⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
      extra05E_crescentUnion Qv ∪
      Set.range Sph.D_sph.disc.framing ∪
      A.F '' cdx25B_annulus ∪
      E.F '' cdx25B_annulus
    ∃ e_arc : ℝ, 0 < e_arc ∧
      ∀ {e δ : ℝ}, 0 < e → e < e_arc → 0 < δ → δ < e_arc →
        ∀ {α ψ : ℝ} {v : Euc 2},
          2 ≤ α → α ≤ s31cMerTubeSeamAlpha + δ → |ψ| ≤ 2 * δ → 1 < ‖v‖ → ‖v‖ ≤ 1 + e →
          let z := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))
          z ∈ V.V_inj t ∧
          (S1.t t.1).torusMap t.2.1 z ∈ Room_t ∧
          (S1.t t.1).torusMap t.2.1 z ∉ Z_noBase ∧
          (α ≤ s31cMerTubeSeamAlpha - δ_z4 →
            (S1.t t.1).torusMap t.2.1 z ∉ S1.B.swarmRetainedBase S1.ρ t.1) := by
  intro t Z_noBase
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  -- Closedness of `Z_noBase`:
  have hZ_cl : IsClosed Z_noBase := by
    have h1 := v0Stage4Obs_noCapBdy_isClosed Qv hLift
    have h2 := ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l : {l : Qv.Q.S.κ // l ≠ t.1} => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
    have h3 := (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      fun l : {l : Qv.Q.S.κ // l ≠ t.1} => (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed
    have h4 : IsClosed (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun i =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t t.1).htor_cd i.1).continuousOn.mono ((S1.t t.1).htor_dom i.1))).isClosed
    exact ((((((((((B.hBody_union_cl.union h1).union h2).union h3).union h4).union
      (s2bLocalFillGropeUnion_isClosed S1)).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)).union
      (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed).union
      (cdx25B_regular_annulus_compact A).isClosed).union
      (cdx25B_regular_annulus_compact E).isClosed)
  -- Helper: compact Euclidean rectangle `K_rect hi := {q : Euc4 | 2 ≤ q 0 ≤ hi, q 1 = 0, ‖q.2‖ ≤ 1}`:
  let K_rect : ℝ → Set Euc4 := fun hi =>
    {q : Euc4 | 2 ≤ q 0 ∧ q 0 ≤ hi ∧ q 1 = 0 ∧ ‖euc4SndCLM q‖ ≤ 1}
  have hK_cpt (hi : ℝ) : IsCompact (K_rect hi) := by
    let mk : (ℝ × Euc 2) → Euc4 := fun p => euc2ProdToEuc4 (WithLp.toLp 2 ![p.1, 0], p.2)
    have hmk_cont : Continuous mk := by
      have h2 : Continuous (fun a : ℝ => (WithLp.toLp 2 ![a, (0 : ℝ)] : Euc 2)) := by
        have hEq : (fun a : ℝ => (WithLp.toLp 2 ![a, (0 : ℝ)] : Euc 2)) =
            fun a => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => 0) := by
          funext a; ext i; fin_cases i <;> rfl
        rw [hEq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_id
        · exact continuous_const
      exact euc2ProdToEuc4CLM.continuous.comp ((h2.comp continuous_fst).prodMk continuous_snd)
    have hEq : K_rect hi = mk '' (Icc 2 hi ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
      ext q; constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨(q 0, euc4SndCLM q), ⟨⟨h1, h2⟩, mem_closedBall_zero_iff.mpr h4⟩, ?_⟩
        ext i; fin_cases i <;> simp [mk, euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod, mkEuc2, h3]
      · rintro ⟨⟨a, v⟩, ⟨⟨h1, h2⟩, hv⟩, rfl⟩
        exact ⟨h1, h2, rfl, by simpa [mk, childBAnn_euc4Snd_mk] using mem_closedBall_zero_iff.mp hv⟩
    rw [hEq]; exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image hmk_cont
  -- Open pullbacks in `Euc4`:
  let U_arc : Set Euc4 := (s31cMerTubeChart4D false) ⁻¹'
    (V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1) ⁻¹' (Room_t ∩ Z_noBaseᶜ))
  have hUarc_open : IsOpen U_arc := by
    have h1 : IsOpen (V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1) ⁻¹' (Room_t ∩ Z_noBaseᶜ)) :=
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).isOpen_inter_preimage
        (V.hVinj_open t) (hRoom_open.inter hZ_cl.isOpen_compl)
    exact h1.preimage (s31cMerTubeChart4D_contDiff false).continuous
  have hKarc_sub : K_rect s31cMerTubeSeamAlpha ⊆ U_arc := by
    intro q ⟨h1, h2, h3, h4⟩
    have hbox : s31cMerTubeChart4D false q ∈ cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha 0 0 1 :=
      ⟨q, ⟨h1, h2, by rw [h3, abs_zero], norm_nonneg _, h4⟩, rfl⟩
    have hfoot := hArc_foot hbox
    have hmod : s31cMerTubeChart4D false q ∈ modelPuncturedTorus4D := hfoot.1
    have hxT : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false q) ∈
        (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := ⟨_, hmod, rfl⟩
    have hStage : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false q) ∈
        (S1.T t.1).stage.toThickened.thickening :=
      S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, hxT⟩)
    refine ⟨V.hMod_Vinj t hmod, hRoom_sub hStage, ?_⟩
    rintro ((((((((((hBody | hNo) | hForSt) | hForCol) | hOthTor) | hLoc) | hM1) | hCres) | hSph) | hA) | hE)
    · exact Set.disjoint_left.mp (cdx25B2_far_torus_foot_clear_body B t.1 t.2.1 hSin_gt) ⟨_, hfoot, rfl⟩ hBody
    · rcases hNo with (hW | hCol) | hNS
      · exact Set.disjoint_left.mp ((S1.t t.1).htor_K t.2.1) hxT hW
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
        by_cases he : l = t.1
        · subst l; exact Set.disjoint_left.mp (S1.torus_own_collar t.1 t.2.1) hxT hl
        · exact Set.disjoint_left.mp (S1.torus_foreign_collar t.1 l (Ne.symm he) t.2.1) hxT (Set.image_subset_range _ _ hl)
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hNS
        exact Set.disjoint_left.mp (hS1_clear.2.1 l t.1 t.2.1) hxT hl
    · obtain ⟨⟨l, hl⟩, hL⟩ := mem_iUnion.mp hForSt
      exact Set.disjoint_left.mp (S1.stage1_pw hl.symm) hStage hL
    · obtain ⟨⟨l, hl⟩, hL⟩ := mem_iUnion.mp hForCol
      exact Set.disjoint_left.mp (S1.torus_foreign_collar t.1 l hl.symm t.2.1) hxT hL
    · obtain ⟨⟨i, hi⟩, hI⟩ := mem_iUnion.mp hOthTor
      exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hi.symm) hxT hI
    · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 t.2.2) hxT hLoc
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hM1
      exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m t.1 t.2.1) hxT hm
    · exact Set.disjoint_left.mp
        (s2b_stage1ParTorus_clear_crescent Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hCr hS1_clear t.2.2)
        hxT hCres
    · exact Set.disjoint_left.mp (Sph.hFraming_disj_stage1 t.1) hSph hStage
    · exact Set.disjoint_left.mp hACar hA
        (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t.1, hStage⟩)))))
    · rcases hE with ⟨zE, hzE, hEqE⟩
      by_cases hlt : ‖(euc4ToEuc2Prod zE).1‖ < 3 / 2
      · exact Set.disjoint_left.mp hEOpen ⟨zE, ⟨hzE.1, hlt, hzE.2.2⟩, hEqE⟩
          (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t.1, hStage⟩)))))
      · have h32 : ‖(euc4ToEuc2Prod zE).1‖ = 3 / 2 := le_antisymm hzE.2.1 (le_of_not_gt hlt)
        let uE : Euc 2 := (2 / 3 : ℝ) • (euc4ToEuc2Prod zE).1
        have huE : ‖uE‖ = 1 := by
          dsimp only [uE]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), h32]; norm_num
        let qE : attachingRegion := ⟨(⟨uE, mem_closedBall_zero_iff.mpr huE.le⟩,
          ⟨(euc4ToEuc2Prod zE).2, mem_closedBall_zero_iff.mpr hzE.2.2⟩), mem_sphere_zero_iff_norm.mpr huE⟩
        have hzE_eq : zE = euc2ProdToEuc4 ((3 / 2 : ℝ) • qE.1.1.1, qE.1.2.1) := by
          have : (3 / 2 : ℝ) • uE = (euc4ToEuc2Prod zE).1 := by dsimp only [uE]; rw [smul_smul]; norm_num
          change zE = euc2ProdToEuc4 ((3 / 2 : ℝ) • uE, (euc4ToEuc2Prod zE).2)
          rw [this, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [hzE_eq, hEOut qE] at hEqE
        have hInBody : ((B.branch x).bB j).map qE ∈ ⋃ y, (B.branch y).bodyEnv := by
          refine mem_iUnion.mpr ⟨x, ?_⟩
          rw [(B.branch x).hBody_eq, (B.branch x).hbB_eq j qE]
          exact Or.inr (mem_iUnion.mpr ⟨j, _, s2bCollarOutPt_mem_model true qE, rfl⟩)
        exact Set.disjoint_left.mp (cdx25B2_far_torus_foot_clear_body B t.1 t.2.1 hSin_gt)
          ⟨_, hfoot, rfl⟩ (hEqE ▸ hInBody)
  obtain ⟨r₁, hr1_0, hr1_sub⟩ := (hK_cpt s31cMerTubeSeamAlpha).exists_thickening_subset_open hUarc_open hKarc_sub
  -- Open pullback for `S1.B.swarmRetainedBase S1.ρ t.1` on `K_rect (α_seam - δ_z4)`:
  let U_far : Set Euc4 := (s31cMerTubeChart4D false) ⁻¹'
    (V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1) ⁻¹' (S1.B.swarmRetainedBase S1.ρ t.1)ᶜ)
  have hUfar_open : IsOpen U_far :=
    ((((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).isOpen_inter_preimage
      (V.hVinj_open t) (s2b_isCompact_swarmRetainedBase S1 t.1).isClosed.isOpen_compl).preimage
      (s31cMerTubeChart4D_contDiff false).continuous
  have hKfar_sub : K_rect (s31cMerTubeSeamAlpha - δ_z4) ⊆ U_far := by
    intro q ⟨h1, h2, h3, h4⟩
    have hbox : s31cMerTubeChart4D false q ∈ cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha 0 0 1 :=
      ⟨q, ⟨h1, by linarith, by rw [h3, abs_zero], norm_nonneg _, h4⟩, rfl⟩
    have hmod : s31cMerTubeChart4D false q ∈ modelPuncturedTorus4D := (hArc_foot hbox).1
    refine ⟨V.hMod_Vinj t hmod, ?_⟩
    have hq_eq : q = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, 0], euc4SndCLM q) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod, mkEuc2, h3]
    change (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false q) ∉ S1.B.swarmRetainedBase S1.ρ t.1
    rw [hq_eq, s31cMerTubeChart4D_apply]
    simp only [s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte]
    let Θ : BoundaryS1 := ⟨rotAngle2D (q 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let Φ : BoundaryS1 := ⟨rotAngle2D 0 torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact cdx24_torus_strictQ_disj_retainedBase Qv hLift S1 t.1 t.2.1 (θ := Θ) (φ := Φ)
      (hFar_strictQ (q 0) h1 h2) ⟨euc4SndCLM q, mem_closedBall_zero_iff.mpr h4⟩
  obtain ⟨r₂, hr2_0, hr2_sub⟩ :=
    (hK_cpt (s31cMerTubeSeamAlpha - δ_z4)).exists_thickening_subset_open hUfar_open hKfar_sub
  let e_arc := min (r₁ / 8) (r₂ / 8)
  have hearc0 : 0 < e_arc := lt_min (by positivity) (by positivity)
  refine ⟨e_arc, hearc0, fun {e δ} he0 he_lt hδ0 hδ_lt {α ψ v} hα2 hαhi hψ hv1 hv_hi => ?_⟩
  have hdist_pt : ∀ (hi : ℝ) (α₀ : ℝ), 2 ≤ α₀ → α₀ ≤ hi → |α - α₀| ≤ δ →
      euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v) ∈ Metric.thickening (4 * e_arc) (K_rect hi) := fun hi α₀ hα0_lo hα0_hi hα_d => by
    let v₀ : Euc 2 := ‖v‖⁻¹ • v
    have hv0 : ‖v₀‖ = 1 := by
      dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
    have hdv : ‖v - v₀‖ = ‖v‖ - 1 := by
      have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
    let q₀ := euc2ProdToEuc4 (WithLp.toLp 2 ![α₀, 0], v₀)
    have hq0_K : q₀ ∈ K_rect hi := ⟨hα0_lo, hα0_hi, rfl, by rw [childBAnn_euc4Snd_mk, hv0]⟩
    refine Metric.mem_thickening_iff.mpr ⟨q₀, hq0_K, ?_⟩
    rw [dist_eq_norm]
    have hsub := norm_euc2ProdToEuc4_sub_le (WithLp.toLp 2 ![α, ψ]) v (WithLp.toLp 2 ![α₀, 0]) v₀
    have hu_le : ‖(WithLp.toLp 2 ![α, ψ] : Euc 2) - WithLp.toLp 2 ![α₀, 0]‖ ≤ |α - α₀| + |ψ| := by
      have hsq : ‖(WithLp.toLp 2 ![α, ψ] : Euc 2) - WithLp.toLp 2 ![α₀, 0]‖ ^ 2 = (α - α₀) ^ 2 + ψ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [hsq, sq_abs (α - α₀), sq_abs ψ, abs_nonneg (α - α₀), abs_nonneg ψ,
        norm_nonneg ((WithLp.toLp 2 ![α, ψ] : Euc 2) - WithLp.toLp 2 ![α₀, 0])]
    linarith [hsub, hu_le, hdv]
  have h1 := hr1_sub (Metric.thickening_mono (show 4 * e_arc ≤ r₁ by have := min_le_left (r₁ / 8) (r₂ / 8); linarith) _
    (hdist_pt s31cMerTubeSeamAlpha (min α s31cMerTubeSeamAlpha)
      (le_min hα2 (by unfold s31cMerTubeSeamAlpha; linarith [Real.pi_gt_three, s31cMerTubeSeamAngle_bounds.2]))
      (min_le_right _ _)
      (abs_le.mpr ⟨by linarith [min_le_left α s31cMerTubeSeamAlpha], by
        by_cases h : α ≤ s31cMerTubeSeamAlpha
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right (le_of_not_ge h)]; linarith⟩)))
  refine ⟨h1.1, h1.2.1, h1.2.2, fun hα_far => ?_⟩
  have h2 := hr2_sub (Metric.thickening_mono (show 4 * e_arc ≤ r₂ by have := min_le_right (r₁ / 8) (r₂ / 8); linarith) _
    (hdist_pt (s31cMerTubeSeamAlpha - δ_z4) α hα2 hα_far (by rw [sub_self, abs_zero]; exact hδ0.le)))
  exact h2.2

end ReserveClearEndpoints

#print axioms swSeamAlt_reserveClear_sphere_and_box
#print axioms swSeamAlt_reserveClear_baseExit_of_sphere
#print axioms swSeamAlt_reserveClear_narrowExit
#print axioms swSeamAlt_arc4_clear_margin

end Poincare4DModern.Core
