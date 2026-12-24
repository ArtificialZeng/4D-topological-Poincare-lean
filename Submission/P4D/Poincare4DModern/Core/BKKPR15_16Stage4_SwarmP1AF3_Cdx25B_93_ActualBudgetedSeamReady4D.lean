import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_34_DualSphereClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_40_NativeSeamBox4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_84_FullBaseExitFace4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_79_ExitTurnModelLift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_89_WideBudgetedNativeExit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01B_ExitTurnModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous actual sphere, native seam transition, fixed-obstacle
product room, and budgeted regular base exit on one literal wide
puncture. All Euclidean transition constants are selected before
the actual source radius and full outgoing frame. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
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



def Cdx25BActualBudgetedSeamReady
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) (C : ℝ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    (A : Cdx25B2RegularAnnulus M) : Prop :=
  let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
  let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a := (S1.C t.1).u t.2.1+(S1.δ t.1).1 t.2.1 • z.1
  ∃ (U : Set Euc4) (Room : Set M) (d_box : ℝ) (Wtr : Set Euc4) (Ttr : Euc4 → Euc4)
    (Est : Cdx25B2SeamEstimateData Ttr Wtr (WithLp.toLp 2 ![s31cMerTubeSeamAlpha,0]) a)
    (src : ℝ) (a_exit : Euc 2) (δ_out R_out : ℝ),
      (IsOpen U) ∧
      (cdx25B_nativeRetProduct (S1 := S1) t.1 (1+2*Sph.ε_punc) ⊆ U) ∧
      (ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ ((S1.B.base t.1).F (S1.ρ t.1)) U) ∧
      (∀ p ∈ U, Function.Bijective (fderiv ℝ
    (chartAt Euc4 ((S1.B.base t.1).F (S1.ρ t.1) p) ∘ (S1.B.base t.1).F (S1.ρ t.1)) p)) ∧
      (InjOn ((S1.B.base t.1).F (S1.ρ t.1)) U) ∧
      (IsOpen Room) ∧
      ((S1.T t.1).stage.toThickened.thickening ⊆ Room) ∧
      (HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room) ∧
      (0 < d_box) ∧
      (childBAnnProdBox a d_box (1+d_box) ⊆ U) ∧
      ((S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox a d_box (1+d_box) ⊆ Room) ∧
      (Disjoint ((S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox a d_box (1+d_box))
    (cdx25B2_seamFixedObs B t.1 Sph)) ∧
      (IsOpen Wtr) ∧
      (s31cSeamDisc4D ⊆ Wtr) ∧
      (ContDiffOn ℝ ∞ Ttr Wtr) ∧
      (∀ p ∈ Wtr, Function.Bijective (fderiv ℝ Ttr p)) ∧
      (InjOn Ttr Wtr) ∧
      (∀ p ∈ Wtr, Ttr p ∈ U ∧
    (S1.B.base t.1).F (S1.ρ t.1) (Ttr p) = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false p)) ∧
      (0 < src) ∧
      (src < d_box/2) ∧
      (0 < δ_out) ∧
      (1 < R_out) ∧
      (R_out < 1+d_box/2) ∧
      (R_out < 1+Est.ε₀/2) ∧
      (R_out < 1+src/C) ∧
      (∀ w : Euc 2, ‖w‖ ≤ 1 → a_exit+δ_out • w ∈ Metric.ball (a+src • z.1) (src/4)) ∧
      (∀ q : attachingRegion,
    euc2ProdToEuc4 (a_exit+δ_out • q.1.2.1,R_out • q.1.1.1) ∈ childBAnnProdBox a d_box (1+d_box)) ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
    (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (a_exit+δ_out • q.1.2.1,R_out • q.1.1.1))) ∧
      (A.F '' cdx25B_openAnnulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
    (U ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖})) ∧
      (A.F '' cdx25B_annulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
    (U ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖})) ∧
      (A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart t.1).chart.imgBall) ∧
      (Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x)) ∧
      (Disjoint (A.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
    ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      (Disjoint (A.F '' cdx25B_annulus)
    (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) ∧
      (HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus))

set_option maxHeartbeats 1500000 in
theorem cdx25B_actual_budgeted_seam_ready
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) {C : ℝ} (hC : 0 < C) :
    ∃ Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1,
      ∃ A : Cdx25B2RegularAnnulus M, Cdx25BActualBudgetedSeamReady B x j C Sph A := by
  let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
  let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a := (S1.C t.1).u t.2.1+(S1.δ t.1).1 t.2.1 • z.1
  let F := (S1.B.base t.1).F (S1.ρ t.1)
  obtain ⟨Sph⟩ := cdx25B_wide_dualSphereV2_on_body cdx25B2_dualSpherePieceV2 B hFull probe hClear t.1
  obtain ⟨U,hU,hUsub,hUcd,hUbij,hUinj⟩ := cdx25B_native_chart_of_sphere Sph
  have hRet : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph.hε_pos])))).trans hUsub
  have hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T t.1).stage.toThickened.thickening :=
    fun a ha b hb => (S1.stage1_small_capSep t.1 a ha b hb).trans_le
      ((stage4CapSepRadius_le_target_A3 _ _).trans (stage4TargetRadius_lt_etaFill_A3 _ _).le)
  obtain ⟨Room,hRoom,hRoomSub,hRoomSmall⟩ := s2b_exists_open_nhd_controlDiam P.continuous_r
    (S1.T t.1).stage.toThickened.isCompact_thickening hSmall
  obtain ⟨dbox,hdbox,hBoxSub,hBoxRoom,hBoxClear⟩ :=
    cdx25B2_native_seam_clear_box B t.1 Sph hFull probe hClear t.2.1 z hU hRet hUcd hRoom hRoomSub
  obtain ⟨Wtr,Ttr,hW,hWsub,hTcd,hTbij,hTinj,hCompat,hSeam,hJac⟩ :=
    cdx25B_common_native_seam_chart t.1 t.2.1 false hU hRet
  obtain ⟨Est⟩ := cdx25B2_seam_estimate_data Ttr hW (WithLp.toLp 2 ![s31cMerTubeSeamAlpha,0]) a
    hWsub hTcd hTbij (fun v hv => hSeam v (mem_closedBall_zero_iff.mp hv))
  let bd (v : ℝ) := min (dbox/2) (min (Est.ε₀/2) (v/C))
  have hbd : ∀ v > 0, 0 < bd v :=
    fun v hv => lt_min (half_pos hdbox) (lt_min (half_pos Est.hε) (div_pos hv hC))
  obtain ⟨Sph',a_exit,δ,R,src,A,hsrc,hsrc_box,hRbd,hPos,hε,hRange,hARoom,hAbove,hClosed,_,_,hδ,hR,hRhi,hIn,hOut,
    hCar,hExact,hSphere,hASmall⟩ :=
    cdx25B_wide_budgeted_native_radial_exit B hFull probe hClear x j Sph z (half_pos hdbox) bd hbd
      (c := 1/8) (by norm_num) hRoom hRoomSub hRoomSmall hU hUsub hUcd hUbij
  let b := a+src • z.1
  have hb : b = (S1.C t.1).u t.2.1+((S1.δ t.1).1 t.2.1+src) • z.1 := by dsimp [b,a]; rw [add_smul]; abel
  have hPos' : dist a_exit b < (src/4)/2 := by rw [hb]; linarith
  obtain ⟨δ',A',hδ',_,_,hcl,hop,hAin,hAout,hFace⟩ := cdx25B_full_base_exit_face_in_ball A F a_exit b
    hδ (show 0 < src/4 by positivity) hPos' hOut
  have hRbox : R < 1+dbox/2 := hRbd.trans_le (by dsimp [bd]; linarith [min_le_left (dbox/2) (min (Est.ε₀/2) (src/C))])
  have hRε : R < 1+Est.ε₀/2 := hRbd.trans_le (by dsimp [bd]; linarith [min_le_left (Est.ε₀/2) (src/C), min_le_right (dbox/2) (min (Est.ε₀/2) (src/C))])
  have hRsrc : R < 1+src/C := hRbd.trans_le (by dsimp [bd]; linarith [min_le_right (Est.ε₀/2) (src/C), min_le_right (dbox/2) (min (Est.ε₀/2) (src/C))])
  have hFaceBox (q : attachingRegion) :
      euc2ProdToEuc4 (a_exit+δ' • q.1.2.1,R • q.1.1.1) ∈ childBAnnProdBox a dbox (1+dbox) := by
    have hdist : dist b a = src := by dsimp [b]; rw [dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg hsrc.le,norm_eq_one_of_boundaryS1 z,mul_one]
    have hq := Metric.mem_ball.mp (hFace q.1.2.1 (mem_closedBall_zero_iff.mp q.1.2.2))
    refine ⟨_,⟨mem_closedBall.mpr ?_,mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
    · linarith [dist_triangle (a_exit+δ' • q.1.2.1) b a]
    · rw [norm_smul,Real.norm_of_nonneg (by linarith),mem_sphere_zero_iff_norm.mp q.2,mul_one]
      linarith
  have hFixedSub : cdx25B2_seamFixedObs B t.1 Sph' ⊆ cdx25B2_seamFixedObs B t.1 Sph :=
    union_subset_union Subset.rfl hRange
  have hUsub' : cdx25B_nativeRetProduct (S1 := S1) t.1 (1+2*Sph'.ε_punc) ⊆ U := by
    rw [hε]
    exact hUsub
  refine ⟨Sph', A', ?_⟩
  exact ⟨U,Room,dbox,Wtr,Ttr,Est,src,a_exit,δ',R,hU,hUsub',
    hUcd,hUbij,hUinj,hRoom,hRoomSub,hRoomSmall,hdbox,hBoxSub,hBoxRoom,hBoxClear.mono_right hFixedSub,
    hW,hWsub,hTcd,hTbij,hTinj,hCompat,hsrc,hsrc_box,hδ',hR,hRbox,hRε,hRsrc,hFace,hFaceBox,
    fun q => (hAin q).trans (hIn q),hAout,hop.trans hAbove,hcl.trans hClosed,hcl.trans hARoom,
    hCar.mono_left hcl,hExact.mono_left hcl,hSphere.mono_left hcl,hASmall.mono hcl⟩

end Pointwise
#print axioms cdx25B_actual_budgeted_seam_ready
end Poincare4DModern.Core
