import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferThinLiteral4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveInput4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A joint construction, not a theorem for an already frozen arbitrary Stage-1.
Reserve a literal half-normal transverse donor before selecting the Stage-1
handoff. The donor body is among the extra closed obstacles. Every actual
Stage-1 retained base, filled local puncture and near neck avoids it by
construction; every far parallel model lies in a strictly smaller offset
band. The removed pole remains a genuine transverse receiving-sheet hit.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter SwarmV5
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private s1_torusChordMap_zero from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage1Prep4D_V5

section Generic
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The donor cutoff can be fixed *before* Stage-1 chooses its puncture
sizes, by avoiding the closed maximal excision disks. -/
theorem cdxUltra25_donor_hits_avoid_maxExcision_before_stage1
    (k : Qv.Q.S.κ) :
    ∃ d > (0 : ℝ), ∀ {α ρ : ℝ} (sgn : Bool) (ha : |α| ≤ 1/16)
      (hr : 0 < ρ) (hr' : ρ ≤ 1/32) (T : SwarmV5.SwarmLiftedParallelTorus Qv k sgn α ρ ha hr hr'),
      |α| ≤ d → ∀ z : ClosedD2, (Qv.Q.S.whitney k).core z = T.torusMap (torusChordMap 0) →
        ∀ j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g, (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax j < ‖z.1 - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j‖ := by
  let W := (Qv.Q.S.whitney k).core
  let A (j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g) := {z : ClosedD2 | ‖z.1 - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j‖ ≤ (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax j}
  let bad := ⋃ j, W '' A j
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcl : IsClosed bad := isClosed_iUnion_of_finite fun j =>
    ((isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact.image
      W.continuous).isClosed
  have hq : Qv.Q.q k ∉ bad := by
    intro h
    obtain ⟨j,z,hz,hqz⟩ := mem_iUnion.mp h
    exact (not_lt_of_ge hz) ((Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).private_hit_clear z hqz j)
  let f (a : ℝ) : Euc4 := WithLp.toLp 2 ![1+Real.sin a / 64,0,1-Real.sin a / 64,0]
  have hf : Continuous f := by
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  have hf0 : f 0 = DiffTop.cliffordParam 1 (0,0) := by
    ext i; fin_cases i <;> simp [f,DiffTop.cliffordParam]
  have hball : f 0 ∈ ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]
    have hn : ‖f 0‖ ^ 2 = 2 := by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]; norm_num [f]
    nlinarith [norm_nonneg (f 0)]
  let C := (Qv.Q.cornerChart k).chart
  have hc : ContinuousAt (C.scaledEmbed ∘ f) 0 :=
    ((C.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hball) Metric.ball_subset_closedBall)).comp hf.continuousAt
  have hp : (C.scaledEmbed ∘ f) 0 ∉ bad := by
    obtain ⟨_,_,hp,_⟩ := Qv.Q.body_transverse k
    change (Qv.Q.cornerChart k).chart.scaledEmbed (f 0) ∉ bad
    rw [hf0,← hp]; exact hq
  obtain ⟨e,he,hsub⟩ := Metric.mem_nhds_iff.mp (hc (hcl.isOpen_compl.mem_nhds hp))
  refine ⟨e/2, half_pos he, ?_⟩
  intro α ρ sgn ha hr hr' T hα z hz j
  have hmem : α ∈ ball (0 : ℝ) e := mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; linarith)
  have havoid := hsub hmem
  have ht : T.torusMap (torusChordMap 0) = (C.scaledEmbed ∘ f) α := by
    rw [s1_torusChordMap_zero,T.puncture_center_eq]; rfl
  by_contra! hbad
  exact havoid (mem_iUnion.mpr ⟨j,z,hbad,hz.trans ht⟩)


end Generic

section Joint
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Joint selection on any prescribed receiver label. The chosen donor's
literal half-normal body clears **every actual Stage-1 thickening** and
the future exact B dual of every separator on this same handoff. The
transverse intersection with the receiving retained core remains present
at the removed donor pole. No arbitrary Stage-1 handoff is assumed. -/
theorem cdxUltra25_joint_select_stage1_with_transverse_donor
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (l : Qv.Q.S.κ)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZcl : IsClosed Z)
    (hZwhit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZcol : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (α : ℝ) (ha : |α| ≤ 1/16) (hw : 0 < α/16) (hw' : α/16 ≤ 1/32)
      (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α (α/16) ha hw hw')
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      let F := T.torusMap ∘ torusNormalScale (1/2)
      let D := F '' modelPuncturedTorus4D
      0 < α ∧ α ≤ 1/200 ∧
      V0Stage1ClearV3_ClosedLoc (fun i => min (ε i) (2*α)) (Z ∪ D) S1 ∧
      Disjoint D (v0AllCapBdy Qv) ∧
      (∀ k, Disjoint D (S1.T k).stage.toThickened.thickening) ∧
      (∃ u : ClosedD2, ‖(u : Euc2)‖ < Qv.Q.bandStart l ∧
        (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u.1 - (S1.C l).u j‖) ∧
        (Qv.Q.S.whitney l).core u = T.torusMap (torusChordMap 0) ∧
        T.torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ l ∧
        IsManifoldTransverseAt 4 (fun q : Euc2 =>
          T.torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
          (discCoreMap4D (Qv.Q.S.whitney l)) 0 u.1) ∧
      ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
        (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
        InjOn F modelPuncturedTorus4D ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) D ∧
        ∀ {η_c η_p η_s : ControlRadius} {oc : Sub24OutwardCapsGen η_c η_p Qv hLift}
          (sep : Extra05Round1SeparatedCapsV2Gen η_c η_p η_s Qv hLift oc S1) m,
          Disjoint D (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  obtain ⟨aMax,haMax,hcut⟩ := cdxUltra25_donor_hits_avoid_maxExcision_before_stage1 (Qv := Qv) l
  obtain ⟨_,aTrans,zOf,haTrans,h200,_,_,_,_,_,hTrans⟩ :=
    SwarmV5.swarmS1_whitney_hits_parTorus_transverse Qv hLift l
  let a := min aMax aTrans / 2
  have ha0 : 0 < a := half_pos (lt_min haMax haTrans)
  have hal : a ≤ aMax := by dsimp only [a]; linarith [min_le_left aMax aTrans]
  have hat : a ≤ aTrans := by dsimp only [a]; linarith [min_le_right aMax aTrans]
  have ha200 : a ≤ 1/200 := hat.trans h200
  have ha : |a| ≤ 1/16 := by rw [abs_of_pos ha0]; linarith
  have hw : 0 < a/16 := by positivity
  have hw' : a/16 ≤ 1/32 := by linarith
  have hw8 : a/16 ≤ a/8 := by linarith
  let T := SwarmV5.swarmLiftParTorus Qv hLift l false ha hw hw'
  let F := T.torusMap ∘ torusNormalScale (1/2)
  let D := F '' modelPuncturedTorus4D
  obtain ⟨U,hU,hDom,hCD,hBij,hInj,_,hDwalls,hDwhit,hDsmall⟩ :=
    cdxUltra25_transfer_thinLiteral_regular_clear hFull ha0 ha200 hw8 T
      (by norm_num : (0 : ℝ) < 1/2) le_rfl
  have hDcl : IsClosed D := (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    (hCD.continuousOn.mono hDom)).isClosed
  have hDsub : D ⊆ T.torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hz),rfl⟩
  let E i := min (ε i) (2*a)
  obtain ⟨S1,hClear⟩ := v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond η_fill Qv hLift E
    (fun i => lt_min (hε i) (by positivity)) (Z ∪ D) (hZcl.union hDcl)
      (fun k => (hZwhit k).union_right (hDwhit k).symm)
      (fun k => (hZcol k).union_right ((T.disjoint_collars k).mono_left hDsub).symm)
  have hStage1 (k : Qv.Q.S.κ) : Disjoint D (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]
    refine ((hClear.1.1.2.2.2.2.1 k).mono_right subset_union_right).symm.union_right
      (disjoint_iUnion_right.mpr ?_)
    intro j
    have hk := hClear.1.1.2.2.2.1 k j
    have hkKind := hClear.1.1.2.2.1 k j
    cases hkind : S1.kind k j with
    | localFill V fill ht hlr hlot hloc hfor hsm =>
      rw [hkind] at hk
      exact (hk.2.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))).symm
    | parallelTorus m s b v hb hv hv' hA hB =>
      rw [hkind] at hk hkKind
      obtain ⟨N,_,hSub,hN⟩ := hk
      have hN' : Disjoint D N :=
        (hN.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))).symm
      have hiss : S1.isParTorus k j := by
        unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus
        rw [hkind]
        trivial
      have hx := hClear.1.1.1 ⟨k,⟨j,hiss⟩⟩
      dsimp only at hx
      obtain ⟨hlabel,hs,hα,hρ⟩ := S1.parTorus_eq_of_kind k j hkind hiss
      have hbε : |8 * S1.parTorusAlpha k j hiss| < 2*a :=
        hx.2.2.2.1.trans_le (min_le_right _ _)
      rw [hα,abs_of_pos (mul_pos (by norm_num) hkKind.1)] at hbε
      have hbound : b + 2*v < a - 2*(a/16) := by
        linarith [hkKind.2.2.1]
      have hPar : Disjoint (T.torusMap '' swarmFullThickTorus4D)
          ((SwarmV5.swarmLiftParTorus Qv hLift m s hb hv hv').torusMap '' swarmFullThickTorus4D) := by
        by_cases hm : l = m
        · rw [← hm]
          exact (SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift l s false
            hkKind.1 hkKind.2.1 hv hkKind.2.2.1 ha0 ha200 hw hw8 hbound).symm
        · exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift hm false s ha hw hw' hb hv hv'
      exact (hN'.union_right (hPar.mono_left hDsub)).mono_right hSub
  have ht := (hTrans a ⟨ha0,hat⟩)
  have hZ := ht.2.2.2 (a/16) hw hw' ha
  have hStrict := hcut false ha hw hw' T ((abs_of_pos ha0).trans_le hal) (zOf a) hZ.1
  have hStrict' (j : Fin (S1.C l).g) : (S1.δ l).1 j < ‖(zOf a).1 - (S1.C l).u j‖ :=
    ((S1.δ l).2 j).2.trans_lt (hStrict j)
  have hRet : T.torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ l := by
    let p : StandardHandle := (zOf a,⟨0,mem_closedBall_self zero_le_one⟩)
    exact ⟨handleToEuc4 p,⟨p,fun j => (hStrict' j).le,rfl⟩,
      (S1.B.swarmF_core_eq S1.ρ l (zOf a)).trans hZ.1⟩
  refine ⟨a,ha,hw,hw',T,S1,ha0,ha200,hClear,hDwalls,hStage1,
    ⟨zOf a,ht.1,hStrict',hZ.1,hRet,hZ.2⟩,U,hU,hDom,hCD,hBij,hInj,hDsmall,?_⟩
  intro _ _ _ oc sep m
  exact (cdxAstra25_donor_clear_selected_exact_dual T ha0 ha200 hw8 sep m).mono_left hDsub

#print axioms cdxUltra25_donor_hits_avoid_maxExcision_before_stage1
#print axioms cdxUltra25_joint_select_stage1_with_transverse_donor

end Joint
end Poincare4DModern.Core
