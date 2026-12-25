import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferThinLiteral4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reserve finitely many literal donors at every Stage-0 receiver before
Stage-1 selection. All actual later Stage-1 pieces avoid the same
reserve if selected with the prescribed closed obstacle and offset
budgets. The removed donor poles still hit the receiving base
transversely. The per-label demand is an input, not a bound on
the number of later selected intersections. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter SwarmV5
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private s1_torusChordMap_zero from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage1Prep4D_V5

-- Local version of the cutoff argument in TransferReserveBeforeStage1.
section Generic
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The donor cutoff can be fixed *before* Stage-1 chooses its puncture
sizes, by avoiding the closed maximal excision disks. -/
private theorem cdxUltra25B_donor_hits_avoid_maxExcision_before_stage1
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

private theorem cdxUltra25B_finite_positive_floor {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) : ∃ b > (0:ℝ), ∀ i, b ≤ a i := by
  classical
  have h : ∀ s : Finset (Fin n), ∃ b > (0:ℝ), ∀ i ∈ s, b ≤ a i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨b,hb,hbs⟩ := ih
      refine ⟨min b (a i),lt_min hb (ha i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbs j hj)
  obtain ⟨b,hb,hba⟩ := h Finset.univ
  exact ⟨b,hb,fun i => hba i (Finset.mem_univ i)⟩

section Joint
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- A locally finite, pairwise disjoint collection of literal punctured
transverse donors can be reserved for prescribed finite demand at every
receiver, simultaneously. A uniform (per-label) offset ceiling and the
closed union of all donors are valid input to Stage-1 construction.
For ANY closed-local Stage-1 handoff made with those inputs, the entire
reserve clears the actual Stage-1 carriers and the removed poles still
meet the retained receiving base. The same donor maps retain exact
B-dual clearance under every subsequent legal separator. -/
theorem cdxUltra25B_reserve_joint_preStage1_family
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (n : Qv.Q.S.κ → ℕ)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZcl : IsClosed Z)
    (hZwhit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZcol : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ)
      (ha : ∀ l i, |α l i| ≤ 1/16) (hw : ∀ l, 0 < w l)
      (hw' : ∀ l (_i : Fin (n l)), w l ≤ 1/32)
      (T : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l false (α l i) (w l)
        (ha l i) (hw l) (hw' l i))
      (E : SwarmV5.SwarmV4CapLabel Qv → ℝ),
      let F := fun p : Σ l, Fin (n l) => (T p.1 p.2).torusMap ∘ torusNormalScale (1/2)
      let D := fun p => F p '' modelPuncturedTorus4D
      let R := ⋃ p, D p
      (∀ i, 0 < E i ∧ E i ≤ ε i) ∧ IsClosed R ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) R ∧
        Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) R) ∧
      Pairwise (Disjoint on D) ∧ LocallyFinite D ∧
      (∀ p, Disjoint (D p) (v0AllCapBdy Qv) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (D p) ∧
        ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
          ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F p) U ∧
          (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p z) ∘ F p) z)) ∧
          InjOn (F p) modelPuncturedTorus4D) ∧
      (∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
        V0Stage1ClearV3_ClosedLoc E (Z ∪ R) S1) ∧
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc E (Z ∪ R) S1 →
        (∀ p k, Disjoint (D p) (S1.T k).stage.toThickened.thickening) ∧
        (∀ p : Σ l, Fin (n l), ∃ u : ClosedD2, ‖(u : Euc2)‖ < Qv.Q.bandStart p.1 ∧
          (∀ j : Fin (S1.C p.1).g, (S1.δ p.1).1 j < ‖u.1 - (S1.C p.1).u j‖) ∧
          (Qv.Q.S.whitney p.1).core u = (T p.1 p.2).torusMap (torusChordMap 0) ∧
          (T p.1 p.2).torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ p.1 ∧
          IsManifoldTransverseAt 4 (fun q : Euc2 =>
            (T p.1 p.2).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
            (discCoreMap4D (Qv.Q.S.whitney p.1)) 0 u.1) ∧
        ∀ {η_c η_p η_s : ControlRadius} {oc : Sub24OutwardCapsGen η_c η_p Qv hLift}
          (sep : Extra05Round1SeparatedCapsV2Gen η_c η_p η_s Qv hLift oc S1) p m,
          Disjoint (D p) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  classical
  choose aMax haMax hcut using cdxUltra25B_donor_hits_avoid_maxExcision_before_stage1 (Qv := Qv)
  choose x₀ aTrans zOf haTrans h200 hOrig hLo hBand hUnique hZero hTrans using
    SwarmV5.swarmS1_whitney_hits_parTorus_transverse Qv hLift
  obtain ⟨α,w,hw,hnum,build⟩ := SwarmV5.swarm_exists_simultaneous_parallel_tori Qv hLift n
    (fun l => min (aMax l) (aTrans l)) (fun l => lt_min (haMax l) (haTrans l))
  obtain ⟨ha,hw',T,hpw⟩ := build (fun _ _ => false) (fun l _ => w l)
    (fun l _ => hw l) (fun _ _ => le_rfl)
  choose b hb hbα using fun l => cdxUltra25B_finite_positive_floor (α l) (fun i => (hnum l i).1)
  let E (i : SwarmV5.SwarmV4CapLabel Qv) := min (ε i) (2*b i.1)
  let F (p : Σ l, Fin (n l)) := (T p.1 p.2).torusMap ∘ torusNormalScale (1/2)
  let D (p : Σ l, Fin (n l)) := F p '' modelPuncturedTorus4D
  let R := ⋃ p, D p
  have hE (i) : 0 < E i := lt_min (hε i) (mul_pos (by norm_num) (hb i.1))
  have hDsub (p : Σ l, Fin (n l)) : D p ⊆ (T p.1 p.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num : (0:ℝ) < 1/2) (by norm_num) hz),rfl⟩
  have hReg (p : Σ l, Fin (n l)) := cdxUltra25_transfer_thinLiteral_regular_clear hFull
    (hnum p.1 p.2).1 (hnum p.1 p.2).2.2.1 (hnum p.1 p.2).2.2.2 (T p.1 p.2)
    (by norm_num : (0:ℝ) < 1/2) le_rfl
  have hDcl (p) : IsClosed (D p) := by
    obtain ⟨U,hU,hDom,hCD,_,_,_,_,_,_⟩ := hReg p
    exact (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (hCD.continuousOn.mono hDom)).isClosed
  have hlf : LocallyFinite D := by
    intro z
    obtain ⟨U,hU,hfin⟩ := hFull.cornerChart_lf z
    refine ⟨U,hU,(hfin.biUnion fun l _ => (Set.toFinite (Set.univ : Set (Fin (n l)))).image
      (fun i => (⟨l,i⟩ : Σ l, Fin (n l)))).subset ?_⟩
    rintro p ⟨m,hm,hmU⟩
    refine mem_biUnion (x := p.1) ⟨m,?_,hmU⟩ ⟨p.2,trivial,rfl⟩
    obtain ⟨v,hv,rfl⟩ := hDsub p hm
    rw [(T p.1 p.2).torusMap_eq]
    exact (Qv.Q.cornerChart p.1).chart.scaledEmbed_subset_imgBall
      (Qv.Q.cornerChart p.1).scale_four.le
      ⟨_,Metric.ball_subset_closedBall
        (swarmParTorusMap_mem_ball4 false (ha p.1 p.2) (hw p.1) (hw' p.1 p.2) hv),rfl⟩
  have hRcl : IsClosed R := hlf.isClosed_iUnion hDcl
  have hWh (k) : Disjoint (Set.range (Qv.Q.S.whitney k).core) R := by
    refine disjoint_iUnion_right.mpr fun p => ?_
    obtain ⟨_,_,_,_,_,_,_,_,hwh,_⟩ := hReg p
    exact (hwh k).symm
  have hCol (k) : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) R :=
    disjoint_iUnion_right.mpr fun p => ((T p.1 p.2).disjoint_collars k).symm.mono_right (hDsub p)
  have hClearAny := v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond η_fill Qv hLift E hE (Z ∪ R)
    (hZcl.union hRcl) (fun k => (hZwhit k).union_right (hWh k))
    (fun k => (hZcol k).union_right (hCol k))
  refine ⟨α,w,ha,hw,hw',T,E,fun i => ⟨hE i,min_le_left _ _⟩,hRcl,
    fun k => ⟨hWh k,hCol k⟩,fun p q hpq => (hpw hpq).mono (hDsub p) (hDsub q),
    hlf,?_,hClearAny,?_⟩
  · intro p
    obtain ⟨U,hU,hDom,hCD,hBij,hInj,_,hWall,_,hSmall⟩ := hReg p
    exact ⟨hWall,hSmall,U,hU,hDom,hCD,hBij,hInj⟩
  intro S1 hClear
  have hStage1 (p : Σ l, Fin (n l)) (k : Qv.Q.S.κ) : Disjoint (D p) (S1.T k).stage.toThickened.thickening := by
    have hDR : D p ⊆ R := subset_iUnion D p
    rw [S1.stage1_thickening_eq]
    refine ((hClear.1.1.2.2.2.2.1 k).mono_right
      (hDR.trans subset_union_right)).symm.union_right (disjoint_iUnion_right.mpr ?_)
    intro j
    have hk := hClear.1.1.2.2.2.1 k j
    have hkKind := hClear.1.1.2.2.1 k j
    cases hkind : S1.kind k j with
    | localFill V fill ht hlr hlot hloc hfor hsm =>
      rw [hkind] at hk
      exact (hk.2.mono_right
        (hDR.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm
    | parallelTorus m s a v hab hv hv' hA hB =>
      rw [hkind] at hk hkKind
      obtain ⟨N,_,hSub,hN⟩ := hk
      have hN' : Disjoint (D p) N := (hN.mono_right
        (hDR.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm
      have hiss : S1.isParTorus k j := by
        unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus
        rw [hkind]
        trivial
      have hx := hClear.1.1.1 ⟨k,⟨j,hiss⟩⟩
      dsimp only at hx
      obtain ⟨hlab,hs,hα,hρ⟩ := S1.parTorus_eq_of_kind k j hkind hiss
      have hPar : Disjoint ((T p.1 p.2).torusMap '' swarmFullThickTorus4D)
          ((SwarmV5.swarmLiftParTorus Qv hLift m s hab hv hv').torusMap '' swarmFullThickTorus4D) := by
        by_cases hm : p.1 = m
        · have hbε : |8 * S1.parTorusAlpha k j hiss| < 2*b m := by
            apply hx.2.2.2.1.trans_le
            exact (min_le_right _ _).trans (by change 2*b (S1.parTorusLabel k j hiss) ≤ 2*b m; rw [hlab])
          rw [hα,abs_of_pos (mul_pos (by norm_num) hkKind.1)] at hbε
          have hbnd : a + 2*v < α p.1 p.2 - 2*w p.1 := by
            rw [← hm] at hbε
            linarith [hkKind.2.2.1,hbα p.1 p.2,(hnum p.1 p.2).2.2.2,(hnum p.1 p.2).1]
          have heq : (T p.1 p.2).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift p.1 false
            (ha p.1 p.2) (hw p.1) (hw' p.1 p.2)).torusMap := funext (T p.1 p.2).torusMap_eq
          rw [heq]
          clear hlab
          subst m
          exact (SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift p.1 s false
            hkKind.1 hkKind.2.1 hv hkKind.2.2.1
            (hnum p.1 p.2).1 (hnum p.1 p.2).2.2.1 (hw p.1) (hnum p.1 p.2).2.2.2 hbnd).symm
        · rw [show (T p.1 p.2).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift p.1 false
            (ha p.1 p.2) (hw p.1) (hw' p.1 p.2)).torusMap from funext (T p.1 p.2).torusMap_eq]
          exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift hm false s
            (ha p.1 p.2) (hw p.1) (hw' p.1 p.2) hab hv hv'
      exact (hN'.union_right (hPar.mono_left (hDsub p))).mono_right hSub
  refine ⟨hStage1,?_,?_⟩
  · intro p
    have ht := hTrans p.1 (α p.1 p.2) ⟨(hnum p.1 p.2).1,
      (hnum p.1 p.2).2.1.trans (min_le_right _ _)⟩
    have hZ := ht.2.2.2 (w p.1) (hw p.1) (hw' p.1 p.2) (ha p.1 p.2)
    rw [← show (T p.1 p.2).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift p.1 false
      (ha p.1 p.2) (hw p.1) (hw' p.1 p.2)).torusMap from funext (T p.1 p.2).torusMap_eq] at hZ
    have hStrict := hcut p.1 false (ha p.1 p.2) (hw p.1) (hw' p.1 p.2) (T p.1 p.2)
      ((abs_of_pos (hnum p.1 p.2).1).trans_le ((hnum p.1 p.2).2.1.trans (min_le_left _ _))) _ hZ.1
    have hStrict' (j : Fin (S1.C p.1).g) : (S1.δ p.1).1 j < ‖(zOf p.1 (α p.1 p.2)).1 - (S1.C p.1).u j‖ :=
      ((S1.δ p.1).2 j).2.trans_lt (hStrict j)
    let q : StandardHandle := (zOf p.1 (α p.1 p.2),⟨0,mem_closedBall_self zero_le_one⟩)
    exact ⟨q.1,ht.1,hStrict',hZ.1,
      ⟨handleToEuc4 q,⟨q,fun j => (hStrict' j).le,rfl⟩,
        (S1.B.swarmF_core_eq S1.ρ p.1 q.1).trans hZ.1⟩,hZ.2⟩
  · intro _ _ _ oc sep p m
    apply Disjoint.mono_left (hDsub p)
    rw [show (T p.1 p.2).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift p.1 false
      (ha p.1 p.2) (hw p.1) (hw' p.1 p.2)).torusMap from funext (T p.1 p.2).torusMap_eq]
    exact SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift m p.1
      (sep.M_B1 m) (sep.validMB1.hCollar m) false (hnum p.1 p.2).1
      (hnum p.1 p.2).2.2.1 (hw p.1) (hnum p.1 p.2).2.2.2
      (sep.validMB1.hCoreDisjPar m p.1 false (hnum p.1 p.2).1
        (hnum p.1 p.2).2.2.1 (hw p.1) (hnum p.1 p.2).2.2.2).symm

#print axioms cdxUltra25B_reserve_joint_preStage1_family
end Joint
end Poincare4DModern.Core
