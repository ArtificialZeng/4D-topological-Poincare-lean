import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A2_Stage1TorusTube4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2B_SeamStageBAdapter4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B3A_SeamClearAndBaseSetup4D

/-! # S31C_04B2B3B: Final 5-Segment Meridian Tube Join & Unconditional `Sub2.5` `ChildB` Closure

Closes `S31CSub25SingleChildBCap Body x j` and `Extra05ESub25ChildBData Body` unconditionally
(under `V0Stage1ClosedLocalFillClear S1`, `S31CExitBdryInVinj Body Spec`, and
`S31CExitBdryInUmer Body Spec`) via the acyclic 5-segment smooth framed annulus join:
`C_base ++ A1 ++ A2 ++ B ++ C_tor` (4× `cdx25B2_join_annuli`), glued smoothly onto
`s31c_smoothCap_flipNormal Sph'.D_sph flipW` via `s31c_attachSmoothAnnulus4D_finDP`,
with exact `SwarmFilledPairing` transport via `s31c_transport_filledPairing_scale32`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ChildBClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- Endpoint meridian-tube containment condition for `bB j` inside `Spec.U_mer x j`
(automatic for every concrete `S2B` / `CdxUltra25` shell body whose entire shell lies in `U_mer`). -/
def S31CExitBdryInUmer
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpec Body) : Prop :=
  ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus),
    Set.range ((Body.branch x).bB j).map ⊆ Spec.U_mer x j

/-- Exact closedness of `⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)`. -/
private lemma s31c_isClosed_allExactDualCores
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  have hEq : (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) =
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
      (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) := by
    ext pt; constructor
    · intro h
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hm
      rcases hm with hns | ⟨u, _, rfl⟩
      · exact Or.inl (Set.mem_iUnion.mpr ⟨m, hns⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨m, u, rfl⟩)
    · rintro (h | h)
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
        exact Set.mem_iUnion.mpr ⟨m, extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m) hm⟩
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
        exact Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩
  rw [hEq]
  have hNS : IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    (hFull.cornerChart_lf.subset (r2b_exactNeckAndSlab_subset_imgBall Qv)).isClosed_iUnion
      (fun m => (r2b_exactNeckAndSlab_isCompact Qv m).isClosed)
  have hB : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) :=
    ((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      (fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  exact hNS.union hB

/-- Exact closedness of `⋃ l, (S1.T l).stage.toThickened.thickening`. -/
private lemma s31c_isClosed_allStage1Thick :
    IsClosed (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
  (extra05E_stage1_thickening_lf S1).isClosed_iUnion
    (fun l => (S1.T l).stage.toThickened.isCompact_thickening.isClosed)

/-- Upgrades `(stage1_all_clear + cdx25B_allLocalAndCollar k_y clear)` to `v5cStage1ExtObstacle S1 l` clear
for EVERY `l` (same 10-line pattern as `Cdx25B_36_FullExternalBaseAnnulus4D`). -/
private lemma s31c_clear_v5cExt_of_stage1_and_localCollar
    {A : Set M} (k : Qv.Q.S.κ)
    (hStage : Disjoint A (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening))
    (hLocal : Disjoint A (cdx25B_allLocalAndCollar S1 k)) :
    ∀ l : Qv.Q.S.κ, Disjoint A (SwarmV5Close.v5cStage1ExtObstacle S1 l) := by
  have hCollar := cdx25B_clear_all_collars_of_stage1 k hStage hLocal
  intro l
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
  · exact hStage.mono_right (iUnion_subset fun m =>
      Set.subset_iUnion (fun l' : Qv.Q.S.κ => (S1.T l').stage.toThickened.thickening) m.1)
  · refine hLocal.mono_right ?_
    intro v hv
    obtain ⟨a, ha⟩ := mem_iUnion.mp hv
    obtain ⟨b, hb⟩ := mem_iUnion.mp ha
    cases hk : S1.kind a b with
    | parallelTorus => simp [hk] at hb
    | localFill =>
      have hnot : ¬ S1.isParTorus a b := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      left
      refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨⟨b, hnot⟩, ?_⟩⟩
      simpa only [hk] using hb
  · exact hCollar.mono_right (union_subset ((Set.image_subset_range _ _).trans
      (Set.subset_iUnion (fun l' : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar l').collarMap) l))
      (iUnion_subset fun m => Set.subset_iUnion
        (fun l' : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar l').collarMap) m.1))

/-- Upgrades `(stage1_all_clear + allCollars_clear + s31sLocalFillClosedBalls_clear)` to
`v5cStage1ExtObstacle S1 l` clear for EVERY `l` (used for `turnArrival` and `V_punc`). -/
private lemma s31c_clear_v5cExt_of_stage1_collar_locBalls
    {A : Set M}
    (hStage : Disjoint A (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening))
    (hCollar : Disjoint A (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hLoc : Disjoint A (s31sLocalFillClosedBalls S1)) :
    ∀ l : Qv.Q.S.κ, Disjoint A (SwarmV5Close.v5cStage1ExtObstacle S1 l) := by
  intro l
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
  · exact hStage.mono_right (iUnion_subset fun m =>
      Set.subset_iUnion (fun l' : Qv.Q.S.κ => (S1.T l').stage.toThickened.thickening) m.1)
  · refine hLoc.mono_right ?_
    intro v hv
    obtain ⟨a, ha⟩ := mem_iUnion.mp hv
    obtain ⟨b, hb⟩ := mem_iUnion.mp ha
    cases hk : S1.kind a b with
    | parallelTorus => simp [hk] at hb
    | localFill =>
      have hnot : ¬ S1.isParTorus a b := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hnot, ?_⟩⟩⟩
      simpa only [hk] using hb
  · exact hCollar.mono_right (union_subset ((Set.image_subset_range _ _).trans
      (Set.subset_iUnion (fun l' : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar l').collarMap) l))
      (iUnion_subset fun m => Set.subset_iUnion
        (fun l' : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar l').collarMap) m.1))

/-- Helper 1: Builds open puncture-seam room `V_punc ⊆ (Qv.Q.cornerChart k_y).chart.imgBall` and
`S_dual := Set.range Sph'.D_sph.disc.framing ∪ A.Frel '' cdx25B_turnArrival Sph' ∪ V_punc` clearing
ALL closed obstacles (`K`, `Z_body`, all Stage-1 thickenings, all outer collars, all closed local-fill
balls, all Round-2 exact dual cores) and intersecting `W` nontrivially! -/
private lemma s31c_sub25_build_Vpunc_and_Sdual
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpecV2 Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ z, (Body.branch z).bodyEnv)
      (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ z, (Body.branch z).bodyEnv)
      (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (A : Cdx25BTurnReadyChart M)
    (hA : A.Valid Body (s2bParBranchTorusIdx ((Body.branch x).target j)).1 Sph'
      (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1
      (((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).seamParam
        (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1).symm
        (s31cMerTubeSeamPt ((Body.branch x).target j).2.1.isRight))
      (A.t + 1) (Spec.U_mer x j))
    (hArr_sub_Sph : A.Frel '' cdx25B_turnArrival Sph' ⊆
      ((S1.B.base (s2bParBranchTorusIdx ((Body.branch x).target j)).1).F
        (S1.ρ (s2bParBranchTorusIdx ((Body.branch x).target j)).1) ∘ Sph.Φ_str.toEquiv) ''
        cdx25B_turnArrival Sph)
    (hArr_locFill : Disjoint
      (((S1.B.base (s2bParBranchTorusIdx ((Body.branch x).target j)).1).F
        (S1.ρ (s2bParBranchTorusIdx ((Body.branch x).target j)).1) ∘ Sph.Φ_str.toEquiv) ''
        cdx25B_turnArrival Sph)
      (s31sLocalFillClosedBalls S1))
    (flipW : Bool) :
    let k_y := (s2bParBranchTorusIdx ((Body.branch x).target j)).1
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    ∃ (V_punc S_dual : Set M),
      IsOpen V_punc ∧
      V_punc ⊆ (Qv.Q.cornerChart k_y).chart.imgBall ∧
      Set.range (s31cFramedDiskBoundaryFlip Sph'.b_punc flipW).map ⊆ V_punc ∧
      Disjoint V_punc (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      Disjoint V_punc Z_body ∧
      Disjoint V_punc (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∧
      Disjoint V_punc (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∧
      Disjoint V_punc (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      S_dual = Set.range Sph'.D_sph.disc.framing ∪ A.Frel '' cdx25B_turnArrival Sph' ∪ V_punc ∧
      S_dual ⊆ (Qv.Q.cornerChart k_y).chart.imgBall ∪ Set.range (sep.M_B1 k_y).disc.framing ∧
      (Spec.U_mer x j ∩ S_dual).Nonempty := by
  intro k_y Z_body
  let Z_punc : Set M :=
    stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
    (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
    s31sLocalFillClosedBalls S1 ∪
    (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  have hZpunc_cl : IsClosed Z_punc :=
    ((((Qv.Q.S.isClosed_obstacleW.union Spec.hBody_union_cl).union
      (s31c_isClosed_allStage1Thick (S1 := S1))).union
      (SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv)).union
      (s31sLocalFillClosedBalls_isClosed S1)).union
      (s31c_isClosed_allExactDualCores hFull)
  let V_punc : Set M := (Qv.Q.cornerChart k_y).chart.imgBall \ Z_punc
  let S_dual : Set M := Set.range Sph'.D_sph.disc.framing ∪ A.Frel '' cdx25B_turnArrival Sph' ∪ V_punc
  have hVpunc_open : IsOpen V_punc := (Qv.Q.cornerChart k_y).chart.isOpen_imgBall.sdiff hZpunc_cl
  have hArr'_sub_img : A.Frel '' cdx25B_turnArrival Sph' ⊆ (Qv.Q.cornerChart k_y).chart.imgBall :=
    hArr_sub_Sph.trans Sph.hArr_sub_cball
  have hArr'_disj_Zpunc : Disjoint (A.Frel '' cdx25B_turnArrival Sph') Z_punc := by
    have h1 := Sph.hArr_disj_obs.mono_left hArr_sub_Sph
    have h2 := hArr_locFill.mono_left hArr_sub_Sph
    rw [Set.disjoint_left]
    rintro pt hpt (((((hK | hB) | hS) | hC) | hL) | hE)
    · exact Set.disjoint_left.mp h1 hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK)))))
    · exact Set.disjoint_left.mp h1 hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hB)))))
    · exact Set.disjoint_left.mp h1 hpt (Or.inl (Or.inl (Or.inl (Or.inr hS))))
    · exact Set.disjoint_left.mp h1 hpt (Or.inl (Or.inl (Or.inr hC)))
    · exact Set.disjoint_left.mp h2 hpt hL
    · exact Set.disjoint_left.mp h1 hpt (Or.inr hE)
  have hbpunc_sub_arr : Set.range (s31cFramedDiskBoundaryFlip Sph'.b_punc flipW).map ⊆
      A.Frel '' cdx25B_turnArrival Sph' := by
    rintro _ ⟨q, rfl⟩
    change Sph'.b_punc.map (s31cFlipAtt flipW q) ∈ _
    rw [Sph'.hb_punc_eq]
    have hFrel := hA.1
    have hArrEq := hA.2.2.2.2.2.2.2.2.2.2.1
    let w' : Euc 2 := tgReflY2D flipW q.1.2.1
    have hw'_le : ‖w'‖ ≤ 1 := by
      dsimp only [w']; rw [tgReflY2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2
    have hu_mem : Sph'.x_hit.1 + Sph'.ρ_punc • w' ∈ Metric.closedBall Sph'.x_hit.1 Sph'.ρ_punc := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg Sph'.hρ_pos.le]
      exact mul_le_of_le_one_right Sph'.hρ_pos.le hw'_le
    have hv_norm : ‖(1 + Sph'.ε_punc) • q.1.1.1‖ = 1 + Sph'.ε_punc := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [Sph'.hε_pos]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine ⟨euc2ProdToEuc4 (Sph'.x_hit.1 + Sph'.ρ_punc • w', (1 + Sph'.ε_punc) • q.1.1.1),
      ⟨(Sph'.x_hit.1 + Sph'.ρ_punc • w', (1 + Sph'.ε_punc) • q.1.1.1),
        ⟨hu_mem, by rw [hv_norm]; linarith [Sph'.hε_pos], by rw [hv_norm]⟩, rfl⟩, ?_⟩
    rw [hFrel, Function.comp_apply, hArrEq _ _ hu_mem]; rfl
  have hVpunc_disj_stage1 : Disjoint V_punc (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
    Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hVpunc_disj_col : Disjoint V_punc (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inl (Or.inl (Or.inr h)))
  have hVpunc_disj_loc : Disjoint V_punc (s31sLocalFillClosedBalls S1) :=
    Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inl (Or.inr h))
  have hMerS : (Spec.U_mer x j ∩ S_dual).Nonempty := by
    let e0 : Euc 2 := WithLp.toLp 2 ![1, 0]
    have he0 : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
    have hRe0 : ‖A.R • e0‖ = A.R := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hA.2.2.2.2.1, hA.2.2.2.2.2.1]), he0, mul_one]
    let pt := A.Frel (euc2ProdToEuc4 (Sph'.x_hit.1, A.R • e0))
    have hpt_arr : pt ∈ A.Frel '' cdx25B_turnArrival Sph' :=
      ⟨euc2ProdToEuc4 (Sph'.x_hit.1, A.R • e0),
        ⟨(Sph'.x_hit.1, A.R • e0),
          ⟨mem_closedBall_self Sph'.hρ_pos.le,
            by rw [hRe0]; linarith [hA.2.2.2.2.1, hA.2.2.2.2.2.1],
            by rw [hRe0]; linarith [hA.2.2.2.2.1, hA.2.2.2.2.2.2.1]⟩, rfl⟩, rfl⟩
    have hpt_band : pt ∈ A.Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band := by
      refine ⟨euc2ProdToEuc4 (Sph'.x_hit.1, A.R • e0),
        ⟨(Sph'.x_hit.1, A.R • e0), ⟨⟨WithLp.toLp 2 ![(1 / 4 : ℝ), A.y], ?_, hA.2.2.2.2.2.2.2.2.1⟩,
          by rw [hRe0]; linarith [hA.2.2.2.2.1], by rw [hRe0]; linarith [hA.2.2.2.2.1]⟩, rfl⟩, rfl⟩
      exact ⟨by simp; linarith [hA.2.2.2.1], by simp; linarith [hA.2.2.2.1]⟩
    have hpt_Umer : pt ∈ Spec.U_mer x j := by
      by_contra hnot
      exact Set.disjoint_left.mp hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpt_band
        (Or.inl (Or.inl (Or.inl (Or.inr hnot))))
    exact ⟨pt, hpt_Umer, Or.inl (Or.inr hpt_arr)⟩
  refine ⟨V_punc, S_dual, hVpunc_open, sdiff_subset,
    fun pt hpt => ⟨hArr'_sub_img (hbpunc_sub_arr hpt), fun hz => Set.disjoint_left.mp hArr'_disj_Zpunc (hbpunc_sub_arr hpt) hz⟩,
    Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))),
    Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))),
    hVpunc_disj_stage1,
    s31c_clear_v5cExt_of_stage1_collar_locBalls hVpunc_disj_stage1 hVpunc_disj_col hVpunc_disj_loc x.1,
    Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inr h),
    rfl,
    union_subset (union_subset Sph'.hFraming_sub (hArr'_sub_img.trans subset_union_left))
      (sdiff_subset.trans subset_union_left),
    hMerS⟩

/-- Helper 2: Strict-base + normal-radius injectivity between `A.Frel '' (turnArrival ∪ turnBand)`
and raw `F_base (u, v)` (`u ∈ cdx25B_strictBase S1 k`, `‖v‖ ≤ R_out`). -/
private lemma s31c_Frel_disj_Fbase_of_norm_gt
    {Z : Set M} {k : Qv.Q.S.κ}
    (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z k)
    (H : SmoothEucDiffeo 4)
    (hHsnd : ∀ q : Euc4, euc4SndCLM (H.toEquiv q) = euc4SndCLM q)
    (hHfix : ∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
      H.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v))
    {u₁ v₁ u₂ v₂ : Euc 2}
    (hu₁ : u₁ ∈ cdx25B_strictBase S1 k) (hv₁_hi : ‖v₁‖ ≤ 1 + Sph'.ε_punc)
    (hu₂ : u₂ ∈ cdx25B_strictBase S1 k) (hv₂_hi : ‖v₂‖ ≤ 1 + Sph'.ε_punc)
    (hv_lt : ‖v₂‖ < ‖v₁‖) :
    ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (euc2ProdToEuc4 (u₁, v₁)) ≠
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u₂, v₂)) := by
  intro hEq
  obtain ⟨U_ret, _, hUret_sub, _, _, hFstr_inj⟩ := Sph'.hFstr_open_dom
  have hSfix (u v : Euc 2) (hu : u ∉ cdx25B_strictBase S1 k) :
      Sph'.Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) :=
    Sph'.hΦ_fix_out u v (fun h => hu (Sph'.hBox_ret u (Metric.ball_subset_closedBall h)))
  -- Pull both points back through `Sph'.Φ_str.symm` into `A_ret × closedBall 0 (1 + 2 * Sph'.ε_punc) ⊆ U_ret`:
  let q₁ := Sph'.Φ_str.toEquiv.symm (H.toEquiv (euc2ProdToEuc4 (u₁, v₁)))
  let q₂ := Sph'.Φ_str.toEquiv.symm (euc2ProdToEuc4 (u₂, v₂))
  have hT_snd : ∀ z : Euc4, euc4SndCLM ((H.trans Sph'.Φ_str.symm).toEquiv z) = euc4SndCLM z := fun z => by
    change euc4SndCLM (Sph'.Φ_str.toEquiv.symm (H.toEquiv z)) = _
    rw [cdx25B_normal_preserving_symm Sph'.Φ_str Sph'.hΦ_snd, hHsnd]
  have hT_fix : ∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
      (H.trans Sph'.Φ_str.symm).toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v hu => by
    change Sph'.Φ_str.toEquiv.symm (H.toEquiv (euc2ProdToEuc4 (u, v))) = _
    rw [hHfix u v hu, cdx25B_fixed_compl_symm Sph'.Φ_str (cdx25B_strictBase S1 k) hSfix u v hu]
  have hq₁_str := cdx25B_fixed_compl_preserves (H.trans Sph'.Φ_str.symm) (cdx25B_strictBase S1 k) hT_snd hT_fix u₁ v₁ hu₁
  have hq₁_snd : euc4SndCLM q₁ = v₁ := by
    change euc4SndCLM ((H.trans Sph'.Φ_str.symm).toEquiv (euc2ProdToEuc4 (u₁, v₁))) = v₁
    rw [hT_snd, s31c_euc4Snd_euc2Prod]
  have hq₂_snd_symm : ∀ z : Euc4, euc4SndCLM (Sph'.Φ_str.symm.toEquiv z) = euc4SndCLM z := fun z =>
    cdx25B_normal_preserving_symm Sph'.Φ_str Sph'.hΦ_snd z
  have hq₂_fix_symm : ∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
      Sph'.Φ_str.symm.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v hu =>
    cdx25B_fixed_compl_symm Sph'.Φ_str (cdx25B_strictBase S1 k) hSfix u v hu
  have hq₂_str := cdx25B_fixed_compl_preserves Sph'.Φ_str.symm (cdx25B_strictBase S1 k)
    hq₂_snd_symm hq₂_fix_symm u₂ v₂ hu₂
  have hq₂_snd : euc4SndCLM q₂ = v₂ := by
    change euc4SndCLM (Sph'.Φ_str.symm.toEquiv (euc2ProdToEuc4 (u₂, v₂))) = v₂
    rw [hq₂_snd_symm, s31c_euc4Snd_euc2Prod]
  have hq₁_U : q₁ ∈ U_ret := hUret_sub ⟨(euc4FstCLM q₁, v₁),
    ⟨⟨hq₁_str.1.le, fun m => (hq₁_str.2 m).le⟩, mem_closedBall_zero_iff.mpr (by linarith [Sph'.hε_pos])⟩,
    by rw [← hq₁_snd]; exact euc2ProdToEuc4_euc4ToEuc2Prod q₁⟩
  have hq₂_U : q₂ ∈ U_ret := hUret_sub ⟨(euc4FstCLM q₂, v₂),
    ⟨⟨hq₂_str.1.le, fun m => (hq₂_str.2 m).le⟩, mem_closedBall_zero_iff.mpr (by linarith [Sph'.hε_pos])⟩,
    by rw [← hq₂_snd]; exact euc2ProdToEuc4_euc4ToEuc2Prod q₂⟩
  have hEq' : ((S1.B.base k).F (S1.ρ k) ∘ Sph'.Φ_str.toEquiv) q₁ =
      ((S1.B.base k).F (S1.ρ k) ∘ Sph'.Φ_str.toEquiv) q₂ := by
    dsimp only [Function.comp_apply, q₁, q₂]
    rw [Sph'.Φ_str.toEquiv.apply_symm_apply, Sph'.Φ_str.toEquiv.apply_symm_apply]
    exact hEq
  have hq_eq : q₁ = q₂ := hFstr_inj hq₁_U hq₂_U hEq'
  have hv_eq : v₁ = v₂ := by rw [← hq₁_snd, hq_eq, hq₂_snd]
  rw [hv_eq] at hv_lt; exact lt_irrefl _ hv_lt

set_option maxHeartbeats 4000000 in
/-- **Main Per-Puncture Meridian-Tube + Gluing Engine (`s31c_singleChildBCap_v2_closedLoc`)**:
Builds the complete 5-segment smooth embedded framed meridian annulus `C_base ++ A1 ++ A2 ++ B ++ C_tor`
and glues it onto `s31c_smoothCap_flipNormal Sph'.D_sph flipW` to deliver `S31CSub25SingleChildBCap Body x j`! -/
theorem s31c_singleChildBCap_v2_closedLoc
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpecV2 Body)
    (hBdryV : S31CExitBdryInVinj Body Spec.toS31CSub25ConcreteShellBodySpec)
    (hBdryU : S31CExitBdryInUmer Body Spec.toS31CSub25ConcreteShellBodySpec)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) :
    Nonempty (S31CSub25SingleChildBCap Body x j) := by
  classical
  let y := (Body.branch x).target j
  let t := s2bParBranchTorusIdx y
  let k_y : Qv.Q.S.κ := t.1
  let j_y : Fin (S1.C k_y).g := t.2.1
  let hPar_y : S1.isParTorus k_y j_y := t.2.2
  let isB : Bool := y.2.1.isRight
  let sgn : Bool := Spec.sgn x j
  let sgn_L : Bool := !sgn
  let z_seam : BoundaryS1 := ((S1.t k_y).seamParam j_y).symm (s31cMerTubeSeamPt isB)
  let u_seam : Euc 2 := (S1.C k_y).u j_y + (S1.δ k_y).1 j_y • z_seam.1
  let F_base : Euc4 → M := (S1.B.base k_y).F (S1.ρ k_y)
  let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
  have hR := Spec.hRadii x j
  have hFbase_ok := (S1.B.base k_y).chartOK (S1.ρ k_y)
  have hRoom_Umer : S1.B.swarmRetainedBase S1.ρ k_y ⊆ Spec.U_mer x j :=
    (by rw [S1.stage1_thickening_eq k_y]; exact subset_union_left : _ ⊆ _).trans (Spec.hUmer_stage1 x j)
  -- ==========================================================================
  -- STEP 1: Seam transition chart + uniform C² bounds
  -- ==========================================================================
  obtain ⟨V_F, W_tr, Φ_tr, hVF_open, hVF_sub_UF, hVF_ret, hVF_inj, hW_open, hW_disc,
    hΦ_cd, hΦ_bij, hΦ_inj, hW_eq, hΦ_disc_raw, hΦ_deriv_raw⟩ :=
    s31c_seam_transition_chart S1 k_y j_y isB
  have hΦ_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 → Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) = euc2ProdToEuc4 (u_seam, v) :=
    hΦ_disc_raw
  have hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv) :=
    fun v hv => (hΦ_deriv_raw v hv).1
  have hOrth : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![0, 1])) z_seam.1 = 0 :=
    fun v hv => (hΦ_deriv_raw v hv).2.2.1
  obtain ⟨δ₀, ε₀, c_A, c_out, M_T, hδ₀, hδ₀_le, hε₀, hε₀_le, hcA, hcout, hMT1,
    hBox_sub, hBd, hLip, hAT_low, hOut⟩ :=
    s31c_seamTrans_uniform_bounds hW_open hW_disc hΦ_cd hΦ_deriv_raw
  have hMT0 : 0 < M_T := by linarith
  have hcout_le_MT : c_out ≤ M_T := by
    have h1 := hOut 0 (by simp)
    have hp0 : euc2ProdToEuc4 (s31cSeamP0, 0) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
      ⟨by simp [s31c_euc4Fst_euc2Prod, hδ₀.le], by simp [s31c_euc4Snd_euc2Prod]; linarith⟩
    have h2 : inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, 0)) (WithLp.toLp 2 ![1, 0])) z_seam.1 ≤ M_T := by
      calc inner ℝ _ z_seam.1 ≤ |inner ℝ _ z_seam.1| := le_abs_self _
        _ ≤ ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, 0)) (WithLp.toLp 2 ![1, 0])‖ * ‖z_seam.1‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, 0)) (WithLp.toLp 2 ![1, 0])‖ := by
            rw [norm_eq_one_of_boundaryS1 z_seam, mul_one]
        _ ≤ ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, 0))‖ * ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, 0))‖ := by
            have : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
            rw [this, mul_one]
        _ ≤ M_T := (s31cSeam_block_norm_le (hBd _ hp0)).1
    linarith
  let ε_drop : ℝ := min (ε₀ / 2) (1 / (4 * M_T))
  have hεdrop0 : 0 < ε_drop := lt_min (by positivity) (by positivity)
  have hεdrop_le_ε0 : ε_drop ≤ ε₀ / 2 := min_le_left _ _
  have hεdrop_MT : M_T * ε_drop ≤ 1 / 4 := by
    have h1 : ε_drop ≤ 1 / (4 * M_T) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_T)).mp h1
    linarith
  -- ==========================================================================
  -- STEP 2: Torus-clear & localFill-clear punctured dual sphere `Sph` + `K_arr_cl`
  -- ==========================================================================
  obtain ⟨hZtor_cl, _, hZtor_strict⟩ := s31c_zTorusAvoid_props Body Spec hBdryV own hOwn hRetNS x j
  obtain ⟨Sph, hSph_disj_tor, hArr_disj_tor, hArr_disj_locFill⟩ :=
    s31c_build_torusClear_sphereV2 hFull own hOwn hRetNS Body Spec hBdryV x j
  let F_str : Euc4 → M := F_base ∘ Sph.Φ_str.toEquiv
  obtain ⟨U_ret, _, hUret_sub, hFstr_cd, _, _⟩ := Sph.hFstr_open_dom
  let K_arr_cl : Set M := F_str '' (euc2ProdToEuc4 ''
    (Metric.closedBall Sph.x_hit.1 Sph.ρ_punc ×ˢ Metric.closedBall (0 : Euc 2) (1 + Sph.ε_punc)))
  have hKarr_cl : IsClosed K_arr_cl := by
    have hsub : euc2ProdToEuc4 '' (Metric.closedBall Sph.x_hit.1 Sph.ρ_punc ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + Sph.ε_punc)) ⊆ U_ret := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hstr := Sph.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith [Sph.hρ_lt_box, Sph.hρ_pos]) hu)
      exact hUret_sub ⟨(u, v), ⟨⟨hstr.1.le, fun m => (hstr.2 m).le⟩,
        mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv, Sph.hε_pos])⟩, rfl⟩
    exact ((((isCompact_closedBall Sph.x_hit.1 Sph.ρ_punc).prod
      (isCompact_closedBall (0 : Euc 2) (1 + Sph.ε_punc))).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hFstr_cd.continuousOn.mono hsub)).isClosed
  -- Seam disc geometry helpers:
  have hδj0 : 0 < (S1.δ k_y).1 j_y := (S1.C k_y).size_pos (S1.δ k_y) j_y
  have hu_dj : ‖u_seam - (S1.C k_y).u j_y‖ = (S1.δ k_y).1 j_y := by
    dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le,
      norm_eq_one_of_boundaryS1 z_seam, mul_one]
  have hu_lt1 : ‖u_seam‖ < 1 := by
    calc ‖u_seam‖ ≤ ‖(S1.C k_y).u j_y‖ + ‖(S1.δ k_y).1 j_y • z_seam.1‖ := norm_add_le _ _
      _ = ‖(S1.C k_y).u j_y‖ + (S1.δ k_y).1 j_y := by
          rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
      _ < 1 := (S1.C k_y).size_in (S1.δ k_y) j_y
  have hu_ret : ∀ m : Fin (S1.C k_y).g, (S1.δ k_y).1 m ≤ ‖u_seam - (S1.C k_y).u m‖ := fun m => by
    by_cases hmj : m = j_y
    · rw [hmj, hu_dj]
    · have hg := (S1.C k_y).size_gap (S1.δ k_y) (Ne.symm hmj)
      have htri := norm_add_le ((S1.C k_y).u j_y - u_seam) (u_seam - (S1.C k_y).u m)
      rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k_y).u j_y) u_seam, hu_dj] at htri; linarith
  have hSeamDisc_ret : F_base '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2)) ⊆ S1.B.swarmRetainedBase S1.ρ k_y := by
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩
    let p_s : StandardHandle := (⟨u_seam, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
    exact ⟨handleToEuc4 p_s, ⟨p_s, hu_ret, rfl⟩, rfl⟩
  have hKarr_disj : Disjoint (F_base '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2))) K_arr_cl := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, hEq⟩
    by_cases hv1 : 1 < ‖v'‖
    · have hT : F_base (euc2ProdToEuc4 (u_seam, v)) ∈ (S1.T k_y).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq k_y]
        exact Or.inl (hSeamDisc_ret ⟨_, ⟨(u_seam, v), ⟨rfl, hv⟩, rfl⟩, rfl⟩)
      exact Set.disjoint_left.mp Sph.hArr_disj_obs
        ⟨_, ⟨(u', v'), ⟨hu', hv1, mem_closedBall_zero_iff.mp hv'⟩, rfl⟩, hEq⟩
        (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k_y, hT⟩)))))
    · push Not at hv1
      have hu'_str : u' ∈ cdx25B_strictBase S1 k_y :=
        Sph.hBox_ret u' (Metric.closedBall_subset_closedBall (by linarith [Sph.hρ_lt_box, Sph.hρ_pos]) hu')
      have hu'' := cdx25B_straightening_strict Sph.toS31CSub25PuncturedDualSphere hu'_str.1 hu'_str.2 (v := v')
      change F_base (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u', v'))) = _ at hEq
      rw [cdx25B_normal_preserving_apply Sph.Φ_str Sph.hΦ_snd] at hEq
      set u'' := euc4FstCLM (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u', v')))
      let p_s : StandardHandle := (⟨u_seam, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
      let p'' : StandardHandle := (⟨u'', mem_closedBall_zero_iff.mpr hu''.1.le⟩, ⟨v', mem_closedBall_zero_iff.mpr hv1⟩)
      have hp_eq := hFbase_ok.2.2.2.2.1 ⟨p'', fun m => (hu''.2 m).le, rfl⟩ ⟨p_s, hu_ret, rfl⟩ hEq
      have hu_eq : u'' = u_seam := by simpa [handleToEuc4, s31c_euc4Fst_euc2Prod] using congrArg euc4FstCLM hp_eq
      have hjj := hu''.2 j_y
      rw [hu_eq, hu_dj] at hjj; exact lt_irrefl _ hjj
  -- ==========================================================================
  -- STEP 3: Forward cone torus clearance (`c_cone`, `Z_tor_away`, `r_cone_tor`)
  -- ==========================================================================
  let c_cone : ℝ := min (1 / 4) (c_out / (8 * M_T))
  have hccone0 : 0 < c_cone := lt_min (by norm_num) (by positivity)
  have hccone_14 : c_cone ≤ 1 / 4 := min_le_left _ _
  have hccone_out : c_cone ≤ c_out / (8 * M_T) := min_le_right _ _
  obtain ⟨Z_tor_away, r_cone_tor, hZaway_cl, hZaway_disj, hrconetor0, hCone_clear⟩ :=
    s31c_cone_clear_torus k_y j_y isB hVF_ret hVF_inj hW_open hΦ_cd hW_eq hΦ_disc
      hδ₀ hε₀ (by linarith) hcA hMT1 hccone0 hBox_sub hBd hLip hAT_low hD0 hOrth
      (fun v hv => le_trans hcout.le (hOut v hv))
  -- ==========================================================================
  -- STEP 4: Seam-disc fixed-obstacle & own-neck clearance (`r_fix`, `ε_fix`)
  -- ==========================================================================
  let Z_exit_path : Set M := (S1.t k_y).torusMap j_y ''
    (s31cShellExitClosedSet isB (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
      (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) sgn (Spec.δ_exit x j) ∪
     s31cMerTubeModelPath isB (Spec.τ_star x j) (Spec.φ_star x j)
      (Spec.r_gap x j) (Spec.r_cross x j) (Spec.r_seam x j))
  let Z_drop_hi : Set M := (S1.t k_y).torusMap j_y ''
    s31cMerTubeSeamDropClosedSet isB (1 + ε_drop) (Spec.r_seam x j)
  have hZexit_cl : IsClosed Z_exit_path := by
    have hdom : s31cShellExitClosedSet isB (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
        (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) sgn (Spec.δ_exit x j) ∪
       s31cMerTubeModelPath isB (Spec.τ_star x j) (Spec.φ_star x j)
        (Spec.r_gap x j) (Spec.r_cross x j) (Spec.r_seam x j) ⊆ (S1.t k_y).torusOpenDom j_y := by
      rintro z (hz | hz)
      · rw [s31c_shellExitClosedSet_eq _ _ _ _ _ _ _ _ _ hR.1.le] at hz
        rcases hz with hz | ⟨q, rfl⟩
        · exact Spec.hVinj_dom t (Spec.hExit_sub_Vinj x j hz)
        · exact Spec.hVinj_dom t (hBdryV x j q)
      · exact Spec.hVinj_dom t (Spec.hPath_sub_Vinj x j hz)
    exact (((s31c_isCompact_shellExitClosedSet _ _ _ _ _ _ _ _ hR.2.1).union
      (s31c_isCompact_merTubeModelPath _ _ _ _ _ _)).image_of_continuousOn
      (((S1.t k_y).htor_cd j_y).continuousOn.mono hdom)).isClosed
  have hZexit_disj : Disjoint (F_base '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2))) Z_exit_path := by
    rw [Set.disjoint_left]
    rintro pt hpt ⟨z, hz | hz, rfl⟩
    · have hRet := hSeamDisc_ret hpt
      have hT : (S1.t k_y).torusMap j_y z ∈ (S1.T k_y).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq k_y]; exact Or.inl hRet
      rw [s31c_shellExitClosedSet_eq _ _ _ _ _ _ _ _ _ hR.1.le] at hz
      rcases hz with hz | ⟨q, rfl⟩
      · exact Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨z, Or.inl hz, rfl⟩
          (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k_y, hT⟩))))
      · have hbB : (S1.t k_y).torusMap j_y (s2bShellPinched isB (Spec.τ_star x j) (Spec.φ_star x j)
            (Spec.s_star x j) (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) sgn (torusBasisBMap q)) ∈ Z_body := by
          rw [← Spec.hbB_shell x j q]; exact Set.mem_iUnion.mpr ⟨x, s31c_bB_range_subset_bodyEnv Body x j ⟨q, rfl⟩⟩
        exact Set.disjoint_left.mp (Spec.hBody_disj_retBase k_y) hbB hRet
    · have hT : (S1.t k_y).torusMap j_y z ∈ (S1.T k_y).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq k_y]; exact Or.inl (hSeamDisc_ret hpt)
      exact Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨z, Or.inr hz, rfl⟩
        (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k_y, hT⟩))))
  have hDropHi_sub : s31cMerTubeSeamDropClosedSet isB (1 + ε_drop) (Spec.r_seam x j) ⊆
      s31cMerTubeSeamDropSet isB (Spec.r_seam x j) := by
    rintro _ ⟨r_v, u, hu, hr1, hr2, rfl⟩
    exact ⟨r_v, u, hu, by linarith, hr2, rfl⟩
  have hZdropHi_cl : IsClosed Z_drop_hi :=
    ((s31c_isCompact_seamDropClosedSet isB (1 + ε_drop) (Spec.r_seam x j)).image_of_continuousOn
      (((S1.t k_y).htor_cd j_y).continuousOn.mono
        (hDropHi_sub.trans ((Spec.hSeamDrop_sub_Vinj x j).trans (Spec.hVinj_dom t))))).isClosed
  have hZdropHi_disj : Disjoint (F_base '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2))) Z_drop_hi := by
    rw [Set.disjoint_left]
    rintro pt hpt ⟨z, hz, rfl⟩
    have hT : (S1.t k_y).torusMap j_y z ∈ (S1.T k_y).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq k_y]; exact Or.inl (hSeamDisc_ret hpt)
    exact Set.disjoint_left.mp (Spec.hSeamDrop_disj_obs x j) ⟨z, hDropHi_sub hz, rfl⟩
      (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k_y, hT⟩))))
  let Z_extra_seam : Set M :=
    Set.range Sph.D_sph.disc.framing ∪ K_arr_cl ∪ Z_tor_away ∪ Z_exit_path ∪ Z_drop_hi
  have hZextra_cl : IsClosed Z_extra_seam :=
    ((((isCompact_range Sph.D_sph.disc.framing.continuous).isClosed.union hKarr_cl).union
      hZaway_cl).union hZexit_cl).union hZdropHi_cl
  have hZextra_disj : Disjoint (F_base '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2))) Z_extra_seam := by
    have hSph_d : Disjoint (F_base '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2))) (Set.range Sph.D_sph.disc.framing) :=
      (Sph.hFraming_disj_stage1 k_y).symm.mono_left
        (hSeamDisc_ret.trans (by rw [S1.stage1_thickening_eq k_y]; exact subset_union_left))
    exact (((hSph_d.union_right hKarr_disj).union_right hZaway_disj).union_right hZexit_disj).union_right hZdropHi_disj
  obtain ⟨r_fix, ε_fix, hrfix0, hεfix0, hεfix_le, hBox_disj_fix, hSeamClear⟩ :=
    s31c_seamDisc_clear_allFixed Body k_y Sph hFull own hOwn (fun m hmk => hRetNS m k_y hmk) hCL
      j_y hPar_y z_seam hVF_open hVF_ret (Spec.hUmer_open x j) hRoom_Umer hZextra_cl hZextra_disj
  -- ==========================================================================
  -- STEP 5: Choose `r_cone`, `ε_cap` and build cusp- & torus-clear `(Sph', A)`
  -- ==========================================================================
  have hOther_gap : ∃ r_oth : ℝ, 0 < r_oth ∧
      ∀ m : Fin (S1.C k_y).g, m ≠ j_y → r_oth ≤ ‖u_seam - (S1.C k_y).u m‖ - (S1.δ k_y).1 m := by
    let S_oth : Finset (Fin (S1.C k_y).g) := Finset.univ.erase j_y
    by_cases hne : S_oth.Nonempty
    · refine ⟨S_oth.inf' hne (fun m => ‖u_seam - (S1.C k_y).u m‖ - (S1.δ k_y).1 m), ?_, fun m hmj => ?_⟩
      · rw [Finset.lt_inf'_iff]; intro m hm
        have hmj : m ≠ j_y := Finset.ne_of_mem_erase hm
        have hg := (S1.C k_y).size_gap (S1.δ k_y) (Ne.symm hmj)
        have htri := norm_add_le ((S1.C k_y).u j_y - u_seam) (u_seam - (S1.C k_y).u m)
        rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k_y).u j_y) u_seam, hu_dj] at htri; linarith
      · exact Finset.inf'_le (f := fun m => ‖u_seam - (S1.C k_y).u m‖ - (S1.δ k_y).1 m)
          (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩)
    · refine ⟨1, zero_lt_one, fun m hmj => False.elim (hne ⟨m, Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩⟩)⟩
  obtain ⟨r_oth, hroth0, hroth_le⟩ := hOther_gap
  let r_cone : ℝ := min r_fix (min r_cone_tor (min ((1 - ‖u_seam‖) / 2) (r_oth / 2)))
  have hrcone0 : 0 < r_cone := lt_min hrfix0 (lt_min hrconetor0 (lt_min (by linarith) (by positivity)))
  have hrcone_fix : r_cone ≤ r_fix := min_le_left _ _
  have hrcone_tor : r_cone ≤ r_cone_tor := (min_le_right _ _).trans (min_le_left _ _)
  have hCone_strict : ∀ u : Euc 2, ‖u - u_seam‖ < r_cone → 0 < inner ℝ (u - u_seam) z_seam.1 →
      u ∈ cdx25B_strictBase S1 k_y := fun u hu hin => by
    have hu1 : ‖u‖ < 1 := by
      have hle : r_cone ≤ (1 - ‖u_seam‖) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have htri := norm_add_le (u - u_seam) u_seam
      rw [sub_add_cancel] at htri; linarith
    refine ⟨hu1, fun m => ?_⟩
    by_cases hmj : m = j_y
    · subst hmj
      have hdecomp : u - (S1.C k_y).u m = (u - u_seam) + (S1.δ k_y).1 m • z_seam.1 := by
        dsimp only [u_seam]; abel
      have hsq : ‖u - (S1.C k_y).u m‖ ^ 2 =
          ‖u - u_seam‖ ^ 2 + 2 * ((S1.δ k_y).1 m * inner ℝ (u - u_seam) z_seam.1) + ((S1.δ k_y).1 m) ^ 2 := by
        rw [hdecomp, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hδj0.le,
          norm_eq_one_of_boundaryS1 z_seam, mul_one]
        ring
      have hprod : 0 < (S1.δ k_y).1 m * inner ℝ (u - u_seam) z_seam.1 := mul_pos hδj0 hin
      nlinarith only [hsq, hprod, sq_nonneg ‖u - u_seam‖, norm_nonneg (u - (S1.C k_y).u m), hδj0]
    · have hle : r_cone ≤ r_oth / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have htri := norm_add_le (u_seam - u) (u - (S1.C k_y).u m)
      rw [sub_add_sub_cancel, norm_sub_rev u_seam u] at htri
      linarith [hroth_le m hmj]
  let ε_cap : ℝ := min (ε_fix / 2) (min (ε_drop / 2) (min (Sph.ε_punc / 2) ((Spec.r_seam x j - 1) / 2)))
  have hεcap0 : 0 < ε_cap :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith [Sph.hε_pos]) (by linarith [hR.2.2.1])))
  have hεcap_lt_Sph : ε_cap < Sph.ε_punc :=
    lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith [Sph.hε_pos])
  have hεcap_fix : ε_cap ≤ ε_fix / 2 := min_le_left _ _
  have hεcap_drop : ε_cap ≤ ε_drop / 2 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨Sph', hSph'_core, hSph'_coreMap, hSph'_range, A, hA, hAR_lt_cap, hCusp_lt,
    hHsnd, hHfix, hΨ_strict, hBand_disj_tor, hArr'_sub_Sph⟩ :=
    s31c_baseTurnReady_cuspAndTorusClear Body k_y Sph hFull own hOwn (fun m hmk => hRetNS m k_y hmk)
      hCL j_y z_seam (Spec.hUmer_open x j) hRoom_Umer (Spec.hUmer_small x j)
      hZtor_cl (fun u v hu hv => hZtor_strict Sph.toS31CSub25PuncturedDualSphere u v hu hv)
      (T_base := r_cone / 2) (ε_cap := ε_cap) (r_cusp := r_cone) (C_cusp := 64 * M_T)
      (by positivity) (by linarith) hεcap0 hεcap_lt_Sph hrcone0 (by positivity)
      (hBox_disj_fix.mono_left (Metric.closedBall_subset_closedBall hrcone_fix))
  have hAt0 : 0 < A.t := hA.2.1
  have hAt_lt : A.t < r_cone / 2 := hA.2.2.1
  -- ==========================================================================
  -- STEP 6: Pick `flipW`, build `C_base`, `V_punc`, `S_dual`, and `K_A1_env`
  -- ==========================================================================
  have hM0_bij : Function.Bijective ((s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, 0))).comp (s31cSeamL sgn_L)) :=
    (hΦ_deriv_raw 0 (by simp)).2.1.comp (s31cSeamL_bijective sgn_L)
  obtain ⟨flipW, hdet0⟩ := s31c_exists_seam_flipW hM0_bij
  obtain ⟨_, a_exit, δ_out, R_out, C_base, hδout0, hRout1, hRout_eq, _, ha_exit_sub, _,
    hCb_in, hCb_out, hCb_ann, hCb_open⟩ :=
    childBAnn_lifted_vertical_baseBridge4D Body k_y Sph' j_y z_seam (r_cone / 2) (Spec.U_mer x j) A hA
      (δ_loc := A.t / 4) (by positivity) flipW
  have hRout_lt_cap : R_out < 1 + ε_cap := by linarith [hRout_eq, hA.2.2.2.2.1, hAR_lt_cap]
  have hCusp_Rout : 64 * M_T * (R_out - 1) ^ 2 < A.t := by rwa [hRout_eq]
  have hA_val_ext : A.Valid Body k_y Sph' j_y z_seam (A.t + 1) (Spec.U_mer x j) :=
    ⟨hA.1, hA.2.1, by linarith, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨V_punc, S_dual, hVpunc_open, hVpunc_img, hbpunc_Vpunc, hVpunc_K, hVpunc_body,
    hVpunc_stage1, hVpunc_ext, hVpunc_exact, hSdual_eq, hSdual_sub, hMerS⟩ :=
    s31c_sub25_build_Vpunc_and_Sdual hFull Body Spec x j Sph Sph' A hA_val_ext hArr'_sub_Sph hArr_disj_locFill flipW
  -- Geometry of `ball a_seam_t (A.t / 4)`:
  let a_seam_t : Euc 2 := (S1.C k_y).u j_y + ((S1.δ k_y).1 j_y + A.t) • z_seam.1
  have haseam_eq : a_seam_t = u_seam + A.t • z_seam.1 := by dsimp only [a_seam_t, u_seam]; rw [add_smul]; abel
  have hBallAt_props : ∀ u ∈ Metric.closedBall a_seam_t (A.t / 4),
      ‖u - u_seam‖ < r_cone ∧
      (3 / 4 : ℝ) * A.t ≤ inner ℝ (u - u_seam) z_seam.1 ∧
      c_cone * ‖u - u_seam‖ < inner ℝ (u - u_seam) z_seam.1 := fun u hu => by
    have hd : ‖u - a_seam_t‖ ≤ A.t / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu_sub : u - u_seam = (u - a_seam_t) + A.t • z_seam.1 := by rw [haseam_eq]; abel
    have hnorm_le : ‖u - u_seam‖ ≤ (5 / 4 : ℝ) * A.t := by
      have htri := norm_add_le (u - a_seam_t) (A.t • z_seam.1)
      rw [← hu_sub, norm_smul, Real.norm_of_nonneg hAt0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one] at htri
      linarith
    have hinner_ge : (3 / 4 : ℝ) * A.t ≤ inner ℝ (u - u_seam) z_seam.1 := by
      rw [hu_sub, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_one_of_boundaryS1 z_seam]
      have hab : |inner ℝ (u - a_seam_t) z_seam.1| ≤ A.t / 4 := by
        calc |inner ℝ (u - a_seam_t) z_seam.1| ≤ ‖u - a_seam_t‖ * ‖z_seam.1‖ := abs_real_inner_le_norm _ _
          _ = ‖u - a_seam_t‖ := by rw [norm_eq_one_of_boundaryS1 z_seam, mul_one]
          _ ≤ A.t / 4 := hd
      simp only [conj_trivial, one_pow, mul_one]
      linarith [(abs_le.mp hab).1]
    refine ⟨by linarith, hinner_ge, ?_⟩
    have h1 : c_cone * ‖u - u_seam‖ ≤ (1 / 4 : ℝ) * ((5 / 4 : ℝ) * A.t) :=
      mul_le_mul hccone_14 hnorm_le (norm_nonneg _) (by norm_num)
    linarith
  -- Open forward-cone master room `V_cone_open`:
  let U_cone_open : Set Euc4 :=
    {q : Euc4 | ‖euc4FstCLM q - u_seam‖ < r_cone ∧
      c_cone * ‖euc4FstCLM q - u_seam‖ < inner ℝ (euc4FstCLM q - u_seam) z_seam.1 ∧
      1 < ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ < 1 + ε_fix}
  have hUcone_open : IsOpen U_cone_open :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt (continuous_const.mul (euc4FstCLM.continuous.sub continuous_const).norm)
        ((euc4FstCLM.continuous.sub continuous_const).inner continuous_const)).inter
        ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
         (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  have hUcone_VF : U_cone_open ⊆ V_F := fun q hq => by
    have h1 := hSeamClear (euc4FstCLM q) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq.1.le.trans hrcone_fix))
      (euc4SndCLM q) (mem_closedBall_zero_iff.mpr hq.2.2.2.le)
    rw [euc2ProdToEuc4_euc4ToEuc2Prod q] at h1; exact h1.1
  let V_cone_open : Set M := F_base '' U_cone_open
  have hVcone_open : IsOpen V_cone_open :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hFbase_ok.1 hFbase_ok.2.1 hFbase_ok.2.2.1 hUcone_open
      (hUcone_VF.trans hVF_sub_UF)
  have hVcone_clear :
      V_cone_open ⊆ Spec.U_mer x j ∧
      Disjoint V_cone_open (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      Disjoint V_cone_open Z_body ∧
      Disjoint V_cone_open (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∧
      Disjoint V_cone_open (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∧
      Disjoint V_cone_open (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint V_cone_open (Set.range Sph.D_sph.disc.framing) := by
    have hClear_pt : ∀ q ∈ U_cone_open,
        F_base q ∈ Spec.U_mer x j ∧
        F_base q ∉ cdx25B_baseAnnulusFixedObs Body k_y ∧
        F_base q ∉ cdx25B_allLocalAndCollar S1 k_y ∧
        (∀ l : Qv.Q.S.κ, F_base q ∉ (S1.T l).stage.toThickened.thickening) ∧
        F_base q ∉ Set.range Sph.D_sph.disc.framing ∧
        F_base q ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k_y := fun q hq => by
      have hS := hSeamClear (euc4FstCLM q) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq.1.le.trans hrcone_fix))
        (euc4SndCLM q) (mem_closedBall_zero_iff.mpr hq.2.2.2.le)
      rw [euc2ProdToEuc4_euc4ToEuc2Prod q] at hS
      have hin0 : 0 < inner ℝ (euc4FstCLM q - u_seam) z_seam.1 :=
        lt_of_le_of_lt (mul_nonneg hccone0.le (norm_nonneg _)) hq.2.1
      have hstr := hCone_strict (euc4FstCLM q) hq.1 hin0
      have hC := hCone_clear (euc4FstCLM q) (euc4SndCLM q) (by rw [euc2ProdToEuc4_euc4ToEuc2Prod q]; exact hS.1)
        hq.2.2.1 (lt_of_lt_of_le hq.1 hrcone_tor) hq.2.1 (by rw [euc2ProdToEuc4_euc4ToEuc2Prod q]; intro hz; exact hS.2.2.2.2.2.2.1 (Or.inl (Or.inl (Or.inr hz))))
      rw [euc2ProdToEuc4_euc4ToEuc2Prod q] at hC
      refine ⟨hS.2.1, hS.2.2.1, hS.2.2.2.1, fun l => ?_, fun h => hS.2.2.2.2.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl h)))),
        hS.2.2.2.2.2.2.2 hstr.1.le⟩
      by_cases hlk : l = k_y
      · subst hlk; rw [S1.stage1_thickening_eq l]
        rintro (hret | htor)
        · exact hC.1 hret
        · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp htor
          by_cases hmj : m = j_y
          · subst hmj; exact hC.2 hm
          · exact hS.2.2.2.2.2.1 m hmj hm
      · exact hS.2.2.2.2.1 l hlk
    have hStage : Disjoint V_cone_open (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) := by
      rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ h; obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h
      exact (hClear_pt q hq).2.2.2.1 l hl
    have hLocal : Disjoint V_cone_open (cdx25B_allLocalAndCollar S1 k_y) :=
      Set.disjoint_left.mpr fun _ ⟨q, hq, rfl⟩ h => (hClear_pt q hq).2.2.1 h
    refine ⟨fun _ ⟨q, hq, rfl⟩ => (hClear_pt q hq).1,
      Set.disjoint_left.mpr fun _ ⟨q, hq, rfl⟩ h => (hClear_pt q hq).2.1 (Or.inl (Or.inl (Or.inl h))),
      Set.disjoint_left.mpr fun _ ⟨q, hq, rfl⟩ h => (hClear_pt q hq).2.1 (Or.inl (Or.inl (Or.inr h))),
      hStage, s31c_clear_v5cExt_of_stage1_and_localCollar k_y hStage hLocal x.1, ?_,
      Set.disjoint_left.mpr fun _ ⟨q, hq, rfl⟩ h => (hClear_pt q hq).2.2.2.2.1 h⟩
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ h
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hm
    rcases hm with hns | ⟨u, _, rfl⟩
    · by_cases hmk : m = k_y
      · subst hmk; exact (hClear_pt q hq).2.2.2.2.2 hns
      · exact (hClear_pt q hq).2.1 (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, hns⟩))
    · exact (hClear_pt q hq).2.1 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr ⟨u, rfl⟩⟩)))
  -- Compact Stage-A1 envelope `K_A1_env` (depends ONLY on `A`, `R_out`, BEFORE `ε_seam`!):
  let R_a1_hi : ℝ := 1 + (3 / 2 : ℝ) * (R_out - 1)
  have hRa1_gt : R_out < R_a1_hi := by dsimp only [R_a1_hi]; linarith
  have hRa1_le_fix : R_a1_hi < 1 + ε_fix := by dsimp only [R_a1_hi]; linarith [hRout_lt_cap, hεcap_fix, hεfix0]
  have hRa1_le_drop : R_a1_hi < 1 + ε_drop := by dsimp only [R_a1_hi]; linarith [hRout_lt_cap, hεcap_drop, hεdrop0]
  let K_A1_box : Set Euc4 := euc2ProdToEuc4 ''
    (Metric.closedBall a_seam_t (A.t / 4) ×ˢ Metric.closedBall (0 : Euc 2) R_a1_hi)
  have hKA1_sub_VF : K_A1_box ⊆ V_F := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact (hSeamClear u (mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hBallAt_props u hu).1.le.trans hrcone_fix))
      v (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans hRa1_le_fix.le))).1
  let K_A1_env : Set M := F_base '' K_A1_box
  have hKA1_cpt : IsCompact K_A1_env :=
    (((isCompact_closedBall a_seam_t (A.t / 4)).prod (isCompact_closedBall (0 : Euc 2) R_a1_hi)).image
      euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hFbase_ok.2.1.continuousOn.mono (hKA1_sub_VF.trans hVF_sub_UF))
  have hKA1_disj_seam : Disjoint (F_base '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2))) K_A1_env := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨_, v₁⟩, ⟨rfl, hv₁⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩, hEq⟩
    have h1 := hVF_ret ⟨(u_seam, v₁), ⟨⟨hu_lt1.le, hu_ret⟩, hv₁⟩, rfl⟩
    have h2 := hKA1_sub_VF ⟨(u₂, v₂), ⟨hu₂, hv₂⟩, rfl⟩
    have harg := hVF_inj h1 h2 hEq.symm
    have hueq : u_seam = u₂ := by simpa [s31c_euc4Fst_euc2Prod] using congrArg euc4FstCLM harg
    have hin := (hBallAt_props u₂ hu₂).2.1
    rw [← hueq, sub_self, inner_zero_left] at hin; linarith
  have hKA1_disj_tor : Disjoint K_A1_env (s31cZTorusAvoid Body Spec x j) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ ⟨z, ((hz | hz) | hz), hEq⟩
    · have hS := hSeamClear u (mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hBallAt_props u hu).1.le.trans hrcone_fix))
        v (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans hRa1_le_fix.le))
      exact hS.2.2.2.2.2.2.1 (Or.inl (Or.inr ⟨z, Or.inl hz, hEq⟩))
    · have hS := hSeamClear u (mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hBallAt_props u hu).1.le.trans hrcone_fix))
        v (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans hRa1_le_fix.le))
      exact hS.2.2.2.2.2.2.1 (Or.inl (Or.inr ⟨z, Or.inr hz, hEq⟩))
    · rcases hz with ⟨r_v, u₁, hu₁, hr1, hr2, rfl⟩
      by_cases hhi : 1 + ε_drop ≤ r_v
      · have hS := hSeamClear u (mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hBallAt_props u hu).1.le.trans hrcone_fix))
          v (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans hRa1_le_fix.le))
        exact hS.2.2.2.2.2.2.1 (Or.inr ⟨_, ⟨r_v, u₁, hu₁, hhi, hr2, rfl⟩, hEq⟩)
      · push Not at hhi
        let q_d : Euc4 := euc2ProdToEuc4 (s31cSeamP0, r_v • u₁)
        have hnr : ‖r_v • u₁‖ = r_v := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hu₁, mul_one]
        have hqd_box : q_d ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
          ⟨by simp [q_d, s31c_euc4Fst_euc2Prod, hδ₀.le], by simp [q_d, s31c_euc4Snd_euc2Prod, hnr]; linarith⟩
        obtain ⟨hΦ_VF, hΦ_eq⟩ := hW_eq q_d (hBox_sub hqd_box)
        dsimp only [q_d, s31cSeamP0] at hΦ_eq
        rw [s31cMerTubeChart4D_apply] at hΦ_eq
        have hEq_base : F_base (Φ_tr q_d) = F_base (euc2ProdToEuc4 (u, v)) := hΦ_eq.trans hEq
        have harg := hVF_inj hΦ_VF (hKA1_sub_VF ⟨(u, v), ⟨hu, hv⟩, rfl⟩) hEq_base
        have hu_eq : euc4FstCLM (Φ_tr q_d) = u := by simpa [s31c_euc4Fst_euc2Prod] using congrArg euc4FstCLM harg
        have hv_eq : euc4SndCLM (Φ_tr q_d) = v := by simpa [s31c_euc4Snd_euc2Prod] using congrArg euc4SndCLM harg
        have hT1 := s31c_seamTrans_T1_approx hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc hLip hD0
          (q := s31cSeamP0) (v := r_v • u₁) (by simp [hδ₀.le]) (by rw [hnr]; linarith)
        have hT2 := s31c_seamTrans_T2_approx hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc hBd hLip hD0
          (q := s31cSeamP0) (v := r_v • u₁) (by simp [hδ₀.le]) (by rw [hnr]; linarith)
        dsimp only at hT1 hT2
        simp only [sub_self, map_zero, sub_zero, norm_zero, mul_zero, add_zero, zero_add, hnr,
          max_eq_right (by linarith : (0 : ℝ) ≤ r_v - 1)] at hT1 hT2
        rw [show euc2ProdToEuc4 (s31cSeamP0, r_v • u₁) = q_d from rfl, hu_eq] at hT1
        rw [show euc2ProdToEuc4 (s31cSeamP0, r_v • u₁) = q_d from rfl, hv_eq] at hT2
        have hv_le : ‖v‖ ≤ R_a1_hi := mem_closedBall_zero_iff.mp hv
        have hrv_bd : r_v - 1 ≤ 2 * (R_out - 1) := by
          have hrev := norm_sub_norm_le (r_v • u₁) v
          rw [hnr, norm_sub_rev] at hrev
          have hsq : M_T * (r_v - 1) ^ 2 ≤ (1 / 4 : ℝ) * (r_v - 1) := by
            have h1 : M_T * (r_v - 1) ≤ 1 / 4 := by nlinarith only [hhi, hεdrop_MT, hMT0]
            nlinarith only [h1, hr1]
          dsimp only [R_a1_hi] at hv_le; linarith
        have hu_norm : ‖u - u_seam‖ ≤ 4 * M_T * (R_out - 1) ^ 2 := by
          have hsq : (r_v - 1) ^ 2 ≤ 4 * (R_out - 1) ^ 2 := by nlinarith only [hr1, hrv_bd, hRout1]
          nlinarith only [hT1, hsq, hMT0]
        have hin := (hBallAt_props u hu).2.1
        have hin_le : inner ℝ (u - u_seam) z_seam.1 ≤ ‖u - u_seam‖ := by
          calc inner ℝ (u - u_seam) z_seam.1 ≤ |inner ℝ (u - u_seam) z_seam.1| := le_abs_self _
            _ ≤ ‖u - u_seam‖ * ‖z_seam.1‖ := abs_real_inner_le_norm _ _
            _ = ‖u - u_seam‖ := by rw [norm_eq_one_of_boundaryS1 z_seam, mul_one]
        linarith [hCusp_Rout]
  -- ==========================================================================
  -- STEP 7: Compactness radii around `s31cSeamDisc4D` clearing `C_base`, `K_A1_env`, and inside `Spec.V_inj t`
  -- ==========================================================================
  have hCb_cpt : IsCompact (C_base.F '' cdx25B_annulus) :=
    cdx25B_annulus_compact.image_of_continuousOn (C_base.hcd.continuousOn.mono C_base.hSub)
  have hCb_disj_stage1 : Disjoint (C_base.F '' cdx25B_annulus) (S1.T k_y).stage.toThickened.thickening := by
    refine Disjoint.mono_left hCb_ann (Set.image_union _ _ _ ▸ Disjoint.union_left ?_ ?_)
    · exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.mono_right
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k_y).trans
          (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
    · exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_right
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k_y).trans
          (subset_union_right.trans subset_union_left))
  have hDisc_open_clear : ∃ r_sm : ℝ, 0 < r_sm ∧ r_sm ≤ min δ₀ ε_drop ∧
      ∀ q ∈ s31cSeamBox s31cSeamP0 r_sm (1 + r_sm),
        s31cMerTubeChart4D isB q ∈ Spec.V_inj t ∧
        F_base (Φ_tr q) ∉ C_base.F '' cdx25B_annulus ∧
        F_base (Φ_tr q) ∉ K_A1_env := by
    let O_sm : Set Euc4 :=
      (s31cMerTubeChart4D isB ⁻¹' Spec.V_inj t) ∩
      (W_tr ∩ (F_base ∘ Φ_tr) ⁻¹' (C_base.F '' cdx25B_annulus ∪ K_A1_env)ᶜ)
    have hFΦ_cont : ContinuousOn (F_base ∘ Φ_tr) W_tr :=
      (hFbase_ok.2.1.continuousOn.mono hVF_sub_UF).comp hΦ_cd.continuousOn (fun q hq => (hW_eq q hq).1)
    have hOsm_open : IsOpen O_sm :=
      ((Spec.hVinj_open t).preimage (s31cMerTubeChart4D_contDiff isB).continuous).inter
        (hFΦ_cont.isOpen_inter_preimage hW_open (hCb_cpt.isClosed.union hKA1_cpt.isClosed).isOpen_compl)
    have hDisc_Osm : s31cSeamDisc4D ⊆ O_sm := by
      rintro q ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      have hsc_mod : s31cMerTubeChart4D isB (euc2ProdToEuc4 (s31cSeamP0, v)) ∈ modelPuncturedTorus4D := by
        dsimp only [s31cSeamP0]; rw [s31cMerTubeChart4D_apply]
        exact ⟨((s31cMerTubeSeamPt isB).1, ⟨v, hv⟩), ⟨le_of_eq (s31cMerTubeSeamPt isB).2.symm, trivial⟩, rfl⟩
      have hmem_disc : F_base (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) ∈
          F_base '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2)) := by
        rw [hΦ_disc v hv1]; exact ⟨_, ⟨(u_seam, v), ⟨rfl, hv⟩, rfl⟩, rfl⟩
      refine ⟨Spec.hMod_Vinj t hsc_mod, hW_disc ⟨(s31cSeamP0, v), ⟨rfl, hv⟩, rfl⟩, ?_⟩
      rintro (hcb | ha1)
      · have hT : F_base (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) ∈ (S1.T k_y).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq k_y]; exact Or.inl (hSeamDisc_ret hmem_disc)
        exact Set.disjoint_left.mp hCb_disj_stage1 hcb hT
      · exact Set.disjoint_left.mp hKA1_disj_seam hmem_disc ha1
    obtain ⟨r_th, hrth0, hrth_sub⟩ := s31cSeamDisc4D_isCompact.exists_thickening_subset_open hOsm_open hDisc_Osm
    let r_sm : ℝ := min (r_th / 4) (min δ₀ ε_drop)
    refine ⟨r_sm, lt_min (by positivity) (lt_min hδ₀ hεdrop0), min_le_right _ _, fun q hq => ?_⟩
    have hq_th : q ∈ Metric.thickening r_th s31cSeamDisc4D := by
      rw [Metric.mem_thickening_iff]
      let v_p := s31cRadProj2 (euc4SndCLM q)
      refine ⟨euc2ProdToEuc4 (s31cSeamP0, v_p),
        ⟨(s31cSeamP0, v_p), ⟨rfl, mem_closedBall_zero_iff.mpr (s31cRadProj2_norm_le _)⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsp : q - euc2ProdToEuc4 (s31cSeamP0, v_p) =
          euc2ProdToEuc4 (euc4FstCLM q - s31cSeamP0, euc4SndCLM q - v_p) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod q]
        change euc2ProdToEuc4CLM (euc4FstCLM q, euc4SndCLM q) - euc2ProdToEuc4CLM (s31cSeamP0, v_p) =
          euc2ProdToEuc4CLM (euc4FstCLM q - s31cSeamP0, euc4SndCLM q - v_p)
        rw [← map_sub]; rfl
      have hsq := v0_euc4_norm_sq_split (euc2ProdToEuc4 (euc4FstCLM q - s31cSeamP0, euc4SndCLM q - v_p))
      simp only [s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod] at hsq
      have hnle : ‖euc2ProdToEuc4 (euc4FstCLM q - s31cSeamP0, euc4SndCLM q - v_p)‖ ≤
          ‖euc4FstCLM q - s31cSeamP0‖ + ‖euc4SndCLM q - v_p‖ := by
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (euc4FstCLM q - s31cSeamP0, euc4SndCLM q - v_p)),
          norm_nonneg (euc4FstCLM q - s31cSeamP0), norm_nonneg (euc4SndCLM q - v_p)]
      rw [hsp, s31cRadProj2_sub_norm] at hnle ⊢
      have hrle : max 0 (‖euc4SndCLM q‖ - 1) ≤ r_sm := max_le (by linarith [hrth0, hδ₀, hεdrop0, min_le_left (r_th / 4) (min δ₀ ε_drop)]) (by linarith [hq.2])
      have hsm_th : r_sm ≤ r_th / 4 := min_le_left _ _
      linarith [hq.1]
    have hqO := hrth_sub hq_th
    exact ⟨hqO.1, fun h => hqO.2.2 (Or.inl h), fun h => hqO.2.2 (Or.inr h)⟩
  obtain ⟨r_sm, hrsm0, hrsm_le, hBox_sm_clear⟩ := hDisc_open_clear
  -- ==========================================================================
  -- STEP 8: Choose explicit closed-form `(c_L, ε_seam, δ_w_max)`, define `K_A2B_env`, build `C_tor`, `B`, `A2`, `A1`
  -- ==========================================================================
  let C_st : ℝ := s31cSmoothTransDerivBound
  have hCst1 : 1 ≤ C_st := s31cSmoothTransDerivBound_ge_one
  let c_L : ℝ := min (1 / 2) (1 / (640 * M_T * C_st))
  have hcL0 : 0 < c_L := lt_min (by norm_num) (by positivity)
  have hcL_half : c_L ≤ 1 / 2 := min_le_left _ _
  have hcL_Cst : M_T * c_L ≤ 1 / (640 * C_st) := by
    have h1 : c_L ≤ 1 / (640 * M_T * C_st) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 640 * M_T * C_st)).mp h1
    have h3 : M_T * c_L * (640 * C_st) ≤ 1 := by linarith
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 640 * C_st)).mpr h3
  have hcL_24 : M_T * c_L ≤ 1 / 24 := hcL_Cst.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hCst1])
  let ε_seam : ℝ :=
    min (1 / 16)
    (min ((R_out - 1) / 8)
    (min ((Spec.r_seam x j - 1) / 8)
    (min (r_sm / 8)
    (min (r_cone / (8 * M_T))
    (min (A.t / (2 * c_out * c_L))
    (min (1 / (4608 * M_T * C_st))
    (min (c_A / (256 * M_T ^ 2))
         (c_out * c_L / (512 * M_T)))))))))
  have hεs0 : 0 < ε_seam :=
    lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith [hR.2.2.1])
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
        (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))))
  have hεs_16 : ε_seam ≤ 1 / 16 := min_le_left _ _
  have hεs_Rout : 4 * ε_seam < R_out - 1 := by
    have : ε_seam ≤ (R_out - 1) / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hεs_rseam : 1 + 4 * ε_seam < Spec.r_seam x j := by
    have : ε_seam ≤ (Spec.r_seam x j - 1) / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hεs_rsm : 4 * ε_seam < r_sm := by
    have : ε_seam ≤ r_sm / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hεs_rcone : 4 * M_T * ε_seam ≤ r_cone / 2 := by
    have h1 : ε_seam ≤ r_cone / (8 * M_T) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M_T)).mp h1
    linarith
  have hεs_At : c_out * c_L * ε_seam ≤ A.t / 2 := by
    have h1 : ε_seam ≤ A.t / (2 * c_out * c_L) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c_out * c_L)).mp h1
    linarith
  have hεs_Cst : 4608 * M_T * C_st * ε_seam ≤ 1 := by
    have h1 : ε_seam ≤ 1 / (4608 * M_T * C_st) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4608 * M_T * C_st)).mp h1
    linarith
  have hεs_cA : 4 * M_T * ε_seam ≤ c_A / (64 * M_T) := by
    have h1 : ε_seam ≤ c_A / (256 * M_T ^ 2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * M_T ^ 2)).mp h1
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 64 * M_T)]
    nlinarith only [h2, hMT0]
  have hεs_cusp : 512 * M_T * ε_seam ≤ c_out * c_L := by
    have h1 : ε_seam ≤ c_out * c_L / (512 * M_T) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * M_T)).mp h1
    linarith
  let L_push : ℝ := c_L * ε_seam
  have hLp0 : 0 < L_push := mul_pos hcL0 hεs0
  have hLp_eps : L_push ≤ ε_seam / 2 := by dsimp only [L_push]; nlinarith only [hcL_half, hεs0]
  have hLp_ang : L_push ≤ s31cMerTubeSeamAngle / 4 := by
    linarith [hLp_eps, hεs_16, s31cMerTubeSeamAngle_ge_quarter]
  let r_mid : ℝ := 1 + 3 * ε_seam
  let r_mid_hi : ℝ := 1 + (7 / 2 : ℝ) * ε_seam
  let δ_w_max : ℝ :=
    min (c_A / (64 * M_T ^ 2))
    (min (1 / (64 * M_T))
    (min (ε_seam / (256 * M_T * C_st))
         (3 * c_out * c_L * ε_seam / (32 * M_T))))
  have hδwmax0 : 0 < δ_w_max := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  -- Compact envelope `K_A2B_env` for `A2`, `B`, `V_2`, `V_3` (built BEFORE calling `C_tor`!):
  let K_A2B_box : Set Euc4 := euc2ProdToEuc4 ''
    ((Metric.closedBall u_seam r_cone ∩ {u : Euc 2 | (1 / 4 : ℝ) * c_out * c_L * ε_seam ≤ inner ℝ (u - u_seam) z_seam.1}) ×ˢ
     Metric.closedBall (0 : Euc 2) (1 + 4 * ε_seam))
  have hKA2B_sub_VF : K_A2B_box ⊆ V_F := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu, _⟩, hv⟩, rfl⟩
    exact (hSeamClear u (Metric.closedBall_subset_closedBall hrcone_fix hu) v
      (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans (by linarith [hεs_Rout, hRout_lt_cap, hεcap_fix, hεfix0])))).1
  let K_A2B_env : Set M := F_base '' K_A2B_box
  have hKA2B_cpt : IsCompact K_A2B_env := by
    have hU_cpt : IsCompact (Metric.closedBall u_seam r_cone ∩
        {u : Euc 2 | (1 / 4 : ℝ) * c_out * c_L * ε_seam ≤ inner ℝ (u - u_seam) z_seam.1}) :=
      (isCompact_closedBall u_seam r_cone).inter_right
        (isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
    exact ((hU_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + 4 * ε_seam))).image
      euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hFbase_ok.2.1.continuousOn.mono (hKA2B_sub_VF.trans hVF_sub_UF))
  have hKA2B_disj_tor : Disjoint K_A2B_env (s31cZTorusAvoid Body Spec x j) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨hu, hu_in⟩, hv⟩, rfl⟩, rfl⟩ ⟨z, ((hz | hz) | hz), hEq⟩
    · have hS := hSeamClear u (Metric.closedBall_subset_closedBall hrcone_fix hu) v
        (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans (by linarith [hεs_Rout, hRout_lt_cap, hεcap_fix, hεfix0])))
      exact hS.2.2.2.2.2.2.1 (Or.inl (Or.inr ⟨z, Or.inl hz, hEq⟩))
    · have hS := hSeamClear u (Metric.closedBall_subset_closedBall hrcone_fix hu) v
        (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans (by linarith [hεs_Rout, hRout_lt_cap, hεcap_fix, hεfix0])))
      exact hS.2.2.2.2.2.2.1 (Or.inl (Or.inr ⟨z, Or.inr hz, hEq⟩))
    · rcases hz with ⟨r_v, u₁, hu₁, hr1, hr2, rfl⟩
      by_cases hhi : 1 + ε_drop ≤ r_v
      · have hS := hSeamClear u (Metric.closedBall_subset_closedBall hrcone_fix hu) v
          (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans (by linarith [hεs_Rout, hRout_lt_cap, hεcap_fix, hεfix0])))
        exact hS.2.2.2.2.2.2.1 (Or.inr ⟨_, ⟨r_v, u₁, hu₁, hhi, hr2, rfl⟩, hEq⟩)
      · push Not at hhi
        let q_d : Euc4 := euc2ProdToEuc4 (s31cSeamP0, r_v • u₁)
        have hnr : ‖r_v • u₁‖ = r_v := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hu₁, mul_one]
        have hqd_box : q_d ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
          ⟨by simp [q_d, s31c_euc4Fst_euc2Prod, hδ₀.le], by simp [q_d, s31c_euc4Snd_euc2Prod, hnr]; linarith⟩
        obtain ⟨hΦ_VF, hΦ_eq⟩ := hW_eq q_d (hBox_sub hqd_box)
        dsimp only [q_d, s31cSeamP0] at hΦ_eq
        rw [s31cMerTubeChart4D_apply] at hΦ_eq
        have harg := hVF_inj hΦ_VF (hKA2B_sub_VF ⟨(u, v), ⟨⟨hu, hu_in⟩, hv⟩, rfl⟩) (hΦ_eq.trans hEq)
        have hu_eq : euc4FstCLM (Φ_tr q_d) = u := by simpa [s31c_euc4Fst_euc2Prod] using congrArg euc4FstCLM harg
        have hv_eq : euc4SndCLM (Φ_tr q_d) = v := by simpa [s31c_euc4Snd_euc2Prod] using congrArg euc4SndCLM harg
        have hT1 := s31c_seamTrans_T1_approx hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc hLip hD0
          (q := s31cSeamP0) (v := r_v • u₁) (by simp [hδ₀.le]) (by rw [hnr]; linarith)
        have hT2 := s31c_seamTrans_T2_approx hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc hBd hLip hD0
          (q := s31cSeamP0) (v := r_v • u₁) (by simp [hδ₀.le]) (by rw [hnr]; linarith)
        dsimp only at hT1 hT2
        simp only [sub_self, map_zero, sub_zero, norm_zero, mul_zero, add_zero, zero_add, hnr,
          max_eq_right (by linarith : (0 : ℝ) ≤ r_v - 1)] at hT1 hT2
        rw [show euc2ProdToEuc4 (s31cSeamP0, r_v • u₁) = q_d from rfl, hu_eq] at hT1
        rw [show euc2ProdToEuc4 (s31cSeamP0, r_v • u₁) = q_d from rfl, hv_eq] at hT2
        have hv_le : ‖v‖ ≤ 1 + 4 * ε_seam := mem_closedBall_zero_iff.mp hv
        have hrv_bd : r_v - 1 ≤ 6 * ε_seam := by
          have hrev := norm_sub_norm_le (r_v • u₁) v
          rw [hnr, norm_sub_rev] at hrev
          have hsq : M_T * (r_v - 1) ^ 2 ≤ (1 / 4 : ℝ) * (r_v - 1) := by
            have h1 : M_T * (r_v - 1) ≤ 1 / 4 := by nlinarith only [hhi, hεdrop_MT, hMT0]
            nlinarith only [h1, hr1]
          linarith
        have hu_norm : ‖u - u_seam‖ ≤ 36 * M_T * ε_seam ^ 2 := by
          have hsq : (r_v - 1) ^ 2 ≤ 36 * ε_seam ^ 2 := by nlinarith only [hr1, hrv_bd, hεs0]
          nlinarith only [hT1, hsq, hMT0]
        have hin_le : inner ℝ (u - u_seam) z_seam.1 ≤ ‖u - u_seam‖ := by
          calc inner ℝ (u - u_seam) z_seam.1 ≤ |inner ℝ (u - u_seam) z_seam.1| := le_abs_self _
            _ ≤ ‖u - u_seam‖ * ‖z_seam.1‖ := abs_real_inner_le_norm _ _
            _ = ‖u - u_seam‖ := by rw [norm_eq_one_of_boundaryS1 z_seam, mul_one]
        have hcusp_contra : 36 * M_T * ε_seam ^ 2 < (1 / 4 : ℝ) * c_out * c_L * ε_seam := by
          nlinarith only [hεs_cusp, hεs0, hMT0, hcout, hcL0]
        linarith
  -- Define `W_path` subtracting ALL closed obstacles AND `Set.range Sph'.D_sph.disc.framing ∪ C_base ∪ K_A1_env ∪ K_A2B_env`!
  let Z_Wpath_obs : Set M :=
    stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
    (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    SwarmV5Close.v5cStage1ExtObstacle S1 x.1 ∪
    (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
    Set.range Sph'.D_sph.disc.framing ∪ C_base.F '' cdx25B_annulus ∪ K_A1_env ∪ K_A2B_env
  have hZWpath_cl : IsClosed Z_Wpath_obs :=
    ((((((((Qv.Q.S.isClosed_obstacleW.union Spec.hBody_union_cl).union
      (s31c_isClosed_allStage1Thick (S1 := S1))).union
      (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1)).union
      (s31c_isClosed_allExactDualCores hFull)).union
      (isCompact_range Sph'.D_sph.disc.framing.continuous).isClosed).union
      hCb_cpt.isClosed).union hKA1_cpt.isClosed).union hKA2B_cpt.isClosed
  let W_path : Set Euc4 := Spec.V_inj t ∩ (S1.t k_y).torusMap j_y ⁻¹' (Spec.U_mer x j \ Z_Wpath_obs)
  have hWpath_open : IsOpen W_path :=
    ((((S1.t k_y).htor_cd j_y).continuousOn.mono (Spec.hVinj_dom t)).isOpen_inter_preimage
      (Spec.hVinj_open t) ((Spec.hUmer_open x j).sdiff hZWpath_cl))
  have hCb_disj_Ztor : Disjoint (C_base.F '' cdx25B_annulus) (s31cZTorusAvoid Body Spec x j) :=
    Disjoint.mono_left hCb_ann (Set.image_union _ _ _ ▸ Disjoint.union_left
      (hArr_disj_tor.mono_left hArr'_sub_Sph) hBand_disj_tor)
  have hPath_sub_W : s31cMerTubeModelPath isB (Spec.τ_star x j) (Spec.φ_star x j)
      (Spec.r_gap x j) (Spec.r_cross x j) (Spec.r_seam x j) ⊆ W_path := fun z hz => by
    refine ⟨Spec.hPath_sub_Vinj x j hz, Spec.hUmer_exit_path x j ⟨z, Or.inr hz, rfl⟩, ?_⟩
    have hZtor_mem : (S1.t k_y).torusMap j_y z ∈ s31cZTorusAvoid Body Spec x j := ⟨z, Or.inl (Or.inr hz), rfl⟩
    rintro ((((((((hK | hB) | hS) | hE) | hD) | hSp) | hCb) | hA1) | hA2)
    · exact Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨z, Or.inr hz, rfl⟩ (Or.inl (Or.inl (Or.inl hK)))
    · exact Set.disjoint_left.mp (Spec.hPath_disj_body x j) ⟨z, hz, rfl⟩ hB
    · exact Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨z, Or.inr hz, rfl⟩ (Or.inl (Or.inl (Or.inr hS)))
    · exact Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨z, Or.inr hz, rfl⟩ (Or.inl (Or.inr hE))
    · exact Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨z, Or.inr hz, rfl⟩ (Or.inr hD)
    · exact Set.disjoint_left.mp hSph_disj_tor (hSph'_range hSp) hZtor_mem
    · exact Set.disjoint_left.mp hCb_disj_Ztor hCb hZtor_mem
    · exact Set.disjoint_left.mp hKA1_disj_tor hA1 hZtor_mem
    · exact Set.disjoint_left.mp hKA2B_disj_tor hA2 hZtor_mem
  have hDrop_sub_W : s31cMerTubeSeamDropSet isB (Spec.r_seam x j) ⊆ W_path := fun z hz => by
    refine ⟨Spec.hSeamDrop_sub_Vinj x j hz, Spec.hSeamDrop_sub_Umer x j ⟨z, hz, rfl⟩, ?_⟩
    have hZtor_mem : (S1.t k_y).torusMap j_y z ∈ s31cZTorusAvoid Body Spec x j := by
      rcases hz with ⟨r_v, u, hu, hr1, hr2, rfl⟩
      exact ⟨_, Or.inr ⟨r_v, u, hu, hr1.le, hr2, rfl⟩, rfl⟩
    rintro ((((((((hK | hB) | hS) | hE) | hD) | hSp) | hCb) | hA1) | hA2)
    · exact Set.disjoint_left.mp (Spec.hSeamDrop_disj_obs x j) ⟨z, hz, rfl⟩ (Or.inl (Or.inl (Or.inl hK)))
    · exact Set.disjoint_left.mp (Spec.hSeamDrop_disj_body x j) ⟨z, hz, rfl⟩ hB
    · exact Set.disjoint_left.mp (Spec.hSeamDrop_disj_obs x j) ⟨z, hz, rfl⟩ (Or.inl (Or.inl (Or.inr hS)))
    · exact Set.disjoint_left.mp (Spec.hSeamDrop_disj_obs x j) ⟨z, hz, rfl⟩ (Or.inl (Or.inr hE))
    · exact Set.disjoint_left.mp (Spec.hSeamDrop_disj_obs x j) ⟨z, hz, rfl⟩ (Or.inr hD)
    · exact Set.disjoint_left.mp hSph_disj_tor (hSph'_range hSp) hZtor_mem
    · exact Set.disjoint_left.mp hCb_disj_Ztor hCb hZtor_mem
    · exact Set.disjoint_left.mp hKA1_disj_tor hA1 hZtor_mem
    · exact Set.disjoint_left.mp hKA2B_disj_tor hA2 hZtor_mem
  -- BUILD `C_tor` (Stage-1 torus tube)!
  obtain ⟨α_exit, r_end, c_tail, δ_w, η_ov, U_tor_raw, Φ_tor_raw,
    hαex_lo, hαex_hi, hrend_lo, hrend_hi, hctail0, hδw0, hδw_le, hηov0, hηov_64, _,
    hUtor_open, hUtor_sub, hΦtor_cd, hΦtor_bij, hΦtor_inj, hΦtor_bB, hΦtor_tail, hΦtor_range⟩ :=
    s31c_exists_stage1_torus_merTube4D isB (Spec.hp_params x j) (Spec.hτ_pos x j) sgn hR
      hWpath_open hPath_sub_W hDrop_sub_W hεs0 hεs_rseam hεs_16 hLp0 hLp_ang hLp_eps hδwmax0
  have hδw_max : δ_w ≤ δ_w_max := hδw_le.trans (min_le_left _ _)
  have hδw_Lp16 : δ_w ≤ L_push / 16 := hδw_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  -- Corner-box properties for `C_tor`:
  let Box_cor : Set Euc4 := {q : Euc4 |
    s31cMerTubeSeamAlpha - L_push / 4 ≤ q 0 ∧ q 0 ≤ s31cMerTubeSeamAlpha + 2 * L_push ∧
    |q 1| ≤ δ_w ∧ 1 + ε_seam / 2 ≤ ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ ≤ 1 + (5 / 2 : ℝ) * ε_seam}
  have hBoxCor_props : ∀ q ∈ Box_cor,
      q ∈ s31cSeamBox s31cSeamP0 r_sm (1 + r_sm) ∧
      q ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ∧
      ‖euc4FstCLM q - s31cSeamP0‖ ≤ 4 * (α_exit - s31cMerTubeSeamAlpha) ∧
      ‖euc4FstCLM (Φ_tr q) - u_seam‖ ≤ r_cone ∧
      1 < ‖euc4SndCLM (Φ_tr q)‖ ∧
      ‖euc4SndCLM (Φ_tr q)‖ ≤ 1 + (11 / 4 : ℝ) * ε_seam := fun q hq => by
    have hq0_abs : |q 0 - s31cMerTubeSeamAlpha| ≤ 2 * L_push := abs_le.mpr ⟨by linarith [hq.1, hLp0], by linarith [hq.2.1]⟩
    have hq_dist : ‖euc4FstCLM q - s31cSeamP0‖ ≤ (33 / 16 : ℝ) * L_push := by
      have hsq : ‖euc4FstCLM q - s31cSeamP0‖ ^ 2 = (q 0 - s31cMerTubeSeamAlpha) ^ 2 + (q 1) ^ 2 := by
        have h0 : (euc4FstCLM q) 0 = q 0 := rfl
        have h1 : (euc4FstCLM q) 1 = q 1 := rfl
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [s31cSeamP0, h0, h1, Real.norm_eq_abs, sq_abs]
      have h1 : (q 0 - s31cMerTubeSeamAlpha) ^ 2 ≤ (2 * L_push) ^ 2 := by
        nlinarith only [sq_abs (q 0 - s31cMerTubeSeamAlpha), hq0_abs, abs_nonneg (q 0 - s31cMerTubeSeamAlpha), hLp0]
      have h2 : (q 1) ^ 2 ≤ (L_push / 16) ^ 2 := by
        nlinarith only [sq_abs (q 1), hq.2.2.1, hδw_Lp16, abs_nonneg (q 1), hLp0]
      nlinarith only [hsq, h1, h2, norm_nonneg (euc4FstCLM q - s31cSeamP0), hLp0]
    have hq_sm : q ∈ s31cSeamBox s31cSeamP0 r_sm (1 + r_sm) :=
      ⟨hq_dist.trans (by linarith [hLp_eps, hεs_rsm]), hq.2.2.2.2.trans (by linarith [hεs_rsm])⟩
    have hq_box : q ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
      ⟨hq_sm.1.trans (hrsm_le.trans (min_le_left _ _)),
       hq_sm.2.trans (by linarith [hrsm_le.trans (min_le_right _ _), hεdrop_le_ε0, hε₀])⟩
    have hT1 := s31c_seamTrans_T1_approx hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc hLip hD0 hq_box.1 hq_box.2
    have hT2 := s31c_seamTrans_T2_approx hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc hBd hLip hD0 hq_box.1 hq_box.2
    have hq_eta : euc2ProdToEuc4 (euc4FstCLM q, euc4SndCLM q) = q := euc2ProdToEuc4_euc4ToEuc2Prod q
    dsimp only at hT1 hT2; rw [hq_eta] at hT1 hT2
    have hρ_le : max 0 (‖euc4SndCLM q‖ - 1) ≤ (5 / 2 : ℝ) * ε_seam := max_le (by positivity) (by linarith [hq.2.2.2.2])
    have hρ_sq : (max 0 (‖euc4SndCLM q‖ - 1)) ^ 2 ≤ (25 / 4 : ℝ) * ε_seam ^ 2 := by
      have h0 : 0 ≤ max (0 : ℝ) (‖euc4SndCLM q‖ - 1) := le_max_left _ _
      nlinarith only [h0, hρ_le, hεs0]
    have hT2_err : ‖euc4SndCLM (Φ_tr q) - euc4SndCLM q‖ ≤ ε_seam / 4 := by
      have h1 : M_T * ((33 / 16 : ℝ) * L_push) ≤ ε_seam / 8 := by
        dsimp only [L_push]; nlinarith only [hcL_24, hεs0, hMT0]
      have h2 : M_T * ((25 / 4 : ℝ) * ε_seam ^ 2) ≤ ε_seam / 8 := by
        nlinarith only [hεs_Cst, hCst1, hεs0, hMT0]
      nlinarith only [hT2, hq_dist, hρ_sq, h1, h2, hMT0]
    have hv_lo : 1 < ‖euc4SndCLM (Φ_tr q)‖ := by
      have hrev := norm_sub_norm_le (euc4SndCLM q) (euc4SndCLM q - euc4SndCLM (Φ_tr q))
      rw [sub_sub_cancel, norm_sub_rev] at hrev; linarith [hq.2.2.2.1]
    have hv_hi : ‖euc4SndCLM (Φ_tr q)‖ ≤ 1 + (11 / 4 : ℝ) * ε_seam := by
      have htri := norm_add_le (euc4SndCLM (Φ_tr q) - euc4SndCLM q) (euc4SndCLM q)
      rw [sub_add_cancel] at htri; linarith [hq.2.2.2.2]
    have hu_hi : ‖euc4FstCLM (Φ_tr q) - u_seam‖ ≤ r_cone := by
      let v_p := s31cRadProj2 (euc4SndCLM q)
      have hvp_box : euc2ProdToEuc4 (s31cSeamP0, v_p) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
        ⟨by simp [s31c_euc4Fst_euc2Prod, hδ₀.le], by simp [s31c_euc4Snd_euc2Prod]; linarith [s31cRadProj2_norm_le (euc4SndCLM q), hε₀]⟩
      have hA_le : ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) (euc4FstCLM q - s31cSeamP0)‖ ≤
          M_T * ‖euc4FstCLM q - s31cSeamP0‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (s31cSeam_block_norm_le (hBd _ hvp_box)).1 (norm_nonneg _))
      have htri := norm_add_le (euc4FstCLM (Φ_tr q) - u_seam - s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) (euc4FstCLM q - s31cSeamP0))
        (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) (euc4FstCLM q - s31cSeamP0))
      rw [sub_add_cancel] at htri
      have hq_2ε : ‖euc4FstCLM q - s31cSeamP0‖ ≤ 2 * ε_seam := by linarith [hq_dist, hLp_eps]
      have hq_sq : ‖euc4FstCLM q - s31cSeamP0‖ ^ 2 ≤ 4 * ε_seam ^ 2 := by nlinarith only [hq_2ε, norm_nonneg (euc4FstCLM q - s31cSeamP0), hεs0]
      have hmul : max 0 (‖euc4SndCLM q‖ - 1) * ‖euc4FstCLM q - s31cSeamP0‖ ≤ 5 * ε_seam ^ 2 := by
        nlinarith only [hρ_le, le_max_left (0 : ℝ) (‖euc4SndCLM q‖ - 1), hq_2ε, norm_nonneg (euc4FstCLM q - s31cSeamP0), hεs0]
      have hsum : 2 * ε_seam + (25 / 4 : ℝ) * ε_seam ^ 2 + 5 * ε_seam ^ 2 + 4 * ε_seam ^ 2 ≤ 4 * ε_seam := by
        nlinarith only [hεs0, hεs_16]
      nlinarith only [htri, hT1, hA_le, hq_2ε, hρ_sq, hmul, hq_sq, hsum, hεs_rcone, hrcone0, hMT0]
    exact ⟨hq_sm, hq_box, hq_dist.trans (by linarith [hαex_lo, hLp0]), hu_hi, hv_lo, hv_hi⟩
  -- Reparameterize `Φ_tor_raw` on `[1, 3/2] → [5/4, 3/2]` via `cdx25B2_radAffine (5/4) (2/5)` and lift by `(S1.t k_y).torusMap j_y`:
  let J_tor : Euc4 → Euc4 := cdx25B2_radAffine (5 / 4) (2 / 5)
  let D_tor_aff : Set Euc4 := cdx25B2_radAffineDom (2 / 5)
  obtain ⟨hJtor_cd, hJtor_bij, hJtor_inj⟩ := cdx25B2_radAffine_regular (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 2 / 5)
  have hJtor_band : ∀ z ∈ cdx25B_annulus, z ∈ D_tor_aff ∧
      5 / 4 ≤ ‖(euc4ToEuc2Prod (J_tor z)).1‖ ∧ ‖(euc4ToEuc2Prod (J_tor z)).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod (J_tor z)).2‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (J_tor z)).1‖ = 5 / 4 + (1 / 2 : ℝ) * (‖(euc4ToEuc2Prod z).1‖ - 1) := fun z hz => by
    have hD : z ∈ D_tor_aff := ⟨by linarith [hz.1], by linarith [hz.1]⟩
    have hn := cdx25B2_radAffine_norm (c := 5 / 4) (L := 2 / 5) (by norm_num) hD
    have hs : ‖(euc4ToEuc2Prod (J_tor z)).2‖ ≤ 1 := by rw [cdx25B2_radAffine_snd]; exact hz.2.2
    refine ⟨hD, by linarith [hz.1], by linarith [hz.2.1], hs, by linarith⟩
  have hΦtor_Vinj : ∀ z ∈ cdx25B_annulus, Φ_tor_raw (J_tor z) ∈ Spec.V_inj t := fun z hz => by
    have hb := hJtor_band z hz
    by_cases h32 : ‖(euc4ToEuc2Prod (J_tor z)).1‖ < 3 / 2
    · rcases hΦtor_range (J_tor z) (by linarith [hb.2.1, hηov0]) h32 hb.2.2.2.1 with (h1 | h2) | ⟨q, hq, hEq⟩
      · exact Spec.hExit_sub_Vinj x j h1
      · exact h2.1
      · rw [← hEq]; exact (hBox_sm_clear q (hBoxCor_props q hq).1).1
    · have heq32 : ‖(euc4ToEuc2Prod (J_tor z)).1‖ = 3 / 2 := le_antisymm hb.2.2.1 (not_lt.mp h32)
      obtain ⟨q, hq⟩ := cdx25B2_at_radius (3 / 2) (by norm_num) heq32 hb.2.2.2.1
      rw [hq, hΦtor_bB q]; exact hBdryV x j q
  let U_tor_m : Set Euc4 := U_tor_raw ∩ Φ_tor_raw ⁻¹' Spec.V_inj t
  have hUtorm_open : IsOpen U_tor_m := hΦtor_cd.continuousOn.isOpen_inter_preimage hUtor_open (Spec.hVinj_open t)
  have hTor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.t k_y).torusMap j_y ∘ Φ_tor_raw) U_tor_m :=
    (((S1.t k_y).htor_cd j_y).mono (Spec.hVinj_dom t)).comp (hΦtor_cd.mono inter_subset_left).contMDiffOn (fun _ hz => hz.2)
  have hTor_bij : ∀ z ∈ U_tor_m, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((S1.t k_y).torusMap j_y (Φ_tor_raw z)) ∘ ((S1.t k_y).torusMap j_y ∘ Φ_tor_raw)) z) := fun z hz => by
    let c := chartAt Euc4 ((S1.t k_y).torusMap j_y (Φ_tor_raw z))
    have hD1 : DifferentiableAt ℝ (c ∘ (S1.t k_y).torusMap j_y) (Φ_tor_raw z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (((S1.t k_y).htor_cd j_y).contMDiffAt (((S1.t k_y).htor_open j_y).mem_nhds (Spec.hVinj_dom t hz.2))))).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ Φ_tor_raw z := (hΦtor_cd.contDiffAt (hUtor_open.mem_nhds hz.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((c ∘ (S1.t k_y).torusMap j_y) ∘ Φ_tor_raw) z)
    rw [fderiv_comp z hD1 hD2]
    exact (((S1.t k_y).htor_bij j_y) _ (Spec.hVinj_dom t hz.2)).comp (hΦtor_bij z hz.1)
  obtain ⟨hWCtor_open, hCtor_cd, hCtor_bij⟩ :=
    cdx25B2_precomp_regular (cdx25B2_radAffineDom_open (2 / 5)) hUtorm_open hTor_cd hTor_bij hJtor_cd hJtor_bij
  let C_tor : Cdx25B2RegularAnnulus M := {
    U := D_tor_aff ∩ J_tor ⁻¹' U_tor_m
    F := ((S1.t k_y).torusMap j_y ∘ Φ_tor_raw) ∘ J_tor
    hU := hWCtor_open
    hSub := fun z hz => ⟨(hJtor_band z hz).1,
      hUtor_sub ⟨by linarith [(hJtor_band z hz).2.1, hηov0], (hJtor_band z hz).2.2.1, (hJtor_band z hz).2.2.2.1⟩,
      hΦtor_Vinj z hz⟩
    hcd := hCtor_cd
    hbij := hCtor_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => by
      have h1 := Spec.hVinj_inj t (hΦtor_Vinj z₁ hz₁) (hΦtor_Vinj z₂ hz₂) hEq
      have h2 := hΦtor_inj ⟨by linarith [(hJtor_band z₁ hz₁).2.1, hηov0], (hJtor_band z₁ hz₁).2.2.1, (hJtor_band z₁ hz₁).2.2.2.1⟩
        ⟨by linarith [(hJtor_band z₂ hz₂).2.1, hηov0], (hJtor_band z₂ hz₂).2.2.1, (hJtor_band z₂ hz₂).2.2.2.1⟩ h1
      exact hJtor_inj (hJtor_band z₁ hz₁).1 (hJtor_band z₂ hz₂).1 h2 }
  -- Boundary formulas for `C_tor`:
  let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
  have hCtor_in : ∀ q : attachingRegion,
      C_tor.F (handleToEuc4 q.1) = F_base (Φ_tr (euc2ProdToEuc4 (q_ex + δ_w • s31cSeamL sgn_L q.1.2.1, r_end • q.1.1.1))) := fun q => by
    have hJq : J_tor (handleToEuc4 q.1) = euc2ProdToEuc4 ((5 / 4 : ℝ) • q.1.1.1, q.1.2.1) := by
      have h1 := cdx25B2_radAffine_boundary (5 / 4) (2 / 5) zero_lt_one q
      simpa [J_tor, handleToEuc4] using h1
    have hnorm54 : ‖(5 / 4 : ℝ) • q.1.1.1‖ = 5 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have htail := hΦtor_tail (euc2ProdToEuc4 ((5 / 4 : ℝ) • q.1.1.1, q.1.2.1))
      (by simp [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm54]; linarith)
      (by simp [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm54]; linarith)
      (by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2)
    have harg_eq : euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit + s31cSgnVal sgn * δ_w * q.1.2.1 1, δ_w * q.1.2.1 0],
        (r_end - c_tail * (5 / 4 - 5 / 4)) • ((5 / 4 : ℝ)⁻¹ • ((5 / 4 : ℝ) • q.1.1.1))) =
        euc2ProdToEuc4 (q_ex + δ_w • s31cSeamL sgn_L q.1.2.1, r_end • q.1.1.1) := by
      congr 1; apply Prod.ext
      · ext i; fin_cases i
        · simp [q_ex, s31cSeamL_apply, s31cSgnVal, sgn_L]; ring
        · simp [q_ex, s31cSeamL_apply, sgn_L]
      · simp [smul_smul]
    have hbox_mem : euc2ProdToEuc4 (q_ex + δ_w • s31cSeamL sgn_L q.1.2.1, r_end • q.1.1.1) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
      refine ⟨?_, ?_⟩
      · simp only [s31c_euc4Fst_euc2Prod]
        have htri := norm_add_le (q_ex - s31cSeamP0) (δ_w • s31cSeamL sgn_L q.1.2.1)
        rw [show q_ex - s31cSeamP0 + δ_w • s31cSeamL sgn_L q.1.2.1 = q_ex + δ_w • s31cSeamL sgn_L q.1.2.1 - s31cSeamP0 by abel] at htri
        have hqex_d : ‖q_ex - s31cSeamP0‖ = α_exit - s31cMerTubeSeamAlpha := by
          have hsq : ‖q_ex - s31cSeamP0‖ ^ 2 = (α_exit - s31cMerTubeSeamAlpha) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q_ex, s31cSeamP0, Real.norm_eq_abs, sq_abs]
          nlinarith only [hsq, norm_nonneg (q_ex - s31cSeamP0), hαex_lo, hLp0]
        have hdw_d : ‖δ_w • s31cSeamL sgn_L q.1.2.1‖ ≤ δ_w := by
          rw [norm_smul, Real.norm_of_nonneg hδw0.le, s31cSeamL_norm]
          exact mul_le_of_le_one_right hδw0.le (mem_closedBall_zero_iff.mp q.1.2.2)
        have hδ0_ge : r_sm ≤ δ₀ := hrsm_le.trans (min_le_left _ _)
        linarith [hαex_hi, hδw_Lp16, hLp_eps, hεs_rsm]
      · simp only [s31c_euc4Snd_euc2Prod, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ r_end),
          mem_sphere_zero_iff_norm.mp q.2, mul_one]
        linarith [hrend_hi, hεs_rsm, hrsm_le.trans (min_le_right _ _), hεdrop_le_ε0, hε₀]
    change (S1.t k_y).torusMap j_y (Φ_tor_raw (J_tor (handleToEuc4 q.1))) = _
    rw [hJq]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm54] at htail
    rw [htail, harg_eq, (hW_eq _ (hBox_sub hbox_mem)).2]
  have hCtor_out : ∀ q : attachingRegion,
      C_tor.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((Body.branch x).bB j).map q := fun q => by
    have hJq : J_tor (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) := by
      have h1 := cdx25B2_radAffine_boundary (5 / 4) (2 / 5) (by norm_num : (0 : ℝ) < 3 / 2) q
      simpa [J_tor] using h1
    change (S1.t k_y).torusMap j_y (Φ_tor_raw (J_tor _)) = _
    rw [hJq, hΦtor_bB q, Spec.hbB_shell x j q]
  -- BUILD `B` (Stage-B seam-crossing adapter)!
  let L_ex : ℝ := α_exit - s31cMerTubeSeamAlpha
  have hLex_lo : (3 / 4 : ℝ) * L_push ≤ L_ex := by dsimp only [L_ex]; linarith
  have hLex_hi : L_ex ≤ (5 / 4 : ℝ) * L_push := by dsimp only [L_ex]; linarith
  have hLex0 : 0 < L_ex := by linarith
  let δ_room : ℝ := 3 * M_T * L_ex
  have hδroom0 : 0 < δ_room := by positivity
  have hδroom_le_rcone : δ_room ≤ r_cone := by
    dsimp only [δ_room]; have h1 : L_ex ≤ (5 / 8 : ℝ) * ε_seam := by linarith [hLex_hi, hLp_eps]
    nlinarith only [h1, hεs_rcone, hrcone0, hMT0]
  have hSmall1 : M_T * (L_ex + (r_mid - 1)) ≤ min (1 / 64) (c_A / (64 * M_T)) := by
    have hsum : L_ex + (r_mid - 1) ≤ 4 * ε_seam := by dsimp only [r_mid]; linarith [hLex_hi, hLp_eps]
    refine le_min ?_ ?_
    · have h1 : M_T * (4 * ε_seam) ≤ 1 / 64 := by nlinarith only [hεs_Cst, hCst1, hεs0, hMT0]
      nlinarith only [hsum, h1, hMT0]
    · nlinarith only [hsum, hεs_cA, hMT0]
  have hSmall2 : M_T * δ_w ≤ min (c_A / 32) (min (1 / 64) (min (c_A / (64 * M_T))
      ((r_mid - r_end) / (256 * C_st)))) := by
    have hrm_re : ε_seam ≤ r_mid - r_end := by dsimp only [r_mid]; linarith
    have hd1 : M_T * δ_w ≤ c_A / (64 * M_T) := by
      have h1 : δ_w ≤ c_A / (64 * M_T ^ 2) := hδw_max.trans (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * M_T ^ 2)).mp h1
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 64 * M_T)]; nlinarith only [h2, hMT0]
    have hd2 : M_T * δ_w ≤ 1 / 64 := by
      have h1 : δ_w ≤ 1 / (64 * M_T) := hδw_max.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * M_T)).mp h1
      linarith
    have hd3 : M_T * δ_w ≤ (r_mid - r_end) / (256 * C_st) := by
      have h1 : δ_w ≤ ε_seam / (256 * M_T * C_st) :=
        hδw_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * M_T * C_st)).mp h1
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 256 * C_st)]; nlinarith only [h2, hrm_re, hCst1]
    have hd0 : M_T * δ_w ≤ c_A / 32 := hd1.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hcA, hMT1])
    exact le_min hd0 (le_min hd2 (le_min hd1 hd3))
  have hSmall3 : M_T * (L_ex + (r_mid - 1) ^ 2) ≤ (r_mid - r_end) / (256 * C_st) := by
    have hrm_re : ε_seam ≤ r_mid - r_end := by dsimp only [r_mid]; linarith
    have h1 : M_T * L_ex ≤ ε_seam / (512 * C_st) := by
      have ha : M_T * L_ex ≤ (5 / 4 : ℝ) * (M_T * c_L) * ε_seam := by
        dsimp only [L_push] at hLex_hi; nlinarith only [hLex_hi, hMT0]
      have hb : (5 / 4 : ℝ) * (1 / (640 * C_st)) = 1 / (512 * C_st) := by ring
      have hc : (5 / 4 : ℝ) * (M_T * c_L) ≤ 1 / (512 * C_st) := by rw [← hb]; linarith [hcL_Cst]
      calc M_T * L_ex ≤ (5 / 4 : ℝ) * (M_T * c_L) * ε_seam := ha
        _ ≤ (1 / (512 * C_st)) * ε_seam := mul_le_mul_of_nonneg_right hc hεs0.le
        _ = ε_seam / (512 * C_st) := by ring
    have h2 : M_T * (r_mid - 1) ^ 2 ≤ ε_seam / (512 * C_st) := by
      have ha : (r_mid - 1) ^ 2 = 9 * ε_seam ^ 2 := by dsimp only [r_mid]; ring
      rw [ha, le_div_iff₀ (by positivity : (0 : ℝ) < 512 * C_st)]
      have hb : 4608 * M_T * C_st * ε_seam * ε_seam ≤ 1 * ε_seam := mul_le_mul_of_nonneg_right hεs_Cst hεs0.le
      linarith
    have hsum : M_T * (L_ex + (r_mid - 1) ^ 2) ≤ ε_seam / (256 * C_st) := by
      have : ε_seam / (512 * C_st) + ε_seam / (512 * C_st) = ε_seam / (256 * C_st) := by ring
      linarith
    exact hsum.trans (div_le_div_of_nonneg_right hrm_re (by positivity))
  have hRoom_lo : M_T * ((r_mid - 1) ^ 2 + (r_mid - 1) * L_ex + L_ex ^ 2 + 2 * δ_w) ≤ (c_out / 2) * L_ex := by
    have h1 : (r_mid - 1) ^ 2 = 9 * ε_seam ^ 2 := by dsimp only [r_mid]; ring
    have h2 : (r_mid - 1) * L_ex ≤ 4 * ε_seam ^ 2 := by
      have : L_ex ≤ ε_seam := by linarith [hLex_hi, hLp_eps]
      dsimp only [r_mid]; nlinarith only [this, hεs0]
    have h3 : L_ex ^ 2 ≤ ε_seam ^ 2 := by
      have : L_ex ≤ ε_seam := by linarith [hLex_hi, hLp_eps]
      nlinarith only [this, hLex0, hεs0]
    have h4 : M_T * (14 * ε_seam ^ 2) ≤ (3 / 16 : ℝ) * c_out * c_L * ε_seam := by
      nlinarith only [hεs_cusp, hεs0, hMT0, hcout, hcL0]
    have h5 : M_T * (2 * δ_w) ≤ (3 / 16 : ℝ) * c_out * c_L * ε_seam := by
      have ha : δ_w ≤ 3 * c_out * c_L * ε_seam / (32 * M_T) :=
        hδw_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hb := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * M_T)).mp ha
      linarith
    have h6 : (3 / 8 : ℝ) * c_out * c_L * ε_seam ≤ (c_out / 2) * L_ex := by
      dsimp only [L_push] at hLex_lo; nlinarith only [hLex_lo, hcout]
    nlinarith only [h1, h2, h3, h4, h5, h6, hMT0]
  have hRoom_hi : M_T * (L_ex + (r_mid - 1) ^ 2 + (r_mid - 1) * L_ex + L_ex ^ 2 + 2 * δ_w) < δ_room := by
    have h1 : (c_out / 2) * L_ex ≤ M_T * L_ex := by nlinarith only [hcout_le_MT, hLex0]
    dsimp only [δ_room]; linarith [hRoom_lo, h1, mul_pos hMT0 hLex0]
  obtain ⟨U_B, Φ_B, hUB_open, hUB_sub, hΦB_cd, hΦB_bij, hΦB_inj, hB_in, hB_out, hB_range, hB_disj⟩ :=
    s31c_seam_stageB_adapter4D hδ₀ hε₀ hcA hcout hMT1 hW_open hBox_sub hΦ_cd hΦ_inj hΦ_disc
      hBd hLip hAT_low hD0 hOrth hOut sgn_L (by linarith) (by linarith) (by dsimp only [r_mid]; linarith)
      (by dsimp only [r_mid]; linarith [hrend_lo, hεs_rsm, hrsm_le.trans (min_le_right _ _), hεdrop_le_ε0, hε₀])
      (by dsimp only [r_mid]; linarith) hδw0 hδroom0
      (by linarith [hLex_hi, hδw_Lp16, hLp_eps, hεs_rsm, hrsm_le.trans (min_le_left _ _)])
      hSmall1 hSmall2 hSmall3 hRoom_lo hRoom_hi
  -- Verify `Φ_B '' cdx25B_annulus ⊆ U_cone_open` AND `K_A2B_box`:
  have hB_in_cone : ∀ z ∈ cdx25B_annulus, Φ_B z ∈ U_cone_open ∧ Φ_B z ∈ K_A2B_box := fun z hz => by
    obtain ⟨hu_ball, hu_in, hv1, hv_hi⟩ := hB_range z hz
    have hu_lt : ‖euc4FstCLM (Φ_B z) - u_seam‖ < δ_room := by simpa [Metric.mem_ball, dist_eq_norm] using hu_ball
    have hcc_lt : c_cone * ‖euc4FstCLM (Φ_B z) - u_seam‖ < inner ℝ (euc4FstCLM (Φ_B z) - u_seam) z_seam.1 := by
      have h1 : c_cone * ‖euc4FstCLM (Φ_B z) - u_seam‖ < c_cone * δ_room := mul_lt_mul_of_pos_left hu_lt hccone0
      have h2 : c_cone * δ_room ≤ (3 / 8 : ℝ) * c_out * L_ex := by
        dsimp only [δ_room]
        have ha : c_cone * (3 * M_T) ≤ (3 / 8 : ℝ) * c_out := by
          have hb := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M_T)).mp hccone_out
          linarith
        nlinarith only [ha, hLex0]
      linarith
    have hin_ge : (1 / 4 : ℝ) * c_out * c_L * ε_seam < inner ℝ (euc4FstCLM (Φ_B z) - u_seam) z_seam.1 := by
      dsimp only [L_push] at hLex_lo
      have h1 : (3 / 8 : ℝ) * c_out * c_L * ε_seam ≤ (c_out / 2) * L_ex := by nlinarith only [hLex_lo, hcout]
      have h2 : 0 < c_out * c_L * ε_seam := by positivity
      linarith
    have hv_lt_fix : ‖euc4SndCLM (Φ_B z)‖ < 1 + ε_fix := by
      change ‖(euc4ToEuc2Prod (Φ_B z)).2‖ ≤ r_mid at hv_hi
      dsimp only [r_mid] at hv_hi; linarith [hεs_Rout, hRout_lt_cap, hεcap_fix, hεfix0]
    refine ⟨⟨lt_of_lt_of_le hu_lt hδroom_le_rcone, hcc_lt, hv1, hv_lt_fix⟩, ?_⟩
    refine ⟨euc4ToEuc2Prod (Φ_B z), ⟨⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact (lt_of_lt_of_le hu_lt hδroom_le_rcone).le),
      hin_ge.le⟩, mem_closedBall_zero_iff.mpr (by dsimp only [r_mid] at hv_hi; linarith)⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩
  obtain ⟨hWB_open, hB_cd, hB_bij⟩ :=
    cdx25B2_precomp_regular hUB_open hVF_open (hFbase_ok.2.1.mono hVF_sub_UF)
      (fun z hz => hFbase_ok.2.2.1 z (hVF_sub_UF hz)) hΦB_cd hΦB_bij
  let Ann_B : Cdx25B2RegularAnnulus M := {
    U := U_B ∩ Φ_B ⁻¹' V_F
    F := F_base ∘ Φ_B
    hU := hWB_open
    hSub := fun z hz => ⟨hUB_sub hz, hUcone_VF (hB_in_cone z hz).1⟩
    hcd := hB_cd
    hbij := hB_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      hΦB_inj hz₁ hz₂ (hVF_inj (hUcone_VF (hB_in_cone z₁ hz₁).1) (hUcone_VF (hB_in_cone z₂ hz₂).1) hEq) }
  -- BUILD `A2` (slide from `a_exit` to `T₁(q_ex, 0)` + `GL⁺(2)` framing rotation at `[r_mid, r_mid_hi]`)!
  let H_out_2 : Set (Euc 2) := {u : Euc 2 | ‖u - u_seam‖ < r_cone ∧
    c_cone * ‖u - u_seam‖ < inner ℝ (u - u_seam) z_seam.1 ∧
    (1 / 4 : ℝ) * c_out * c_L * ε_seam < inner ℝ (u - u_seam) z_seam.1}
  have hH2_open : IsOpen H_out_2 :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm)
        ((continuous_id.sub continuous_const).inner continuous_const)).inter
        (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)))
  have hH2_conv : Convex ℝ H_out_2 := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    have hsub : (a • u₁ + b • u₂) - u_seam = a • (u₁ - u_seam) + b • (u₂ - u_seam) := by
      have : u_seam = (a + b) • u_seam := by rw [hab, one_smul]
      conv_lhs => rw [this, add_smul]
      abel
    have htri : ‖(a • u₁ + b • u₂) - u_seam‖ ≤ a * ‖u₁ - u_seam‖ + b * ‖u₂ - u_seam‖ := by
      rw [hsub]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hlin : inner ℝ ((a • u₁ + b • u₂) - u_seam) z_seam.1 =
        a * inner ℝ (u₁ - u_seam) z_seam.1 + b * inner ℝ (u₂ - u_seam) z_seam.1 := by
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left]; simp
    have hstrict : ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ < y₁ → x₂ < y₂ → a * x₁ + b * x₂ < a * y₁ + b * y₂ := fun x₁ y₁ x₂ y₂ h1 h2 => by
      by_cases ha0 : a = 0
      · subst ha0; simp at hab; subst hab; simpa using h2
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith only [hap, hb, h1, h2]
    refine ⟨lt_of_le_of_lt htri (by simpa [← add_mul, hab] using hstrict _ _ _ _ hu₁.1 hu₂.1),
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left htri hccone0.le) (by
        rw [hlin, mul_add, ← mul_assoc, mul_comm c_cone a, mul_assoc, ← mul_assoc, mul_comm c_cone b, mul_assoc]
        exact hstrict _ _ _ _ hu₁.2.1 hu₂.2.1),
      by rw [hlin]; simpa [← add_mul, hab] using hstrict _ _ _ _ hu₁.2.2 hu₂.2.2⟩
  have hH2_exit : Metric.closedBall a_exit δ_out ⊆ H_out_2 := fun u hu => by
    have hp := hBallAt_props u (Metric.ball_subset_closedBall (ha_exit_sub hu))
    exact ⟨hp.1, hp.2.2, by linarith [hp.2.1, hεs_At]⟩
  have hH2_tgt : ∀ w : Euc 2, ‖w‖ ≤ 1 →
      euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, 0))) +
        δ_w • (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, 0))).comp (s31cSeamL sgn_L) w ∈ H_out_2 := fun w hw => by
    let e0 : Euc 2 := WithLp.toLp 2 ![1, 0]
    have he0 : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
    let q : attachingRegion := ⟨(⟨e0, mem_closedBall_zero_iff.mpr he0.le⟩,
      ⟨w, mem_closedBall_zero_iff.mpr hw⟩), mem_sphere_zero_iff_norm.mpr he0⟩
    have hq_ann : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hB1 := hB_in q
    have hcon := (hB_in_cone _ hq_ann).1
    have hrg := (hB_range _ hq_ann).2.1
    have hu_eq : euc4FstCLM (Φ_B (handleToEuc4 q.1)) =
        euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, 0))) +
          δ_w • (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, 0))).comp (s31cSeamL sgn_L) w := by
      rw [hB1, s31c_euc4Fst_euc2Prod]; rfl
    rw [← hu_eq]
    have hin_gt : (1 / 4 : ℝ) * c_out * c_L * ε_seam < inner ℝ (euc4FstCLM (Φ_B (handleToEuc4 q.1)) - u_seam) z_seam.1 := by
      dsimp only [L_push] at hLex_lo
      have h1 : (3 / 8 : ℝ) * c_out * c_L * ε_seam ≤ (c_out / 2) * L_ex := by nlinarith only [hLex_lo, hcout]
      have h2 : 0 < c_out * c_L * ε_seam := by positivity
      linarith [hrg]
    exact ⟨hcon.1, hcon.2.1, hin_gt⟩
  have hdet_qex : 0 < LinearMap.det (((s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, 0))).comp (s31cSeamL sgn_L)).comp
      (tgReflY2D flipW)).toLinearMap := by
    have hqex_d : ‖q_ex - s31cSeamP0‖ ≤ δ₀ := by
      have hsq : ‖q_ex - s31cSeamP0‖ ^ 2 = L_ex ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q_ex, s31cSeamP0, L_ex, Real.norm_eq_abs, sq_abs]
      have : ‖q_ex - s31cSeamP0‖ = L_ex := by nlinarith only [hsq, norm_nonneg (q_ex - s31cSeamP0), hLex0]
      rw [this]; linarith [hLex_hi, hLp_eps, hεs_rsm, hrsm_le.trans (min_le_left _ _)]
    have h1 := s31c_seamTrans_det_const_sign hδ₀ hε₀ hcA hW_open hBox_sub hΦ_cd hAT_low sgn_L flipW
      (by simpa [ContinuousLinearMap.comp_assoc] using hdet0) hqex_d
    simpa [ContinuousLinearMap.comp_assoc] using h1
  obtain ⟨U_A2, Φ_A2, hUA2_open, hUA2_sub, hΦA2_cd, hΦA2_bij, hΦA2_inj, hA2_in, hA2_out, hA2_range⟩ :=
    s31c_seam_stageA_adapter4D
      (a_exit := a_exit) (a_tgt := euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, 0))))
      (M_tgt := (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, 0))).comp (s31cSeamL sgn_L))
      hδout0 hδw0 (by dsimp only [r_mid]; linarith) (by dsimp only [r_mid, r_mid_hi]; linarith)
      hH2_open hH2_conv hH2_exit hH2_tgt flipW hdet_qex
  have hA2_in_cone : ∀ z ∈ cdx25B_annulus, Φ_A2 z ∈ U_cone_open ∧ Φ_A2 z ∈ K_A2B_box := fun z hz => by
    obtain ⟨hu, hv_lo, hv_hi, _, _⟩ := hA2_range z hz
    have hv_lt_fix : ‖euc4SndCLM (Φ_A2 z)‖ < 1 + ε_fix := by
      change ‖(euc4ToEuc2Prod (Φ_A2 z)).2‖ ≤ r_mid_hi at hv_hi
      dsimp only [r_mid_hi] at hv_hi; linarith [hεs_Rout, hRout_lt_cap, hεcap_fix, hεfix0]
    refine ⟨⟨hu.1, hu.2.1, by dsimp only [r_mid] at hv_lo; linarith, hv_lt_fix⟩,
      ⟨euc4ToEuc2Prod (Φ_A2 z), ⟨⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hu.1.le), hu.2.2.le⟩,
        mem_closedBall_zero_iff.mpr (by dsimp only [r_mid_hi] at hv_hi; linarith)⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩⟩
  obtain ⟨hWA2_open, hA2_cd, hA2_bij⟩ :=
    cdx25B2_precomp_regular hUA2_open hVF_open (hFbase_ok.2.1.mono hVF_sub_UF)
      (fun z hz => hFbase_ok.2.2.1 z (hVF_sub_UF hz)) hΦA2_cd hΦA2_bij
  let Ann_A2 : Cdx25B2RegularAnnulus M := {
    U := U_A2 ∩ Φ_A2 ⁻¹' V_F
    F := F_base ∘ Φ_A2
    hU := hWA2_open
    hSub := fun z hz => ⟨hUA2_sub hz, hUcone_VF (hA2_in_cone z hz).1⟩
    hcd := hA2_cd
    hbij := hA2_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      hΦA2_inj hz₁ hz₂ (hVF_inj (hUcone_VF (hA2_in_cone z₁ hz₁).1) (hUcone_VF (hA2_in_cone z₂ hz₂).1) hEq) }
  -- BUILD `A1` (pure vertical drop at `a_exit` from `R_out` down to `r_mid_hi`)!
  have hdet_id : 0 < LinearMap.det ((tgReflY2D flipW).comp (tgReflY2D flipW)).toLinearMap := by
    have hid : (tgReflY2D flipW).comp (tgReflY2D flipW) = ContinuousLinearMap.id ℝ (Euc 2) := by
      ext v i; simp [tgReflY2D_invol]
    rw [hid]; change (0 : ℝ) < LinearMap.det LinearMap.id; rw [LinearMap.det_id]; exact zero_lt_one
  obtain ⟨U_A1, Φ_A1, hUA1_open, hUA1_sub, hΦA1_cd, hΦA1_bij, hΦA1_inj, hA1_in, hA1_out, hA1_range⟩ :=
    s31c_seam_stageA_adapter4D (a_exit := a_exit) (a_tgt := a_exit) (M_tgt := tgReflY2D flipW) hδout0 hδout0
      (by dsimp only [r_mid_hi]; linarith) (by dsimp only [r_mid_hi]; linarith [hεs_Rout])
      Metric.isOpen_ball (convex_ball a_seam_t (A.t / 4)) ha_exit_sub
      (fun w hw => ha_exit_sub (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδout0.le, tgReflY2D_norm]
        exact mul_le_of_le_one_right hδout0.le hw))
      flipW hdet_id
  have hA1_in_cone : ∀ z ∈ cdx25B_annulus, Φ_A1 z ∈ U_cone_open ∧ Φ_A1 z ∈ K_A1_box := fun z hz => by
    obtain ⟨hu, hv_lo, hv_hi, _, _⟩ := hA1_range z hz
    have hp := hBallAt_props _ (Metric.ball_subset_closedBall hu)
    refine ⟨⟨hp.1, hp.2.2, by dsimp only [r_mid_hi] at hv_lo; linarith,
        lt_of_le_of_lt hv_hi (by linarith [hRout_lt_cap, hεcap_fix, hεfix0])⟩,
      ⟨euc4ToEuc2Prod (Φ_A1 z), ⟨Metric.ball_subset_closedBall hu,
        mem_closedBall_zero_iff.mpr (hv_hi.trans hRa1_gt.le)⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩⟩
  obtain ⟨hWA1_open, hA1_cd, hA1_bij⟩ :=
    cdx25B2_precomp_regular hUA1_open hVF_open (hFbase_ok.2.1.mono hVF_sub_UF)
      (fun z hz => hFbase_ok.2.2.1 z (hVF_sub_UF hz)) hΦA1_cd hΦA1_bij
  let Ann_A1 : Cdx25B2RegularAnnulus M := {
    U := U_A1 ∩ Φ_A1 ⁻¹' V_F
    F := F_base ∘ Φ_A1
    hU := hWA1_open
    hSub := fun z hz => ⟨hUA1_sub hz, hUcone_VF (hA1_in_cone z hz).1⟩
    hcd := hA1_cd
    hbij := hA1_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      hΦA1_inj hz₁ hz₂ (hVF_inj (hUcone_VF (hA1_in_cone z₁ hz₁).1) (hUcone_VF (hA1_in_cone z₂ hz₂).1) hEq) }
  -- ==========================================================================
  -- STEP 9: Four disjointness-certified `cdx25B2_join_annuli` joins (`C_base ++ A1 ++ A2 ++ B ++ C_tor`)
  -- ==========================================================================
  -- Helper: `C_base '' ann` avoids any `F_base (u, v)` with `u ∈ closedBall u_seam r_fix`, `u ∈ strictBase`, `‖v‖ < R_out`:
  have hCb_disj_below : ∀ u v : Euc 2, u ∈ Metric.closedBall u_seam r_fix → u ∈ cdx25B_strictBase S1 k_y →
      ‖v‖ < R_out → F_base (euc2ProdToEuc4 (u, v)) ∉ C_base.F '' cdx25B_annulus := fun u v hu_fix hu_str hv_lt hmem => by
    rcases hCb_ann hmem with ⟨q, hq | hq, hEq⟩
    · have hS := hSeamClear u hu_fix v (mem_closedBall_zero_iff.mpr (by linarith [hRout_lt_cap, hεcap_fix, hεfix0]))
      have hArr_K : A.Frel q ∈ K_arr_cl := by
        have h1 := hArr'_sub_Sph ⟨q, hq, rfl⟩
        rcases h1 with ⟨_, ⟨⟨u', v'⟩, ⟨hu', _, hv2⟩, rfl⟩, hqeq⟩
        exact ⟨_, ⟨(u', v'), ⟨hu', mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩, hqeq⟩
      exact hS.2.2.2.2.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inr (hEq ▸ hArr_K)))))
    · rcases hq with ⟨⟨u₁, v₁⟩, ⟨⟨p, ⟨hp0, hp1⟩, rfl⟩, hv1_lo, hv1_hi⟩, rfl⟩
      rw [hA.1] at hEq
      exact s31c_Frel_disj_Fbase_of_norm_gt Sph' A.H hHsnd hHfix
        (hΨ_strict p hp0 hp1) (by linarith [hA.2.2.2.2.1, hA.2.2.2.2.2.2.1])
        hu_str (by linarith [hRout_lt_cap, hεcap_lt_Sph, hA.2.2.2.2.2.2.1, hA.2.2.2.2.1, hRout_eq])
        (by linarith [hRout_eq]) hEq
  -- JOIN 1 (`C_base ++ A1 → J1`) with open room `V_1 ⊆ K_A1_env ∩ V_cone_open`, `‖v‖ > (r_mid_hi + R_out)/2`:
  let U_1 : Set Euc4 := {q : Euc4 | euc4FstCLM q ∈ Metric.ball a_seam_t (A.t / 4) ∧
    (r_mid_hi + R_out) / 2 < ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ < R_a1_hi}
  have hU1_open : IsOpen U_1 :=
    (Metric.isOpen_ball.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hU1_sub : U_1 ⊆ U_cone_open ∧ U_1 ⊆ K_A1_box := ⟨fun q hq => by
    have hp := hBallAt_props _ (Metric.ball_subset_closedBall hq.1)
    exact ⟨hp.1, hp.2.2, by dsimp only [r_mid_hi] at hq; linarith [hεs_Rout, hRout1], hq.2.2.trans hRa1_le_fix⟩,
    fun q hq => ⟨euc4ToEuc2Prod q, ⟨Metric.ball_subset_closedBall hq.1, mem_closedBall_zero_iff.mpr hq.2.2.le⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod q⟩⟩
  let V_1 : Set M := F_base '' U_1
  have hV1_open : IsOpen V_1 :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hFbase_ok.1 hFbase_ok.2.1 hFbase_ok.2.2.1 hU1_open
      ((hU1_sub.1.trans hUcone_VF).trans hVF_sub_UF)
  have hDisj_Cb_A1 : Disjoint (C_base.F '' cdx25B_openAnnulus) (Ann_A1.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ hcb ⟨z₂, hz₂, hEq⟩
    rcases hCb_open hcb with ⟨q, ⟨hq | hq, hq_gt⟩, hqEq⟩
    · have hcon := (hA1_in_cone z₂ hz₂).1
      have hS := hSeamClear (euc4FstCLM (Φ_A1 z₂))
        (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hcon.1.le.trans hrcone_fix))
        (euc4SndCLM (Φ_A1 z₂)) (mem_closedBall_zero_iff.mpr hcon.2.2.2.le)
      rw [euc2ProdToEuc4_euc4ToEuc2Prod (Φ_A1 z₂)] at hS
      have hArr_K : A.Frel q ∈ K_arr_cl := by
        rcases hArr'_sub_Sph ⟨q, hq, rfl⟩ with ⟨_, ⟨⟨u', v'⟩, ⟨hu', _, hv2⟩, rfl⟩, hqeq⟩
        exact ⟨_, ⟨(u', v'), ⟨hu', mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩, hqeq⟩
      exact hS.2.2.2.2.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inr (hEq.symm ▸ hqEq ▸ hArr_K)))))
    · rcases hq with ⟨⟨u₁, v₁⟩, ⟨⟨p, ⟨hp0, hp1⟩, rfl⟩, _, hv1_hi⟩, rfl⟩
      rw [hA.1] at hqEq
      have hcon := (hA1_in_cone z₂ hz₂).1
      have hin0 : 0 < inner ℝ (euc4FstCLM (Φ_A1 z₂) - u_seam) z_seam.1 :=
        lt_of_le_of_lt (mul_nonneg hccone0.le (norm_nonneg _)) hcon.2.1
      have harg_eq : ((S1.B.base k_y).F (S1.ρ k_y) ∘ A.H.toEquiv) (euc2ProdToEuc4 (A.Ψ.toEquiv p, v₁)) =
          (S1.B.base k_y).F (S1.ρ k_y) (euc2ProdToEuc4 (euc4FstCLM (Φ_A1 z₂), euc4SndCLM (Φ_A1 z₂))) := by
        rw [euc2ProdToEuc4_euc4ToEuc2Prod (Φ_A1 z₂)]; exact hqEq.trans hEq.symm
      exact s31c_Frel_disj_Fbase_of_norm_gt Sph' A.H hHsnd hHfix
        (hΨ_strict p hp0 hp1) (by linarith [hA.2.2.2.2.1, hA.2.2.2.2.2.2.1])
        (hCone_strict _ hcon.1 hin0) (by linarith [(hA1_range z₂ hz₂).2.2.1, hRout_lt_cap, hεcap_lt_Sph, hA.2.2.2.2.2.2.1, hA.2.2.2.2.1, hRout_eq])
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using lt_of_le_of_lt (hA1_range z₂ hz₂).2.2.1 hq_gt) harg_eq
  obtain ⟨J1, hJ1_in, hJ1_out, hJ1_ann, hJ1_open⟩ := cdx25B2_join_annuli C_base Ann_A1 hV1_open
    (fun q => by rw [hCb_out q]; change _ = F_base (Φ_A1 (handleToEuc4 q.1)); rw [hA1_in q])
    hDisj_Cb_A1
    (fun q => ⟨Φ_A1 (handleToEuc4 q.1), by
      rw [hA1_in q]; refine ⟨ha_exit_sub (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδout0.le, tgReflY2D_norm]
        exact mul_le_of_le_one_right hδout0.le (mem_closedBall_zero_iff.mp q.1.2.2)), ?_, ?_⟩
      · simp only [s31c_euc4Snd_euc2Prod, norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
        dsimp only [r_mid_hi]; linarith [hεs_Rout]
      · simp only [s31c_euc4Snd_euc2Prod, norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
        exact hRa1_gt, rfl⟩)
  -- JOIN 2 (`J1 ++ A2 → J2`) with open room `V_2 ⊆ K_A2B_env ∩ V_cone_open`, `(r_mid + r_mid_hi)/2 < ‖v‖ < min ((r_mid_hi + R_out)/2) (1 + 4*ε_seam)`:
  let r_v2_hi : ℝ := min ((r_mid_hi + R_out) / 2) (1 + 4 * ε_seam)
  have hrv2_gt : r_mid_hi < r_v2_hi := lt_min (by dsimp only [r_mid_hi]; linarith [hεs_Rout]) (by dsimp only [r_mid_hi]; linarith)
  let U_2 : Set Euc4 := {q : Euc4 | euc4FstCLM q ∈ H_out_2 ∧
    (r_mid + r_mid_hi) / 2 < ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ < r_v2_hi}
  have hU2_open : IsOpen U_2 :=
    (hH2_open.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hU2_sub : U_2 ⊆ U_cone_open ∧ U_2 ⊆ K_A2B_box := ⟨fun q hq =>
    ⟨hq.1.1, hq.1.2.1, by dsimp only [r_mid, r_mid_hi] at hq; linarith,
      lt_of_lt_of_le hq.2.2 ((min_le_right _ _).trans (by linarith [hεs_Rout, hRout_lt_cap, hεcap_fix, hεfix0]))⟩,
    fun q hq => ⟨euc4ToEuc2Prod q, ⟨⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq.1.1.le), hq.1.2.2.le⟩,
      mem_closedBall_zero_iff.mpr (hq.2.2.le.trans (min_le_right _ _))⟩, euc2ProdToEuc4_euc4ToEuc2Prod q⟩⟩
  let V_2 : Set M := F_base '' U_2
  have hV2_open : IsOpen V_2 :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hFbase_ok.1 hFbase_ok.2.1 hFbase_ok.2.2.1 hU2_open
      ((hU2_sub.1.trans hUcone_VF).trans hVF_sub_UF)
  have hDisj_J1_A2 : Disjoint (J1.F '' cdx25B_openAnnulus) (Ann_A2.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro pt h1 ⟨z₂, hz₂, hEq⟩
    have hcon2 := (hA2_in_cone z₂ hz₂).1
    have hv2_hi : ‖euc4SndCLM (Φ_A2 z₂)‖ ≤ r_mid_hi := (hA2_range z₂ hz₂).2.2.1
    rcases hJ1_open h1 with (hcb | ⟨q₁, hq₁, hq₁Eq⟩) | ⟨z₁, hz₁, hz₁Eq⟩
    · have hin0 : 0 < inner ℝ (euc4FstCLM (Φ_A2 z₂) - u_seam) z_seam.1 :=
        lt_of_le_of_lt (mul_nonneg hccone0.le (norm_nonneg _)) hcon2.2.1
      have hcb' : F_base (euc2ProdToEuc4 (euc4FstCLM (Φ_A2 z₂), euc4SndCLM (Φ_A2 z₂))) ∈ C_base.F '' cdx25B_annulus := by
        rw [euc2ProdToEuc4_euc4ToEuc2Prod (Φ_A2 z₂)]; exact hEq ▸ hcb
      exact hCb_disj_below _ _ (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hcon2.1.le.trans hrcone_fix))
        (hCone_strict _ hcon2.1 hin0) (lt_of_le_of_lt hv2_hi (by dsimp only [r_mid_hi]; linarith [hεs_Rout])) hcb'
    · have harg := hVF_inj (hUcone_VF (hU1_sub.1 hq₁)) (hUcone_VF hcon2) (hq₁Eq.trans hEq.symm)
      have hv_eq := congrArg (fun w => ‖euc4SndCLM w‖) harg
      linarith [hq₁.2.1, hv2_hi, show r_mid_hi < R_out by dsimp only [r_mid_hi]; linarith [hεs_Rout]]
    · have hz₁A : z₁ ∈ cdx25B_annulus := ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
      have harg := hVF_inj (hUcone_VF (hA1_in_cone z₁ hz₁A).1) (hUcone_VF hcon2) (hz₁Eq.trans hEq.symm)
      have hv_eq := congrArg (fun w => ‖euc4SndCLM w‖) harg
      have hv1_gt : r_mid_hi < ‖euc4SndCLM (Φ_A1 z₁)‖ := (hA1_range z₁ hz₁A).2.2.2.2 hz₁.2.1
      linarith [hv1_gt, hv2_hi]
  obtain ⟨J2, hJ2_in, hJ2_out, hJ2_ann, hJ2_open⟩ := cdx25B2_join_annuli J1 Ann_A2 hV2_open
    (fun q => by rw [hJ1_out q]; change F_base (Φ_A1 _) = F_base (Φ_A2 (handleToEuc4 q.1)); rw [hA1_out q, hA2_in q])
    hDisj_J1_A2
    (fun q => ⟨Φ_A2 (handleToEuc4 q.1), by
      rw [hA2_in q]
      refine ⟨hH2_exit (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδout0.le, tgReflY2D_norm]
        exact mul_le_of_le_one_right hδout0.le (mem_closedBall_zero_iff.mp q.1.2.2)), ?_, ?_⟩
      · simp only [s31c_euc4Snd_euc2Prod, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid_hi]; linarith),
          mem_sphere_zero_iff_norm.mp q.2, mul_one]
        dsimp only [r_mid, r_mid_hi]; linarith
      · simp only [s31c_euc4Snd_euc2Prod, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid_hi]; linarith),
          mem_sphere_zero_iff_norm.mp q.2, mul_one]
        exact hrv2_gt, rfl⟩)
  -- JOIN 3 (`J2 ++ B → J3`) with open room `V_3 ⊆ K_A2B_env ∩ V_cone_open`, `1 + (23/8)*ε_seam < ‖v‖ < r_mid_hi`:
  let U_3 : Set Euc4 := {q : Euc4 | euc4FstCLM q ∈ H_out_2 ∧
    1 + (23 / 8 : ℝ) * ε_seam < ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ < r_mid_hi}
  have hU3_open : IsOpen U_3 :=
    (hH2_open.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hU3_sub : U_3 ⊆ U_cone_open ∧ U_3 ⊆ K_A2B_box := ⟨fun q hq =>
    ⟨hq.1.1, hq.1.2.1, by linarith [hq.2.1],
      lt_of_lt_of_le hq.2.2 (by dsimp only [r_mid_hi]; linarith [hεs_Rout, hRout_lt_cap, hεcap_fix, hεfix0])⟩,
    fun q hq => ⟨euc4ToEuc2Prod q, ⟨⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq.1.1.le), hq.1.2.2.le⟩,
      mem_closedBall_zero_iff.mpr (hq.2.2.le.trans (by dsimp only [r_mid_hi]; linarith))⟩, euc2ProdToEuc4_euc4ToEuc2Prod q⟩⟩
  let V_3 : Set M := F_base '' U_3
  have hV3_open : IsOpen V_3 :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hFbase_ok.1 hFbase_ok.2.1 hFbase_ok.2.2.1 hU3_open
      ((hU3_sub.1.trans hUcone_VF).trans hVF_sub_UF)
  have hDisj_J2_B : Disjoint (J2.F '' cdx25B_openAnnulus) (Ann_B.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro pt h2 ⟨z₂, hz₂, hEq⟩
    have hcon2 := (hB_in_cone z₂ hz₂).1
    have hv2_hi : ‖euc4SndCLM (Φ_B z₂)‖ ≤ r_mid := (hB_range z₂ hz₂).2.2.2
    rcases hJ2_open h2 with (hj1 | ⟨q₂, hq₂, hq₂Eq⟩) | ⟨z₁, hz₁, hz₁Eq⟩
    · rcases hJ1_ann hj1 with (hcb | ⟨q₁, hq₁, hq₁Eq⟩) | ⟨z₁, hz₁, hz₁Eq⟩
      · have hin0 : 0 < inner ℝ (euc4FstCLM (Φ_B z₂) - u_seam) z_seam.1 :=
          lt_of_le_of_lt (mul_nonneg hccone0.le (norm_nonneg _)) hcon2.2.1
        have hcb' : F_base (euc2ProdToEuc4 (euc4FstCLM (Φ_B z₂), euc4SndCLM (Φ_B z₂))) ∈ C_base.F '' cdx25B_annulus := by
          rw [euc2ProdToEuc4_euc4ToEuc2Prod (Φ_B z₂)]; exact hEq ▸ hcb
        exact hCb_disj_below _ _ (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hcon2.1.le.trans hrcone_fix))
          (hCone_strict _ hcon2.1 hin0) (lt_of_le_of_lt hv2_hi (by dsimp only [r_mid]; linarith [hεs_Rout])) hcb'
      · have harg := hVF_inj (hUcone_VF (hU1_sub.1 hq₁)) (hUcone_VF hcon2) (hq₁Eq.trans hEq.symm)
        have hv_eq := congrArg (fun w => ‖euc4SndCLM w‖) harg
        linarith [hq₁.2.1, hv2_hi, show r_mid < r_mid_hi by dsimp only [r_mid, r_mid_hi]; linarith,
          show r_mid_hi < R_out by dsimp only [r_mid_hi]; linarith [hεs_Rout]]
      · have harg := hVF_inj (hUcone_VF (hA1_in_cone z₁ hz₁).1) (hUcone_VF hcon2) (hz₁Eq.trans hEq.symm)
        have hv_eq := congrArg (fun w => ‖euc4SndCLM w‖) harg
        have hv1_ge : r_mid_hi ≤ ‖euc4SndCLM (Φ_A1 z₁)‖ := (hA1_range z₁ hz₁).2.1
        linarith [hv1_ge, hv2_hi, show r_mid < r_mid_hi by dsimp only [r_mid, r_mid_hi]; linarith]
    · have harg := hVF_inj (hUcone_VF (hU2_sub.1 hq₂)) (hUcone_VF hcon2) (hq₂Eq.trans hEq.symm)
      have hv_eq := congrArg (fun w => ‖euc4SndCLM w‖) harg
      linarith [hq₂.2.1, hv2_hi, show r_mid < r_mid_hi by dsimp only [r_mid, r_mid_hi]; linarith]
    · have hz₁A : z₁ ∈ cdx25B_annulus := ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
      have harg := hVF_inj (hUcone_VF (hA2_in_cone z₁ hz₁A).1) (hUcone_VF hcon2) (hz₁Eq.trans hEq.symm)
      have hv_eq := congrArg (fun w => ‖euc4SndCLM w‖) harg
      have hv1_gt : r_mid < ‖euc4SndCLM (Φ_A2 z₁)‖ := (hA2_range z₁ hz₁A).2.2.2.2 hz₁.2.1
      linarith [hv1_gt, hv2_hi]
  obtain ⟨J3, hJ3_in, hJ3_out, hJ3_ann, hJ3_open⟩ := cdx25B2_join_annuli J2 Ann_B hV3_open
    (fun q => by
      rw [hJ2_out q]; change F_base (Φ_A2 _) = F_base (Φ_B (handleToEuc4 q.1))
      rw [hA2_out q, hB_in q]; rfl)
    hDisj_J2_B
    (fun q => ⟨Φ_B (handleToEuc4 q.1), by
      rw [hB_in q]
      refine ⟨hH2_tgt q.1.2.1 (mem_closedBall_zero_iff.mp q.1.2.2), ?_, ?_⟩
      · simp only [s31c_euc4Snd_euc2Prod, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid]; linarith),
          mem_sphere_zero_iff_norm.mp q.2, mul_one]
        dsimp only [r_mid]; linarith
      · simp only [s31c_euc4Snd_euc2Prod, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid]; linarith),
          mem_sphere_zero_iff_norm.mp q.2, mul_one]
        dsimp only [r_mid, r_mid_hi]; linarith, rfl⟩)
  -- JOIN 4 (`J3 ++ C_tor → J4`) with open room `V_cone_open`:
  have hDisj_J3_Ctor : Disjoint (J3.F '' cdx25B_openAnnulus) (C_tor.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro pt h3 ⟨z₂, hz₂, hEq⟩
    -- Classify `C_tor.F z₂`: either `‖J_tor z₂‖ = 3/2` (`bB ⊆ Z_body`), `s31cShellExitOpenSet`, `W_path`, or `Box_cor` (`‖v‖ ≤ r_end`!):
    have hJ2b := hJtor_band z₂ hz₂
    have hpt_not_Z : pt ∈ C_base.F '' cdx25B_annulus ∪ K_A1_env ∪ K_A2B_env := by
      rcases hJ3_open h3 with (hj2 | ⟨q₃, hq₃, hq₃Eq⟩) | ⟨z₁, hz₁, hz₁Eq⟩
      · rcases hJ2_ann hj2 with (hj1 | ⟨q₂, hq₂, hq₂Eq⟩) | ⟨z₁, hz₁, hz₁Eq⟩
        · rcases hJ1_ann hj1 with (hcb | ⟨q₁, hq₁, hq₁Eq⟩) | ⟨z₁, hz₁, hz₁Eq⟩
          · exact Or.inl (Or.inl hcb)
          · exact Or.inl (Or.inr ⟨q₁, hU1_sub.2 hq₁, hq₁Eq⟩)
          · exact Or.inl (Or.inr ⟨Φ_A1 z₁, (hA1_in_cone z₁ hz₁).2, hz₁Eq⟩)
        · exact Or.inr ⟨q₂, hU2_sub.2 hq₂, hq₂Eq⟩
        · exact Or.inr ⟨Φ_A2 z₁, (hA2_in_cone z₁ hz₁).2, hz₁Eq⟩
      · exact Or.inr ⟨q₃, hU3_sub.2 hq₃, hq₃Eq⟩
      · exact Or.inr ⟨Φ_B z₁, (hB_in_cone z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2, hz₁Eq⟩
    have hpt_not_exit_bB : ∀ z ∈ s31cShellExitClosedSet isB (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
        (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) sgn (Spec.δ_exit x j), (S1.t k_y).torusMap j_y z ≠ pt := fun z hz hEqz => by
      have hzt : pt ∈ s31cZTorusAvoid Body Spec x j := ⟨z, Or.inl (Or.inl hz), hEqz⟩
      rcases hpt_not_Z with (hcb | ha1) | ha2
      · exact Set.disjoint_left.mp hCb_disj_Ztor hcb hzt
      · exact Set.disjoint_left.mp hKA1_disj_tor ha1 hzt
      · exact Set.disjoint_left.mp hKA2B_disj_tor ha2 hzt
    by_cases h32 : ‖(euc4ToEuc2Prod (J_tor z₂)).1‖ < 3 / 2
    · rcases hΦtor_range (J_tor z₂) (by linarith [hJ2b.2.1, hηov0]) h32 hJ2b.2.2.2.1 with (hEx | hWp) | ⟨q_c, hqc, hqcEq⟩
      · have hcl : Φ_tor_raw (J_tor z₂) ∈ s31cShellExitClosedSet isB (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
            (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) sgn (Spec.δ_exit x j) := by
          rw [s31c_shellExitClosedSet_eq _ _ _ _ _ _ _ _ _ hR.1.le]; exact Or.inl hEx
        exact hpt_not_exit_bB _ hcl hEq
      · exact hWp.2.2 (by
          rw [hEq]
          rcases hpt_not_Z with (hcb | ha1) | ha2
          · exact Or.inl (Or.inl (Or.inr hcb))
          · exact Or.inl (Or.inr ha1)
          · exact Or.inr ha2)
      · -- Corner box `q_c ∈ Box_cor` with `‖euc4SndCLM q_c‖ ≤ r_end` (both `5/4 < ‖J_tor z₂‖` AND `‖J_tor z₂‖ = 5/4`!):
        have hqc_p := hBoxCor_props q_c ⟨hqc.1, hqc.2.1, hqc.2.2.1, hqc.2.2.2.1, hqc.2.2.2.2.1⟩
        have hpt_eq_Φ : pt = F_base (Φ_tr q_c) := by
          rw [← hEq]; change (S1.t k_y).torusMap j_y (Φ_tor_raw (J_tor z₂)) = _
          rw [← hqcEq, ← (hW_eq q_c (hBox_sub hqc_p.2.1)).2]
        have hqc_v_le : ‖euc4SndCLM q_c‖ ≤ r_end := by
          by_cases hgt54 : 5 / 4 < ‖(euc4ToEuc2Prod (J_tor z₂)).1‖
          · exact (hqc.2.2.2.2.2 hgt54).le
          · have heq54 : ‖(euc4ToEuc2Prod (J_tor z₂)).1‖ = 5 / 4 := le_antisymm (not_lt.mp hgt54) hJ2b.2.1
            have htail := hΦtor_tail (J_tor z₂) (by linarith) (by linarith) hJ2b.2.2.2.1
            rw [heq54, sub_self, mul_zero, sub_zero] at htail
            have hEq_ch := hqcEq.trans htail
            let q_tail : Euc4 := euc2ProdToEuc4
              (WithLp.toLp 2 ![α_exit + s31cSgnVal sgn * δ_w * (euc4ToEuc2Prod (J_tor z₂)).2 1,
                δ_w * (euc4ToEuc2Prod (J_tor z₂)).2 0],
               r_end • ((5 / 4 : ℝ)⁻¹ • (euc4ToEuc2Prod (J_tor z₂)).1))
            have hqc_dom : -(1 / 2 : ℝ) < q_c 0 ∧ q_c 0 < Real.pi ∧ |q_c 1| < 1 / 2 ∧ ‖euc4SndCLM q_c‖ < 2 := by
              have hαbd := s31cMerTubeSeamAngle_bounds
              refine ⟨by unfold s31cMerTubeSeamAlpha at hqc; linarith [hqc.1, hLp_ang, hαbd.2, Real.pi_pos],
                by unfold s31cMerTubeSeamAlpha at hqc; linarith [hqc.2.1, hLp_ang, hαbd.1],
                lt_of_le_of_lt hqc.2.2.1 (by linarith [hδw_Lp16, hLp_eps, hεs_16]),
                lt_of_le_of_lt hqc.2.2.2.2.1 (by linarith [hεs_16])⟩
            have hqt_dom : -(1 / 2 : ℝ) < q_tail 0 ∧ q_tail 0 < Real.pi ∧ |q_tail 1| < 1 / 2 ∧ ‖euc4SndCLM q_tail‖ < 2 := by
              have hαbd := s31cMerTubeSeamAngle_bounds
              have hw1 : |(euc4ToEuc2Prod (J_tor z₂)).2 1| ≤ 1 :=
                (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans hJ2b.2.2.2.1
              have hw0 : |(euc4ToEuc2Prod (J_tor z₂)).2 0| ≤ 1 :=
                (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans hJ2b.2.2.2.1
              have hsgn1 : |s31cSgnVal sgn| = 1 := by cases sgn <;> simp [s31cSgnVal]
              have ht0 : |s31cSgnVal sgn * δ_w * (euc4ToEuc2Prod (J_tor z₂)).2 1| ≤ δ_w := by
                rw [abs_mul, abs_mul, hsgn1, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
              have ht1 : |δ_w * (euc4ToEuc2Prod (J_tor z₂)).2 0| ≤ δ_w := by
                rw [abs_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw0
              have hnr : ‖euc4SndCLM q_tail‖ = r_end := by
                have h54 : (5 / 4 : ℝ)⁻¹ * (5 / 4) = 1 := by norm_num
                simp only [q_tail, s31c_euc4Snd_euc2Prod, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ r_end),
                  Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (5 / 4)⁻¹), heq54, h54, mul_one]
              have hq0_eq : q_tail 0 = α_exit + s31cSgnVal sgn * δ_w * (euc4ToEuc2Prod (J_tor z₂)).2 1 := rfl
              have hq1_eq : q_tail 1 = δ_w * (euc4ToEuc2Prod (J_tor z₂)).2 0 := rfl
              refine ⟨by rw [hq0_eq]; unfold s31cMerTubeSeamAlpha at hαex_lo; linarith [(abs_le.mp ht0).1, hαex_lo, hδw_Lp16, hLp_ang, hαbd.2, Real.pi_pos],
                by rw [hq0_eq]; unfold s31cMerTubeSeamAlpha at hαex_hi; linarith [(abs_le.mp ht0).2, hαex_hi, hδw_Lp16, hLp_ang, hαbd.1],
                by rw [hq1_eq]; exact lt_of_le_of_lt ht1 (by linarith [hδw_Lp16, hLp_eps, hεs_16]),
                by rw [hnr]; linarith [hrend_hi, hεs_16]⟩
            have hq_eq := s31cMerTubeChart4D_injOn isB hqc_dom hqt_dom hEq_ch
            rw [hq_eq]
            have h54 : (5 / 4 : ℝ)⁻¹ * (5 / 4) = 1 := by norm_num
            simp only [q_tail, s31c_euc4Snd_euc2Prod, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ r_end),
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (5 / 4)⁻¹), heq54, h54, mul_one, le_refl]
        -- Now match `h3` against `pt = F_base (Φ_tr q_c)`:
        have hΦqc_VF : Φ_tr q_c ∈ V_F := (hW_eq q_c (hBox_sub hqc_p.2.1)).1
        rcases hJ3_open h3 with (hj2 | ⟨q₃, hq₃, hq₃Eq⟩) | ⟨z₁, hz₁, hz₁Eq⟩
        · rcases hJ2_ann hj2 with (hj1 | ⟨q₂, hq₂, hq₂Eq⟩) | ⟨z₁, hz₁, hz₁Eq⟩
          · rcases hJ1_ann hj1 with (hcb | ⟨q₁, hq₁, hq₁Eq⟩) | ⟨z₁, hz₁, hz₁Eq⟩
            · exact (hBox_sm_clear q_c hqc_p.1).2.1 (hpt_eq_Φ ▸ hcb)
            · exact (hBox_sm_clear q_c hqc_p.1).2.2 (hpt_eq_Φ ▸ ⟨q₁, hU1_sub.2 hq₁, hq₁Eq⟩)
            · exact (hBox_sm_clear q_c hqc_p.1).2.2 (hpt_eq_Φ ▸ ⟨Φ_A1 z₁, (hA1_in_cone z₁ hz₁).2, hz₁Eq⟩)
          · have harg := hVF_inj (hUcone_VF (hU2_sub.1 hq₂)) hΦqc_VF (hq₂Eq.trans hpt_eq_Φ)
            have hnv := congrArg (fun w => ‖euc4SndCLM w‖) harg
            dsimp only [r_mid, r_mid_hi] at hq₂; linarith [hq₂.2.1, hqc_p.2.2.2.2.2]
          · have harg := hVF_inj (hUcone_VF (hA2_in_cone z₁ hz₁).1) hΦqc_VF (hz₁Eq.trans hpt_eq_Φ)
            have hnv := congrArg (fun w => ‖euc4SndCLM w‖) harg
            have hv1_ge : r_mid ≤ ‖euc4SndCLM (Φ_A2 z₁)‖ := (hA2_range z₁ hz₁).2.1
            dsimp only [r_mid] at hv1_ge; linarith [hv1_ge, hqc_p.2.2.2.2.2]
        · have harg := hVF_inj (hUcone_VF (hU3_sub.1 hq₃)) hΦqc_VF (hq₃Eq.trans hpt_eq_Φ)
          have hnv := congrArg (fun w => ‖euc4SndCLM w‖) harg
          linarith [hq₃.2.1, hqc_p.2.2.2.2.2]
        · have harg := hVF_inj (hUcone_VF (hB_in_cone z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).1) hΦqc_VF (hz₁Eq.trans hpt_eq_Φ)
          exact hB_disj z₁ hz₁ q_c hqc_p.2.1 hqc_p.2.2.1 hqc_v_le harg
    · have heq32 : ‖(euc4ToEuc2Prod (J_tor z₂)).1‖ = 3 / 2 := le_antisymm hJ2b.2.2.1 (not_lt.mp h32)
      obtain ⟨q, hq⟩ := cdx25B2_at_radius (3 / 2) (by norm_num) heq32 hJ2b.2.2.2.1
      have hcl : Φ_tor_raw (J_tor z₂) ∈ s31cShellExitClosedSet isB (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
          (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) sgn (Spec.δ_exit x j) := by
        rw [s31c_shellExitClosedSet_eq _ _ _ _ _ _ _ _ _ hR.1.le, hq, hΦtor_bB q]; exact Or.inr ⟨q, rfl⟩
      exact hpt_not_exit_bB _ hcl hEq
  obtain ⟨J4, hJ4_in, hJ4_out, hJ4_ann, hJ4_open⟩ := cdx25B2_join_annuli J3 C_tor hVcone_open
    (fun q => by
      rw [hJ3_out q, hCtor_in q]; change F_base (Φ_B _) = _; rw [hB_out q])
    hDisj_J3_Ctor
    (fun q => by
      rw [hCtor_in q, ← hB_out q]
      exact ⟨Φ_B (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)),
        (hB_in_cone _ (cdx25B2_param_mem (by norm_num) le_rfl q)).1, rfl⟩)
  -- ==========================================================================
  -- STEP 10: Obstacle clearance of `J4` + Final attachment via `s31c_attachSmoothAnnulus4D_finDP`
  -- ==========================================================================
  -- Helper: classify every point of `C_tor.F '' cdx25B_openAnnulus` (avoids `K`, `Z_body`, `stage1`, `ext`, `ExactDualCore`, `Sph'` framing, and lies in `Spec.U_mer x j`):
  have hCtor_open_clear : ∀ z ∈ cdx25B_openAnnulus,
      let pt := C_tor.F z
      pt ∈ Spec.U_mer x j ∧
      pt ∉ stage3WhitneyObstacle P Qv.Q.S.F' ∧
      pt ∉ Z_body ∧
      pt ∉ (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∧
      pt ∉ SwarmV5Close.v5cStage1ExtObstacle S1 x.1 ∧
      pt ∉ (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      pt ∉ Set.range Sph'.D_sph.disc.framing := fun z hz => by
    have hzA : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
    have hJb := hJtor_band z hzA
    have hlt32 : ‖(euc4ToEuc2Prod (J_tor z)).1‖ < 3 / 2 := by linarith [hJb.2.2.2.2, hz.2.1]
    rcases hΦtor_range (J_tor z) (by linarith [hJb.2.1, hηov0]) hlt32 hJb.2.2.2.1 with (hEx | hWp) | ⟨q_c, hqc, hqcEq⟩
    · have hZtor_m : C_tor.F z ∈ s31cZTorusAvoid Body Spec x j := by
        refine ⟨Φ_tor_raw (J_tor z), Or.inl (Or.inl ?_), rfl⟩
        rw [s31c_shellExitClosedSet_eq _ _ _ _ _ _ _ _ _ hR.1.le]; exact Or.inl hEx
      refine ⟨Spec.hUmer_exit_path x j ⟨_, Or.inl hEx, rfl⟩,
        fun h => Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨_, Or.inl hEx, rfl⟩ (Or.inl (Or.inl (Or.inl h))),
        fun h => Set.disjoint_left.mp (Spec.hExit_disj_body x j) ⟨_, hEx, rfl⟩ h,
        fun h => Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨_, Or.inl hEx, rfl⟩ (Or.inl (Or.inl (Or.inr h))),
        fun h => Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨_, Or.inl hEx, rfl⟩ (Or.inl (Or.inr h)),
        fun h => Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨_, Or.inl hEx, rfl⟩ (Or.inr h),
        fun h => Set.disjoint_left.mp hSph_disj_tor (hSph'_range h) hZtor_m⟩
    · refine ⟨hWp.2.1,
        fun h => hWp.2.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))),
        fun h => hWp.2.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))),
        fun h => hWp.2.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))),
        fun h => hWp.2.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))),
        fun h => hWp.2.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))),
        fun h => hWp.2.2 (Or.inl (Or.inl (Or.inl (Or.inr h))))⟩
    · have hqc_p := hBoxCor_props q_c ⟨hqc.1, hqc.2.1, hqc.2.2.1, hqc.2.2.2.1, hqc.2.2.2.2.1⟩
      have hpt_eq : C_tor.F z = F_base (Φ_tr q_c) := by
        change (S1.t k_y).torusMap j_y (Φ_tor_raw (J_tor z)) = _
        rw [← hqcEq, ← (hW_eq q_c (hBox_sub hqc_p.2.1)).2]
      have hS := hSeamClear (euc4FstCLM (Φ_tr q_c))
        (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hqc_p.2.2.2.1.trans hrcone_fix))
        (euc4SndCLM (Φ_tr q_c))
        (mem_closedBall_zero_iff.mpr (hqc_p.2.2.2.2.2.trans (by linarith [hεs_Rout, hRout_lt_cap, hεcap_fix, hεfix0])))
      rw [euc2ProdToEuc4_euc4ToEuc2Prod (Φ_tr q_c)] at hS
      have hu_lt1_qc : ‖euc4FstCLM (Φ_tr q_c)‖ ≤ 1 := by
        have hle : r_cone ≤ (1 - ‖u_seam‖) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have htri := norm_add_le (euc4FstCLM (Φ_tr q_c) - u_seam) u_seam
        rw [sub_add_cancel] at htri; linarith [hqc_p.2.2.2.1]
      have hnot_ret : F_base (Φ_tr q_c) ∉ S1.B.swarmRetainedBase S1.ρ k_y := by
        rintro ⟨_, ⟨p_r, hp_r, rfl⟩, hEq_r⟩
        have harg := hVF_inj (hVF_ret ⟨(p_r.1.1, p_r.2.1), ⟨⟨mem_closedBall_zero_iff.mp p_r.1.2, hp_r⟩, p_r.2.2⟩, rfl⟩)
          hS.1 hEq_r
        have hv_eq : p_r.2.1 = euc4SndCLM (Φ_tr q_c) := by
          simpa [handleToEuc4, s31c_euc4Snd_euc2Prod] using congrArg euc4SndCLM harg
        linarith [mem_closedBall_zero_iff.mp p_r.2.2, hv_eq ▸ hqc_p.2.2.2.2.1]
      have hnot_own_tor : F_base (Φ_tr q_c) ∉ (S1.t k_y).torusMap j_y '' modelPuncturedTorus4D := by
        rintro ⟨w, hw_mod, hEq_w⟩
        have hw_V : w ∈ Spec.V_inj t := Spec.hMod_Vinj t hw_mod
        have hsc_V : s31cMerTubeChart4D isB q_c ∈ Spec.V_inj t := (hBox_sm_clear q_c hqc_p.1).1
        have hEq_tor : (S1.t k_y).torusMap j_y w = (S1.t k_y).torusMap j_y (s31cMerTubeChart4D isB q_c) :=
          hEq_w.trans (hW_eq q_c (hBox_sub hqc_p.2.1)).2
        have hw_eq := Spec.hVinj_inj t hw_V hsc_V hEq_tor
        rcases hw_mod with ⟨⟨⟨θ_m, φ_m⟩, v_m⟩, _, hm_eq⟩
        dsimp only at hm_eq
        have hinv_m := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ_m.2)
          (mem_sphere_zero_iff_norm.mp φ_m.2) (mem_closedBall_zero_iff.mp v_m.2)
        have hθ_p : ‖(s31cMerTubeTorusPt isB (q_c 0) (q_c 1)).1‖ = 1 := by
          cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
        have hφ_p : ‖(s31cMerTubeTorusPt isB (q_c 0) (q_c 1)).2‖ = 1 := by
          cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
        have hv_lt2 : ‖euc4SndCLM q_c‖ < 2 := lt_of_le_of_lt hqc.2.2.2.2.1 (by linarith [hεs_16])
        obtain ⟨_, _, hinv3, _⟩ := torusThickInv_leftInverse_open hθ_p hφ_p
          (lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0) hv_lt2)
          (lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1) hv_lt2)
        have hch_eq : s31cMerTubeChart4D isB q_c =
            torusThickMap (s31cMerTubeTorusPt isB (q_c 0) (q_c 1)).1 (s31cMerTubeTorusPt isB (q_c 0) (q_c 1)).2 (euc4SndCLM q_c) := by
          have hq_eta : euc4FstCLM q_c = WithLp.toLp 2 ![q_c 0, q_c 1] := by ext i; fin_cases i <;> rfl
          have h1 : q_c = euc2ProdToEuc4 (WithLp.toLp 2 ![q_c 0, q_c 1], euc4SndCLM q_c) := by
            rw [← hq_eta]; exact (euc2ProdToEuc4_euc4ToEuc2Prod q_c).symm
          rw [h1, s31cMerTubeChart4D_apply]
        have hv_eq : v_m.1 = euc4SndCLM q_c := by rw [← hinv_m.2.2, hm_eq, hw_eq, hch_eq, hinv3]
        linarith [mem_closedBall_zero_iff.mp v_m.2, hv_eq ▸ hqc.2.2.2.1, hεs0]
      have hnot_stage1 : F_base (Φ_tr q_c) ∉ ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening := by
        intro h; obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h
        by_cases hlk : l = k_y
        · subst hlk; rw [S1.stage1_thickening_eq l] at hl
          rcases hl with hret | htor
          · exact hnot_ret hret
          · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp htor
            by_cases hmj : m = j_y
            · subst hmj; exact hnot_own_tor hm
            · exact hS.2.2.2.2.2.1 m hmj hm
        · exact hS.2.2.2.2.1 l hlk hl
      have hnot_ext : F_base (Φ_tr q_c) ∉ SwarmV5Close.v5cStage1ExtObstacle S1 x.1 :=
        Set.disjoint_left.mp (s31c_clear_v5cExt_of_stage1_and_localCollar k_y
          (Set.disjoint_singleton_left.mpr hnot_stage1)
          (Set.disjoint_singleton_left.mpr hS.2.2.2.1) x.1) (Set.mem_singleton _)
      have hnot_exact : F_base (Φ_tr q_c) ∉ ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
        intro h; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hm
        rcases hm with hns | ⟨u, _, rfl⟩
        · by_cases hmk : m = k_y
          · subst hmk; exact hS.2.2.2.2.2.2.2 hu_lt1_qc hns
          · exact hS.2.2.1 (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, hns⟩))
        · exact hS.2.2.1 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr ⟨u, rfl⟩⟩)))
      rw [hpt_eq]
      exact ⟨hS.2.1, fun h => hS.2.2.1 (Or.inl (Or.inl (Or.inl h))),
        fun h => hS.2.2.1 (Or.inl (Or.inl (Or.inr h))), hnot_stage1, hnot_ext, hnot_exact,
        fun h => hS.2.2.2.2.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (hSph'_range h)))))⟩
  -- Summarize `J3.F '' cdx25B_annulus ∪ V_cone_open` clearance (every piece is either `C_base '' ann` or `⊆ V_cone_open`!):
  have hJ3_sub_Cb_or_cone : J3.F '' cdx25B_annulus ⊆ C_base.F '' cdx25B_annulus ∪ V_cone_open := by
    refine hJ3_ann.trans (union_subset (union_subset ?_ (Set.image_mono hU3_sub.1)) ?_)
    · refine hJ2_ann.trans (union_subset (union_subset ?_ (Set.image_mono hU2_sub.1)) ?_)
      · refine hJ1_ann.trans (union_subset (union_subset subset_union_left (Set.image_mono hU1_sub.1 |>.trans subset_union_right)) ?_)
        rintro _ ⟨z, hz, rfl⟩; exact Or.inr ⟨Φ_A1 z, (hA1_in_cone z hz).1, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩; exact Or.inr ⟨Φ_A2 z, (hA2_in_cone z hz).1, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩; exact Or.inr ⟨Φ_B z, (hB_in_cone z hz).1, rfl⟩
  -- Helper: `C_base.F '' cdx25B_annulus` obstacle clearances (directly from `A.Valid` + `hArr_disj_locFill`!):
  have hCb_clear_all :
      C_base.F '' cdx25B_annulus ⊆ Spec.U_mer x j ∪ A.Frel '' cdx25B_turnArrival Sph' ∧
      Disjoint (C_base.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      Disjoint (C_base.F '' cdx25B_annulus) Z_body ∧
      Disjoint (C_base.F '' cdx25B_annulus) (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∧
      Disjoint (C_base.F '' cdx25B_annulus) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∧
      Disjoint (C_base.F '' cdx25B_annulus) (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (C_base.F '' cdx25B_annulus) (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
    have hBand_disj := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hArr_disj := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hBand_Umer : A.Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ⊆ Spec.U_mer x j := fun pt hpt => by
      by_contra hnot; exact Set.disjoint_left.mp hBand_disj hpt (Or.inl (Or.inl (Or.inl (Or.inr hnot))))
    have hBand_stage : Disjoint (A.Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band)
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
      hBand_disj.mono_right (subset_union_right.trans subset_union_left)
    have hBand_loc : Disjoint (A.Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band) (cdx25B_allLocalAndCollar S1 k_y) :=
      hBand_disj.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
    have hArr_stage : Disjoint (A.Frel '' cdx25B_turnArrival Sph')
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
      hArr_disj.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    have hArr_col : Disjoint (A.Frel '' cdx25B_turnArrival Sph')
        (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
      hArr_disj.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
    have hBand_exact : Disjoint (A.Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band)
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
      rw [Set.disjoint_left]; rintro pt hpt h; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hm
      rcases hm with hns | ⟨u, _, rfl⟩
      · by_cases hmk : m = k_y
        · subst hmk; exact Set.disjoint_left.mp hBand_disj hpt (Or.inr hns)
        · exact Set.disjoint_left.mp hBand_disj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, hns⟩))))))
      · exact Set.disjoint_left.mp hBand_disj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr ⟨u, rfl⟩⟩)))))))
    refine ⟨hCb_ann.trans (Set.image_union _ _ _ ▸ union_subset subset_union_right (hBand_Umer.trans subset_union_left)),
      Disjoint.mono_left hCb_ann (Set.image_union _ _ _ ▸ Disjoint.union_left
        (hArr_disj.mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
        (hBand_disj.mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))))),
      Disjoint.mono_left hCb_ann (Set.image_union _ _ _ ▸ Disjoint.union_left
        (hArr_disj.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
        (hBand_disj.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))))),
      Disjoint.mono_left hCb_ann (Set.image_union _ _ _ ▸ Disjoint.union_left hArr_stage hBand_stage),
      Disjoint.mono_left hCb_ann (Set.image_union _ _ _ ▸ Disjoint.union_left
        (s31c_clear_v5cExt_of_stage1_collar_locBalls hArr_stage hArr_col (hArr_disj_locFill.mono_left hArr'_sub_Sph) x.1)
        (s31c_clear_v5cExt_of_stage1_and_localCollar k_y hBand_stage hBand_loc x.1)),
      Disjoint.mono_left hCb_ann (Set.image_union _ _ _ ▸ Disjoint.union_left (hArr_disj.mono_right subset_union_right) hBand_exact),
      Disjoint.mono_left hCb_ann (Set.image_union _ _ _ ▸ Disjoint.union_left
        hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
  -- Helper: `C_tor.F '' cdx25B_annulus` = `C_tor.F '' cdx25B_openAnnulus ∪ Set.range ((Body.branch x).bB j).map`!
  have hCtor_ann_split : C_tor.F '' cdx25B_annulus ⊆ C_tor.F '' cdx25B_openAnnulus ∪ Set.range ((Body.branch x).bB j).map := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 3 / 2
    · exact Or.inl ⟨z, ⟨hz.1, hlt, hz.2.2⟩, rfl⟩
    · have heq : ‖(euc4ToEuc2Prod z).1‖ = 3 / 2 := le_antisymm hz.2.1 (not_lt.mp hlt)
      obtain ⟨q, rfl⟩ := cdx25B2_at_radius (3 / 2) (by norm_num) heq hz.2.2
      exact Or.inr ⟨q, (hCtor_out q).symm⟩
  -- Attach `J4` onto `D_in := s31c_smoothCap_flipNormal Sph'.D_sph flipW`!
  let D_in := s31c_smoothCap_flipNormal Sph'.D_sph flipW
  have hbB_sub_Zbody : Set.range ((Body.branch x).bB j).map ⊆ Z_body :=
    (s31c_bB_range_subset_bodyEnv Body x j).trans
      (Set.subset_iUnion (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (Body.branch z).bodyEnv) x)
  have hJ4_disj_in : Disjoint (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (J4.F '' cdx25B_annulus) := by
    rw [s31c_smoothCap_flipNormal_open_eq, Set.disjoint_left]
    rintro pt hpt hj4
    have hpt_rng : pt ∈ Set.range Sph'.D_sph.disc.framing := by rcases hpt with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hJ4_ann hj4 with (hj3 | hvc) | htor
    · rcases hJ3_sub_Cb_or_cone hj3 with hcb | hvc
      · exact Set.disjoint_left.mp hCb_clear_all.2.2.2.2.2.2 hcb hpt
      · exact Set.disjoint_left.mp hVcone_clear.2.2.2.2.2.2 hvc (hSph'_range hpt_rng)
    · exact Set.disjoint_left.mp hVcone_clear.2.2.2.2.2.2 hvc (hSph'_range hpt_rng)
    · rcases hCtor_ann_split htor with ⟨z, hz, rfl⟩ | hbB
      · exact (hCtor_open_clear z hz).2.2.2.2.2.2 hpt_rng
      · exact Set.disjoint_left.mp Sph'.hFraming_disj_body hpt_rng (hbB_sub_Zbody hbB)
  have hJ4_disj_K : Disjoint (J4.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [Set.disjoint_left]; rintro pt hj4 hK
    rcases hJ4_ann hj4 with (hj3 | hvc) | htor
    · rcases hJ3_sub_Cb_or_cone hj3 with hcb | hvc
      · exact Set.disjoint_left.mp hCb_clear_all.2.1 hcb hK
      · exact Set.disjoint_left.mp hVcone_clear.2.1 hvc hK
    · exact Set.disjoint_left.mp hVcone_clear.2.1 hvc hK
    · rcases hCtor_ann_split htor with ⟨z, hz, rfl⟩ | hbB
      · exact (hCtor_open_clear z hz).2.1 hK
      · exact Set.disjoint_left.mp ((Body.branch x).bB j).disjoint_K hbB hK
  have hJ4_open_disj_body : Disjoint (J4.F '' cdx25B_openAnnulus) Z_body := by
    rw [Set.disjoint_left]; rintro pt hj4 hB
    rcases hJ4_open hj4 with (hj3 | hvc) | ⟨z, hz, rfl⟩
    · rcases hJ3_sub_Cb_or_cone hj3 with hcb | hvc
      · exact Set.disjoint_left.mp hCb_clear_all.2.2.1 hcb hB
      · exact Set.disjoint_left.mp hVcone_clear.2.2.1 hvc hB
    · exact Set.disjoint_left.mp hVcone_clear.2.2.1 hvc hB
    · exact (hCtor_open_clear z hz).2.2.1 hB
  have hJ4_open_disj_stage1 : Disjoint (J4.F '' cdx25B_openAnnulus)
      (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) := by
    rw [Set.disjoint_left]; rintro pt hj4 hS
    rcases hJ4_open hj4 with (hj3 | hvc) | ⟨z, hz, rfl⟩
    · rcases hJ3_sub_Cb_or_cone hj3 with hcb | hvc
      · exact Set.disjoint_left.mp hCb_clear_all.2.2.2.1 hcb hS
      · exact Set.disjoint_left.mp hVcone_clear.2.2.2.1 hvc hS
    · exact Set.disjoint_left.mp hVcone_clear.2.2.2.1 hvc hS
    · exact (hCtor_open_clear z hz).2.2.2.1 hS
  have hJ4_open_disj_ext : Disjoint (J4.F '' cdx25B_openAnnulus) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
    rw [Set.disjoint_left]; rintro pt hj4 hE
    rcases hJ4_open hj4 with (hj3 | hvc) | ⟨z, hz, rfl⟩
    · rcases hJ3_sub_Cb_or_cone hj3 with hcb | hvc
      · exact Set.disjoint_left.mp hCb_clear_all.2.2.2.2.1 hcb hE
      · exact Set.disjoint_left.mp hVcone_clear.2.2.2.2.1 hvc hE
    · exact Set.disjoint_left.mp hVcone_clear.2.2.2.2.1 hvc hE
    · exact (hCtor_open_clear z hz).2.2.2.2.1 hE
  have hJ4_ann_disj_exact : Disjoint (J4.F '' cdx25B_annulus)
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    rw [Set.disjoint_left]; rintro pt hj4 hEx
    rcases hJ4_ann hj4 with (hj3 | hvc) | htor
    · rcases hJ3_sub_Cb_or_cone hj3 with hcb | hvc
      · exact Set.disjoint_left.mp hCb_clear_all.2.2.2.2.2.1 hcb hEx
      · exact Set.disjoint_left.mp hVcone_clear.2.2.2.2.2.1 hvc hEx
    · exact Set.disjoint_left.mp hVcone_clear.2.2.2.2.2.1 hvc hEx
    · rcases hCtor_ann_split htor with ⟨z, hz, rfl⟩ | hbB
      · exact (hCtor_open_clear z hz).2.2.2.2.2.1 hEx
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hEx
        exact Set.disjoint_left.mp (Spec.hBody_clear_exact m) (hbB_sub_Zbody hbB) hm
  have hJ4_ann_sub_merS : J4.F '' cdx25B_annulus ⊆ Spec.U_mer x j ∪ S_dual := by
    rintro pt hj4
    rcases hJ4_ann hj4 with (hj3 | hvc) | htor
    · rcases hJ3_sub_Cb_or_cone hj3 with hcb | hvc
      · rcases hCb_clear_all.1 hcb with hu | ha
        · exact Or.inl hu
        · exact Or.inr (by rw [hSdual_eq]; exact Or.inl (Or.inr ha))
      · exact Or.inl (hVcone_clear.1 hvc)
    · exact Or.inl (hVcone_clear.1 hvc)
    · rcases hCtor_ann_split htor with ⟨z, hz, rfl⟩ | hbB
      · exact Or.inl (hCtor_open_clear z hz).1
      · exact Or.inl (hBdryU x j hbB)
  have hIn_disj_bout : Disjoint (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range ((Body.branch x).bB j).map) := by
    rw [s31c_smoothCap_flipNormal_open_eq]
    exact Sph'.hFraming_disj_body.mono (Set.image_subset_range _ _) hbB_sub_Zbody
  obtain ⟨CB, hCB_fin, hCB_range, hCB_open, hCB_core_half, hCB_core_germ, hCB_core_outer⟩ :=
    s31c_attachSmoothAnnulus4D_finDP D_in
      (by rw [s31c_smoothCap_flipNormal_doublePoints_eq]; exact Sph'.hFin)
      (s31c_smoothCap_flipNormal_collar_inj Sph'.D_sph flipW Sph'.hCollar_inj)
      (by rw [s31c_smoothCap_flipNormal_core_eq]; exact Sph'.hCore_half_disj)
      J4.hU J4.hSub J4.hcd J4.hbij J4.hinj
      (fun q => by rw [hJ4_in q, hJ3_in q, hJ2_in q, hJ1_in q, hCb_in q])
      (fun q => by rw [hJ4_out q, hCtor_out q])
      hJ4_disj_in hJ4_disj_K hIn_disj_bout
      (hJ4_open_disj_body.mono_right hbB_sub_Zbody)
      V_punc hVpunc_open hbpunc_Vpunc hVpunc_K (hVpunc_body.mono_right hbB_sub_Zbody)
  have hD_in_ext : Disjoint (Set.range Sph'.D_sph.disc.framing) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) :=
    s31c_clear_v5cExt_of_stage1_collar_locBalls
      (disjoint_iUnion_right.mpr Sph'.hFraming_disj_stage1)
      (disjoint_iUnion_right.mpr Sph'.hFraming_disj_collar)
      (disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j' =>
        disjoint_iUnion_right.mpr fun hnot => Sph'.hFraming_disj_localFill l j' hnot) x.1
  have hPair_all : ∀ m : Qv.Q.S.κ,
      (∀ u v : ClosedD2, CB.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
      (∀ u v : ClosedD2, CB.disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D CB.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      Nonempty (SwarmV5.SwarmFilledPairing r (stage4CapRadius_v4 η_fill) (v0Stage4Obs Qv)
        CB.disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | CB.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D CB.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)) := fun m => by
    have hHit_half : ∀ u v : ClosedD2, CB.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc 2)‖ < 1 / 2 := fun u v hEq => by
      by_contra hge; push Not at hge
      have hout := hCB_core_outer u hge
      rcases hout with (⟨w, hw, hwEq⟩ | hj4) | hvp
      · rw [s31c_smoothCap_flipNormal_core_eq] at hwEq
        have hlt := (Sph'.hHit_inner m w v (hwEq.trans hEq)).1
        linarith
      · exact Set.disjoint_left.mp hJ4_ann_disj_exact hj4
          (Set.mem_iUnion.mpr ⟨m, Or.inr ⟨v, hEq.symm⟩⟩)
      · exact Set.disjoint_left.mp hVpunc_exact hvp
          (Set.mem_iUnion.mpr ⟨m, Or.inr ⟨v, hEq.symm⟩⟩)
    obtain ⟨pair_in⟩ := Sph'.hPair m
    exact s31c_transport_filledPairing_scale32 P.orient D_in CB (sep.M_B1 m)
      hCB_core_half hCB_core_germ
      (by simpa only [s31c_smoothCap_flipNormal_core_eq] using Sph'.hHit_inner m)
      hHit_half
      (by simpa only [s31c_smoothCap_flipNormal_core_eq, s31c_smoothCap_flipNormal_discCoreMap4D_eq] using Sph'.hHit_transv m)
      (by simpa only [s31c_smoothCap_flipNormal_core_eq, s31c_smoothCap_flipNormal_discCoreMap4D_eq] using pair_in)
  exact ⟨{
    CB := CB
    hFin := hCB_fin
    hOpen_disj_stage1 := fun l =>
      Disjoint.mono_left hCB_open (Disjoint.union_left (Disjoint.union_left
        (by rw [s31c_smoothCap_flipNormal_open_eq]; exact (Sph'.hFraming_disj_stage1 l).mono_left (Set.image_subset_range _ _))
        (hJ4_open_disj_stage1.mono_right (Set.subset_iUnion (fun l' => (S1.T l').stage.toThickened.thickening) l)))
        (hVpunc_stage1.mono_right (Set.subset_iUnion (fun l' => (S1.T l').stage.toThickened.thickening) l)))
    hOpen_disj_body := fun y' =>
      Disjoint.mono_left hCB_open (Disjoint.union_left (Disjoint.union_left
        (by rw [s31c_smoothCap_flipNormal_open_eq]
            exact Sph'.hFraming_disj_body.mono (Set.image_subset_range _ _)
              (Set.subset_iUnion (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (Body.branch z).bodyEnv) y'))
        (hJ4_open_disj_body.mono_right
          (Set.subset_iUnion (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (Body.branch z).bodyEnv) y')))
        (hVpunc_body.mono_right
          (Set.subset_iUnion (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (Body.branch z).bodyEnv) y')))
    hOpen_disj_ext :=
      Disjoint.mono_left hCB_open (Disjoint.union_left (Disjoint.union_left
        (by rw [s31c_smoothCap_flipNormal_open_eq]; exact hD_in_ext.mono_left (Set.image_subset_range _ _))
        hJ4_open_disj_ext) hVpunc_ext)
    hInner_clear_capBdy := fun m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hcb
      rw [hCB_core_half u hu.le, s31c_smoothCap_flipNormal_core_eq]
      exact Set.disjoint_left.mp (Sph'.hCore_clear_capBdy m) ⟨_, rfl⟩ hcb
    hClear_neckSlab := fun m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hns
      by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
      · rw [hCB_core_half u hu.le, s31c_smoothCap_flipNormal_core_eq] at hns
        exact Set.disjoint_left.mp (Sph'.hCore_clear_neckSlab m) ⟨_, rfl⟩ hns
      · rcases hCB_core_outer u (not_lt.mp hu) with (⟨w, _, hwEq⟩ | hj4) | hvp
        · rw [s31c_smoothCap_flipNormal_core_eq] at hwEq
          exact Set.disjoint_left.mp (Sph'.hCore_clear_neckSlab m) ⟨w, hwEq⟩ hns
        · exact Set.disjoint_left.mp hJ4_ann_disj_exact hj4
            (Set.mem_iUnion.mpr ⟨m, extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m) hns⟩)
        · exact Set.disjoint_left.mp hVpunc_exact hvp
            (Set.mem_iUnion.mpr ⟨m, extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m) hns⟩)
    merTube := Spec.U_mer x j
    S_dual := S_dual
    hMer_small := Spec.hUmer_small x j
    hSdual_sub := hSdual_sub
    hMerS := hMerS
    hSub_merS := hCB_range.trans (union_subset (union_subset
      (by rw [s31c_smoothCap_flipNormal_range_eq, hSdual_eq]
          exact subset_union_left.trans (subset_union_left.trans subset_union_right))
      hJ4_ann_sub_merS) (by rw [hSdual_eq]; exact subset_union_right.trans subset_union_right))
    hHit_inner := fun m => (hPair_all m).1
    hHit_transv := fun m => (hPair_all m).2.1
    hPair := fun m => (hPair_all m).2.2
  }⟩

/-- **Unconditional `Sub2.5` `ChildB` Closure (`s31c_sub25_childB_v2_closedLoc`, `k = 0`)**:
Assembles literal `Nonempty (Extra05ESub25ChildBData Body)` for EVERY concrete V2 shell body
satisfying `V0Stage1ClosedLocalFillClear S1`, `S31CExitBdryInVinj`, and `S31CExitBdryInUmer`! -/
theorem s31c_sub25_childB_v2_closedLoc
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpecV2 Body)
    (hBdryV : S31CExitBdryInVinj Body Spec.toS31CSub25ConcreteShellBodySpec)
    (hBdryU : S31CExitBdryInUmer Body Spec.toS31CSub25ConcreteShellBodySpec) :
    Nonempty (Extra05ESub25ChildBData Body) := by
  classical
  let Cap : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus),
      S31CSub25SingleChildBCap Body x j := fun x j =>
    Classical.choice (s31c_singleChildBCap_v2_closedLoc hFull own hOwn hRetNS hCL Body Spec hBdryV hBdryU x j)
  exact ⟨{
    CB := fun x j => (Cap x j).CB
    hFin := fun x j => (Cap x j).hFin
    hOpen_disj_stage1 := fun x j => (Cap x j).hOpen_disj_stage1
    hOpen_disj_body := fun x j => (Cap x j).hOpen_disj_body
    hOpen_disj_ext := fun x j => (Cap x j).hOpen_disj_ext
    hInner_clear_capBdy := fun x j => (Cap x j).hInner_clear_capBdy
    hClear_neckSlab := fun x j => (Cap x j).hClear_neckSlab
    m_dual := fun x j => (s2bParBranchTorusIdx ((Body.branch x).target j)).1
    merTube := fun x j => (Cap x j).merTube
    S_dual := fun x j => (Cap x j).S_dual
    C_ball := fun x j => (Qv.Q.cornerChart (s2bParBranchTorusIdx ((Body.branch x).target j)).1).chart.imgBall
    hMer_small := fun x j => (Cap x j).hMer_small
    hCball_small := fun x j => (s31c_sub25_cball_props Qv sep _).1
    hCM := fun x j => (s31c_sub25_cball_props Qv sep _).2
    hSdual_sub := fun x j => (Cap x j).hSdual_sub
    hMerS := fun x j => (Cap x j).hMerS
    hSub_merS := fun x j => (Cap x j).hSub_merS
    hHit_inner := fun x j => (Cap x j).hHit_inner
    hHit_transv := fun x j => (Cap x j).hHit_transv
    hPair := fun x j => (Cap x j).hPair
  }⟩

end ChildBClosure

#print axioms s31c_singleChildBCap_v2_closedLoc
#print axioms s31c_sub25_childB_v2_closedLoc

end Poincare4DModern.Core
