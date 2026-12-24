import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_23_SelectedCaseAClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_CaseAGenericFromBCores4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# CaseASep Module 01: Unconditional Outer-Collar Collective Injectivity of Initial B-Side Caps

For ANY `sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1` under `SwarmP1AStage3ExtraFull`:
1. Each `outCaps.toF3S2.clean.capB l` is globally injective on its outer half-collar
   `{p : StandardHandle | 1/2 ≤ ‖p.1‖}` (matching `scaledEmbed ∘ swarmModelMeridianB`).
2. All initial B-side parallel caps `extra05E_sub25_initCap sep x` (`x.2.1.isRight = true`) are
   **unconditionally** collectively injective on the outer half-collar `{u : ClosedD2 | 1/2 ≤ ‖u‖}`:
   distinct corner labels separate via `hFull.cornerChart_imgBall_pairwise_disjoint`, distinct
   parallel tori targeting the same corner separate via `extra05E_stage1_parTorus_alpha_ne` +
   `extra05E_parSubCap_disjoint_collar_of_ne_offset`, and each individual cap is injective on
   `{1/2 ≤ ‖u‖}` via `extra05E_parSubCap_inj_collar`.
3. Consequently, full-disk B-side collective core injectivity of `extra05E_sub25_initCap sep` is
   equivalent (`↔`) to inner-half (`‖u‖ < 1/2`) collective injectivity plus inner-to-outer
   avoidance, giving a direct inner-half entry into `CdxUltra25_27` and `CdxUltra25_23`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}

/-- The lifted `swarmModelMeridianB` framing maps every `p : StandardHandle` into
`(Qv.Q.cornerChart l).chart.imgBall`. -/
lemma caseASep_modelMeridianB_mem_imgBall (l : Qv.Q.S.κ) (p : StandardHandle) :
    (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈
      (Qv.Q.cornerChart l).chart.imgBall :=
  (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
    ⟨swarmModelMeridianB.framing p,
      Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩

/-- `outCaps.toF3S2.clean.capB l` is injective on its entire outer half-collar `{1/2 ≤ ‖p.1‖}`. -/
theorem caseASep_capB_outer_injOn (l : Qv.Q.S.κ) :
    Set.InjOn (outCaps.toF3S2.clean.capB l).disc.framing
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 1} := by
  intro p hp q hq hEq
  rw [outCaps.toF3S2.clean.capB_outer_eq l p hp.1,
    outCaps.toF3S2.clean.capB_outer_eq l q hq.1] at hEq
  have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
  have hp4 : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
  have hq4 : swarmModelMeridianB.framing q ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩))
  exact swarmMeridianB_handle_injective (hInj4 hp4 hq4 hEq)

/-- On `{1/2 ≤ ‖u‖}`, every initial B-side cap `extra05E_sub25_initCap sep x` (`x.2.1.isRight = true`)
maps into the corner chart `imgBall` of its target Stage-1 torus label. -/
theorem caseASep_initB_outer_mem_cornerBall
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hx : x.2.1.isRight = true) (u : ClosedD2) (hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖) :
    (extra05E_sub25_initCap sep x).disc.core u ∈
      (Qv.Q.cornerChart
        (S1.parTorusLabel x.1 ((Sum.elim id id x.2.1).cast (sep.hG_eq x.1)) x.2.2)).chart.imgBall := by
  rcases x with ⟨k, ⟨j | j, h⟩⟩
  · simp at hx
  · let j' := j.cast (sep.hG_eq k)
    let l := S1.parTorusLabel k j' h
    let sgn := S1.parTorusSgn k j' h
    let hb := S1.parTorus_bounds k j' h
    let C := outCaps.toF3S2.clean.capB l
    have hcol : (sep.C_parB k j h).disc.core u =
        (C.swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.core u :=
      (sep.hCpar_collar k j h (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu).2
    let u' : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
      rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2⟩
    let w : ClosedD2 := ⟨SwarmV5.swarmCapOffset (-(8 * S1.parTorusAlpha k j' h)), by
      rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
      exact (extra05E_abs_neg_eight_le_half hb.1).trans (by norm_num)⟩
    have hcore : (C.swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.core u =
        C.disc.framing (u', w) := by
      let D := C.swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2
      change D.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = C.disc.framing (u', w)
      rw [← D.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
      exact (C.swarm_parallel_coreMap_eq_v5 sgn
        (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 u.1).trans (C.disc.extMap_eq (u', w))
    have hu'_ge : (1 / 2 : ℝ) ≤ ‖(u' : Euc 2)‖ := by
      change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖
      rwa [norm_swarmPuncDiskDiffeo2D]
    have hEq : (sep.C_parB k j h).disc.core u =
        (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing (u', w)) :=
      hcol.trans (hcore.trans (outCaps.toF3S2.clean.capB_outer_eq l (u', w) hu'_ge))
    change (sep.C_parB k j h).disc.core u ∈ (Qv.Q.cornerChart l).chart.imgBall
    rw [hEq]
    exact caseASep_modelMeridianB_mem_imgBall l (u', w)

private lemma caseASep_capB_parSubCap_core_eq_of_label_eq
    {l₁ l₂ : Qv.Q.S.κ} (hl : l₁ = l₂) (sgn : Bool) {o ρ : ℝ}
    (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (v : ClosedD2) :
    ((outCaps.toF3S2.clean.capB l₁).swarmParSubCap sgn ho hρ0 hρ).disc.core v =
      ((outCaps.toF3S2.clean.capB l₂).swarmParSubCap sgn ho hρ0 hρ).disc.core v := by
  subst hl; rfl

set_option maxHeartbeats 1000000 in
/-- **Unconditional Outer-Collar Collective Injectivity of Initial B-Side Caps**:
Under `SwarmP1AStage3ExtraFull`, ALL initial B-side caps `extra05E_sub25_initCap sep x`
(`x.2.1.isRight = true`) are globally injective and pairwise disjoint on the outer half-collar
`{u : ClosedD2 | 1/2 ≤ ‖u‖}` — with ZERO additional hypotheses on `sep`. -/
theorem caseASep_initB_outer_collar_collective_inj
    (hCorner_pw : Pairwise (Disjoint on fun l : Qv.Q.S.κ => (Qv.Q.cornerChart l).chart.imgBall))
    (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = true)
    (u v : ClosedD2) (hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖) (hv : (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖)
    (hEq : (extra05E_sub25_initCap sep x).disc.core u =
      (extra05E_sub25_initCap sep y).disc.core v) :
    (x, u) = (y, v) := by
  by_cases hxy : x = y
  · subst hxy
    rcases x with ⟨kx, ⟨jx | jx, hpx⟩⟩
    · simp at hx
    let jx' := jx.cast (sep.hG_eq kx)
    let lx := S1.parTorusLabel kx jx' hpx
    have hcol_x := (sep.hCpar_collar kx jx hpx (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu).2
    have hcol_y := (sep.hCpar_collar kx jx hpx (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv).2
    have hEq' : ((outCaps.toF3S2.clean.capB lx).swarmParSubCap
        (S1.parTorusSgn kx jx' hpx)
        (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds kx jx' hpx).1)
        (S1.parTorus_bounds kx jx' hpx).2.1 (S1.parTorus_bounds kx jx' hpx).2.2).disc.core u =
      ((outCaps.toF3S2.clean.capB lx).swarmParSubCap
        (S1.parTorusSgn kx jx' hpx)
        (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds kx jx' hpx).1)
        (S1.parTorus_bounds kx jx' hpx).2.1 (S1.parTorus_bounds kx jx' hpx).2.2).disc.core v :=
      hcol_x.symm.trans (hEq.trans hcol_y)
    have hInj := extra05E_parSubCap_inj_collar (outCaps.toF3S2.clean.capB lx)
      (caseASep_capB_outer_injOn lx)
      (s := S1.parTorusSgn kx jx' hpx)
      (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds kx jx' hpx).1)
      (S1.parTorus_bounds kx jx' hpx).2.1 (S1.parTorus_bounds kx jx' hpx).2.2
      ((extra05E_abs_neg_eight_le_half (S1.parTorus_bounds kx jx' hpx).1).trans (by norm_num))
    exact Prod.ext rfl (hInj hu hv hEq')
  · exfalso
    have hmem_x := caseASep_initB_outer_mem_cornerBall sep x hx u hu
    have hmem_y := caseASep_initB_outer_mem_cornerBall sep y hy v hv
    rcases x with ⟨kx, ⟨jx | jx, hpx⟩⟩
    · simp at hx
    rcases y with ⟨ky, ⟨jy | jy, hpy⟩⟩
    · simp at hy
    let jx' := jx.cast (sep.hG_eq kx)
    let jy' := jy.cast (sep.hG_eq ky)
    let lx := S1.parTorusLabel kx jx' hpx
    let ly := S1.parTorusLabel ky jy' hpy
    have hl_eq : lx = ly := by
      by_contra hne
      exact Set.disjoint_left.mp (hCorner_pw hne) hmem_x (hEq ▸ hmem_y)
    have hcol_x := (sep.hCpar_collar kx jx hpx (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu).2
    have hcol_y := (sep.hCpar_collar ky jy hpy (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv).2
    have hEq' : ((outCaps.toF3S2.clean.capB lx).swarmParSubCap
        (S1.parTorusSgn kx jx' hpx)
        (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds kx jx' hpx).1)
        (S1.parTorus_bounds kx jx' hpx).2.1 (S1.parTorus_bounds kx jx' hpx).2.2).disc.core u =
      ((outCaps.toF3S2.clean.capB ly).swarmParSubCap
        (S1.parTorusSgn ky jy' hpy)
        (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds ky jy' hpy).1)
        (S1.parTorus_bounds ky jy' hpy).2.1 (S1.parTorus_bounds ky jy' hpy).2.2).disc.core v :=
      hcol_x.symm.trans (hEq.trans hcol_y)
    have hne_sig : (⟨kx, jx'⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨ky, jy'⟩ := by
      intro hsig
      apply hxy
      have hk : kx = ky := congrArg Sigma.fst hsig
      subst hk
      have hj' : jx' = jy' := eq_of_heq (Sigma.mk.inj hsig).2
      have hj_eq : jx = jy := Fin.ext (by simpa [jx', jy'] using congrArg Fin.val hj')
      subst hj_eq
      rfl
    have hα_ne : S1.parTorusAlpha kx jx' hpx ≠ S1.parTorusAlpha ky jy' hpy :=
      extra05E_stage1_parTorus_alpha_ne S1 hne_sig hpx hpy hl_eq
    have ho_ne : -(8 * S1.parTorusAlpha kx jx' hpx) ≠ -(8 * S1.parTorusAlpha ky jy' hpy) := by
      intro h; apply hα_ne; linarith
    have hEq_lx : ((outCaps.toF3S2.clean.capB lx).swarmParSubCap
        (S1.parTorusSgn kx jx' hpx)
        (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds kx jx' hpx).1)
        (S1.parTorus_bounds kx jx' hpx).2.1 (S1.parTorus_bounds kx jx' hpx).2.2).disc.core u =
      ((outCaps.toF3S2.clean.capB lx).swarmParSubCap
        (S1.parTorusSgn ky jy' hpy)
        (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds ky jy' hpy).1)
        (S1.parTorus_bounds ky jy' hpy).2.1 (S1.parTorus_bounds ky jy' hpy).2.2).disc.core v :=
      hEq'.trans (caseASep_capB_parSubCap_core_eq_of_label_eq hl_eq.symm _ _ _ _ v)
    have hDisj := extra05E_parSubCap_disjoint_collar_of_ne_offset
      (outCaps.toF3S2.clean.capB lx) (caseASep_capB_outer_injOn lx)
      (s₁ := S1.parTorusSgn kx jx' hpx) (s₂ := S1.parTorusSgn ky jy' hpy)
      (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds kx jx' hpx).1)
      (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds ky jy' hpy).1)
      (S1.parTorus_bounds kx jx' hpx).2.1 (S1.parTorus_bounds kx jx' hpx).2.2
      (S1.parTorus_bounds ky jy' hpy).2.1 (S1.parTorus_bounds ky jy' hpy).2.2
      ((extra05E_abs_neg_eight_le_half (S1.parTorus_bounds kx jx' hpx).1).trans (by norm_num))
      ((extra05E_abs_neg_eight_le_half (S1.parTorus_bounds ky jy' hpy).1).trans (by norm_num))
      ho_ne
    exact Set.disjoint_left.mp hDisj ⟨u, hu, rfl⟩ ⟨v, hv, hEq_lx.symm⟩

/-- Exact equivalence: full-disk collective B-core injectivity of `extra05E_sub25_initCap sep`
holds iff inner-half (`‖u‖ < 1/2`) B-cores are collectively injective and avoid outer B-collars. -/
theorem caseASep_initB_core_inj_iff_inner
    (hCorner_pw : Pairwise (Disjoint on fun l : Qv.Q.S.κ => (Qv.Q.cornerChart l).chart.imgBall)) :
    (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
        x.2.1.isRight = true → y.2.1.isRight = true →
        (extra05E_sub25_initCap sep x).disc.core u =
          (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v)) ↔
      ((∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
          x.2.1.isRight = true → y.2.1.isRight = true →
          ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
          (extra05E_sub25_initCap sep x).disc.core u =
            (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v)) ∧
       (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
          x.2.1.isRight = true → y.2.1.isRight = true →
          ‖(u : Euc 2)‖ < 1 / 2 → (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ →
          (extra05E_sub25_initCap sep x).disc.core u ≠
            (extra05E_sub25_initCap sep y).disc.core v)) := by
  constructor
  · intro hAll
    refine ⟨fun x y u v hx hy _ _ hEq => hAll x y u v hx hy hEq, ?_⟩
    intro x y u v hx hy hu hv hEq
    have hPair := hAll x y u v hx hy hEq
    have huv : u = v := congrArg Prod.snd hPair
    rw [huv] at hu
    linarith
  · rintro ⟨hIn, hIO⟩ x y u v hx hy hEq
    by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
    · by_cases hv : ‖(v : Euc 2)‖ < 1 / 2
      · exact hIn x y u v hx hy hu hv hEq
      · exact False.elim (hIO x y u v hx hy hu (not_lt.mp hv) hEq)
    · by_cases hv : ‖(v : Euc 2)‖ < 1 / 2
      · exact False.elim (hIO y x v u hy hx hv (not_lt.mp hu) hEq.symm)
      · exact caseASep_initB_outer_collar_collective_inj hCorner_pw x y hx hy u v
          (not_lt.mp hu) (not_lt.mp hv) hEq

section CanonicalRadius

variable {η_fill : ControlRadius}
  {P' : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv' : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P'}
  {hLift' : SwarmCliffordModelLiftEq_v5 Qv'}
  {outCaps' : Sub24OutwardCaps Qv' hLift'}
  {S1' : SwarmV5.SwarmTorusStage1NeckHandoff Qv' hLift'}
  {sep' : Extra05Round1SeparatedCapsV2 η_fill Qv' hLift' outCaps' S1'}

/-- Direct inner-half constructor of a B-side core-injective `Extra05EGenericCapFamily` +
Case-A-only puncture selection ready for `CdxUltra25_23.cdxUltra25_round1_of_selected_caseA`. -/
theorem caseASep_exists_B_core_inj_generic_of_inner_B_cores
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P' Qv' hLift')
    (hIn : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1' sep'.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (extra05E_sub25_initCap sep' x).disc.core u =
        (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v))
    (hIO : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1' sep'.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ →
      (extra05E_sub25_initCap sep' x).disc.core u ≠
        (extra05E_sub25_initCap sep' y).disc.core v) :
    ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1') (hG_eq := sep'.hG_eq))
        (extra05E_sub25_initCap sep') P'.orient
        (extra05E_sub25_Zopen Qv' S1') (extra05E_sub25_Zcore sep'),
      (∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
        (G.C x).disc.core u = (G.C y).disc.core v → (x, u) = (y, v)) ∧
      ∃ Sel : Extra05EPunctureSelection G,
        ∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false := by
  have hB_core :=
    (caseASep_initB_core_inj_iff_inner (sep := sep') hFull.cornerChart_imgBall_pairwise_disjoint).mpr
      ⟨hIn, hIO⟩
  obtain ⟨G, Sel, hSel⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB_core
  exact ⟨G, (cdxUltra25_sub25_caseA_targets_iff G).mp ⟨Sel, hSel⟩, Sel, hSel⟩

end CanonicalRadius

#print axioms caseASep_modelMeridianB_mem_imgBall
#print axioms caseASep_capB_outer_injOn
#print axioms caseASep_initB_outer_mem_cornerBall
#print axioms caseASep_initB_outer_collar_collective_inj
#print axioms caseASep_initB_core_inj_iff_inner
#print axioms caseASep_exists_B_core_inj_generic_of_inner_B_cores

end Poincare4DModern.Core
