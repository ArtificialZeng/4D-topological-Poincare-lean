import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_36_SelectedLimitGlobalPlan4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` Lead — Module 03: Unconditional Closure of V15 Slot 3 (`V0D04CaseABodyWithR2BChildASpecV3`)
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_03_CloseV15Slot3_4D`)

Closes **V15 Slot 3 (`V0D04CaseABodyWithR2BChildASpecV3`)** and concrete `Sub2.5` `ChildA`
(`Nonempty (Extra05ESub25ChildAData D.Body)`, `k = 0`) unconditionally on the **original** generic
cap family `G` and all-Case-A puncture selection `Sel` (zero pre-thinning of `G`, zero change to
`Sel`, zero extra assumptions beyond `V0Stage1ClearV3_ClosedLoc`!):
1. Combines compiled `CdxUltra25_36.cdxUltra25_selectedLimitClear_of_closedLoc`,
   `Sub25ChildAGlue_02B.sub25ChildAGlue_exists_reserved_widePlan_and_GN`, and
   `Sub25ChildAGlue_03B.sub25ChildAGlue_exists_wideBodyData_clear_obs` to build a limit-clear,
   corridor- and slab-reserved selected wide Case-A body `D : CdxUltra25SelectedWideBodyData Sel`.
2. Inhabits every field of `R2BSub25ChildAShellSpecV3 D.Body` (`R2B_09D1A`), discharging:
   - `hCorridor_uniform` via `sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj` and
     `sub25ChildAGlue_wideBody_disj_Zres`,
   - `hCompactSlab_clear_body` directly from `T.KSlab (1 - T.c_Lam / 64) ⊆ R.Z_res` and
     `sub25ChildAGlue_wideBody_disj_Zres`,
   - `hEntryImg_clear_body` from `R.hEntry_sub_Zobs`, `sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell`,
     and vertical-slab wide-shell exclusion `sub25ChildAGlue_verticalSlab_clear_shell`.
3. Immediately invokes compiled `R2B_09D1B.r2b_09d1b_sub25_childA_of_specV3` to also export literal
   `Nonempty (Extra05ESub25ChildAData D.Body)` (`k = 0`) alongside literal
   `childALead_03_v15_slot3_uncond : V0D04CaseABodyWithR2BChildASpecV3`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Dependent-Type Transport Helpers for `tr_opp`, `entryBundle`, and `M_opp` -/

section DependentHelpers

private def childALead03_trOpp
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
    (R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
      (R.V.V_inj (s2bParBranchTorusIdx y))
      (G.C (s2bOppBranch y))
      (!y.2.1.isRight) :=
  match y with
  | ⟨k, ⟨.inl i, hi⟩⟩ => (R.TG ⟨k, ⟨.inl i, hi⟩⟩ rfl).tr_opp
  | ⟨k, ⟨.inr i, hi⟩⟩ =>
      Classical.choice (s2b_exists_parBranch_collarTransition G R.V ⟨k, ⟨.inl i, hi⟩⟩)

private def childALead03_castEntryBundle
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
    (R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext)
    {y₀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hEq : y = y₀) (hy₀ : y₀.2.1.isRight = false)
    {τ φ s ε_s ε_t0 ε_t1 r_n r_hi tol₁ tol₂ : ℝ} {sgn : Bool}
    (htol : tol₁ = tol₂)
    (E : R2BChildAEntryBundle (isB := false) (R.TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₁) :
    R2BChildAEntryBundle (isB := y.2.1.isRight) (childALead03_trOpp R y)
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₂ := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · exact E
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma childALead03_castEntryBundle_cLam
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
    (R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext)
    {y₀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hEq : y = y₀) (hy₀ : y₀.2.1.isRight = false)
    {τ φ s ε_s ε_t0 ε_t1 r_n r_hi tol₁ tol₂ : ℝ} {sgn : Bool}
    (htol : tol₁ = tol₂)
    (E : R2BChildAEntryBundle (isB := false) (R.TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₁) :
    (childALead03_castEntryBundle R hEq hy₀ htol E).c_Lam = E.c_Lam := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · rfl
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma childALead03_castEntryBundle_straightMap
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
    (R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext)
    {y₀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hEq : y = y₀) (hy₀ : y₀.2.1.isRight = false)
    {τ φ s ε_s ε_t0 ε_t1 r_n r_hi tol₁ tol₂ : ℝ} {sgn : Bool}
    (htol : tol₁ = tol₂)
    (E : R2BChildAEntryBundle (isB := false) (R.TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₁) (z : Euc4) :
    r2b_09b_straightEntryMap (isB := y.2.1.isRight) (childALead03_trOpp R y)
      τ φ s ε_s ε_t0 ε_t1 sgn (childALead03_castEntryBundle R hEq hy₀ htol E).c_Lam z =
    r2b_09b_straightEntryMap (isB := false) (R.TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn E.c_Lam z := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · rfl
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma childALead03_Mopp_framing_of_false
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {isB : Bool} (his : isB = false) :
    (r2bChildAMOppCap sep l isB).disc.framing = (sep.M_B1 l).disc.framing := by
  subst his; rfl

private lemma childALead03_shellPinched_eq_of_idx_eq
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {y y₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hEq : y = y₀)
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (u : Euc4) :
    (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1
      (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn u) =
    (S1.t (s2bParBranchTorusIdx y₀).1).torusMap (s2bParBranchTorusIdx y₀).2.1
      (s2bShellPinched y₀.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn u) := by
  subst hEq; rfl

private lemma childALead03_oppExtMap_eq_of_idx_eq
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    {y y₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hEq : y = y₀) (q : Euc4) :
    (G.C (s2bOppBranch y)).disc.extMap q = (G.C (s2bOppBranch y₀)).disc.extMap q := by
  subst hEq; rfl

end DependentHelpers

/-! ## Section 2: Direct Inhabitation of `R2BSub25ChildAShellSpecV3 D.Body` & V15 Slot 3 Closure -/

section CloseV15Slot3

/-- **Same-`(G, Sel)` Selected-Wide Case-A Body with `R2BSub25ChildAShellSpecV3`**:
Under `V0Stage1ClearV3_ClosedLoc` and all-Case-A `Sel`, constructs a concrete limit-clear
`D : CdxUltra25SelectedWideBodyData Sel` on the **original** `(G, Sel)` carrying a complete
`R2BSub25ChildAShellSpecV3 D.Body`. -/
theorem childALead_03_exists_selectedWide_caseA_body_specV3
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel, Nonempty (R2BSub25ChildAShellSpecV3 D.Body) := by
  classical
  have hCr : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    subset_union_right
  have hS1_clear := hClear.1.1
  have hExt := hClear.1.2.1
  have hGuard : cdxUltra25_selectedLimitClear Sel :=
    cdxUltra25_selectedLimitClear_of_closedLoc hClear.2
  -- Step 1: Per-torus limit-clear ceiling `b_ext` for `v5cStage1ExtObstacle`.
  let TIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  have hLimMargins (t : TIdx) : ∃ a : ℝ, 0 < a ∧
      (∀ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ sgn : Bool, |τ| + (5 / 4 : ℝ) * ε_t1 ≤ 1 / 16 → ε_s < a →
        Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 t.1)) := by
    by_cases he : ∃ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t
    · obtain ⟨p, hp⟩ := he
      have h := cdxUltra25_selectedLimit_clear_ext hGuard p
      dsimp only at h; rw [hp] at h
      obtain ⟨a, ha, hS⟩ := cdxUltra25_wideCaseA_clear_limit_guard t.1 t.2.1
        (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 t.1) h
      exact ⟨a, ha, fun _ _ => hS⟩
    · exact ⟨1, one_pos, fun p hp => (he ⟨p, hp⟩).elim⟩
  choose b_ext hb_ext hLimSpec using hLimMargins
  -- Step 2: Reserved slab-separated wide global plan & glued necks `R`, plus obstacle-clear wide body `B`.
  obtain ⟨R⟩ := sub25ChildAGlue_exists_reserved_widePlan_and_GN Qv hLift hFull outCaps probe S1
    hS1_clear hExt sep G Sel hCaseA b_ext hb_ext
  obtain ⟨B, hBase_obs⟩ := sub25ChildAGlue_exists_wideBodyData_clear_obs Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr outCaps S1 hS1_clear hExt sep G Sel
    R.V R.hρB_cl R.hρB_disj R.W R.GN hCaseA R.Z_obs R.hZobs_cl R.hZobs_core
  have hZres_disj_body : Disjoint R.Z_res (⋃ z, (B.branch z).bodyEnv) :=
    sub25ChildAGlue_wideBody_disj_Zres B R.hZres_sub_Zobs R.hZobs_sub_WZ R.hRaw_disj_Zres hBase_obs
  -- Step 3: Assemble `D : CdxUltra25SelectedWideBodyData Sel`.
  have hTight : ∀ p : S2BPuncIdx Sel,
      0 < R.W.old.τ_star p ∧ |R.W.old.τ_star p| ≤ 1 / 32 ∧
      |R.W.old.φ_star p| ≤ 1 / 64 ∧ |R.W.old.s_star p| ≤ 1 / 64 :=
    fun p => ⟨R.hSlab.hτ_pos p, R.hSlab.hτ_tight p, R.hSlab.hφ_tight p, R.hSlab.hs_tight p⟩
  have hOpenExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom)
      (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) := by
    intro p s
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let F := cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom
    have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
      hLimSpec t p rfl (R.W.old.hp_params p) s (R.W.tilt p) (R.hSmall_ext p)
    have hStage (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
      (R.W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩)))
    have hCollar (l : Qv.Q.S.κ) :
        Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
      by_cases hl : l = t.1
      · rw [hl]; exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
      · exact hTarget.mono_right ((Set.image_subset_range _ _).trans
          (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
    exact cdxUltra25_ext_clear_transfer t.1 hTarget hStage hCollar p.1.1
  have hOuterExt (p : S2BPuncIdx Sel) :
      Disjoint (R.GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    (hOpenExt p (R.GN.glued p).sgnV1).mono_left
      ((R.GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
  obtain ⟨Body, hEnv, f, hSel⟩ := cdxUltra25_literal_wide_body_with_longitude_contained hCaseA hOuterExt B
    (fun p => (hTight p).2.1) (fun p => (hTight p).2.2.2)
  let D : CdxUltra25SelectedWideBodyData Sel := {
    V := R.V, ρ_B := R.ρ_B, W := R.W, hTight := hTight, hOpenExt := hOpenExt
    GN := R.GN, hOuterExt := hOuterExt, B := B, Body := Body, hEnv := hEnv, f := f, hSelected := hSel
  }
  have hZbody_eq : (⋃ z, (D.Body.branch z).bodyEnv) = ⋃ z, (B.branch z).bodyEnv :=
    Set.iUnion_congr hEnv
  -- Step 4: Inhabit `R2BSub25ChildAShellSpecV3 D.Body`.
  let p_xj : ∀ x, Fin (D.Body.branch x).genus → S2BPuncIdx Sel :=
    fun x j => ⟨x, (B.branch x).puncEquiv (D.f x j)⟩
  let y_p : ∀ x, Fin (D.Body.branch x).genus → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
    fun x j => (Sel.partner (p_xj x j).1 (p_xj x j).2).1
  let T_xj : ∀ x (j : Fin (D.Body.branch x).genus),
      Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel R.V (y_p x j) (hCaseA (p_xj x j)) :=
    fun x j => R.TG (y_p x j) (hCaseA (p_xj x j))
  let δ_τ_xj : ∀ x, Fin (D.Body.branch x).genus → ℝ :=
    fun x j => sub25ChildAGlue_tauMin Sel (y_p x j) / 2 + 8 * R.W.old.ε_t1 (p_xj x j)
  have htol_eq : ∀ x (j : Fin (D.Body.branch x).genus),
      sub25ChildAGlue_tauMin Sel (y_p x j) / 4 =
        (δ_τ_xj x j - 8 * R.W.old.ε_t1 (p_xj x j)) / 2 := fun x j => by
    dsimp only [δ_τ_xj]; ring
  let entryB_xj : ∀ x (j : Fin (D.Body.branch x).genus),
      let y := (D.Body.branch x).target j
      R2BChildAEntryBundle (childALead03_trOpp R y)
        (R.W.old.τ_star (p_xj x j)) (R.W.old.φ_star (p_xj x j)) (R.W.old.s_star (p_xj x j))
        (R.W.old.ε_s (p_xj x j)) (R.W.old.ε_t0 (p_xj x j)) (R.W.old.ε_t1 (p_xj x j))
        (R.GN.glued (p_xj x j)).sgnV1
        (T_xj x j).r_near (T_xj x j).r_cor_hi ((δ_τ_xj x j - 8 * R.W.old.ε_t1 (p_xj x j)) / 2) :=
    fun x j =>
      childALead03_castEntryBundle R (D.hSelected x j).2.2.1 (hCaseA (p_xj x j)) (htol_eq x j)
        (R.entryB (p_xj x j))
  refine ⟨D, ⟨{
    hBody_union_cl := cdxUltra25_selectedWideBody_union_closed D
    V_inj := R.V.V_inj
    hVinj_open := R.V.hVinj_open
    hMod_Vinj := R.V.hMod_Vinj
    hVinj_dom := R.V.hVinj_dom
    hVinj_inj := R.V.hVinj_inj
    tr_opp := childALead03_trOpp R
    τ_star := fun x j => R.W.old.τ_star (p_xj x j)
    φ_star := fun x j => R.W.old.φ_star (p_xj x j)
    s_star := fun x j => R.W.old.s_star (p_xj x j)
    ε_s := fun x j => R.W.old.ε_s (p_xj x j)
    ε_t0 := fun x j => R.W.old.ε_t0 (p_xj x j)
    ε_t1 := fun x j => R.W.old.ε_t1 (p_xj x j)
    sgn := fun x j => (R.GN.glued (p_xj x j)).sgnV1
    hp_params := fun x j => R.W.old.hp_params (p_xj x j)
    hτ_pos := fun x j => R.hSlab.hτ_pos (p_xj x j)
    hτ_tight := fun x j => R.hSlab.hτ_tight (p_xj x j)
    hφ_tight := fun x j => R.hSlab.hφ_tight (p_xj x j)
    hs_tight := fun x j => R.hSlab.hs_tight (p_xj x j)
    hbA_shell := fun x j q => by
      dsimp only
      have hy_eq : (D.Body.branch x).target j = y_p x j := (D.hSelected x j).2.2.1
      rw [(D.hSelected x j).1, (B.branch x).hbA_eq (D.f x j) q,
        cdxUltra25_wideGlued_basisA_old_eq R.W R.GN (p_xj x j) (hCaseA (p_xj x j))
          (B.branch x).hρx0 ((B.branch x).hρx_le (D.f x j)) q]
      unfold s2bPlanTEnd
      exact (childALead03_shellPinched_eq_of_idx_eq sep hy_eq _ _ _ _ _ _ _ _).symm
    r_near := fun x j => (T_xj x j).r_near
    r_cor_hi := fun x j => (T_xj x j).r_cor_hi
    c_bound := fun _ _ => 3 / 4
    c₀ := fun _ _ => 3 / 8
    δ_t_max := fun x j => (T_xj x j).δ_t_max
    δ_τ := δ_τ_xj
    hr_near_bounds := fun x j => by
      dsimp only
      rw [(D.hSelected x j).2.2.1]
      exact ⟨(T_xj x j).hrn_ge, (T_xj x j).hrn_lt_cor.trans (T_xj x j).hrcor_lt1⟩
    hr_cor_hi := fun x j => ⟨(T_xj x j).hrn_lt_cor, (T_xj x j).hrcor_lt1⟩
    hc_bounds := fun x j => by
      dsimp only
      have hyA : ((D.Body.branch x).target j).2.1.isRight = false := (D.hSelected x j).2.2.2.1
      simp only [hyA, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by norm_num, by norm_num, le_rfl, (T_xj x j).hδtmax0, (T_xj x j).hδtmax4⟩
    hδτ_gt := fun x j => by
      dsimp only [δ_τ_xj]
      linarith [(sub25ChildAGlue_tauMin_bounds Sel (y_p x j)).1]
    hv0_lt_c0 := fun x j => by
      dsimp only
      rw [(D.hSelected x j).2.2.1]
      let t_y := s2bParBranchTorusIdx (y_p x j)
      have hS1_ty := hS1_clear.1 t_y
      have hρ0 : 0 < S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 :=
        (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
      exact (sub25ChildAGlue_caseA_Apar_bounds (S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2)
        hS1_ty.1 hS1_ty.2.1 hρ0 hS1_ty.2.2.1
        (R.hSlab.hτ_tight (p_xj x j)) (R.hSlab.hs_tight (p_xj x j))).2.2.2.2
    hNear_clear_inner := fun x j => by
      dsimp only
      have hy_eq : (D.Body.branch x).target j = y_p x j := (D.hSelected x j).2.2.1
      have hyA : ((D.Body.branch x).target j).2.1.isRight = false := (D.hSelected x j).2.2.2.1
      rw [childALead03_Mopp_framing_of_false sep _ hyA, hy_eq]
      exact ⟨(T_xj x j).hNear_MB1, (T_xj x j).δ_in, (T_xj x j).hδin0, (T_xj x j).hNear_self⟩
    entryBundle := entryB_xj
    hParRoom := fun x j => by
      dsimp only
      have hy_eq : (D.Body.branch x).target j = y_p x j := (D.hSelected x j).2.2.1
      have hyA : ((D.Body.branch x).target j).2.1.isRight = false := (D.hSelected x j).2.2.2.1
      simp only [hyA, Bool.false_eq_true, ↓reduceIte]
      rw [hy_eq]
      let t_y := s2bParBranchTorusIdx (y_p x j)
      have hS1_ty := hS1_clear.1 t_y
      have hρ0 : 0 < S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 :=
        (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
      have hApar := sub25ChildAGlue_caseA_Apar_bounds (S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2)
        hS1_ty.1 hS1_ty.2.1 hρ0 hS1_ty.2.2.1
        (R.hSlab.hτ_tight (p_xj x j)) (R.hSlab.hs_tight (p_xj x j))
      refine ⟨hApar.1, fun _ => hApar.2.1, ?_⟩
      have hv1_le : |-(8 * S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2) +
          (if S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2 then -S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
            else S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2) * (8 * R.W.old.s_star (p_xj x j))| ≤ 1 / 4 := by
        linarith [hApar.2.2.1, hS1_ty.2.1, hS1_ty.2.2.1]
      have hv1_sq : (-(8 * S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2) +
          (if S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2 then -S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
            else S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2) * (8 * R.W.old.s_star (p_xj x j))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        nlinarith [abs_le.mp hv1_le]
      have hδ_sq : (T_xj x j).δ_t_max ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        nlinarith [(T_xj x j).hδtmax0, (T_xj x j).hδtmax4]
      have hmax_le : max _ ((T_xj x j).δ_t_max ^ 2) ≤ (1 / 4 : ℝ) ^ 2 := max_le hv1_sq hδ_sq
      linarith
    hCorridor_uniform := fun x j δ_t hδt0 hδt_lt => by
      dsimp only
      have hy_eq : (D.Body.branch x).target j = y_p x j := (D.hSelected x j).2.2.1
      have hyA : ((D.Body.branch x).target j).2.1.isRight = false := (D.hSelected x j).2.2.2.1
      rw [hZbody_eq, childALead03_Mopp_framing_of_false sep _ hyA]
      simp only [hyA, Bool.false_eq_true, ↓reduceIte]
      rw [hy_eq]
      let p := p_xj x j
      let y := y_p x j
      let t_y := s2bParBranchTorusIdx y
      let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
      let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
      let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
      have hS1_ty := hS1_clear.1 t_y
      have hα0 : 0 < α_y := hS1_ty.1
      have hα200 : α_y ≤ 1 / 200 := hS1_ty.2.1
      have hρ8 : ρ_y ≤ α_y / 8 := hS1_ty.2.2.1
      have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
      have hτmin0 : 0 < sub25ChildAGlue_tauMin Sel y := (sub25ChildAGlue_tauMin_bounds Sel y).1
      have hv0_pos : 0 < ρ_y * (4 * sub25ChildAGlue_tauMin Sel y) := by positivity
      have hv0_le : ρ_y * (4 * sub25ChildAGlue_tauMin Sel y) ≤ ρ_y * (8 * R.W.old.τ_star p) := by
        have hlo := R.hSlab.hτ_lower p
        nlinarith [hρ0, hτmin0, hlo]
      have hs_abs : |(if sgn_y then -ρ_y else ρ_y) * (8 * R.W.old.s_star p)| ≤ ρ_y / 8 := by
        have hsgn : |if sgn_y then -ρ_y else ρ_y| = ρ_y := by cases sgn_y <;> simp [abs_of_pos hρ0]
        rw [abs_mul, hsgn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        nlinarith [R.hSlab.hs_tight p, hρ0]
      exact sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj
        (sep.M_B1 (r2bChildATargetLabel sep y)) B.hBody_union_cl
        hv0_pos hv0_le
        (by linarith [hα200, hρ8])
        (by linarith [(abs_le.mp hs_abs).1])
        (by linarith [(abs_le.mp hs_abs).2])
        (by linarith [hα0, hρ8])
        hδt0 hδt_lt (T_xj x j).hδtmax4
        (hZres_disj_body.mono_left (R.hKC_sub_Zres y (hCaseA p)))
    hCompactSlab_clear_body := fun x j q hq_lo hq_hi hq_snd hq_slab => by
      change (G.C (s2bOppBranch ((D.Body.branch x).target j))).disc.extMap q ∉
        ⋃ z, (D.Body.branch z).bodyEnv
      rw [hZbody_eq, childALead03_oppExtMap_eq_of_idx_eq G (D.hSelected x j).2.2.1]
      let p := p_xj x j
      let y := y_p x j
      have hcLam_eq : (entryB_xj x j).c_Lam = (T_xj x j).c_Lam :=
        (childALead03_castEntryBundle_cLam R (D.hSelected x j).2.2.1 (hCaseA p) (htol_eq x j)
          (R.entryB p)).trans (R.hEntry_cLam p)
      rw [hcLam_eq] at hq_hi
      have hτmin0 : 0 < sub25ChildAGlue_tauMin Sel y := (sub25ChildAGlue_tauMin_bounds Sel y).1
      have hτ_lo : 6 * sub25ChildAGlue_tauMin Sel y < 8 * R.W.old.τ_star p := by
        linarith [R.hSlab.hτ_lower p]
      have h8ε : 8 * R.W.old.ε_t1 p ≤ sub25ChildAGlue_tauMin Sel y := by
        linarith [R.hSlab.hεt1_le_tau p]
      have hq0 : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM q) 0 := by
        dsimp only [δ_τ_xj] at hq_slab
        linarith [(abs_lt.mp hq_slab).1, hτ_lo, h8ε, hτmin0]
      have hInRes : (G.C (s2bOppBranch y)).disc.extMap q ∈ R.Z_res :=
        R.hKSlabIn_sub_Zres y (hCaseA p) ⟨q, ⟨hq_lo.le, hq_hi, hq_snd.le, hq0⟩, rfl⟩
      exact Set.disjoint_left.mp hZres_disj_body hInRes
    hEntryImg_clear_body := fun x j z hz59 hz1 hzv => by
      change (G.C (s2bOppBranch ((D.Body.branch x).target j))).disc.extMap
        (r2b_09b_straightEntryMap (childALead03_trOpp R ((D.Body.branch x).target j))
          (R.W.old.τ_star (p_xj x j)) (R.W.old.φ_star (p_xj x j)) (R.W.old.s_star (p_xj x j))
          (R.W.old.ε_s (p_xj x j)) (R.W.old.ε_t0 (p_xj x j)) (R.W.old.ε_t1 (p_xj x j))
          (R.GN.glued (p_xj x j)).sgnV1 (entryB_xj x j).c_Lam z) ∉
        ⋃ z, (D.Body.branch z).bodyEnv
      rw [hZbody_eq, childALead03_oppExtMap_eq_of_idx_eq G (D.hSelected x j).2.2.1,
        childALead03_castEntryBundle_straightMap R (D.hSelected x j).2.2.1 (hCaseA (p_xj x j))
          (htol_eq x j) (R.entryB (p_xj x j)) z]
      let p := p_xj x j
      let y := y_p x j
      let T := T_xj x j
      let EB := R.entryB p
      let sgn := (R.GN.glued p).sgnV1
      let Q := r2b_09b_straightEntryMap (isB := false) T.tr_opp
        (R.W.old.τ_star p) (R.W.old.φ_star p) (R.W.old.s_star p)
        (R.W.old.ε_s p) (R.W.old.ε_t0 p) (R.W.old.ε_t1 p) sgn EB.c_Lam
      have hz29 : (29 / 32 : ℝ) ≤ ‖euc4FstCLM z‖ := by linarith
      have hQb := EB.hQ_bounds z hz29 hz1.le hzv
      have hInObs : (G.C (s2bOppBranch y)).disc.extMap (Q z) ∈ R.Z_obs :=
        R.hEntry_sub_Zobs p z hz29 hz1.le hzv
      have hτ_slab : |(euc4SndCLM (Q z)) 0 - 8 * R.W.old.τ_star p| < sub25ChildAGlue_tauMin Sel y :=
        sub25ChildAGlue_entry_tauSlab_bound (R.W.old.hp_params p).hεt1_pos
          (by linarith [(R.W.old.hp_params p).hεt1_le, R.hEps_tau p])
          (sub25ChildAGlue_tauMin_bounds Sel y).1 hQb.2.2.2.1
      have hNotShell : ∀ p' : S2BPuncIdx Sel,
          (G.C (s2bOppBranch y)).disc.extMap (Q z) ∉ R.GN.outerShell p' := by
        intro p' hOut
        have hInWide := R.GN.hOuter_sub_shell p' hOut
        have hProx := T.hTheta_prox (Q z) hQb.1 hQb.2.1.le (by linarith only [hQb.2.2.1])
        exact sub25ChildAGlue_verticalSlab_clear_shell R.hSlab hCaseA R.hEps_tau R.hWideV
          p sgn T.tr_opp (Q z) hProx.1 hProx.2.1.le hProx.2.2 hQb.2.2.1 hτ_slab
          ((hQb.2.2.2.2 hz1).1 hz59).2 p' (R.GN.glued p').sgnV1 (fun heq => by subst heq; rfl) hInWide
      exact sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs hInObs hNotShell
  }⟩⟩

/-- **Unconditional `ChildA` (`k = 0`) on the Same-`(G, Sel)` Selected-Wide Case-A Body**:
Combines `childALead_03_exists_selectedWide_caseA_body_specV3` with `R2B_09D1B.r2b_09d1b_sub25_childA_of_specV3`. -/
theorem childALead_03_exists_selectedWide_caseA_body_and_childA
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧ Nonempty (Extra05ESub25ChildAData D.Body) := by
  obtain ⟨D, ⟨Spec⟩⟩ := childALead_03_exists_selectedWide_caseA_body_specV3 Qv hLift hFull outCaps probe
    S1 hClear sep G Sel hCaseA
  exact ⟨D, ⟨Spec⟩,
    r2b_09d1b_sub25_childA_of_specV3 Qv hLift hFull outCaps probe hε hεA S1 hClear.1.1 sep G D.Body Spec⟩

/-- **UNCONDITIONAL CLOSURE OF V15 SLOT 3 (`V0D04CaseABodyWithR2BChildASpecV3`)**:
Discharges the exact `Frontier_Swarm_V15` Slot-3 obligation on the original `(G, Sel)` with zero
extra hypotheses and strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem childALead_03_v15_slot3_uncond : V0D04CaseABodyWithR2BChildASpecV3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε _hε _hεA S1 hClear sep G Sel hCaseA
  exact ⟨G, Sel, hCaseA,
    childALead_03_exists_selectedWide_caseA_body_specV3 Qv hLift hFull outCaps probe S1 hClear sep G Sel hCaseA⟩

end CloseV15Slot3

#print axioms Poincare4DModern.Core.childALead_03_exists_selectedWide_caseA_body_specV3
#print axioms Poincare4DModern.Core.childALead_03_exists_selectedWide_caseA_body_and_childA
#print axioms Poincare4DModern.Core.childALead_03_v15_slot3_uncond

end Poincare4DModern.Core
