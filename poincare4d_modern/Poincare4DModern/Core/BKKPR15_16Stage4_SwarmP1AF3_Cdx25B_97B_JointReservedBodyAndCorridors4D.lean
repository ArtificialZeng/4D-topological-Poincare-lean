import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_97A_JointReservedPlan4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_03_CloseV15Slot3_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60A_RadialDescentCorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D

/-! Jointly reserved selected wide Case-A body carrying BOTH:
1. Full `R2BSub25ChildAShellSpecV3 D.Body` + `Extra05ESub25ChildAData D.Body` (`ChildA`), and
2. Pre-reserved ChildB torus corridors (`L_vert`, `L_horiz`, `L_far`) proven disjoint from
   the entire `⋃ y, (B.branch y).bodyEnv` and all `cdxUltra25_directChildCarrierObs B x`,
   Stage-3 obstacles, and exact dual cores. -/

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

section Helpers

private def cdx25B97B_trOpp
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
      (R.V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight) :=
  match y with
  | ⟨k, ⟨.inl i, hi⟩⟩ => (R.TG ⟨k, ⟨.inl i, hi⟩⟩ rfl).tr_opp
  | ⟨k, ⟨.inr i, hi⟩⟩ =>
      Classical.choice (s2b_exists_parBranch_collarTransition G R.V ⟨k, ⟨.inl i, hi⟩⟩)

private def cdx25B97B_castEntryBundle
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
    R2BChildAEntryBundle (isB := y.2.1.isRight) (cdx25B97B_trOpp R y)
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₂ := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · exact E
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma cdx25B97B_castEntryBundle_cLam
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
    (cdx25B97B_castEntryBundle R hEq hy₀ htol E).c_Lam = E.c_Lam := by
  subst hEq; subst htol; rcases y with ⟨k, ⟨i | i, hi⟩⟩; · rfl; · exact absurd hy₀ (by simp [Sum.isRight])

private lemma cdx25B97B_castEntryBundle_straightMap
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
    r2b_09b_straightEntryMap (isB := y.2.1.isRight) (cdx25B97B_trOpp R y)
      τ φ s ε_s ε_t0 ε_t1 sgn (cdx25B97B_castEntryBundle R hEq hy₀ htol E).c_Lam z =
    r2b_09b_straightEntryMap (isB := false) (R.TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn E.c_Lam z := by
  subst hEq; subst htol; rcases y with ⟨k, ⟨i | i, hi⟩⟩; · rfl; · exact absurd hy₀ (by simp [Sum.isRight])

private lemma cdx25B97B_Mopp_framing_of_false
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

private lemma cdx25B97B_shellPinched_eq_of_idx_eq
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

private lemma cdx25B97B_oppExtMap_eq_of_idx_eq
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

end Helpers

/-- One selected wide Case-A body simultaneously carrying full ChildA (`SpecV3` + `CA`)
and pre-reserved ChildB torus corridors (`R`, `CB`, `hBase_obs`). -/
structure Cdx25BJointReservedBody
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
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) where
  b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ
  hb_ext : ∀ t, 0 < b_ext t
  R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext
  CB : Cdx25BChildBReserves R
  B : CdxUltra25WideBodyData R.GN
  Body : Extra05ESub25BodyData G
  hTight : ∀ p : S2BPuncIdx Sel,
    0 < R.W.old.τ_star p ∧ |R.W.old.τ_star p| ≤ 1 / 32 ∧
    |R.W.old.φ_star p| ≤ 1 / 64 ∧ |R.W.old.s_star p| ≤ 1 / 64
  hOpenExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom)
    (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)
  hOuterExt : ∀ p, Disjoint (R.GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)
  hEnv : ∀ x, (Body.branch x).bodyEnv = (B.branch x).bodyEnv
  f : ∀ x, Fin (Body.branch x).genus ≃ Fin (B.branch x).g
  hSelected : ∀ x (j : Fin (Body.branch x).genus),
    (Body.branch x).bA j = (B.branch x).bA (f x j) ∧
    (Body.branch x).bB j = (B.branch x).bB (f x j) ∧
    (Body.branch x).target j = (Sel.partner x ((B.branch x).puncEquiv (f x j))).1 ∧
    ((Body.branch x).target j).2.1.isRight = false ∧
    (Body.branch x).hasCore j = true
  hBase_obs : ∀ x, Disjoint
    ((B.branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (B.branch x).g,
      (R.GN.glued ⟨x, (B.branch x).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((B.branch x).puncEquiv j).1 : Euc 2)‖})
    R.Z_obs
  SpecV3 : R2BSub25ChildAShellSpecV3 Body
  CA : Extra05ESub25ChildAData Body

def Cdx25BJointReservedBody.D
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
    (J : Cdx25BJointReservedBody Qv hLift S1 sep G Sel hCaseA) :
    CdxUltra25SelectedWideBodyData Sel where
  V := J.R.V
  ρ_B := J.R.ρ_B
  W := J.R.W
  hTight := J.hTight
  hOpenExt := J.hOpenExt
  GN := J.R.GN
  hOuterExt := J.hOuterExt
  B := J.B
  Body := J.Body
  hEnv := J.hEnv
  f := J.f
  hSelected := J.hSelected

theorem cdx25B_exists_joint_reserved_body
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
    Nonempty (Cdx25BJointReservedBody Qv hLift S1 sep G Sel hCaseA) := by
  classical
  have hCr : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    subset_union_right
  have hS1_clear := hClear.1.1
  have hExt := hClear.1.2.1
  have hGuard : cdxUltra25_selectedLimitClear Sel :=
    cdxUltra25_selectedLimitClear_of_closedLoc hClear.2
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
  obtain ⟨R, ⟨CB⟩⟩ := cdx25B_exists_joint_reserved_plan_and_GN Qv hLift hFull outCaps probe S1
    hS1_clear hExt sep G Sel hCaseA b_ext hb_ext
  obtain ⟨B, hBase_obs⟩ := sub25ChildAGlue_exists_wideBodyData_clear_obs Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr outCaps S1 hS1_clear hExt sep G Sel
    R.V R.hρB_cl R.hρB_disj R.W R.GN hCaseA R.Z_obs R.hZobs_cl R.hZobs_core
  have hZres_disj_body : Disjoint R.Z_res (⋃ z, (B.branch z).bodyEnv) :=
    sub25ChildAGlue_wideBody_disj_Zres B R.hZres_sub_Zobs R.hZobs_sub_WZ R.hRaw_disj_Zres hBase_obs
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
    GN := R.GN, hOuterExt := hOuterExt, B := B, Body := Body, hEnv := hEnv, f := f, hSelected := hSel }
  have hZbody_eq : (⋃ z, (Body.branch z).bodyEnv) = ⋃ z, (B.branch z).bodyEnv := Set.iUnion_congr hEnv
  let p_xj : ∀ x, Fin (Body.branch x).genus → S2BPuncIdx Sel := fun x j => ⟨x, (B.branch x).puncEquiv (f x j)⟩
  let y_p : ∀ x, Fin (Body.branch x).genus → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
    fun x j => (Sel.partner (p_xj x j).1 (p_xj x j).2).1
  let T_xj : ∀ x (j : Fin (Body.branch x).genus),
      Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel R.V (y_p x j) (hCaseA (p_xj x j)) :=
    fun x j => R.TG (y_p x j) (hCaseA (p_xj x j))
  let δ_τ_xj : ∀ x, Fin (Body.branch x).genus → ℝ :=
    fun x j => sub25ChildAGlue_tauMin Sel (y_p x j) / 2 + 8 * R.W.old.ε_t1 (p_xj x j)
  have htol_eq : ∀ x (j : Fin (Body.branch x).genus),
      sub25ChildAGlue_tauMin Sel (y_p x j) / 4 =
        (δ_τ_xj x j - 8 * R.W.old.ε_t1 (p_xj x j)) / 2 := fun x j => by dsimp only [δ_τ_xj]; ring
  let entryB_xj : ∀ x (j : Fin (Body.branch x).genus),
      let y := (Body.branch x).target j
      R2BChildAEntryBundle (cdx25B97B_trOpp R y)
        (R.W.old.τ_star (p_xj x j)) (R.W.old.φ_star (p_xj x j)) (R.W.old.s_star (p_xj x j))
        (R.W.old.ε_s (p_xj x j)) (R.W.old.ε_t0 (p_xj x j)) (R.W.old.ε_t1 (p_xj x j))
        (R.GN.glued (p_xj x j)).sgnV1
        (T_xj x j).r_near (T_xj x j).r_cor_hi ((δ_τ_xj x j - 8 * R.W.old.ε_t1 (p_xj x j)) / 2) :=
    fun x j => cdx25B97B_castEntryBundle R (hSel x j).2.2.1 (hCaseA (p_xj x j)) (htol_eq x j) (R.entryB (p_xj x j))
  let SpecV3 : R2BSub25ChildAShellSpecV3 Body := {
    hBody_union_cl := cdxUltra25_selectedWideBody_union_closed D
    V_inj := R.V.V_inj, hVinj_open := R.V.hVinj_open, hMod_Vinj := R.V.hMod_Vinj
    hVinj_dom := R.V.hVinj_dom, hVinj_inj := R.V.hVinj_inj, tr_opp := cdx25B97B_trOpp R
    τ_star := fun x j => R.W.old.τ_star (p_xj x j), φ_star := fun x j => R.W.old.φ_star (p_xj x j)
    s_star := fun x j => R.W.old.s_star (p_xj x j), ε_s := fun x j => R.W.old.ε_s (p_xj x j)
    ε_t0 := fun x j => R.W.old.ε_t0 (p_xj x j), ε_t1 := fun x j => R.W.old.ε_t1 (p_xj x j)
    sgn := fun x j => (R.GN.glued (p_xj x j)).sgnV1, hp_params := fun x j => R.W.old.hp_params (p_xj x j)
    hτ_pos := fun x j => R.hSlab.hτ_pos (p_xj x j), hτ_tight := fun x j => R.hSlab.hτ_tight (p_xj x j)
    hφ_tight := fun x j => R.hSlab.hφ_tight (p_xj x j), hs_tight := fun x j => R.hSlab.hs_tight (p_xj x j)
    hbA_shell := fun x j q => by
      dsimp only
      rw [(hSel x j).1, (B.branch x).hbA_eq (f x j) q,
        cdxUltra25_wideGlued_basisA_old_eq R.W R.GN (p_xj x j) (hCaseA (p_xj x j))
          (B.branch x).hρx0 ((B.branch x).hρx_le (f x j)) q]
      unfold s2bPlanTEnd
      exact (cdx25B97B_shellPinched_eq_of_idx_eq sep (hSel x j).2.2.1 _ _ _ _ _ _ _ _).symm
    r_near := fun x j => (T_xj x j).r_near, r_cor_hi := fun x j => (T_xj x j).r_cor_hi
    c_bound := fun _ _ => 3 / 4, c₀ := fun _ _ => 3 / 8
    δ_t_max := fun x j => (T_xj x j).δ_t_max, δ_τ := δ_τ_xj
    hr_near_bounds := fun x j => by
      dsimp only; rw [(hSel x j).2.2.1]; exact ⟨(T_xj x j).hrn_ge, (T_xj x j).hrn_lt_cor.trans (T_xj x j).hrcor_lt1⟩
    hr_cor_hi := fun x j => ⟨(T_xj x j).hrn_lt_cor, (T_xj x j).hrcor_lt1⟩
    hc_bounds := fun x j => by
      dsimp only; have hyA := (hSel x j).2.2.2.1; simp only [hyA, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by norm_num, by norm_num, le_rfl, (T_xj x j).hδtmax0, (T_xj x j).hδtmax4⟩
    hδτ_gt := fun x j => by dsimp only [δ_τ_xj]; linarith [(sub25ChildAGlue_tauMin_bounds Sel (y_p x j)).1]
    hv0_lt_c0 := fun x j => by
      dsimp only; rw [(hSel x j).2.2.1]
      let t_y := s2bParBranchTorusIdx (y_p x j); have hS1_ty := hS1_clear.1 t_y
      exact (sub25ChildAGlue_caseA_Apar_bounds (S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2)
        hS1_ty.1 hS1_ty.2.1 (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1 hS1_ty.2.2.1
        (R.hSlab.hτ_tight (p_xj x j)) (R.hSlab.hs_tight (p_xj x j))).2.2.2.2
    hNear_clear_inner := fun x j => by
      dsimp only; rw [cdx25B97B_Mopp_framing_of_false sep _ (hSel x j).2.2.2.1, (hSel x j).2.2.1]
      exact ⟨(T_xj x j).hNear_MB1, (T_xj x j).δ_in, (T_xj x j).hδin0, (T_xj x j).hNear_self⟩
    entryBundle := entryB_xj
    hParRoom := fun x j => by
      dsimp only; have hyA := (hSel x j).2.2.2.1; simp only [hyA, Bool.false_eq_true, ↓reduceIte]
      rw [(hSel x j).2.2.1]
      let t_y := s2bParBranchTorusIdx (y_p x j); have hS1_ty := hS1_clear.1 t_y
      have hApar := sub25ChildAGlue_caseA_Apar_bounds (S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2)
        hS1_ty.1 hS1_ty.2.1 (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1 hS1_ty.2.2.1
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
      have hδ_sq : (T_xj x j).δ_t_max ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [(T_xj x j).hδtmax0, (T_xj x j).hδtmax4]
      linarith [max_le hv1_sq hδ_sq]
    hCorridor_uniform := fun x j δ_t hδt0 hδt_lt => by
      dsimp only; have hyA := (hSel x j).2.2.2.1
      rw [hZbody_eq, cdx25B97B_Mopp_framing_of_false sep _ hyA]; simp only [hyA, Bool.false_eq_true, ↓reduceIte]
      rw [(hSel x j).2.2.1]
      let p := p_xj x j; let y := y_p x j; let t_y := s2bParBranchTorusIdx y
      have hS1_ty := hS1_clear.1 t_y
      have hρ0 : 0 < S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
      have hτmin0 : 0 < sub25ChildAGlue_tauMin Sel y := (sub25ChildAGlue_tauMin_bounds Sel y).1
      have hs_abs : |(if S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2 then -S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
          else S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2) * (8 * R.W.old.s_star p)| ≤ S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 / 8 := by
        have hsgn : |if S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2 then -S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
            else S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2| = S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 := by
          cases S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2 <;> simp [abs_of_pos hρ0]
        rw [abs_mul, hsgn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; nlinarith [R.hSlab.hs_tight p, hρ0]
      exact sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj
        (sep.M_B1 (r2bChildATargetLabel sep y)) B.hBody_union_cl (by positivity)
        (by nlinarith [hρ0, hτmin0, R.hSlab.hτ_lower p]) (by linarith [hS1_ty.2.1, hS1_ty.2.2.1])
        (by linarith [(abs_le.mp hs_abs).1]) (by linarith [(abs_le.mp hs_abs).2]) (by linarith [hS1_ty.1, hS1_ty.2.2.1])
        hδt0 hδt_lt (T_xj x j).hδtmax4 (hZres_disj_body.mono_left (R.hKC_sub_Zres y (hCaseA p)))
    hCompactSlab_clear_body := fun x j q hq_lo hq_hi hq_snd hq_slab => by
      change (G.C (s2bOppBranch ((Body.branch x).target j))).disc.extMap q ∉ ⋃ z, (Body.branch z).bodyEnv
      rw [hZbody_eq, cdx25B97B_oppExtMap_eq_of_idx_eq G (hSel x j).2.2.1]
      let p := p_xj x j; let y := y_p x j
      rw [(cdx25B97B_castEntryBundle_cLam R (hSel x j).2.2.1 (hCaseA p) (htol_eq x j) (R.entryB p)).trans (R.hEntry_cLam p)] at hq_hi
      have hq0 : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM q) 0 := by
        dsimp only [δ_τ_xj] at hq_slab
        linarith [(abs_lt.mp hq_slab).1, R.hSlab.hτ_lower p, R.hSlab.hεt1_le_tau p, (sub25ChildAGlue_tauMin_bounds Sel y).1]
      exact Set.disjoint_left.mp hZres_disj_body (R.hKSlabIn_sub_Zres y (hCaseA p) ⟨q, ⟨hq_lo.le, hq_hi, hq_snd.le, hq0⟩, rfl⟩)
    hEntryImg_clear_body := fun x j z hz59 hz1 hzv => by
      change (G.C (s2bOppBranch ((Body.branch x).target j))).disc.extMap
        (r2b_09b_straightEntryMap (cdx25B97B_trOpp R ((Body.branch x).target j))
          (R.W.old.τ_star (p_xj x j)) (R.W.old.φ_star (p_xj x j)) (R.W.old.s_star (p_xj x j))
          (R.W.old.ε_s (p_xj x j)) (R.W.old.ε_t0 (p_xj x j)) (R.W.old.ε_t1 (p_xj x j))
          (R.GN.glued (p_xj x j)).sgnV1 (entryB_xj x j).c_Lam z) ∉ ⋃ z, (Body.branch z).bodyEnv
      rw [hZbody_eq, cdx25B97B_oppExtMap_eq_of_idx_eq G (hSel x j).2.2.1,
        cdx25B97B_castEntryBundle_straightMap R (hSel x j).2.2.1 (hCaseA (p_xj x j)) (htol_eq x j) (R.entryB (p_xj x j)) z]
      let p := p_xj x j; let y := y_p x j; let T := T_xj x j; let EB := R.entryB p; let sgn := (R.GN.glued p).sgnV1
      let Q := r2b_09b_straightEntryMap (isB := false) T.tr_opp (R.W.old.τ_star p) (R.W.old.φ_star p)
        (R.W.old.s_star p) (R.W.old.ε_s p) (R.W.old.ε_t0 p) (R.W.old.ε_t1 p) sgn EB.c_Lam
      have hQb := EB.hQ_bounds z (by linarith) hz1.le hzv
      have hτ_slab : |(euc4SndCLM (Q z)) 0 - 8 * R.W.old.τ_star p| < sub25ChildAGlue_tauMin Sel y :=
        sub25ChildAGlue_entry_tauSlab_bound (R.W.old.hp_params p).hεt1_pos
          (by linarith [(R.W.old.hp_params p).hεt1_le, R.hEps_tau p])
          (sub25ChildAGlue_tauMin_bounds Sel y).1 hQb.2.2.2.1
      refine sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs
        (R.hEntry_sub_Zobs p z (by linarith) hz1.le hzv) fun p' hOut => ?_
      have hProx := T.hTheta_prox (Q z) hQb.1 hQb.2.1.le (by linarith only [hQb.2.2.1])
      exact sub25ChildAGlue_verticalSlab_clear_shell R.hSlab hCaseA R.hEps_tau R.hWideV
        p sgn T.tr_opp (Q z) hProx.1 hProx.2.1.le hProx.2.2 hQb.2.2.1 hτ_slab
        ((hQb.2.2.2.2 hz1).1 hz59).2 p' (R.GN.glued p').sgnV1 (fun heq => by subst heq; rfl) (R.GN.hOuter_sub_shell p' hOut) }
  obtain ⟨CA⟩ := r2b_09d1b_sub25_childA_of_specV3 Qv hLift hFull outCaps probe hε hεA S1 hClear.1.1 sep G Body SpecV3
  exact ⟨{
    b_ext := b_ext, hb_ext := hb_ext, R := R, CB := CB, B := B, Body := Body
    hTight := hTight, hOpenExt := hOpenExt, hOuterExt := hOuterExt
    hEnv := hEnv, f := f, hSelected := hSel, hBase_obs := hBase_obs, SpecV3 := SpecV3, CA := CA }⟩

section CorridorClearances
variable {η_fill : ControlRadius}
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

private lemma cdx25B_joint_outerShell_sub_Utor
    (J : Cdx25BJointReservedBody Qv hLift S1 sep G Sel hCaseA) (p' : S2BPuncIdx Sel) :
    J.R.GN.outerShell p' ⊆ J.R.V.U_tor (s2bParBranchTorusIdx (Sel.partner p'.1 p'.2).1) :=
  (J.R.GN.hOuter_sub_shell p').trans
    ((Set.image_mono (J.R.hWideV p' (J.R.GN.glued p').sgnV1)).trans
      (J.R.V.hVinj_Utor (s2bParBranchTorusIdx (Sel.partner p'.1 p'.2).1)))

/-- Both `L_horiz p` and `L_far p` are completely disjoint from the ENTIRE wide body union. -/
theorem cdx25B_joint_horiz_far_clear_body
    (J : Cdx25BJointReservedBody Qv hLift S1 sep G Sel hCaseA) (p : S2BPuncIdx Sel) :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
    let μ := J.R.W.old.ε_min_tor t
    Disjoint (cdx25B2_horizReserve S1 t τ_m μ) (⋃ y, (J.B.branch y).bodyEnv) ∧
    Disjoint (cdx25B2_farReserve S1 t μ) (⋃ y, (J.B.branch y).bodyEnv) := by
  intro t τ_m μ
  have hμ0 : 0 < μ := J.R.W.old.hεmin_pos t
  have hμ_lt : 1 + μ / 4 < 2 := by
    have h1 := J.R.W.old.hεmin_le p; have h2 := J.CB.hεs_32 p; have h3 := (J.R.W.old.hp_params p).hεt0_pos; linarith
  have hClearBox : ∀ {α_lo α_hi r_lo : ℝ},
      cdx25B2_torusBox4D α_lo α_hi (1 / 8) r_lo (1 + μ / 4) ⊆ J.R.V.V_inj t →
      ((S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D α_lo α_hi (1 / 8) r_lo (1 + μ / 4) ⊆ J.R.Z_obs) →
      Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D α_lo α_hi (1 / 8) r_lo (1 + μ / 4))
        (⋃ y, (J.B.branch y).bodyEnv) := fun hV hZ => by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    refine sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell J.B J.R.hZobs_sub_WZ J.hBase_obs
      (hZ ⟨z, hz, rfl⟩) fun p' hOut => ?_
    let t' := s2bParBranchTorusIdx (Sel.partner p'.1 p'.2).1
    by_cases ht : t' = t
    · have hOut' : (S1.t t.1).torusMap t.2.1 z ∈
          (S1.t t.1).torusMap t.2.1 '' (cdxUltra25_widePinchedA (J.R.W.old.τ_star p')
            (J.R.W.old.φ_star p') (J.R.W.old.s_star p') (J.R.W.old.ε_s p')
            (J.R.W.old.ε_t0 p') (J.R.W.old.ε_t1 p') (J.R.GN.glued p').sgnV1 '' swarmFullThickTorus4D) := by
        have h1 := J.R.GN.hOuter_sub_shell p' hOut
        change _ ∈ ((S1.t t'.1).torusMap t'.2.1 ∘ _) '' _ at h1
        rw [ht] at h1; simpa only [Set.image_comp] using h1
      rcases hOut' with ⟨w, hw, hEq⟩
      have hwV : w ∈ J.R.V.V_inj t := by
        have h1 := J.R.hWideV p' (J.R.GN.glued p').sgnV1 (Set.image_mono (s := swarmFullThickTorus4D) Subset.rfl hw)
        simpa [t', ht] using h1
      have hzw : z = w := J.R.V.hVinj_inj t (hV hz) hwV hEq.symm
      rw [hzw] at hz
      have hμ_p' : μ ≤ J.R.W.old.ε_s p' - J.R.W.old.ε_t0 p' := by
        have := J.R.W.old.hεmin_le p'; simpa [μ, t', ht] using this
      exact Set.disjoint_left.mp
        (cdx25B2_torusBox4D_clear_sameTorus_wideShell (J.R.W.old.hp_params p') (J.R.GN.glued p').sgnV1
          hμ0 hμ_p' le_rfl hμ_lt) hz hw
    · exact Set.disjoint_left.mp (J.R.V.hUtor_pw (Ne.symm ht))
        (J.R.V.hVinj_Utor t ⟨z, hV hz, rfl⟩) (cdx25B_joint_outerShell_sub_Utor J p' hOut)
  exact ⟨hClearBox (J.CB.hHoriz_Vinj p) (J.CB.hHoriz_sub_Zobs p),
         hClearBox (J.CB.hFar_Vinj p) (J.CB.hFar_sub_Zobs p)⟩

/-- Any point in `L_vert p` with pre-taper radius strictly below `1 + ε_s p - ε_t0 p`
avoids the ENTIRE wide body union `⋃ y, (J.B.branch y).bodyEnv`. -/
theorem cdx25B_joint_vert_openTop_clear_body
    (J : Cdx25BJointReservedBody Qv hLift S1 sep G Sel hCaseA) (p : S2BPuncIdx Sel)
    {z_pre : Euc4}
    (hz : z_pre ∈ cdxUltra25_radialDescentBand (J.R.W.old.τ_star p) (J.R.W.old.φ_star p)
      (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64)
      (1 + J.R.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) / 4)
      (1 + J.R.W.old.ε_s p - J.R.W.old.ε_t0 p))
    (hStrict : ‖torusThickInvV z_pre‖ < 1 + J.R.W.old.ε_s p - J.R.W.old.ε_t0 p) :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := J.R.W.old.ε_min_tor t
    (S1.t t.1).torusMap t.2.1
      (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z_pre) ∉
        ⋃ y, (J.B.branch y).bodyEnv := by
  intro t μ
  let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
  let tw := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
  have hInVert : (S1.t t.1).torusMap t.2.1 (tw z_pre) ∈ cdxUltra25_selectedDescentReserve J.R.W p τ_m :=
    ⟨tw z_pre, ⟨z_pre, hz, rfl⟩, rfl⟩
  refine sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell J.B J.R.hZobs_sub_WZ J.hBase_obs
    (J.CB.hVert_sub_Zobs p hInVert) fun p' hOut => ?_
  let t' := s2bParBranchTorusIdx (Sel.partner p'.1 p'.2).1
  by_cases ht : t' = t
  · have hOut' : (S1.t t.1).torusMap t.2.1 (tw z_pre) ∈
        (S1.t t.1).torusMap t.2.1 '' (cdxUltra25_widePinchedA (J.R.W.old.τ_star p')
          (J.R.W.old.φ_star p') (J.R.W.old.s_star p') (J.R.W.old.ε_s p')
          (J.R.W.old.ε_t0 p') (J.R.W.old.ε_t1 p') (J.R.GN.glued p').sgnV1 '' swarmFullThickTorus4D) := by
      have h1 := J.R.GN.hOuter_sub_shell p' hOut
      change _ ∈ ((S1.t t'.1).torusMap t'.2.1 ∘ _) '' _ at h1
      rw [ht] at h1; simpa only [Set.image_comp] using h1
    rcases hOut' with ⟨w, hw, hEq⟩
    have hwV : w ∈ J.R.V.V_inj t := by
      have h1 := J.R.hWideV p' (J.R.GN.glued p').sgnV1 (Set.image_mono (s := swarmFullThickTorus4D) Subset.rfl hw)
      simpa [t', ht] using h1
    have hzw : tw z_pre = w := J.R.V.hVinj_inj t (J.CB.hVert_Vinj p ⟨z_pre, hz, rfl⟩) hwV hEq.symm
    rw [← hzw] at hw
    have hμ0 : 0 < μ := J.R.W.old.hεmin_pos t
    have hμ_p' : μ ≤ J.R.W.old.ε_s p' - J.R.W.old.ε_t0 p' := by
      have := J.R.W.old.hεmin_le p'; simpa [μ, t', ht] using this
    let b' := ‖torusThickInvV z_pre‖
    have hcoord := cdxUltra25_radialDescentBand_coordinates (by linarith : 1 < 1 + μ / 4)
      (by linarith [J.CB.hεs_32 p, (J.R.W.old.hp_params p).hεt0_pos]) hz
    have hz_b' : z_pre ∈ cdxUltra25_radialDescentBand (J.R.W.old.τ_star p) (J.R.W.old.φ_star p)
        (τ_m / 64) (1 + μ / 4) b' := by
      obtain ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩ := hz
      refine ⟨α, ψ, v, h1, h2, h3, ?_, rfl⟩
      have hv_lt : ∀ i : Fin 2, |v i| < 2 := fun i =>
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (by linarith [J.CB.hεs_32 p, (J.R.W.old.hp_params p).hεt0_pos])
      have hI := (torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv_lt 0) (hv_lt 1)).2.2.1
      dsimp only [b']; rw [hI]
    have hDisj : Disjoint (tw '' cdxUltra25_radialDescentBand (J.R.W.old.τ_star p) (J.R.W.old.φ_star p)
        (τ_m / 64) (1 + μ / 4) b')
        (cdxUltra25_widePinchedA (J.R.W.old.τ_star p') (J.R.W.old.φ_star p') (J.R.W.old.s_star p')
          (J.R.W.old.ε_s p') (J.R.W.old.ε_t0 p') (J.R.W.old.ε_t1 p') (J.R.GN.glued p').sgnV1 '' swarmFullThickTorus4D) := by
      refine cdxUltra25_radialTaper_transport_caseA (by linarith) (by linarith)
        (J.R.W.old.hp_params p') (J.R.GN.glued p').sgnV1 (by linarith) ?_
      by_cases hp' : p' = p
      · subst hp'
        exact cdxUltra25_radialDescentBand_clear_own (J.R.W.old.hp_params p) (by linarith)
          (by linarith [J.CB.hεs_32 p, (J.R.W.old.hp_params p).hεt0_pos]) hStrict _
      · have hy_eq : (Sel.partner p'.1 p'.2).1 = (Sel.partner p.1 p.2).1 := by
          have h1 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p'.1 p'.2).1) rfl
          have h2 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p.1 p.2).1) rfl
          rw [hCaseA p'] at h1; rw [hCaseA p] at h2; rw [h1, h2]; exact congrArg (fun u => s2bBranchOfTor sep.hG_eq u false) ht
        have hτsep := J.R.hSlab.hτ_sep p p' (Ne.symm hp') hy_eq.symm
        have hεt1' : J.R.W.old.ε_t1 p' < τ_m / 64 := by
          have := J.CB.hεt1_64 p'; rwa [hy_eq] at this
        have hτm_b := sub25ChildAGlue_tauMin_bounds Sel (Sel.partner p.1 p.2).1
        exact cdxUltra25_radialDescentBand_clear_foreign (J.R.W.old.hp_params p') (by linarith)
          (by linarith [J.CB.hεs_32 p, (J.R.W.old.hp_params p).hεt0_pos])
          ((J.R.W.old.hp_params p).hτ_abs) (by linarith [hτm_b.1]) (by linarith [hτm_b.2])
          (by linarith) _
    exact Set.disjoint_left.mp hDisj ⟨z_pre, hz_b', rfl⟩ hw
  · exact Set.disjoint_left.mp (J.R.V.hUtor_pw (Ne.symm ht)) (J.CB.hVert_sub_Utor p hInVert)
      (cdx25B_joint_outerShell_sub_Utor J p' hOut)

/-- Upgrades `cdxUltra25_fixedShellObs` + Stage-1 + body clearance to FULL
`cdxUltra25_directChildCarrierObs` + Stage-3 + exact dual core clearance for ANY source `x`. -/
theorem cdx25B_directObs_of_fixed_stage1_body
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ} {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterData W}
    (B : CdxUltra25WideBodyData GN)
    {S_set : Set M}
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (hBody : Disjoint S_set (⋃ y, (B.branch y).bodyEnv))
    (hStage : Disjoint S_set (⋃ l, (S1.T l).stage.toThickened.thickening))
    (hFix : Disjoint S_set (cdxUltra25_fixedShellObs sep k j)) :
    Disjoint S_set (cdxUltra25_directChildCarrierObs B x) ∧
    Disjoint S_set (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  have hClosedHalf (l : Qv.Q.S.κ) :
      Disjoint S_set ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) :=
    hFix.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩)))))))))
  have hFullCollar (l : Qv.Q.S.κ) : Disjoint S_set (Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    ((hClosedHalf l).union_right (hStage.mono_right fun _ h =>
      mem_iUnion.mpr ⟨l, S1.stage1_thickening_eq l ▸ Or.inl h⟩)).mono_right
      (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 l)
  have hLocal : Disjoint S_set (s2bLocalFillGropeUnion S1) :=
    hFix.mono_right fun _ h => Or.inl (Or.inl (Or.inr h))
  have hWhit : Disjoint S_set (stage3WhitneyObstacle P Qv.Q.S.F') :=
    hFix.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
  have hExact : Disjoint S_set (⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    disjoint_iUnion_right.mpr fun m =>
      hFix.mono_right fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr h⟩))
  exact ⟨Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
    hBody hStage) hLocal) (hClosedHalf x.1)) (disjoint_iUnion_right.mpr fun l => hFullCollar l.1),
    Disjoint.union_right hWhit hExact⟩

end CorridorClearances

#print axioms cdx25B_exists_joint_reserved_body
#print axioms cdx25B_joint_horiz_far_clear_body
#print axioms cdx25B_joint_vert_openTop_clear_body
#print axioms cdx25B_directObs_of_fixed_stage1_body
end Poincare4DModern.Core
