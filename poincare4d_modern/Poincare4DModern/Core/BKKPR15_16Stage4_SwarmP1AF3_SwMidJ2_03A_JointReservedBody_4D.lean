import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49A_JointReservedPlanAndGN4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_36_SelectedLimitGlobalPlan4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60A_RadialDescentCorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D

/-!
# Slot 3 Middle Connector Co-Closer (`SwMidJ2`) — Module 03A: Joint Reserved Body, `SpecV3` & Corridors
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_03A_JointReservedBody_4D`)

Strictly on ALREADY-COMPILED `.olean`s (`Cdx25B2_49A`, `Sub25ChildAGlue_04A1`, `CdxUltra25_36/46D/60A`,
`V0_03D_04`): constructs ONE limit-clear selected wide Case-A body `D : CdxUltra25SelectedWideBodyData Sel`
on the **original `(G, Sel)`** together with:
1. `Nonempty (R2BSub25ChildAShellSpecV3 D.Body)`, and
2. `SwMidJ2JointCorridorProp D Room` (all ChildB vertical-descent, horizontal, and far-torus corridors
   inside `Room t` and `D.V.V_inj t`, clearing `⋃ z, (D.B.branch z).bodyEnv`, `cdxUltra25_fixedShellObs`,
   Stage-1 thickenings / retained bases, and exact dual cores).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

section SwMidJ2ReservedHelpers

private def swMidJ2_trOpp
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

private def swMidJ2_castEntryBundle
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
    R2BChildAEntryBundle (isB := y.2.1.isRight) (swMidJ2_trOpp R y)
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₂ := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · exact E
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma swMidJ2_castEntryBundle_cLam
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
    (swMidJ2_castEntryBundle R hEq hy₀ htol E).c_Lam = E.c_Lam := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · rfl
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma swMidJ2_castEntryBundle_straightMap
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
    r2b_09b_straightEntryMap (isB := y.2.1.isRight) (swMidJ2_trOpp R y)
      τ φ s ε_s ε_t0 ε_t1 sgn (swMidJ2_castEntryBundle R hEq hy₀ htol E).c_Lam z =
    r2b_09b_straightEntryMap (isB := false) (R.TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn E.c_Lam z := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · rfl
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma swMidJ2_Mopp_framing_of_false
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

private lemma swMidJ2_shellPinched_eq_of_idx_eq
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

private lemma swMidJ2_oppExtMap_eq_of_idx_eq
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

end SwMidJ2ReservedHelpers

section SwMidJ2JointBody

/-- Canonical `CdxUltra25SelectedWideBodyData Sel` built from any reserved plan `R`,
wide body `B : CdxUltra25WideBodyData R.GN`, and limit-clear guard `hOpenExt`, keeping
`V = R.V`, `ρ_B = R.ρ_B`, `W = R.W`, `GN = R.GN`, and `B = B` definitionally. -/
def swMidJ2_mkSelectedWideBodyOfReserved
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
    (B : CdxUltra25WideBodyData R.GN)
    (hOpenExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom)
      (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)) :
    CdxUltra25SelectedWideBodyData Sel :=
  let hTight : ∀ p : S2BPuncIdx Sel,
      0 < R.W.old.τ_star p ∧ |R.W.old.τ_star p| ≤ 1 / 32 ∧
      |R.W.old.φ_star p| ≤ 1 / 64 ∧ |R.W.old.s_star p| ≤ 1 / 64 :=
    fun p => ⟨R.hSlab.hτ_pos p, R.hSlab.hτ_tight p, R.hSlab.hφ_tight p, R.hSlab.hs_tight p⟩
  let hOuterExt : ∀ p : S2BPuncIdx Sel,
      Disjoint (R.GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    fun p => (hOpenExt p (R.GN.glued p).sgnV1).mono_left
      ((R.GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
  let hLit := cdxUltra25_literal_wide_body_with_longitude_contained hCaseA hOuterExt B
    (fun p => (hTight p).2.1) (fun p => (hTight p).2.2.2)
  { V := R.V
    ρ_B := R.ρ_B
    W := R.W
    hTight := hTight
    hOpenExt := hOpenExt
    GN := R.GN
    hOuterExt := hOuterExt
    B := B
    Body := Classical.choose hLit
    hEnv := (Classical.choose_spec hLit).1
    f := Classical.choose (Classical.choose_spec hLit).2
    hSelected := Classical.choose_spec (Classical.choose_spec hLit).2 }

set_option maxHeartbeats 8000000 in
/-- Inhabits `R2BSub25ChildAShellSpecV3 D.Body` for `D = swMidJ2_mkSelectedWideBodyOfReserved R B hOpenExt`
whenever `B` clears `R.Z_obs` on every kept base. -/
theorem swMidJ2_specV3_of_mkSelectedWideBody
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
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext)
    (B : CdxUltra25WideBodyData R.GN)
    (hBase_obs : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint
        ((B.branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (B.branch x).g,
          (R.GN.glued ⟨x, (B.branch x).puncEquiv j⟩).r ≤
            ‖(p.1 : Euc 2) - (((B.branch x).puncEquiv j).1 : Euc 2)‖})
        R.Z_obs)
    (hOpenExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom)
      (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)) :
    Nonempty (R2BSub25ChildAShellSpecV3
      (swMidJ2_mkSelectedWideBodyOfReserved R B hOpenExt).Body) := by
  let D := swMidJ2_mkSelectedWideBodyOfReserved R B hOpenExt
  have hZres_disj_body : Disjoint R.Z_res (⋃ z, (B.branch z).bodyEnv) :=
    sub25ChildAGlue_wideBody_disj_Zres B R.hZres_sub_Zobs R.hZobs_sub_WZ R.hRaw_disj_Zres hBase_obs
  have hZbody_eq : (⋃ z, (D.Body.branch z).bodyEnv) = ⋃ z, (B.branch z).bodyEnv :=
    Set.iUnion_congr D.hEnv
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
      R2BChildAEntryBundle (swMidJ2_trOpp R y)
        (R.W.old.τ_star (p_xj x j)) (R.W.old.φ_star (p_xj x j)) (R.W.old.s_star (p_xj x j))
        (R.W.old.ε_s (p_xj x j)) (R.W.old.ε_t0 (p_xj x j)) (R.W.old.ε_t1 (p_xj x j))
        (R.GN.glued (p_xj x j)).sgnV1
        (T_xj x j).r_near (T_xj x j).r_cor_hi ((δ_τ_xj x j - 8 * R.W.old.ε_t1 (p_xj x j)) / 2) :=
    fun x j =>
      swMidJ2_castEntryBundle R (D.hSelected x j).2.2.1 (hCaseA (p_xj x j)) (htol_eq x j)
        (R.entryB (p_xj x j))
  exact ⟨{
    hBody_union_cl := cdxUltra25_selectedWideBody_union_closed D
    V_inj := R.V.V_inj
    hVinj_open := R.V.hVinj_open
    hMod_Vinj := R.V.hMod_Vinj
    hVinj_dom := R.V.hVinj_dom
    hVinj_inj := R.V.hVinj_inj
    tr_opp := swMidJ2_trOpp R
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
      have hbA_eq : ((D.Body.branch x).bA j).map q = ((B.branch x).bA (D.f x j)).map q :=
        congrArg (fun b => b.map q) (D.hSelected x j).1
      rw [hbA_eq, (B.branch x).hbA_eq (D.f x j) q,
        cdxUltra25_wideGlued_basisA_old_eq R.W R.GN (p_xj x j) (hCaseA (p_xj x j))
          (B.branch x).hρx0 ((B.branch x).hρx_le (D.f x j)) q]
      unfold s2bPlanTEnd
      exact (swMidJ2_shellPinched_eq_of_idx_eq sep hy_eq _ _ _ _ _ _ _ _).symm
    r_near := fun x j => (T_xj x j).r_near
    r_cor_hi := fun x j => (T_xj x j).r_cor_hi
    c_bound := fun _ _ => 3 / 4
    c₀ := fun _ _ => 3 / 8
    δ_t_max := fun x j => (T_xj x j).δ_t_max
    δ_τ := δ_τ_xj
    hr_near_bounds := fun x j => by
      dsimp only; rw [(D.hSelected x j).2.2.1]
      exact ⟨(T_xj x j).hrn_ge, (T_xj x j).hrn_lt_cor.trans (T_xj x j).hrcor_lt1⟩
    hr_cor_hi := fun x j => ⟨(T_xj x j).hrn_lt_cor, (T_xj x j).hrcor_lt1⟩
    hc_bounds := fun x j => by
      dsimp only
      have hyA : ((D.Body.branch x).target j).2.1.isRight = false := (D.hSelected x j).2.2.2.1
      have hne : ¬(((D.Body.branch x).target j).2.1.isRight = true) := by rw [hyA]; exact Bool.false_ne_true
      rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
      exact ⟨by norm_num, by norm_num, le_rfl, (T_xj x j).hδtmax0, (T_xj x j).hδtmax4⟩
    hδτ_gt := fun x j => by
      dsimp only [δ_τ_xj]; linarith [(sub25ChildAGlue_tauMin_bounds Sel (y_p x j)).1]
    hv0_lt_c0 := fun x j => by
      dsimp only; rw [(D.hSelected x j).2.2.1]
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
      rw [swMidJ2_Mopp_framing_of_false sep _ hyA, hy_eq]
      exact ⟨(T_xj x j).hNear_MB1, (T_xj x j).δ_in, (T_xj x j).hδin0, (T_xj x j).hNear_self⟩
    entryBundle := entryB_xj
    hParRoom := fun x j => by
      dsimp only
      have hy_eq : (D.Body.branch x).target j = y_p x j := (D.hSelected x j).2.2.1
      have hyA : ((D.Body.branch x).target j).2.1.isRight = false := (D.hSelected x j).2.2.2.1
      have hne : ¬(((D.Body.branch x).target j).2.1.isRight = true) := by rw [hyA]; exact Bool.false_ne_true
      rw [ite_eq_right_iff.mpr fun h => (hne h).elim, hy_eq]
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
      rw [hZbody_eq, swMidJ2_Mopp_framing_of_false sep _ hyA]
      have hne : ¬(((D.Body.branch x).target j).2.1.isRight = true) := by rw [hyA]; exact Bool.false_ne_true
      rw [ite_eq_right_iff.mpr fun h => (hne h).elim, hy_eq]
      let p := p_xj x j; let y := y_p x j; let t_y := s2bParBranchTorusIdx y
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
        nlinarith [hρ0, hτmin0, R.hSlab.hτ_lower p]
      have hs_abs : |(if sgn_y then -ρ_y else ρ_y) * (8 * R.W.old.s_star p)| ≤ ρ_y / 8 := by
        have hsgn : |if sgn_y then -ρ_y else ρ_y| = ρ_y := by cases sgn_y <;> simp [abs_of_pos hρ0]
        rw [abs_mul, hsgn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        nlinarith [R.hSlab.hs_tight p, hρ0]
      exact sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj
        (sep.M_B1 (r2bChildATargetLabel sep y)) B.hBody_union_cl
        hv0_pos hv0_le (by linarith [hα200, hρ8])
        (by linarith [(abs_le.mp hs_abs).1]) (by linarith [(abs_le.mp hs_abs).2])
        (by linarith [hα0, hρ8]) hδt0 hδt_lt (T_xj x j).hδtmax4
        (hZres_disj_body.mono_left (R.hKC_sub_Zres y (hCaseA p)))
    hCompactSlab_clear_body := fun x j q hq_lo hq_hi hq_snd hq_slab => by
      change (G.C (s2bOppBranch ((D.Body.branch x).target j))).disc.extMap q ∉
        ⋃ z, (D.Body.branch z).bodyEnv
      rw [hZbody_eq, swMidJ2_oppExtMap_eq_of_idx_eq G (D.hSelected x j).2.2.1]
      let p := p_xj x j; let y := y_p x j
      have hcLam_eq : (entryB_xj x j).c_Lam = (T_xj x j).c_Lam :=
        (swMidJ2_castEntryBundle_cLam R (D.hSelected x j).2.2.1 (hCaseA p) (htol_eq x j)
          (R.entryB p)).trans (R.hEntry_cLam p)
      rw [hcLam_eq] at hq_hi
      have hτmin0 : 0 < sub25ChildAGlue_tauMin Sel y := (sub25ChildAGlue_tauMin_bounds Sel y).1
      have hτ_lo : 6 * sub25ChildAGlue_tauMin Sel y < 8 * R.W.old.τ_star p := by linarith [R.hSlab.hτ_lower p]
      have h8ε : 8 * R.W.old.ε_t1 p ≤ sub25ChildAGlue_tauMin Sel y := by linarith [R.hSlab.hεt1_le_tau p]
      have hq0 : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM q) 0 := by
        dsimp only [δ_τ_xj] at hq_slab; linarith [(abs_lt.mp hq_slab).1, hτ_lo, h8ε, hτmin0]
      exact Set.disjoint_left.mp hZres_disj_body
        (R.hKSlabIn_sub_Zres y (hCaseA p) ⟨q, ⟨hq_lo.le, hq_hi, hq_snd.le, hq0⟩, rfl⟩)
    hEntryImg_clear_body := fun x j z hz59 hz1 hzv => by
      change (G.C (s2bOppBranch ((D.Body.branch x).target j))).disc.extMap
        (r2b_09b_straightEntryMap (swMidJ2_trOpp R ((D.Body.branch x).target j))
          (R.W.old.τ_star (p_xj x j)) (R.W.old.φ_star (p_xj x j)) (R.W.old.s_star (p_xj x j))
          (R.W.old.ε_s (p_xj x j)) (R.W.old.ε_t0 (p_xj x j)) (R.W.old.ε_t1 (p_xj x j))
          (R.GN.glued (p_xj x j)).sgnV1 (entryB_xj x j).c_Lam z) ∉
        ⋃ z, (D.Body.branch z).bodyEnv
      rw [hZbody_eq, swMidJ2_oppExtMap_eq_of_idx_eq G (D.hSelected x j).2.2.1,
        swMidJ2_castEntryBundle_straightMap R (D.hSelected x j).2.2.1 (hCaseA (p_xj x j))
          (htol_eq x j) (R.entryB (p_xj x j)) z]
      let p := p_xj x j; let y := y_p x j; let T := T_xj x j
      let EB := R.entryB p; let sgn := (R.GN.glued p).sgnV1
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
          (G.C (s2bOppBranch y)).disc.extMap (Q z) ∉ R.GN.outerShell p' := fun p' hOut => by
        have hProx := T.hTheta_prox (Q z) hQb.1 hQb.2.1.le (by linarith only [hQb.2.2.1])
        exact sub25ChildAGlue_verticalSlab_clear_shell R.hSlab hCaseA R.hEps_tau R.hWideV
          p sgn T.tr_opp (Q z) hProx.1 hProx.2.1.le hProx.2.2 hQb.2.2.1 hτ_slab
          ((hQb.2.2.2.2 hz1).1 hz59).2 p' (R.GN.glued p').sgnV1 (fun heq => by subst heq; rfl)
          (R.GN.hOuter_sub_shell p' hOut)
      exact sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs hInObs hNotShell }⟩

/-- Complete ChildB corridor & body-clearance contract attached to ONE jointly reserved
selected wide Case-A body `D : CdxUltra25SelectedWideBodyData Sel` and open room family `Room`. -/
def SwMidJ2JointCorridorProp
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
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M) : Prop :=
  (∀ t, IsOpen (Room t)) ∧
  (∀ t, (S1.T t.1).stage.toThickened.thickening ⊆ Room t) ∧
  (∀ t, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (Room t)) ∧
  (∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let τm := sub25ChildAGlue_tauMin Sel y
    let μ := D.W.old.ε_min_tor t
    let L_vert := cdxUltra25_selectedDescentReserve D.W p τm
    let L_horiz := cdx25B2_horizReserve S1 t τm μ
    let L_far := cdx25B2_farReserve S1 t μ
    0 < τm ∧ τm ≤ 1 / 64 ∧ (3 / 4 : ℝ) * τm < D.W.old.τ_star p ∧ D.W.old.ε_t1 p < τm / 64 ∧
    IsCompact L_vert ∧ IsCompact L_horiz ∧ IsCompact L_far ∧
    L_vert ⊆ Room t ∧ L_horiz ⊆ Room t ∧ L_far ⊆ Room t ∧
    (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
      cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τm / 64)
        (1 + μ / 4) (1 + D.W.old.ε_s p - D.W.old.ε_t0 p) ⊆ D.V.V_inj t) ∧
    (cdx25B2_torusBox4D (τm / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ⊆ D.V.V_inj t) ∧
    (cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) ⊆ D.V.V_inj t) ∧
    Disjoint L_horiz (⋃ z, (D.B.branch z).bodyEnv) ∧
    Disjoint L_far (⋃ z, (D.B.branch z).bodyEnv) ∧
    (∀ b' : ℝ, 1 + μ / 4 ≤ b' → b' < 1 + D.W.old.ε_s p - D.W.old.ε_t0 p →
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
          cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τm / 64)
            (1 + μ / 4) b'))
        (⋃ z, (D.B.branch z).bodyEnv)) ∧
    Disjoint L_vert (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    Disjoint L_horiz (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    Disjoint L_far (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    Disjoint L_vert (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
    Disjoint L_horiz (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
    (∀ l : Qv.Q.S.κ, Disjoint L_far (S1.B.swarmRetainedBase S1.ρ l)) ∧
    (∀ m : Qv.Q.S.κ, Disjoint L_vert (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ m : Qv.Q.S.κ, Disjoint L_horiz (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ m : Qv.Q.S.κ, Disjoint L_far (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ sgn : Bool,
      cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
        (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
        D.V.V_inj t))

/-- **Joint ChildA + ChildB Reserved Body Theorem (`swMidJ2_exists_joint_childA_and_childB_body`)**:
Under `V0Stage1ClearV3_ClosedLoc` and all-Case-A `Sel`, constructs ONE selected wide Case-A body
`D : CdxUltra25SelectedWideBodyData Sel` on the original `(G, Sel)` together with BOTH
`Nonempty (R2BSub25ChildAShellSpecV3 D.Body)` AND `SwMidJ2JointCorridorProp D Room`. -/
theorem swMidJ2_exists_joint_childA_and_childB_body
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
    ∃ (D : CdxUltra25SelectedWideBodyData Sel)
      (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M),
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      SwMidJ2JointCorridorProp D Room := by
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
  obtain ⟨R, Room, hRopen, hRsub, hRsmall, hRP⟩ :=
    cdx25B2_exists_joint_reserved_plan_and_GN Qv hLift hFull outCaps probe S1
      hS1_clear hExt sep G Sel hCaseA b_ext hb_ext
  obtain ⟨B, hBase_obs⟩ := sub25ChildAGlue_exists_wideBodyData_clear_obs Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr outCaps S1 hS1_clear hExt sep G Sel
    R.V R.hρB_cl R.hρB_disj R.W R.GN hCaseA R.Z_obs R.hZobs_cl R.hZobs_core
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
  let D := swMidJ2_mkSelectedWideBodyOfReserved R B hOpenExt
  have hSpec := swMidJ2_specV3_of_mkSelectedWideBody hS1_clear R B hBase_obs hOpenExt
  have hOuter_Utor (q : S2BPuncIdx Sel) :
      R.GN.outerShell q ⊆ R.V.U_tor (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1) := by
    let tq := s2bParBranchTorusIdx (Sel.partner q.1 q.2).1
    intro pt hpt
    obtain ⟨z, hz, rfl⟩ := R.GN.hOuter_sub_shell q hpt
    exact R.V.hVinj_Utor tq ⟨_, R.hWideV q (R.GN.glued q).sgnV1 ⟨z, hz, rfl⟩, rfl⟩
  have hBox_clear_body (p : S2BPuncIdx Sel) {α_lo α_hi ψ_lim r_lo r_hi : ℝ}
      (hr_hi : r_hi ≤ 1 + R.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) / 4)
      (hBoxVinj : cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi ⊆
        R.V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
      (hImgObs : (S1.t (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.1 ''
        cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi ⊆ R.Z_obs) :
      Disjoint ((S1.t (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.1 ''
        cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi)
        (⋃ z, (B.branch z).bodyEnv) := by
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := R.W.old.ε_min_tor t
    have hμ0 : 0 < μ := R.W.old.hεmin_pos t
    have hμ_le_16 : μ ≤ 1 / 64 :=
      (R.W.old.hεmin_le p).trans (by linarith [(R.W.old.hp_params p).hεs_le, (R.W.old.hp_params p).hεt0_pos])
    rw [Set.disjoint_left]
    rintro pt hpt
    refine sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs (hImgObs hpt) fun q hOut => ?_
    let tq := s2bParBranchTorusIdx (Sel.partner q.1 q.2).1
    by_cases hteq : tq = t
    · rcases hpt with ⟨z₁, hz₁, rfl⟩
      rcases R.GN.hOuter_sub_shell q hOut with ⟨z₂, hz₂, hEq⟩
      have hWideQ : cdxUltra25_widePinchedA (R.W.old.τ_star q) (R.W.old.φ_star q) (R.W.old.s_star q)
          (R.W.old.ε_s q) (R.W.old.ε_t0 q) (R.W.old.ε_t1 q) (R.GN.glued q).sgnV1 z₂ ∈ R.V.V_inj t := by
        have := R.hWideV q (R.GN.glued q).sgnV1 ⟨z₂, hz₂, rfl⟩
        change _ ∈ R.V.V_inj tq at this; rwa [hteq] at this
      have hEq' : (S1.t t.1).torusMap t.2.1 (cdxUltra25_widePinchedA (R.W.old.τ_star q)
          (R.W.old.φ_star q) (R.W.old.s_star q) (R.W.old.ε_s q) (R.W.old.ε_t0 q) (R.W.old.ε_t1 q)
          (R.GN.glued q).sgnV1 z₂) = (S1.t t.1).torusMap t.2.1 z₁ := by
        change (S1.t tq.1).torusMap tq.2.1 _ = _ at hEq
        have htr : ∀ (t₁ t₂ : TIdx), t₁ = t₂ → ∀ u, (S1.t t₁.1).torusMap t₁.2.1 u = (S1.t t₂.1).torusMap t₂.2.1 u := by
          rintro _ _ rfl _; rfl
        exact (htr tq t hteq _).symm.trans hEq
      have hzEq := R.V.hVinj_inj t hWideQ (hBoxVinj hz₁) hEq'
      have hμq : μ ≤ R.W.old.ε_s q - R.W.old.ε_t0 q := by
        have := R.W.old.hεmin_le q; change R.W.old.ε_min_tor tq ≤ _ at this; rwa [hteq] at this
      exact Set.disjoint_left.mp
        (cdx25B2_torusBox4D_clear_sameTorus_wideShell (R.W.old.hp_params q) (R.GN.glued q).sgnV1
          hμ0 hμq hr_hi (by linarith))
        hz₁ (hzEq ▸ ⟨z₂, hz₂, rfl⟩)
    · have hInUt : pt ∈ R.V.U_tor t := by
        rcases hpt with ⟨z₁, hz₁, rfl⟩; exact R.V.hVinj_Utor t ⟨z₁, hBoxVinj hz₁, rfl⟩
      exact Set.disjoint_left.mp (R.V.hUtor_pw (Ne.symm hteq)) hInUt (hOuter_Utor q hOut)
  refine ⟨D, Room, hSpec, hRopen, hRsub, hRsmall, fun p => ?_⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let τm := sub25ChildAGlue_tauMin Sel y
  let μ := R.W.old.ε_min_tor t
  have hμ0 : 0 < μ := R.W.old.hεmin_pos t
  have hτmb := sub25ChildAGlue_tauMin_bounds Sel y
  obtain ⟨hεt1_64, hLv_obs, hLh_obs, hLf_obs, hLv_cpt, hLh_cpt, hLf_cpt,
    hLv_Ut, _hLh_Ut, _hLf_Ut, hLv_Rm, hLh_Rm, hLf_Rm, hLv_Vinj, hLh_Vinj, hLf_Vinj,
    hLv_fix, hLh_fix, hLf_fix, hLv_st, hLh_st, hLf_ret, hLv_ex, hLh_ex, hLf_ex⟩ := hRP p
  have hLv_sub_body : ∀ b' : ℝ, 1 + μ / 4 ≤ b' → b' < 1 + R.W.old.ε_s p - R.W.old.ε_t0 p →
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
          cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p) (τm / 64)
            (1 + μ / 4) b'))
        (⋃ z, (B.branch z).bodyEnv) := by
    intro b' hb'lo hb'hi
    have hBandSub : cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p) (τm / 64)
          (1 + μ / 4) b' ⊆
        cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p) (τm / 64)
          (1 + μ / 4) (1 + R.W.old.ε_s p - R.W.old.ε_t0 p) := by
      rintro z ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
      exact ⟨α, ψ, v, h1, h2, h3, h4.trans hb'hi.le, rfl⟩
    rw [Set.disjoint_left]
    rintro pt ⟨z₁, ⟨z₀, hz₀, rfl⟩, rfl⟩
    have hInLv : (S1.t t.1).torusMap t.2.1
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z₀) ∈
        cdxUltra25_selectedDescentReserve R.W p τm :=
      ⟨_, ⟨z₀, hBandSub hz₀, rfl⟩, rfl⟩
    refine sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs
      (hLv_obs hInLv) fun q hOut => ?_
    let tq := s2bParBranchTorusIdx (Sel.partner q.1 q.2).1
    by_cases hteq : tq = t
    · rcases R.GN.hOuter_sub_shell q hOut with ⟨z₂, hz₂, hEq⟩
      have hWideQ : cdxUltra25_widePinchedA (R.W.old.τ_star q) (R.W.old.φ_star q) (R.W.old.s_star q)
          (R.W.old.ε_s q) (R.W.old.ε_t0 q) (R.W.old.ε_t1 q) (R.GN.glued q).sgnV1 z₂ ∈ R.V.V_inj t := by
        have := R.hWideV q (R.GN.glued q).sgnV1 ⟨z₂, hz₂, rfl⟩
        change _ ∈ R.V.V_inj tq at this; rwa [hteq] at this
      have hEq' : (S1.t t.1).torusMap t.2.1 (cdxUltra25_widePinchedA (R.W.old.τ_star q)
          (R.W.old.φ_star q) (R.W.old.s_star q) (R.W.old.ε_s q) (R.W.old.ε_t0 q) (R.W.old.ε_t1 q)
          (R.GN.glued q).sgnV1 z₂) = (S1.t t.1).torusMap t.2.1
          (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z₀) := by
        change (S1.t tq.1).torusMap tq.2.1 _ = _ at hEq
        have htr : ∀ (t₁ t₂ : TIdx), t₁ = t₂ → ∀ u, (S1.t t₁.1).torusMap t₁.2.1 u = (S1.t t₂.1).torusMap t₂.2.1 u := by
          rintro _ _ rfl _; rfl
        exact (htr tq t hteq _).symm.trans hEq
      have hzEq := R.V.hVinj_inj t hWideQ (hLv_Vinj ⟨z₀, hBandSub hz₀, rfl⟩) hEq'
      let Fib := {q' : S2BPuncIdx Sel // s2bParBranchTorusIdx (Sel.partner q'.1 q'.2).1 = t}
      have hyEq (q' : Fib) : (Sel.partner q'.1.1 q'.1.2).1 = y := by
        have h1 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner q'.1.1 q'.1.2).1) q'.2
        have h2 := s2b_eq_branchOfTor_of_torusIdx (y := y) rfl
        rw [hCaseA q'.1] at h1; rw [hCaseA p] at h2; exact h1.trans h2.symm
      have hDisjFam := cdxUltra25_taperedDescentBand_clear_shell_family
        (⟨p, rfl⟩ : Fib)
        (fun q' => R.W.old.τ_star q'.1) (fun q' => R.W.old.φ_star q'.1)
        (fun q' => R.W.old.s_star q'.1) (fun q' => R.W.old.ε_s q'.1)
        (fun q' => R.W.old.ε_t0 q'.1) (fun q' => R.W.old.ε_t1 q'.1)
        (fun q' => R.W.old.hp_params q'.1) (fun q' => (R.GN.glued q'.1).sgnV1)
        (δ := τm / 64) (a := 1 + μ / 4) (b := b') (lo := 1 + μ / 4) (hi := 1 + μ / 2)
        (by linarith [hτmb.1]) (by linarith [hτmb.2]) (by linarith)
        (by linarith [(R.W.old.hp_params p).hεs_le, (R.W.old.hp_params p).hεt0_pos])
        hb'hi
        (fun q' hne => by
          have hpq : p ≠ q'.1 := fun h => hne (Subtype.ext h)
          have hsep := R.hSlab.hτ_sep p q'.1 (hyEq q').symm hpq
          have hεq := (hRP q'.1).1
          dsimp only at hεq; rw [hyEq q'] at hεq
          linarith [hτmb.1])
        (by linarith) (by linarith)
        (fun q' => by
          have hle := R.W.old.hεmin_le q'.1
          rw [q'.2] at hle; linarith)
      exact Set.disjoint_left.mp hDisjFam ⟨z₀, hz₀, rfl⟩
        (mem_iUnion.mpr ⟨⟨q, hteq⟩, hzEq ▸ ⟨z₂, hz₂, rfl⟩⟩)
    · exact Set.disjoint_left.mp (R.V.hUtor_pw (Ne.symm hteq)) (hLv_Ut hInLv) (hOuter_Utor q hOut)
  exact ⟨hτmb.1, hτmb.2, R.hSlab.hτ_lower p, hεt1_64,
    hLv_cpt, hLh_cpt, hLf_cpt, hLv_Rm, hLh_Rm, hLf_Rm,
    hLv_Vinj, hLh_Vinj, hLf_Vinj,
    hBox_clear_body p le_rfl hLh_Vinj hLh_obs,
    hBox_clear_body p le_rfl hLf_Vinj hLf_obs,
    hLv_sub_body,
    hLv_fix, hLh_fix, hLf_fix, hLv_st, hLh_st, hLf_ret, hLv_ex, hLh_ex, hLf_ex, R.hWideV p⟩

end SwMidJ2JointBody

#print axioms Poincare4DModern.Core.swMidJ2_mkSelectedWideBodyOfReserved
#print axioms Poincare4DModern.Core.swMidJ2_specV3_of_mkSelectedWideBody
#print axioms Poincare4DModern.Core.swMidJ2_exists_joint_childA_and_childB_body

end Poincare4DModern.Core
