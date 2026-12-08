import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49A_JointReservedPlanAndGN4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_36_SelectedLimitGlobalPlan4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60A_RadialDescentCorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D

/-!
# Slot 3 Same-`D` Middle Segment `J` — Module SwMidJ_01: Jointly Reserved Wide Body & `SpecV3`
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_01_JointReservedBodyAndSpecV3_4D`)

Builds on compiled `Cdx25B2_49A_JointReservedPlanAndGN4D` to construct ONE single concrete
limit-clear selected wide Case-A body `D : CdxUltra25SelectedWideBodyData Sel` on the
**original** `(G, Sel)` (outside `∀ x j`) carrying simultaneously:
1. Full `R2BSub25ChildAShellSpecV3 D.Body` (and hence literal `ChildA` at `k = 0`), AND
2. Complete bodyEnv-, fixed-obstacle-, Stage-1/retained-base-, and exact-dual-core-cleared
   `ChildB` torus corridors (`Vert`, `Horiz`, `Far`) plus `hWideV` inside `D.V.V_inj t`,
   `D.V.U_tor t`, and the controlled-diameter room `Room t`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Dependent-Type Transport Helpers for `R2BSub25ChildAShellSpecV3` -/

section DependentHelpers

private def swMidJ_trOpp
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

private def swMidJ_castEntryBundle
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
    {τ φ s ε_s ε_t0 ε_t1 r_n r_hi tol₁ tol₂ : ℝ} {sgn : Bool} (htol : tol₁ = tol₂)
    (E : R2BChildAEntryBundle (isB := false) (R.TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₁) :
    R2BChildAEntryBundle (isB := y.2.1.isRight) (swMidJ_trOpp R y)
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₂ := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · exact E
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma swMidJ_castEntryBundle_cLam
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
    {τ φ s ε_s ε_t0 ε_t1 r_n r_hi tol₁ tol₂ : ℝ} {sgn : Bool} (htol : tol₁ = tol₂)
    (E : R2BChildAEntryBundle (isB := false) (R.TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₁) :
    (swMidJ_castEntryBundle R hEq hy₀ htol E).c_Lam = E.c_Lam := by
  subst hEq; subst htol; rcases y with ⟨k, ⟨i | i, hi⟩⟩ <;> [rfl; exact absurd hy₀ (by simp [Sum.isRight])]

private lemma swMidJ_castEntryBundle_straightMap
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
    {τ φ s ε_s ε_t0 ε_t1 r_n r_hi tol₁ tol₂ : ℝ} {sgn : Bool} (htol : tol₁ = tol₂)
    (E : R2BChildAEntryBundle (isB := false) (R.TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₁) (z : Euc4) :
    r2b_09b_straightEntryMap (isB := y.2.1.isRight) (swMidJ_trOpp R y)
      τ φ s ε_s ε_t0 ε_t1 sgn (swMidJ_castEntryBundle R hEq hy₀ htol E).c_Lam z =
    r2b_09b_straightEntryMap (isB := false) (R.TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn E.c_Lam z := by
  subst hEq; subst htol; rcases y with ⟨k, ⟨i | i, hi⟩⟩ <;> [rfl; exact absurd hy₀ (by simp [Sum.isRight])]

private lemma swMidJ_Mopp_framing_of_false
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

private lemma swMidJ_shellPinched_eq_of_idx_eq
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

private lemma swMidJ_oppExtMap_eq_of_idx_eq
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

/-! ## Section 2: Jointly Reserved Wide Case-A Body Bundle & Modular Builders -/

section JointWideBody

/-- Prop-valued bundle of all `ChildA`/`ChildB` reserve and clearance properties for `(D, Room)`,
kept in `Prop` so `SwMidJJointBodyData` remains ultra-lightweight to elaborate. -/
structure SwMidJJointBodyProps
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
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M) : Prop where
  hSpec : Nonempty (R2BSub25ChildAShellSpecV3 D.Body)
  hSlab : Sub25ChildAGlueSlabSepProps D.W.old
  hWideV : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
    cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
      (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
      D.V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
  hεt1_64 : ∀ p : S2BPuncIdx Sel,
    D.W.old.ε_t1 p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64
  hRoom_open : ∀ t, IsOpen (Room t)
  hRoom_sub : ∀ t, (S1.T t.1).stage.toThickened.thickening ⊆ Room t
  hRoom_small : ∀ t, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (Room t)
  hVert_Vinj : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := D.W.old.ε_min_tor t
    cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
      cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p)
        (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64)
        (1 + μ / 4) (1 + D.W.old.ε_s p - D.W.old.ε_t0 p) ⊆ D.V.V_inj t
  hHoriz_Vinj : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_torusBox4D (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2) (1 / 2) (1 / 8)
      (1 + D.W.old.ε_min_tor t / 8) (1 + D.W.old.ε_min_tor t / 4) ⊆ D.V.V_inj t
  hFar_Vinj : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + D.W.old.ε_min_tor t / 4) ⊆ D.V.V_inj t
  hVert_cpt : ∀ p : S2BPuncIdx Sel,
    IsCompact (cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
  hHoriz_cpt : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    IsCompact (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (D.W.old.ε_min_tor t))
  hFar_cpt : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    IsCompact (cdx25B2_farReserve S1 t (D.W.old.ε_min_tor t))
  hVert_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ⊆ D.V.U_tor t
  hHoriz_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (D.W.old.ε_min_tor t) ⊆ D.V.U_tor t
  hFar_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (D.W.old.ε_min_tor t) ⊆ D.V.U_tor t
  hVert_sub_Room : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ⊆ Room t
  hHoriz_sub_Room : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (D.W.old.ε_min_tor t) ⊆ Room t
  hFar_sub_Room : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (D.W.old.ε_min_tor t) ⊆ Room t
  hVert_fix : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hHoriz_fix : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (D.W.old.ε_min_tor t)) (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hFar_fix : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (D.W.old.ε_min_tor t))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hVert_stage : ∀ p : S2BPuncIdx Sel,
    Disjoint (cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (⋃ l, (S1.T l).stage.toThickened.thickening)
  hHoriz_stage : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (D.W.old.ε_min_tor t)) (⋃ l, (S1.T l).stage.toThickened.thickening)
  hFar_ret : ∀ p : S2BPuncIdx Sel, ∀ l : Qv.Q.S.κ,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (D.W.old.ε_min_tor t)) (S1.B.swarmRetainedBase S1.ρ l)
  hVert_exact : ∀ p : S2BPuncIdx Sel, ∀ m : Qv.Q.S.κ,
    Disjoint (cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hHoriz_exact : ∀ p : S2BPuncIdx Sel, ∀ m : Qv.Q.S.κ,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (D.W.old.ε_min_tor t)) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hFar_exact : ∀ p : S2BPuncIdx Sel, ∀ m : Qv.Q.S.κ,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (D.W.old.ε_min_tor t))
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hHoriz_body : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
      (D.W.old.ε_min_tor t)) (⋃ z, (D.B.branch z).bodyEnv)
  hFar_body : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (D.W.old.ε_min_tor t)) (⋃ z, (D.B.branch z).bodyEnv)
  hVert_strict_body : ∀ (p : S2BPuncIdx Sel) {b : ℝ},
    b < 1 + D.W.old.ε_s p - D.W.old.ε_t0 p →
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := D.W.old.ε_min_tor t
    Disjoint
      ((S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
          cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p)
            (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64) (1 + μ / 4) b))
      (⋃ z, (D.B.branch z).bodyEnv)

/-- Jointly reserved selected wide Case-A body `D` on the original `(G, Sel)` carrying BOTH
`R2BSub25ChildAShellSpecV3 D.Body` (`ChildA`) AND complete body- and obstacle-cleared `ChildB`
torus corridors (`Vert`, `Horiz`, `Far`) plus `hWideV`. -/
structure SwMidJJointBodyData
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
  D : CdxUltra25SelectedWideBodyData Sel
  Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M
  hProps : SwMidJJointBodyProps D Room

section JointBodyAccessors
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

def SwMidJJointBodyData.hSpec (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hSpec
def SwMidJJointBodyData.hSlab (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hSlab
def SwMidJJointBodyData.hWideV (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hWideV
def SwMidJJointBodyData.hεt1_64 (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hεt1_64
def SwMidJJointBodyData.hRoom_open (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hRoom_open
def SwMidJJointBodyData.hRoom_sub (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hRoom_sub
def SwMidJJointBodyData.hRoom_small (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hRoom_small
def SwMidJJointBodyData.hVert_Vinj (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hVert_Vinj
def SwMidJJointBodyData.hHoriz_Vinj (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hHoriz_Vinj
def SwMidJJointBodyData.hFar_Vinj (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hFar_Vinj
def SwMidJJointBodyData.hVert_cpt (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hVert_cpt
def SwMidJJointBodyData.hHoriz_cpt (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hHoriz_cpt
def SwMidJJointBodyData.hFar_cpt (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hFar_cpt
def SwMidJJointBodyData.hVert_sub_Utor (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hVert_sub_Utor
def SwMidJJointBodyData.hHoriz_sub_Utor (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hHoriz_sub_Utor
def SwMidJJointBodyData.hFar_sub_Utor (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hFar_sub_Utor
def SwMidJJointBodyData.hVert_sub_Room (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hVert_sub_Room
def SwMidJJointBodyData.hHoriz_sub_Room (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hHoriz_sub_Room
def SwMidJJointBodyData.hFar_sub_Room (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hFar_sub_Room
def SwMidJJointBodyData.hVert_fix (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hVert_fix
def SwMidJJointBodyData.hHoriz_fix (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hHoriz_fix
def SwMidJJointBodyData.hFar_fix (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hFar_fix
def SwMidJJointBodyData.hVert_stage (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hVert_stage
def SwMidJJointBodyData.hHoriz_stage (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hHoriz_stage
def SwMidJJointBodyData.hFar_ret (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hFar_ret
def SwMidJJointBodyData.hVert_exact (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hVert_exact
def SwMidJJointBodyData.hHoriz_exact (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hHoriz_exact
def SwMidJJointBodyData.hFar_exact (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hFar_exact
def SwMidJJointBodyData.hHoriz_body (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hHoriz_body
def SwMidJJointBodyData.hFar_body (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hFar_body
def SwMidJJointBodyData.hVert_strict_body (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := J.hProps.hVert_strict_body

end JointBodyAccessors

/-- Combined ChildB torus corridor reserve union `L_vert p ∪ L_horiz p ∪ L_far p` for puncture `p`. -/
def swMidJ_corridorReserve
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
    (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (p : S2BPuncIdx Sel) : Set M :=
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let τm := sub25ChildAGlue_tauMin Sel y
  let μ := J.D.W.old.ε_min_tor t
  cdxUltra25_selectedDescentReserve J.D.W p τm ∪
    cdx25B2_horizReserve S1 t τm μ ∪
    cdx25B2_farReserve S1 t μ

lemma swMidJ_corridorReserve_props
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
    (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (p : S2BPuncIdx Sel) :
    let Z := swMidJ_corridorReserve J p
    IsClosed Z ∧
    (∀ l : Qv.Q.S.κ, Disjoint Z (S1.B.swarmRetainedBase S1.ρ l)) ∧
    (∀ m : Qv.Q.S.κ, Disjoint Z (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
  refine ⟨(((J.hVert_cpt p).union (J.hHoriz_cpt p)).union (J.hFar_cpt p)).isClosed, ?_, ?_⟩
  · intro l
    have hRetSub : S1.B.swarmRetainedBase S1.ρ l ⊆ ⋃ k, (S1.T k).stage.toThickened.thickening :=
      (S1.stage1_thickening_eq l ▸ subset_union_left).trans
        (Set.subset_iUnion (fun k => (S1.T k).stage.toThickened.thickening) l)
    exact Disjoint.union_left
      (Disjoint.union_left ((J.hVert_stage p).mono_right hRetSub)
        ((J.hHoriz_stage p).mono_right hRetSub))
      (J.hFar_ret p l)
  · intro m
    exact Disjoint.union_left
      (Disjoint.union_left (J.hVert_exact p m) (J.hHoriz_exact p m))
      (J.hFar_exact p m)

private lemma swMidJ_torusSet_clear_body_of_Zobs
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
    (hBase_obs : ∀ x, Disjoint
      ((B.branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (B.branch x).g,
        (R.GN.glued ⟨x, (B.branch x).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((B.branch x).puncEquiv j).1 : Euc 2)‖})
      R.Z_obs)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) {E : Set Euc4}
    (hE_Vinj : E ⊆ R.V.V_inj t)
    (hImg_Zobs : (S1.t t.1).torusMap t.2.1 '' E ⊆ R.Z_obs)
    (hSameTor : ∀ p' : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p'.1 p'.2).1 = t →
      Disjoint E (cdxUltra25_widePinchedA (R.W.old.τ_star p') (R.W.old.φ_star p') (R.W.old.s_star p')
        (R.W.old.ε_s p') (R.W.old.ε_t0 p') (R.W.old.ε_t1 p') (R.GN.glued p').sgnV1 '' swarmFullThickTorus4D)) :
    Disjoint ((S1.t t.1).torusMap t.2.1 '' E) (⋃ z, (B.branch z).bodyEnv) := by
  rw [Set.disjoint_left]
  rintro pt ⟨z, hzE, rfl⟩
  refine sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs
    (hImg_Zobs ⟨z, hzE, rfl⟩) fun p' hOut => ?_
  let t' := s2bParBranchTorusIdx (Sel.partner p'.1 p'.2).1
  have hInWide : (S1.t t.1).torusMap t.2.1 z ∈
      (S1.t t'.1).torusMap t'.2.1 ''
        (cdxUltra25_widePinchedA (R.W.old.τ_star p') (R.W.old.φ_star p') (R.W.old.s_star p')
          (R.W.old.ε_s p') (R.W.old.ε_t0 p') (R.W.old.ε_t1 p') (R.GN.glued p').sgnV1 ''
            swarmFullThickTorus4D) := by
    rcases R.GN.hOuter_sub_shell p' hOut with ⟨w, hw, hwEq⟩
    exact ⟨_, ⟨w, hw, rfl⟩, hwEq⟩
  by_cases ht : t' = t
  · rcases hInWide with ⟨w, hw, hwEq⟩
    have hwV : w ∈ R.V.V_inj t := by
      have := R.hWideV p' (R.GN.glued p').sgnV1 hw
      simpa only [t', ht] using this
    have hMapEq : (S1.t t.1).torusMap t.2.1 w = (S1.t t.1).torusMap t.2.1 z := by
      have hcongr : ∀ {a b : SwarmV5.SwarmStage1ParPunctureIdx S1}, a = b →
          (S1.t a.1).torusMap a.2.1 w = (S1.t b.1).torusMap b.2.1 w := by rintro a _ rfl; rfl
      exact (hcongr ht).symm.trans hwEq
    have hzw : w = z := R.V.hVinj_inj t hwV (hE_Vinj hzE) hMapEq
    exact Set.disjoint_left.mp (hSameTor p' ht) hzE (hzw ▸ hw)
  · have hInU : (S1.t t.1).torusMap t.2.1 z ∈ R.V.U_tor t :=
      R.V.hVinj_Utor t ⟨z, hE_Vinj hzE, rfl⟩
    have hInU' : (S1.t t.1).torusMap t.2.1 z ∈ R.V.U_tor t' := by
      rcases hInWide with ⟨w, hw, hwEq⟩
      exact R.V.hVinj_Utor t' ⟨w, R.hWideV p' (R.GN.glued p').sgnV1 hw, hwEq⟩
    exact Set.disjoint_left.mp (R.V.hUtor_pw (Ne.symm ht)) hInU hInU'

private def swMidJ_mkSelectedWideBody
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

private theorem swMidJ_buildSpecV3_opaque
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
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_s1 : Set M}
    (hS1_clear : P1AStage4Stage1Clear ε Z_s1 S1)
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext)
    (B : CdxUltra25WideBodyData R.GN)
    (hBase_obs : ∀ x, Disjoint
      ((B.branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (B.branch x).g,
        (R.GN.glued ⟨x, (B.branch x).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((B.branch x).puncEquiv j).1 : Euc 2)‖})
      R.Z_obs)
    (Body : Extra05ESub25BodyData G)
    (hBody_union_cl : IsClosed (⋃ z, (Body.branch z).bodyEnv))
    (hEnv : ∀ x, (Body.branch x).bodyEnv = (B.branch x).bodyEnv)
    (f : ∀ x, Fin (Body.branch x).genus ≃ Fin (B.branch x).g)
    (hSelected : ∀ x (j : Fin (Body.branch x).genus),
      (Body.branch x).bA j = (B.branch x).bA (f x j) ∧
      (Body.branch x).bB j = (B.branch x).bB (f x j) ∧
      (Body.branch x).target j = (Sel.partner x ((B.branch x).puncEquiv (f x j))).1 ∧
      ((Body.branch x).target j).2.1.isRight = false ∧
      Set.range ((Body.branch x).bA j).map ⊆
        Set.range (sep.M_B1 (r2bChildATargetLabel sep ((Body.branch x).target j))).disc.framing) :
    Nonempty (R2BSub25ChildAShellSpecV3 Body) := by
  have hZres_disj_body : Disjoint R.Z_res (⋃ z, (B.branch z).bodyEnv) :=
    sub25ChildAGlue_wideBody_disj_Zres B R.hZres_sub_Zobs R.hZobs_sub_WZ R.hRaw_disj_Zres hBase_obs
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
      R2BChildAEntryBundle (swMidJ_trOpp R y)
        (R.W.old.τ_star (p_xj x j)) (R.W.old.φ_star (p_xj x j)) (R.W.old.s_star (p_xj x j))
        (R.W.old.ε_s (p_xj x j)) (R.W.old.ε_t0 (p_xj x j)) (R.W.old.ε_t1 (p_xj x j))
        (R.GN.glued (p_xj x j)).sgnV1
        (T_xj x j).r_near (T_xj x j).r_cor_hi ((δ_τ_xj x j - 8 * R.W.old.ε_t1 (p_xj x j)) / 2) :=
    fun x j => swMidJ_castEntryBundle R (hSelected x j).2.2.1 (hCaseA (p_xj x j)) (htol_eq x j) (R.entryB (p_xj x j))
  exact ⟨{
    hBody_union_cl := hBody_union_cl
    V_inj := R.V.V_inj
    hVinj_open := R.V.hVinj_open
    hMod_Vinj := R.V.hMod_Vinj
    hVinj_dom := R.V.hVinj_dom
    hVinj_inj := R.V.hVinj_inj
    tr_opp := swMidJ_trOpp R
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
      have hy_eq : (Body.branch x).target j = y_p x j := (hSelected x j).2.2.1
      have hbA_eq : ((Body.branch x).bA j).map q = ((B.branch x).bA (f x j)).map q :=
        congrArg (fun b => b.map q) (hSelected x j).1
      rw [hbA_eq, (B.branch x).hbA_eq (f x j) q,
        cdxUltra25_wideGlued_basisA_old_eq R.W R.GN (p_xj x j) (hCaseA (p_xj x j))
          (B.branch x).hρx0 ((B.branch x).hρx_le (f x j)) q]
      unfold s2bPlanTEnd
      exact (swMidJ_shellPinched_eq_of_idx_eq sep hy_eq _ _ _ _ _ _ _ _).symm
    r_near := fun x j => (T_xj x j).r_near
    r_cor_hi := fun x j => (T_xj x j).r_cor_hi
    c_bound := fun _ _ => 3 / 4
    c₀ := fun _ _ => 3 / 8
    δ_t_max := fun x j => (T_xj x j).δ_t_max
    δ_τ := δ_τ_xj
    hr_near_bounds := fun x j => by
      dsimp only; rw [(hSelected x j).2.2.1]
      exact ⟨(T_xj x j).hrn_ge, (T_xj x j).hrn_lt_cor.trans (T_xj x j).hrcor_lt1⟩
    hr_cor_hi := fun x j => ⟨(T_xj x j).hrn_lt_cor, (T_xj x j).hrcor_lt1⟩
    hc_bounds := fun x j => by
      dsimp only
      have hyA : ((Body.branch x).target j).2.1.isRight = false := (hSelected x j).2.2.2.1
      have hne : ¬(((Body.branch x).target j).2.1.isRight = true) := by rw [hyA]; exact Bool.false_ne_true
      rw [if_neg hne]
      exact ⟨by norm_num, by norm_num, le_rfl, (T_xj x j).hδtmax0, (T_xj x j).hδtmax4⟩
    hδτ_gt := fun x j => by dsimp only [δ_τ_xj]; linarith [(sub25ChildAGlue_tauMin_bounds Sel (y_p x j)).1]
    hv0_lt_c0 := fun x j => by
      dsimp only; rw [(hSelected x j).2.2.1]
      let t_y := s2bParBranchTorusIdx (y_p x j)
      have hS1_ty := hS1_clear.1 t_y
      have hρ0 : 0 < S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
      exact (sub25ChildAGlue_caseA_Apar_bounds (S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2)
        hS1_ty.1 hS1_ty.2.1 hρ0 hS1_ty.2.2.1
        (R.hSlab.hτ_tight (p_xj x j)) (R.hSlab.hs_tight (p_xj x j))).2.2.2.2
    hNear_clear_inner := fun x j => by
      dsimp only
      have hy_eq : (Body.branch x).target j = y_p x j := (hSelected x j).2.2.1
      have hyA : ((Body.branch x).target j).2.1.isRight = false := (hSelected x j).2.2.2.1
      rw [swMidJ_Mopp_framing_of_false sep _ hyA, hy_eq]
      exact ⟨(T_xj x j).hNear_MB1, (T_xj x j).δ_in, (T_xj x j).hδin0, (T_xj x j).hNear_self⟩
    entryBundle := entryB_xj
    hParRoom := fun x j => by
      dsimp only
      have hy_eq : (Body.branch x).target j = y_p x j := (hSelected x j).2.2.1
      have hyA : ((Body.branch x).target j).2.1.isRight = false := (hSelected x j).2.2.2.1
      have hne : ¬(((Body.branch x).target j).2.1.isRight = true) := by rw [hyA]; exact Bool.false_ne_true
      rw [if_neg hne, hy_eq]
      let t_y := s2bParBranchTorusIdx (y_p x j)
      have hS1_ty := hS1_clear.1 t_y
      have hρ0 : 0 < S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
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
        nlinarith only [(abs_le.mp hv1_le).1, (abs_le.mp hv1_le).2]
      have hδ_sq : (T_xj x j).δ_t_max ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith only [(T_xj x j).hδtmax0, (T_xj x j).hδtmax4]
      have hmax_le : max _ ((T_xj x j).δ_t_max ^ 2) ≤ (1 / 4 : ℝ) ^ 2 := max_le hv1_sq hδ_sq
      linarith
    hCorridor_uniform := fun x j δ_t hδt0 hδt_lt => by
      dsimp only
      have hy_eq : (Body.branch x).target j = y_p x j := (hSelected x j).2.2.1
      have hyA : ((Body.branch x).target j).2.1.isRight = false := (hSelected x j).2.2.2.1
      rw [hZbody_eq, swMidJ_Mopp_framing_of_false sep _ hyA]
      have hne : ¬(((Body.branch x).target j).2.1.isRight = true) := by rw [hyA]; exact Bool.false_ne_true
      rw [if_neg hne, hy_eq]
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
        nlinarith only [hρ0, hτmin0, R.hSlab.hτ_lower p]
      have hs_abs : |(if sgn_y then -ρ_y else ρ_y) * (8 * R.W.old.s_star p)| ≤ ρ_y / 8 := by
        have hsgn : |if sgn_y then -ρ_y else ρ_y| = ρ_y := by cases sgn_y <;> simp [abs_of_pos hρ0]
        rw [abs_mul, hsgn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        nlinarith only [R.hSlab.hs_tight p, hρ0]
      exact sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj
        (sep.M_B1 (r2bChildATargetLabel sep y)) B.hBody_union_cl
        hv0_pos hv0_le (by linarith [hα200, hρ8])
        (by linarith [(abs_le.mp hs_abs).1]) (by linarith [(abs_le.mp hs_abs).2])
        (by linarith [hα0, hρ8]) hδt0 hδt_lt (T_xj x j).hδtmax4
        (hZres_disj_body.mono_left (R.hKC_sub_Zres y (hCaseA p)))
    hCompactSlab_clear_body := fun x j q hq_lo hq_hi hq_snd hq_slab => by
      change (G.C (s2bOppBranch ((Body.branch x).target j))).disc.extMap q ∉ ⋃ z, (Body.branch z).bodyEnv
      rw [hZbody_eq, swMidJ_oppExtMap_eq_of_idx_eq G (hSelected x j).2.2.1]
      let p := p_xj x j; let y := y_p x j
      have hcLam_eq : (entryB_xj x j).c_Lam = (T_xj x j).c_Lam :=
        (swMidJ_castEntryBundle_cLam R (hSelected x j).2.2.1 (hCaseA p) (htol_eq x j) (R.entryB p)).trans (R.hEntry_cLam p)
      rw [hcLam_eq] at hq_hi
      have hτmin0 : 0 < sub25ChildAGlue_tauMin Sel y := (sub25ChildAGlue_tauMin_bounds Sel y).1
      have hτ_lo : 6 * sub25ChildAGlue_tauMin Sel y < 8 * R.W.old.τ_star p := by linarith [R.hSlab.hτ_lower p]
      have h8ε : 8 * R.W.old.ε_t1 p ≤ sub25ChildAGlue_tauMin Sel y := by linarith [R.hSlab.hεt1_le_tau p]
      have hq0 : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM q) 0 := by
        dsimp only [δ_τ_xj] at hq_slab
        linarith [(abs_lt.mp hq_slab).1, hτ_lo, h8ε, hτmin0]
      exact Set.disjoint_left.mp hZres_disj_body
        (R.hKSlabIn_sub_Zres y (hCaseA p) ⟨q, ⟨hq_lo.le, hq_hi, hq_snd.le, hq0⟩, rfl⟩)
    hEntryImg_clear_body := fun x j z hz59 hz1 hzv => by
      change (G.C (s2bOppBranch ((Body.branch x).target j))).disc.extMap
        (r2b_09b_straightEntryMap (swMidJ_trOpp R ((Body.branch x).target j))
          (R.W.old.τ_star (p_xj x j)) (R.W.old.φ_star (p_xj x j)) (R.W.old.s_star (p_xj x j))
          (R.W.old.ε_s (p_xj x j)) (R.W.old.ε_t0 (p_xj x j)) (R.W.old.ε_t1 (p_xj x j))
          (R.GN.glued (p_xj x j)).sgnV1 (entryB_xj x j).c_Lam z) ∉ ⋃ z, (Body.branch z).bodyEnv
      rw [hZbody_eq, swMidJ_oppExtMap_eq_of_idx_eq G (hSelected x j).2.2.1,
        swMidJ_castEntryBundle_straightMap R (hSelected x j).2.2.1 (hCaseA (p_xj x j))
          (htol_eq x j) (R.entryB (p_xj x j)) z]
      let p := p_xj x j; let y := y_p x j; let T := T_xj x j; let EB := R.entryB p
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
          (G.C (s2bOppBranch y)).disc.extMap (Q z) ∉ R.GN.outerShell p' := fun p' hOut => by
        have hProx := T.hTheta_prox (Q z) hQb.1 hQb.2.1.le (by linarith only [hQb.2.2.1])
        exact sub25ChildAGlue_verticalSlab_clear_shell R.hSlab hCaseA R.hEps_tau R.hWideV
          p sgn T.tr_opp (Q z) hProx.1 hProx.2.1.le hProx.2.2 hQb.2.2.1 hτ_slab
          ((hQb.2.2.2.2 hz1).1 hz59).2 p' (R.GN.glued p').sgnV1 (fun heq => by subst heq; rfl)
          (R.GN.hOuter_sub_shell p' hOut)
      exact sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs hInObs hNotShell }⟩

private theorem swMidJ_buildSpecV3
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
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_s1 : Set M}
    (hS1_clear : P1AStage4Stage1Clear ε Z_s1 S1)
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext)
    (B : CdxUltra25WideBodyData R.GN)
    (hBase_obs : ∀ x, Disjoint
      ((B.branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (B.branch x).g,
        (R.GN.glued ⟨x, (B.branch x).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((B.branch x).puncEquiv j).1 : Euc 2)‖})
      R.Z_obs)
    (hOpenExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom)
      (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)) :
    Nonempty (R2BSub25ChildAShellSpecV3 (swMidJ_mkSelectedWideBody R B hOpenExt).Body) := by
  let D := swMidJ_mkSelectedWideBody R B hOpenExt
  exact swMidJ_buildSpecV3_opaque hS1_clear R B hBase_obs D.Body
    (cdxUltra25_selectedWideBody_union_closed D) D.hEnv D.f D.hSelected

/-- Single-pass unpack of `Cdx25B2ChildBReserveProp` into `SwMidJJointBodyData` with bodyEnv clearances. -/
private theorem swMidJ_packageJointBodyData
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
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M)
    (hRes : Cdx25B2ChildBReserveProp R Room)
    (B : CdxUltra25WideBodyData R.GN)
    (hBase_obs : ∀ x, Disjoint
      ((B.branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (B.branch x).g,
        (R.GN.glued ⟨x, (B.branch x).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((B.branch x).puncEquiv j).1 : Euc 2)‖})
      R.Z_obs)
    (hOpenExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom)
      (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1))
    (hSpec : Nonempty (R2BSub25ChildAShellSpecV3 (swMidJ_mkSelectedWideBody R B hOpenExt).Body)) :
    Nonempty (SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := by
  rcases hRes with ⟨hRo, hRs, hRsm, hP⟩
  let D := swMidJ_mkSelectedWideBody R B hOpenExt
  have hProps : SwMidJJointBodyProps D Room := {
    hSpec := hSpec
    hSlab := R.hSlab
    hWideV := R.hWideV
    hεt1_64 := fun p => by rcases hP p with ⟨h, _⟩; exact h
    hRoom_open := hRo
    hRoom_sub := hRs
    hRoom_small := hRsm
    hVert_Vinj := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hHoriz_Vinj := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hFar_Vinj := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hVert_cpt := fun p => by rcases hP p with ⟨_, _, _, _, h, _⟩; exact h
    hHoriz_cpt := fun p => by rcases hP p with ⟨_, _, _, _, _, h, _⟩; exact h
    hFar_cpt := fun p => by rcases hP p with ⟨_, _, _, _, _, _, h, _⟩; exact h
    hVert_sub_Utor := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, h, _⟩; exact h
    hHoriz_sub_Utor := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, h, _⟩; exact h
    hFar_sub_Utor := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hVert_sub_Room := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hHoriz_sub_Room := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hFar_sub_Room := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hVert_fix := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hHoriz_fix := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hFar_fix := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hVert_stage := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hHoriz_stage := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hFar_ret := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hVert_exact := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hHoriz_exact := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
    hFar_exact := fun p => by rcases hP p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩; exact h
    hHoriz_body := fun p => by
      rcases hP p with ⟨_, _, hHobs, _, _, _, _, _, _, _, _, _, _, _, hHv, _⟩
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      refine swMidJ_torusSet_clear_body_of_Zobs R B hBase_obs t hHv hHobs fun p' ht' => ?_
      have hμle : R.W.old.ε_min_tor t ≤ R.W.old.ε_s p' - R.W.old.ε_t0 p' := by
        simpa only [ht'] using R.W.old.hεmin_le p'
      exact cdx25B2_torusBox4D_clear_sameTorus_wideShell (R.W.old.hp_params p') _
        (R.W.old.hεmin_pos t) hμle le_rfl (by linarith [hμle, (R.W.old.hp_params p').hεs_le, (R.W.old.hp_params p').hεt0_pos])
    hFar_body := fun p => by
      rcases hP p with ⟨_, _, _, hFobs, _, _, _, _, _, _, _, _, _, _, _, hFv, _⟩
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      refine swMidJ_torusSet_clear_body_of_Zobs R B hBase_obs t hFv hFobs fun p' ht' => ?_
      have hμle : R.W.old.ε_min_tor t ≤ R.W.old.ε_s p' - R.W.old.ε_t0 p' := by
        simpa only [ht'] using R.W.old.hεmin_le p'
      exact cdx25B2_torusBox4D_clear_sameTorus_wideShell (R.W.old.hp_params p') _
        (R.W.old.hεmin_pos t) hμle le_rfl (by linarith [hμle, (R.W.old.hp_params p').hεs_le, (R.W.old.hp_params p').hεt0_pos])
    hVert_strict_body := fun p b hb => by
      rcases hP p with ⟨_, hVobs, _, _, _, _, _, _, _, _, _, _, _, hVv, _⟩
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      let μ := R.W.old.ε_min_tor t
      have hSubBand : cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p)
            (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64) (1 + μ / 4) b ⊆
          cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p)
            (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64) (1 + μ / 4)
            (1 + R.W.old.ε_s p - R.W.old.ε_t0 p) := by
        rintro z ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩; exact ⟨α, ψ, v, h1, h2, h3, h4.trans hb.le, rfl⟩
      have hE_sub := Set.image_mono
        (f := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)) hSubBand
      refine swMidJ_torusSet_clear_body_of_Zobs R B hBase_obs t
        (hE_sub.trans hVv) ((Set.image_mono hE_sub).trans hVobs) fun p' ht' => ?_
      have hμ0 : 0 < μ := R.W.old.hεmin_pos t
      have hμle : μ ≤ R.W.old.ε_s p' - R.W.old.ε_t0 p' := by simpa only [ht'] using R.W.old.hεmin_le p'
      refine cdxUltra25_radialTaper_transport_caseA (by linarith) (by linarith)
        (R.W.old.hp_params p') _ (by linarith) ?_
      have hb54 : b < 5 / 4 := by linarith [(R.W.old.hp_params p).hεs_le, (R.W.old.hp_params p).hεt0_pos]
      by_cases hp' : p = p'
      · subst hp'
        exact cdxUltra25_radialDescentBand_clear_own (R.W.old.hp_params p) (by linarith) hb54 hb _
      · have hyEq : (Sel.partner p.1 p.2).1 = (Sel.partner p'.1 p'.2).1 := by
          have h1 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p.1 p.2).1) rfl
          have h2 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p'.1 p'.2).1) rfl
          rw [hCaseA p] at h1; rw [hCaseA p', ht'] at h2; exact h1.trans h2.symm
        have hsep := R.hSlab.hτ_sep p p' hyEq hp'
        have hεt1' : R.W.old.ε_t1 p' < sub25ChildAGlue_tauMin Sel (Sel.partner p'.1 p'.2).1 / 64 := (hP p').1
        rw [← hyEq] at hεt1'
        have hτm_b := sub25ChildAGlue_tauMin_bounds Sel (Sel.partner p.1 p.2).1
        exact cdxUltra25_radialDescentBand_clear_foreign (R.W.old.hp_params p') (by linarith) hb54
          (R.W.old.hp_params p).hτ_abs (by linarith [hτm_b.1]) (by linarith [hτm_b.2])
          (by linarith) _ }
  exact ⟨{ D := D, Room := Room, hProps := hProps }⟩

/-- Constructs a single `SwMidJJointBodyData` on the original `(G, Sel)` under
`V0Stage1ClearV3_ClosedLoc` and all-Case-A `Sel`. -/
theorem swMidJ_exists_joint_reserved_wideBody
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
    Nonempty (SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA) := by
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
  obtain ⟨R, Room, hRes⟩ :=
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
  have hSpec := swMidJ_buildSpecV3 hS1_clear R B hBase_obs hOpenExt
  exact swMidJ_packageJointBodyData R Room hRes B hBase_obs hOpenExt hSpec

end JointWideBody

#print axioms Poincare4DModern.Core.swMidJ_corridorReserve_props
#print axioms Poincare4DModern.Core.swMidJ_exists_joint_reserved_wideBody

end Poincare4DModern.Core
