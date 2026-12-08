import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04B_CaseAWideCapBuilder4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_30_SelectedWideDirectCapAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_45_WideDirectRound1Closure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_26_LiteralBodyReservedCorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_23_SelectedWideExactLongitude4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedBodyLimit4D

/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Master Closure (`Sub25ChildAGlue_CloseChildA_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_CloseChildA_4D`)

Final closure module for **Slot #3 of `Frontier_Swarm_V13`** (`Sub2.5` Concrete Case-A `ChildA`,
`k_ChildA : 1 → 0`), exporting BOTH the guard-free direct wide-body route AND the literal
selected-wide-body `Extra05ESub25ChildAData` route:
1. `sub25ChildAGlue_exists_caseA_wideBody_and_childA_directCaps` (NO `selectedLimitClear` guard!):
   Constructs `(ρ_B, V, W, GN, B, A)` with `B : CdxUltra25WideBodyData GN` and complete
   `A : Sub25ChildAGlueWideChildACaps sep B` (satisfying every `ChildA` field of
   `CdxUltra25WideDirectCaps B`, including `CdxUltra25TopCapGood (sep := sep) (A.CA x j)`).
2. `sub25ChildAGlue_round1_caseA_of_childB_only` (NO `selectedLimitClear` guard!):
   Feeds `CdxUltra25_45.cdxUltra25_round1_of_wide_direct_caps` to reduce `V0Round1WitnessV3`
   purely to `ChildB` caps on `B` (`k_ChildA = 0`).
3. `sub25ChildAGlue_exists_selectedWideBody_and_childAData` (under `cdxUltra25_selectedLimitClear Sel`
   + `hCaseA`): constructs `D : CdxUltra25SelectedWideBodyData Sel`,
   `Nonempty (Sub25SealOutCorBodyCert D.Body)`, literal `chA : Extra05ESub25ChildAData D.Body`
   (all 11 fields, `k = 0`), and `∀ x j, CdxUltra25TopCapGood (sep := sep) (chA.CA x j)`.
4. `sub25ChildAGlue_round1_selectedLimit_of_childB_only` (under `cdxUltra25_selectedLimitClear Sel`
   + `hCaseA`): reduces `V0Round1WitnessV3` purely to `Extra05ESub25ChildBData D.Body`!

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

private def sub25ChildAGlue_capCast {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) : SmoothCap4D b₂ := h ▸ C

omit [SecondCountableTopology M] in
private lemma sub25ChildAGlue_capCast_eq {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (sub25ChildAGlue_capCast h C).disc.doublePoints = C.disc.doublePoints ∧
    (sub25ChildAGlue_capCast h C).disc.framing = C.disc.framing ∧
    (sub25ChildAGlue_capCast h C).disc.core = C.disc.core ∧
    discCoreMap4D (sub25ChildAGlue_capCast h C).disc = discCoreMap4D C.disc := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact transport of `Sub25ChildAGlueWideChildACaps sep D.B` into literal `Extra05ESub25ChildAData D.Body`. -/
def sub25ChildAGlue_literalChildA_of_wideChildA
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (D : CdxUltra25SelectedWideBodyData Sel)
    (A : Sub25ChildAGlueWideChildACaps sep D.B) :
    Extra05ESub25ChildAData D.Body := by
  have hbA (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (D.Body.branch x).genus) :
      (D.B.branch x).bA (D.f x j) = (D.Body.branch x).bA j := (D.hSelected x j).1.symm
  let CA (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (D.Body.branch x).genus) :
      SmoothCap4D ((D.Body.branch x).bA j) :=
    sub25ChildAGlue_capCast (hbA x j) (A.CA x (D.f x j))
  have hC (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (D.Body.branch x).genus) :=
    sub25ChildAGlue_capCast_eq (hbA x j) (A.CA x (D.f x j))
  have hGoodCA (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (D.Body.branch x).genus) :
      CdxUltra25TopCapGood (sep := sep) (CA x j) := by
    have hcast : ∀ {b₁ b₂ : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
        (h : b₁ = b₂) (C : SmoothCap4D b₁),
        CdxUltra25TopCapGood (sep := sep) C →
        CdxUltra25TopCapGood (sep := sep) (sub25ChildAGlue_capCast h C) := by
      rintro _ _ rfl C hG; exact hG
    exact hcast (hbA x j) (A.CA x (D.f x j)) (A.hGoodA x (D.f x j))
  exact {
    CA := CA
    hFin := fun x j => (hC x j).1.symm ▸ A.hFinA x (D.f x j)
    hOpen_disj_stage1 := fun x j l => (hC x j).2.1.symm ▸ A.hOpenA_stage1 x (D.f x j) l
    hOpen_disj_body := fun x j y => by
      rw [(hC x j).2.1, D.hEnv y]; exact A.hOpenA_body x (D.f x j) y
    hOpen_disj_ext := fun x j => (hC x j).2.1.symm ▸ A.hOpenA_ext x (D.f x j)
    hInner_clear_capBdy := fun x j => (hGoodCA x j).2.1
    hClear_neckSlab := fun x j => (hGoodCA x j).2.2.1
    hSub_Mcap := fun x j => by
      dsimp only
      have hTar := (D.hSelected x j).2.2.1
      have hCase := (D.hSelected x j).2.2.2.1
      rw [(hC x j).2.1, hCase]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hLab : r2bChildATargetLabel sep ((D.Body.branch x).target j) =
          r2bChildATargetLabel sep (Sel.partner x ((D.B.branch x).puncEquiv (D.f x j))).1 :=
        congrArg (r2bChildATargetLabel sep) hTar
      change Set.range (A.CA x (D.f x j)).disc.framing ⊆
        Set.range (sep.M_B1 (r2bChildATargetLabel sep ((D.Body.branch x).target j))).disc.framing
      rw [hLab]; exact A.hSub_MB1 x (D.f x j)
    hHit_inner := fun x j => (hGoodCA x j).2.2.2.1
    hHit_transv := fun x j => (hGoodCA x j).2.2.2.2.1
    hPair := fun x j => (hGoodCA x j).2.2.2.2.2 }

/-- **Master Theorem 1 (Guard-Free Case-A Wide Body & `ChildA` Direct Caps)**:
Constructs `(ρ_B, V, W, GN, B, A)` directly from `V0Stage1ClearV3` and `hCaseA` WITHOUT
requiring `cdxUltra25_selectedLimitClear Sel`! Every `ChildA` cap satisfies `CdxUltra25TopCapGood`
and every `ChildA` field of `CdxUltra25WideDirectCaps B`. -/
theorem sub25ChildAGlue_exists_caseA_wideBody_and_childA_directCaps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ (ρ_B : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ_B)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN),
      Nonempty (Sub25ChildAGlueWideChildACaps sep B) := by
  obtain ⟨R⟩ := sub25ChildAGlue_exists_reserved_widePlan_and_GN Qv hLift hFull outCaps probe S1
    hClear.1 hClear.2.1 sep G Sel hCaseA (fun _ => 1) (fun _ => zero_lt_one)
  obtain ⟨B, hBase_obs⟩ := sub25ChildAGlue_exists_wideBodyData_clear_obs Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull subset_union_right outCaps S1 hClear.1 hClear.2.1
    sep G Sel R.V R.hρB_cl R.hρB_disj R.W R.GN hCaseA R.Z_obs R.hZobs_cl R.hZobs_core
  obtain ⟨A⟩ := sub25ChildAGlue_exists_caseA_wideChildACaps hFull hClear.1 R B hBase_obs
  exact ⟨R.ρ_B, R.V, R.W, R.GN, B, ⟨A⟩⟩

/-- **Master Theorem 2 (Guard-Free Case-A Round-1 Reduction to `ChildB` Only, `k_ChildA = 0`)**:
Plugs our guard-free `Sub25ChildAGlueWideChildACaps sep B` directly into
`CdxUltra25_45.cdxUltra25_round1_of_wide_direct_caps` so that `V0Round1WitnessV3` reduces purely
to supplying `ChildB` caps on `B`! -/
theorem sub25ChildAGlue_round1_caseA_of_childB_only
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hChildB : ∀ (ρ_B : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ_B)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN),
      ∃ (CB : ∀ x (j : Fin (B.branch x).g), SmoothCap4D ((B.branch x).bB j)),
        (∀ x j, (CB x j).disc.doublePoints.Finite) ∧
        (∀ x j, CdxUltra25TopCapGood (sep := sep) (CB x j)) ∧
        (∀ x j y, Disjoint ((CB x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (B.branch y).bodyEnv) ∧
        (∀ x j l, Disjoint ((CB x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
          (S1.T l).stage.toThickened.thickening) ∧
        (∀ x j, Disjoint ((CB x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
          (s2bLocalFillGropeUnion S1)) ∧
        (∀ x j, Disjoint ((CB x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
          ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)) ∧
        (∀ x j l, l ≠ x.1 → Disjoint ((CB x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
          (Set.range (Qv.Q.S.outerCollar l).collarMap))) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨ρ_B, V, W, GN, B, ⟨A⟩⟩ :=
    sub25ChildAGlue_exists_caseA_wideBody_and_childA_directCaps Qv hLift hFull outCaps probe S1 hClear sep G Sel hCaseA
  obtain ⟨CB, hFinB, hGoodB, hBodyB, hS1B, hLocB, hOwnB, hForB⟩ := hChildB ρ_B V W GN B
  let D : CdxUltra25WideDirectCaps B := {
    CA := A.CA, CB := CB, hFinA := A.hFinA, hFinB := hFinB
    hGoodA := A.hGoodA, hGoodB := hGoodB
    hOpenA_body := A.hOpenA_body, hOpenB_body := hBodyB
    hOpenA_stage1 := A.hOpenA_stage1, hOpenB_stage1 := hS1B
    hOpenA_loc := A.hOpenA_loc, hOpenB_loc := hLocB
    hOpenA_ownCol := A.hOpenA_ownCol, hOpenB_ownCol := hOwnB
    hOpenA_forCol := A.hOpenA_forCol, hOpenB_forCol := hForB }
  exact cdxUltra25_round1_of_wide_direct_caps probe hClear.1 B D

/-- **Master Theorem 3 (Selected Case-A Wide Body + `OutCor` Cert + Literal `Extra05ESub25ChildAData`, `k = 0`)**:
Under `cdxUltra25_selectedLimitClear Sel` and `hCaseA`, constructs `D : CdxUltra25SelectedWideBodyData Sel`,
`Nonempty (Sub25SealOutCorBodyCert D.Body)`, literal `chA : Extra05ESub25ChildAData D.Body` (all 11 fields,
`k = 0`), and `∀ x j, CdxUltra25TopCapGood (sep := sep) (chA.CA x j)` on the exact same body `D.Body`! -/
theorem sub25ChildAGlue_exists_selectedWideBody_and_childAData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ (D : CdxUltra25SelectedWideBodyData Sel),
      Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
      ∃ (chA : Extra05ESub25ChildAData D.Body),
        ∀ x j, CdxUltra25TopCapGood (sep := sep) (chA.CA x j) := by
  obtain ⟨a_lim, ha_pos, hA_lim⟩ := cdx25p1_selected_limit_ext_margin hGuard
  obtain ⟨R⟩ := sub25ChildAGlue_exists_reserved_widePlan_and_GN Qv hLift hFull outCaps probe S1
    hClear.1 hClear.2.1 sep G Sel hCaseA a_lim ha_pos
  obtain ⟨B, hBase_obs⟩ := sub25ChildAGlue_exists_wideBodyData_clear_obs Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull subset_union_right outCaps S1 hClear.1 hClear.2.1
    sep G Sel R.V R.hρB_cl R.hρB_disj R.W R.GN hCaseA R.Z_obs R.hZobs_cl R.hZobs_core
  obtain ⟨A⟩ := sub25ChildAGlue_exists_caseA_wideChildACaps hFull hClear.1 R B hBase_obs
  have hOuter (p : S2BPuncIdx Sel) (s : Bool) :
      Disjoint (cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom)
        (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) := by
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let F := cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom
    have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
      hA_lim p (R.W.old.hp_params p) s (R.W.tilt p) (R.hSmall_ext p)
    have hS (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
      (R.W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩)))
    have hCollar (l : Qv.Q.S.κ) : Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
      by_cases hl : l = t.1
      · rw [hl]; exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
      · exact hTarget.mono_right ((Set.image_subset_range _ _).trans
          (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
    exact cdxUltra25_ext_clear_transfer t.1 hTarget hS hCollar p.1.1
  have hOuter' (p : S2BPuncIdx Sel) :
      Disjoint (R.GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    (hOuter p (R.GN.glued p).sgnV1).mono_left
      ((R.GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
  have hTight : ∀ p, 0 < R.W.old.τ_star p ∧ |R.W.old.τ_star p| ≤ 1 / 32 ∧
      |R.W.old.φ_star p| ≤ 1 / 64 ∧ |R.W.old.s_star p| ≤ 1 / 64 :=
    fun p => ⟨R.hSlab.hτ_pos p, R.hSlab.hτ_tight p, R.hSlab.hφ_tight p, R.hSlab.hs_tight p⟩
  obtain ⟨Body, hEnv, f, hSel⟩ := cdxUltra25_literal_wide_body_with_longitude_contained hCaseA hOuter' B
    (fun p => (hTight p).2.1) (fun p => (hTight p).2.2.2)
  let D : CdxUltra25SelectedWideBodyData Sel := {
    V := R.V, ρ_B := R.ρ_B, W := R.W, hTight := hTight, hOpenExt := hOuter
    GN := R.GN, hOuterExt := hOuter', B := B, Body := Body, hEnv := hEnv, f := f, hSelected := hSel }
  let chA : Extra05ESub25ChildAData D.Body := sub25ChildAGlue_literalChildA_of_wideChildA D A
  exact ⟨D, cdx25p1_selectedWide_OutCor_cert D, chA, fun x j => cdx25p1_literal_childA_good chA x j⟩

/-- **Master Theorem 4 (Selected-Limit Round-1 Reduction to Literal `Extra05ESub25ChildBData` Only)**:
Combines Master Theorem 3 with `cdx25p1_round1_of_selected_children` so that `V0Round1WitnessV3`
reduces purely to `Extra05ESub25ChildBData D.Body` (`k_ChildA = 0`)! -/
theorem sub25ChildAGlue_round1_selectedLimit_of_childB_only
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hChildB : ∀ D : CdxUltra25SelectedWideBodyData Sel, Nonempty (Extra05ESub25ChildBData D.Body)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨D, _, chA, _⟩ :=
    sub25ChildAGlue_exists_selectedWideBody_and_childAData Qv hLift hFull outCaps probe S1 hClear sep G Sel hGuard hCaseA
  obtain ⟨chB⟩ := hChildB D
  exact cdx25p1_round1_of_selected_children probe hClear.1 D chA chB

#print axioms Poincare4DModern.Core.sub25ChildAGlue_literalChildA_of_wideChildA
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_caseA_wideBody_and_childA_directCaps
#print axioms Poincare4DModern.Core.sub25ChildAGlue_round1_caseA_of_childB_only
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_selectedWideBody_and_childAData
#print axioms Poincare4DModern.Core.sub25ChildAGlue_round1_selectedLimit_of_childB_only

end Poincare4DModern.Core
