import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04B0_TightWidePlan4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_30_SelectedWideDirectCapAssembly4D

/-! Straightened R2B longitude entries on the actual Case-A wide body.
The radial and vertical tolerances may be set separately on each target
before choosing shell widths. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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
  {Sel : Extra05EPunctureSelection G}


private abbrev Branch := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- The opposite transition is chosen before the wide shell plan. -/
def cdxAstra25_oppositeTransition
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (y : Branch (sep := sep)) :
    S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight) := by
  have tr := Classical.choice (s2b_exists_parBranch_collarTransition G V (s2bOppBranch y))
  rcases y with ⟨k,⟨j | j,h⟩⟩ <;> exact tr

/-- Prescribed radial windows and vertical tolerances can be met at every
actual longitude attachment of one wide body under the literal V3 clearance. -/
theorem cdxAstra25_exists_wideBody_with_r2b_entries
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z) (hClear : V0Stage1ClearV3 ε Z S1)
    (hCase : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (lo hi tol : Branch (sep := sep) → ℝ)
    (hlo : ∀ y, 3 / 4 ≤ lo y) (hgap : ∀ y, lo y < hi y)
    (hhi : ∀ y, hi y < 1) (htol : ∀ y, 0 < tol y) :
    ∃ (ρ : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN),
      OutCorTightShellBounds W.old ∧
      ∀ x (j : Fin (B.branch x).g),
        let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
        let y := (Sel.partner p.1 p.2).1
        let tr := cdxAstra25_oppositeTransition (G := G) V y
        let τ := W.old.τ_star p
        let φ := W.old.φ_star p
        let s := W.old.s_star p
        let e := W.old.ε_s p
        let u := W.old.ε_t0 p
        let v := W.old.ε_t1 p
        let sign := (GN.glued p).sgnV1
        ∃ E : R2BChildAEntryBundle (isB := y.2.1.isRight) tr τ φ s e u v sign
            (lo y) (hi y) (tol y),
          ∀ q : attachingRegion,
            (G.C (s2bOppBranch y)).disc.extMap
              (r2b_09b_straightEntryMap tr τ φ s e u v sign E.c_Lam (handleToEuc4 q.1)) =
              ((B.branch x).bA j).map q := by
  classical
  obtain ⟨ρ, _, hρcl, hρdisj⟩ := s2b_exists_bB_thin_rho Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hClear.1
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  let tr (y : Branch (sep := sep)) := cdxAstra25_oppositeTransition (G := G) V y
  have thresholds (y : Branch (sep := sep)) :=
    r2b_09c_exists_entry_bundle_threshold (isB := y.2.1.isRight) (tr y)
      (hlo y) (hgap y) (hhi y) (htol y)
  choose δ hδ hEntry using thresholds
  let b (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :=
    δ (s2bBranchOfTor sep.hG_eq t false) / 2
  obtain ⟨W,hTight,hSmall⟩ := outCor_exists_wideGlobalPlan_tight_with_margin
    (V := V) hFull hCr hClear.1 hClear.2.1 hCase hρcl hρdisj b (fun _ => half_pos (hδ _))
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCase
  obtain ⟨B⟩ := cdxUltra25_exists_wideBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    hFull hCr outCaps S1 hClear.1 hClear.2.1 sep G Sel V hρcl hρdisj W GN hCase
  refine ⟨ρ,V,W,GN,B,hTight,?_⟩
  intro x j
  let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  have hyt : y = s2bBranchOfTor sep.hG_eq t false := by
    have h := s2b_eq_branchOfTor_of_torusIdx (y := y) (t := t) rfl
    rwa [show y.2.1.isRight = false from hCase p] at h
  have hs : W.old.ε_s p < δ y / 2 := by
    have h : W.old.ε_s p < δ (s2bBranchOfTor sep.hG_eq t false) / 2 := hSmall p
    rwa [← hyt] at h
  have hp := W.old.hp_params p
  have hsize : W.old.ε_s p + 3 * W.old.ε_t0 p < δ y := by
    linarith [hp.hεt0_le, hp.hεt1_le, hδ y]
  obtain ⟨E⟩ := hEntry y hp (hTight.hτ_tight p) (hTight.hφ_tight p)
    (hTight.hs_tight p) hsize (GN.glued p).sgnV1
  refine ⟨E,?_⟩
  intro q
  exact (E.hQ_bdy q).trans (((B.branch x).hbA_eq j q).trans
    (cdxUltra25_wideGlued_basisA_old_eq W GN p (hCase p)
      (B.branch x).hρx0 ((B.branch x).hρx_le j) q)).symm

/-- R2B's literal ChildA caps give the direct core-and-entry condition of every
longitude on the corresponding wide body. -/
theorem cdxAstra25_wideChildA_of_literal
    (D : CdxUltra25SelectedWideBodyData Sel)
    (A : Extra05ESub25ChildAData D.Body)
    (x : Branch (sep := sep)) (j : Fin (D.B.branch x).g) :
    CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j) := by
  let k := (D.f x).symm j
  have he : (D.Body.branch x).bA k = (D.B.branch x).bA j := by
    simpa only [k,Equiv.apply_symm_apply] using (D.hSelected x k).1
  rw [← he]
  let C := A.CA x k
  have hExt := A.hOpen_disj_ext x k
  have hBody (y) := D.hEnv y ▸ A.hOpen_disj_body x k y
  have hOpen : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (cdxUltra25_directChildCarrierObs D.B x) :=
    ((((disjoint_iUnion_right.mpr hBody).union_right
      (disjoint_iUnion_right.mpr (A.hOpen_disj_stage1 x k))).union_right
      (hExt.mono_right (cdx25p1_localFillGrope_sub_ext x.1))).union_right
      (hExt.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 x.1))).union_right
      (disjoint_iUnion_right.mpr fun l =>
        hExt.mono_right (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 l.2.symm))
  refine ⟨C,A.hFin x k,cdx25p1_literal_childA_good A x k,hOpen.mono_left ?_,
    1/2,by norm_num,by norm_num,hOpen.mono_left (Set.image_mono fun _ hp => hp.2)⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),hu,rfl⟩

/-- With the R2B shell certificate on this same selected body, only the direct
meridian core-and-entry condition is needed to build the V3 round witness. -/
theorem cdxAstra25_round1_of_r2bV2_and_direct_meridians
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Spec : R2BSub25ChildAShellSpecV2 D.Body)
    (hB : ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2) := by
  obtain ⟨A⟩ := r2b_09c_sub25_childA_concrete_uncond Qv hLift hFull outCaps probe hε hεA
    S1 hClear sep G D.Body Spec
  obtain ⟨caps⟩ := cdxUltra25_directCaps_of_coreEntry D.B (cdxAstra25_wideChildA_of_literal D A) hB
  exact cdxUltra25_round1_of_wide_direct_caps probe hClear D.B caps

/-- Only inputs with an actual initial coincidence need the shell and meridian
provider. Its two outputs refer to the identical chosen body. -/
def CdxAstra25SelectedR2BMeridians : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
        CdxUltra25BSelectedCaseA sep →
          ¬ Function.Injective (fun p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
            (s2bInitCap sep p.1).disc.core p.2) →
          ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G) (D : CdxUltra25SelectedWideBodyData Sel),
            Nonempty (R2BSub25ChildAShellSpecV2 D.Body) ∧
            ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)

/-- Frozen round handoff using one R2B-certified body per selected input
whose initial family has a coincidence. -/
theorem cdxAstra25_sub2V3_of_inner_candidate_r2b_meridians
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hInner : CdxUltra25BInnerCandidateFactory)
    (hChildren : CdxAstra25SelectedR2BMeridians) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  apply cdxUltra25B_sub2V3_of_post_separation_choice h24
    (cdxUltra25B_postSeparation_caseA_of_inner_candidate hInner)
  intro η M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep hCase
  by_cases hinj : Function.Injective (fun p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
      (s2bInitCap sep p.1).disc.core p.2)
  · exact cdxUltra25_round1_of_initial_joint_inj hFull probe hClear hinj
  · obtain ⟨G,Sel,D,⟨Spec⟩,hB⟩ := hChildren η Qv hLift hFull outCaps probe hε hεA S1 hClear sep hCase hinj
    exact cdxAstra25_round1_of_r2bV2_and_direct_meridians hFull probe hε hεA hClear.1 D Spec hB

#print axioms CdxAstra25SelectedR2BMeridians
#print axioms cdxAstra25_sub2V3_of_inner_candidate_r2b_meridians
#print axioms cdxAstra25_wideChildA_of_literal
#print axioms cdxAstra25_round1_of_r2bV2_and_direct_meridians
#print axioms cdxAstra25_oppositeTransition
#print axioms cdxAstra25_exists_wideBody_with_r2b_entries
end Poincare4DModern.Core
