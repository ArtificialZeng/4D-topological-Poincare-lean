import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_30_LiteralWideBody4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16_SelectedLongitudePullback4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GluedArmShellEnvelope4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Witness-preserving refinement of the compiled CdxUltra25_30 literal-body
adapter. Its proof uses the very same branch constructor and clearance
lemmas, with strengthened dependent output: the chosen ChildA boundary
and partner are retained. This is needed because mere carrier equality
does not identify a framed longitude or the parameterizing map.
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
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}

theorem cdx25p1_literal_branch_with_longitude
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hOuterExt : ∀ p : S2BPuncIdx Sel,
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1))
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyDataGen η_body GN x) :
    ∃ E : Extra05ESub25BodyBranch G x,
      E.bodyEnv = B.bodyEnv ∧ ∃ h : E.genus = B.g,
        ∀ j : Fin E.genus, E.bA j = B.bA (j.cast h) ∧
          E.target j = (Sel.partner x (B.puncEquiv (j.cast h))).1 := by
  classical
  let p (j : Fin B.g) : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
  have hρ (j : Fin B.g) : B.ρ_x ≤ (GN.glued (p j)).ρ_max := (B.hρx_le j).trans (GN.hρcap_le_max _)
  have hExt : Disjoint B.bodyEnv (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
    rw [B.hBody_eq]
    refine Disjoint.union_left B.hBase_clear_ext (disjoint_iUnion_left.mpr fun j => ?_)
    exact (Disjoint.union_left (GN.hKneck_disj_ext (p j)) (hOuterExt (p j))).mono_left
      (GN.hTorus_sub_neck_outer (p j) B.hρx0 (B.hρx_le j))
  by_cases hg : B.g = 0
  · have hempty : IsEmpty (Fin B.g) := ⟨fun j => Nat.not_lt_zero j.1 (hg ▸ j.2)⟩
    have hRange : B.bodyEnv = Set.range B.C'.disc.framing := by
      rw [B.hBody_eq]
      ext y
      constructor
      · rintro (⟨q,_,rfl⟩ | hy)
        · exact ⟨q,rfl⟩
        · obtain ⟨j,_⟩ := mem_iUnion.mp hy
          exact (hempty.false j).elim
      · rintro ⟨q,rfl⟩
        exact Or.inl ⟨q,fun j => (hempty.false j).elim,rfl⟩
    have hInj : Function.Injective B.C'.disc.framing := by
      intro q₁ q₂ h
      apply isEmbedding_handleToEuc4.injective
      exact B.hC_inj ⟨q₁,fun j => (hempty.false j).elim,rfl⟩
        ⟨q₂,fun j => (hempty.false j).elim,rfl⟩
        ((B.C'.disc.extMap_eq q₁).trans (h.trans (B.C'.disc.extMap_eq q₂).symm))
    have hSub : B.C'.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} ⊆
        B.C'.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2 ∧
          ∀ j : Fin B.g, (GN.glued (p j)).r ≤ ‖(q.1 : Euc 2)-((B.puncEquiv j).1 : Euc 2)‖} :=
      Set.image_mono (fun _ h => ⟨h,fun j => (hempty.false j).elim⟩)
    have hOpenBody : B.C'.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} ⊆ B.bodyEnv :=
      (Set.image_subset_range _ _).trans (hRange ▸ subset_rfl)
    have hObs : Disjoint (B.C'.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
        (v0Stage4Obs Qv) := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (B.hBody_clear_whitObs.mono_left hOpenBody) (disjoint_iUnion_right.mpr fun m => ?_))
        (B.hC_open_capBdy.mono_left hSub)) (disjoint_iUnion_right.mpr fun m => ?_)
      · by_cases hm : m = x.1
        · subst m; exact B.hBody_clear_ownCollar.mono_left hOpenBody
        · exact (B.hBody_clear_foreignCollar m hm).mono hOpenBody (Set.image_subset_range _ _)
      · have hNS : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆
            SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
          rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
          exact subset_union_left
        exact (B.hBody_clear_MA1_exact m).mono hOpenBody (hNS.trans subset_union_right)
    let E : Extra05ESub25EmbeddedBody G x := {
      C := B.C'
      hInj := hInj
      hSub_G := B.hSub_G
      hOpen_lower := B.hC_open_lower.mono_left hSub
      hOpen_obs := hObs
      hRange_clear_exact := fun m => hRange ▸ (B.hBody_clear_MA1_exact m).mono_right subset_union_right
      hRange_clear_MA1 := fun m => hRange ▸ (B.hBody_clear_MA1_exact m).mono_right subset_union_left
      hRange_clear_crescent := fun m => hRange ▸ B.hBody_clear_crescent.mono_right (fun _ h => mem_iUnion.mpr ⟨m,h⟩)
      hRange_clear_ext := hRange ▸ hExt }
    refine ⟨.embedded E,hRange.symm,hg.symm,?_⟩
    intro j
    exact Fin.elim0 j
  · have hArm (j : Fin B.g) :=
      cdxUltra25_glued_arm_shell_envelope W.old (p j) (GN.glued (p j))
        ((GN.hRcap (p j)).2.le.trans (W.old.hRΨ (p j)).2)
        (cdxUltra25_widePlanTEnd_center_eq_old W.old (p j) _ (hA (p j))) (GN.hBox_base_open (p j))
    have hSsmall (j : Fin B.g) :
        HasControlDiameter r η
          (cdxUltra25_widePlanTEnd W.old (p j) (GN.glued (p j)).sgnV1 '' swarmFullThickTorus4D) :=
      (W.regular (p j) (GN.glued (p j)).sgnV1).2.2.2.2.1.mono
        (Set.image_mono swarmFullThickTorus4D_subset_openDom)
    let E : Extra05ESub25PuncturedBody G x := {
      C := B.C'
      hSub_G := B.hSub_G
      g := B.g
      hg := Nat.one_le_iff_ne_zero.mpr hg
      u := fun j => (B.puncEquiv j).1.1
      δ := fun j => (GN.glued (p j)).r
      hδ0 := fun j => (GN.glued (p j)).hr_pos
      hu_in := B.hu_in
      hu_disj := B.hu_disj
      hC_inj := B.hC_inj
      torusMap := fun j => (GN.glued (p j)).torusMap B.ρ_x
      torusOpenDom := fun j => (GN.glued (p j)).torusOpenDom B.ρ_x
      htor_open := fun j => (GN.glued (p j)).htor_open B.hρx0 (hρ j)
      htor_cd := fun j => (GN.glued (p j)).htor_cd B.hρx0 (hρ j)
      htor_bij := fun j => (GN.glued (p j)).htor_bij B.hρx0 (hρ j)
      htor_dom := fun j => (GN.glued (p j)).htor_dom B.hρx0 (hρ j)
      htor_inj := fun j => (GN.glued (p j)).htor_inj B.hρx0 (hρ j)
      htor_pw := B.htor_pw
      htor_K := B.htor_K
      seamParam := fun j => (GN.glued (p j)).seamParam
      hseam_glue := B.hseam_glue
      hbase_inter_torus := B.hbase_inter_torus
      hseam_open := B.hseam_open
      bA := B.bA
      bB := B.bB
      hbA_eq := B.hbA_eq
      hbB_eq := B.hbB_eq
      hC_punc_lower := B.hC_open_lower
      htor_lower := B.htor_lower
      target := fun j => (Sel.partner x (B.puncEquiv j)).1
      T_arm := fun j => Set.range (G.C (Sel.partner x (B.puncEquiv j)).1).disc.framing
      S_shell := fun j => cdxUltra25_widePlanTEnd W.old (p j) (GN.glued (p j)).sgnV1 '' swarmFullThickTorus4D
      hT_sub := fun _ => subset_rfl
      hS_small := hSsmall
      hCT := fun j => (hArm j).2.1
      hTS := fun j => (hArm j).2.2.1
      htor_sub_armShell := fun j => (hArm j).2.2.2 _ B.hρx0 (hρ j)
      hBody_clear_exact := fun m => B.hBody_eq ▸ (B.hBody_clear_MA1_exact m).mono_right subset_union_right
      hBody_clear_MA1 := fun m => B.hBody_eq ▸ (B.hBody_clear_MA1_exact m).mono_right subset_union_left
      hBody_clear_crescent := fun m => B.hBody_eq ▸ B.hBody_clear_crescent.mono_right (fun _ h => mem_iUnion.mpr ⟨m,h⟩)
      hBody_clear_ext := B.hBody_eq ▸ hExt
      hOpenBody_clear_bB := fun m => B.hOpenBody_clear_bB.mono_right (fun _ h => mem_iUnion.mpr ⟨m,h⟩) }
    refine ⟨.punctured E,B.hBody_eq.symm,rfl,?_⟩
    intro j
    exact ⟨rfl,rfl⟩


/-- Retain the actual chosen global Body, its closed union, exact
puncture labels and exact longitude maps on the same witness. -/
theorem cdx25p1_literal_body_with_longitude
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hOuterExt : ∀ p : S2BPuncIdx Sel,
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1))
    (B : CdxUltra25WideBodyDataGen η_body GN) :
    ∃ Body : Extra05ESub25BodyData G,
      IsClosed (⋃ x, (Body.branch x).bodyEnv) ∧
      ∀ x, (Body.branch x).bodyEnv = (B.branch x).bodyEnv ∧
        ∃ h : (Body.branch x).genus = (B.branch x).g,
        ∀ j : Fin (Body.branch x).genus,
          (Body.branch x).bA j = (B.branch x).bA (j.cast h) ∧
          (Body.branch x).target j = (Sel.partner x ((B.branch x).puncEquiv (j.cast h))).1 := by
  classical
  choose branch hEnv hMatch using fun x => cdx25p1_literal_branch_with_longitude hA hOuterExt (B.branch x)
  let Body : Extra05ESub25BodyData G := {
    branch := branch
    bodies_pw := by
      intro x y hne
      rw [hEnv x,hEnv y]
      exact B.hBody_pw hne }
  refine ⟨Body,?_,fun x => ⟨hEnv x,hMatch x⟩⟩
  change IsClosed (⋃ x, (branch x).bodyEnv)
  have heq : (⋃ x, (branch x).bodyEnv) = ⋃ x, (B.branch x).bodyEnv :=
    congrArg (fun f : _ → Set M => ⋃ x, f x) (funext hEnv)
  rw [heq]
  exact B.hBody_union_cl

/-- The actual glued, normally thinned, selected longitude is in the
opposite Round-1 cap under the two tight angular bounds furnished by
the raw collar-hit builder. -/
theorem cdx25p1_wide_body_longitude_sub_Mopp
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hτ : ∀ p, |W.old.τ_star p| ≤ 1 / 32)
    (hs : ∀ p, |W.old.s_star p| ≤ 1 / 64)
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyDataGen η_body GN x)
    (j : Fin B.g) :
    let y := (Sel.partner x (B.puncEquiv j)).1
    Set.range (B.bA j).map ⊆
      Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight).disc.framing := by
  dsimp only
  rintro _ ⟨q,rfl⟩
  let p : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
  rw [B.hbA_eq j q, (GN.glued p).hbasisA_eq B.hρx0 ((B.hρx_le j).trans (GN.hρcap_le_max p)) q]
  exact (cdx25p1_selected_bumped_longitude_sub_Mopp W.old p (hA p) (hτ p) (hs p)
    (GN.glued p).sgnV1 q).2

/-- Produce the literal frozen Body data with precisely its concrete
ChildA boundary containment and global closedness, without selecting
an unrelated carrier-equal Body. -/
theorem cdx25p1_literal_wide_body_with_BA_containment
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hOuterExt : ∀ p : S2BPuncIdx Sel,
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1))
    (hτ : ∀ p, |W.old.τ_star p| ≤ 1 / 32)
    (hs : ∀ p, |W.old.s_star p| ≤ 1 / 64)
    (B : CdxUltra25WideBodyDataGen η_body GN) :
    ∃ Body : Extra05ESub25BodyData G,
      IsClosed (⋃ x, (Body.branch x).bodyEnv) ∧
      ∀ x j, let y := (Body.branch x).target j
        Set.range ((Body.branch x).bA j).map ⊆
          Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight).disc.framing := by
  obtain ⟨Body,hClosed,hMatch⟩ := cdx25p1_literal_body_with_longitude hA hOuterExt B
  refine ⟨Body,hClosed,?_⟩
  intro x j
  obtain ⟨_,h,hj⟩ := hMatch x
  dsimp only
  rw [(hj j).1,(hj j).2]
  exact cdx25p1_wide_body_longitude_sub_Mopp hA hτ hs (B.branch x) (j.cast h)

/-- A certified literal OutCor body on the same selected wide witness.
No new cap construction enters this theorem. The injective neighborhoods
are the actual Voronoi neighborhoods, and the U_mer fields are supplied
by compactness and the stronger Stage-1 control radius. The source
puncture labels and longitude equality are retained in the output. -/
theorem cdx25p1_literal_wide_body_with_outCorCert
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hOuterExt : ∀ p : S2BPuncIdx Sel,
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1))
    (hτ : ∀ p, |W.old.τ_star p| ≤ 1 / 32)
    (hs : ∀ p, |W.old.s_star p| ≤ 1 / 64)
    (B : CdxUltra25WideBodyDataGen η_body GN) :
    ∃ Body : Extra05ESub25BodyData G,
      Nonempty (Sub25SealOutCorBodyCert Body) ∧
      ∀ x, (Body.branch x).bodyEnv = (B.branch x).bodyEnv ∧
        ∃ h : (Body.branch x).genus = (B.branch x).g,
        ∀ j : Fin (Body.branch x).genus,
          (Body.branch x).bA j = (B.branch x).bA (j.cast h) ∧
          (Body.branch x).target j = (Sel.partner x ((B.branch x).puncEquiv (j.cast h))).1 := by
  classical
  obtain ⟨Body,hClosed,hMatch⟩ := cdx25p1_literal_body_with_longitude hA hOuterExt B
  have hSmall (l : Qv.Q.S.κ) : HasControlDiameter r η (S1.T l).stage.toThickened.thickening :=
    fun a ha b hb => (S1.stage1_small_capSep l a ha b hb).trans_le
      ((stage4CapSepRadius_le_target_A3 η _).trans (stage4TargetRadius_lt_etaFill_A3 η _).le)
  have hU (l : Qv.Q.S.κ) :=
    s2b_exists_open_nhd_controlDiam P.continuous_r (S1.T l).stage.toThickened.isCompact_thickening (hSmall l)
  choose U hUo hUsub hUsmall using hU
  let t (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :=
    s2bParBranchTorusIdx ((Body.branch x).target j)
  refine ⟨Body,⟨{
    hBody_union_cl := hClosed
    hBA_sub_Mopp := ?_
    V_inj := V.V_inj
    hVinj_open := V.hVinj_open
    hMod_Vinj := V.hMod_Vinj
    hVinj_dom := V.hVinj_dom
    hVinj_inj := V.hVinj_inj
    U_mer := fun x j => U (t x j).1
    hUmer_open := fun x j => hUo (t x j).1
    hUmer_small := fun x j => hUsmall (t x j).1
    hUmer_stage1 := fun x j => hUsub (t x j).1
  }⟩,hMatch⟩
  intro x j
  obtain ⟨_,h,hj⟩ := hMatch x
  dsimp only
  rw [(hj j).1,(hj j).2]
  exact cdx25p1_wide_body_longitude_sub_Mopp hA hτ hs (B.branch x) (j.cast h)

#print axioms cdx25p1_literal_branch_with_longitude
#print axioms cdx25p1_literal_body_with_longitude
#print axioms cdx25p1_wide_body_longitude_sub_Mopp
#print axioms cdx25p1_literal_wide_body_with_BA_containment
#print axioms cdx25p1_literal_wide_body_with_outCorCert
end Poincare4DModern.Core
