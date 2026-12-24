import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_30_LiteralWideBody4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The literal wide-body conversion now exports its puncture-coordinate
identification and both attaching maps as well as its carrier equality.
This strengthens the earlier literal conversion in the precise way required
to use geometric top-cap data at the actual selected Body indices. -/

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

theorem cdxUltra25_literal_branch_of_wide_metadata
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hOuterExt : ∀ p : S2BPuncIdx Sel,
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1))
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyDataGen η_body GN x) :
    ∃ E : Extra05ESub25BodyBranch G x, E.bodyEnv = B.bodyEnv ∧
      ∃ f : Fin E.genus ≃ Fin B.g,
        ∀ j : Fin E.genus,
          E.bA j = B.bA (f j) ∧ E.bB j = B.bB (f j) ∧
          E.target j = (Sel.partner x (B.puncEquiv (f j))).1 := by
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
    refine ⟨.embedded E,hRange.symm, finCongr hg.symm, ?_⟩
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
    exact ⟨.punctured E,B.hBody_eq.symm, Equiv.refl _, fun _ => ⟨rfl,rfl,rfl⟩⟩

theorem cdxUltra25_literal_body_of_wide_metadata
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hOuterExt : ∀ p : S2BPuncIdx Sel,
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1))
    (B : CdxUltra25WideBodyDataGen η_body GN) :
    ∃ Body : Extra05ESub25BodyData G,
      (∀ x, (Body.branch x).bodyEnv = (B.branch x).bodyEnv) ∧
      ∃ f : ∀ x, Fin (Body.branch x).genus ≃ Fin (B.branch x).g,
        ∀ x (j : Fin (Body.branch x).genus),
          (Body.branch x).bA j = (B.branch x).bA (f x j) ∧
          (Body.branch x).bB j = (B.branch x).bB (f x j) ∧
          (Body.branch x).target j =
            (Sel.partner x ((B.branch x).puncEquiv (f x j))).1 := by
  classical
  have hEx (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    cdxUltra25_literal_branch_of_wide_metadata hA hOuterExt (B.branch x)
  choose branch hEnv f hF using hEx
  let Body : Extra05ESub25BodyData G :=
    { branch := branch
      bodies_pw := fun x y hne => by
        change Disjoint (branch x).bodyEnv (branch y).bodyEnv
        rw [hEnv x,hEnv y]
        exact B.hBody_pw hne }
  exact ⟨Body,hEnv,f,hF⟩

#print axioms cdxUltra25_literal_branch_of_wide_metadata
#print axioms cdxUltra25_literal_body_of_wide_metadata
end Poincare4DModern.Core
