import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_11_TwoWallOpenBase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_01_StaticObstacleSplit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-! Prop. 16.2 transverse-copy reserve with genuine positive normal
width. The inherited full-width attaching regions meet the original
cap-boundary walls; shrinking the normal domain, not the offset
parameter, removes both walls. This reserve is selected before the
separator and retains exact B-dual clearance for every legal subsequent
separator. It is not yet a glued Stage-2 body or a pair of child caps. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A compact punctured torus with a whole closed half-radius
normal disk at every base point. -/
def cdxUltra25B_halfNormalPuncturedModel : Set Euc4 :=
  (fun p : (BoundaryS1 × BoundaryS1) × Euc2 =>
    torusThickMap p.1.1.1 p.1.2.1 p.2) ''
    (torusPunctured2D ×ˢ closedBall (0 : Euc2) (1/2))

theorem cdxUltra25B_halfNormalPuncturedModel_compact :
    IsCompact cdxUltra25B_halfNormalPuncturedModel := by
  unfold cdxUltra25B_halfNormalPuncturedModel
  exact (v0_isCompact_torusPunctured2D.prod (isCompact_closedBall _ _)).image
    (s32c_torusThickMap_continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))

theorem cdxUltra25B_halfNormalPuncturedModel_sub :
    cdxUltra25B_halfNormalPuncturedModel ⊆ modelPuncturedTorus4D := by
  rintro _ ⟨⟨q,v⟩,⟨hq,hv⟩,rfl⟩
  exact ⟨(q,⟨v,mem_closedBall_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))⟩),⟨hq,trivial⟩,rfl⟩

theorem cdxUltra25B_halfNormal_avoids_both_walls {v : Euc2}
    (hv : ‖v‖ ≤ 1/2) :
    v 0 ≠ r2bVWall (v 1) ∧ v 0 ≠ -r2bVWall (v 1) := by
  have hv0 : |v 0| ≤ 1/2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hw := r2bVWall_lt_neg_705 (v 1)
  constructor <;> intro he
  · linarith [(abs_le.mp hv0).1]
  · linarith [(abs_le.mp hv0).2]

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

private theorem cdxUltra25B_halfNormal_sub_full :
    cdxUltra25B_halfNormalPuncturedModel ⊆ swarmFullThickTorus4D :=
  cdxUltra25B_halfNormalPuncturedModel_sub.trans
    modelPuncturedTorus4D_subset_swarmFullThickTorus4D

/-- A fresh lifted parallel torus restricted to the half-normal domain
clears the *full* original A and B attaching-region images. -/
theorem cdxUltra25B_lift_halfNormal_clear_fullCapBdy
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1/200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α/8)
    {hα : |α| ≤ 1/16} {hρ : ρ ≤ 1/32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ) :
    Disjoint (T.torusMap '' cdxUltra25B_halfNormalPuncturedModel) (v0AllCapBdy Qv) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_,⟨⟨θφ,v⟩,⟨_,hv⟩,rfl⟩,rfl⟩ hbad
  rw [T.torusMap_eq] at hbad
  have hn := mem_closedBall_zero_iff.mp hv
  have hb (i : Fin 2) : |v i| < 5/4 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hn).trans_lt (by norm_num)
  exact cdxUltra25_parTorus_off_fullCapBdy_of_both_walls Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hα0 hα200 hρ0 hρ8
    θφ.1 θφ.2 (hb 0) (hb 1) (cdxUltra25B_halfNormal_avoids_both_walls hn) hbad

/-- Prescribe a finite demand on each actual Stage-0 label before making
a separator. The returned half-normal copies are compact, regular,
mutually disjoint, clear both original boundary walls and crescents,
and clear the lifted Stage-1 model bands. Every subsequent legal
restoration, with any choices for its main B caps, preserves the exact
B-dual clearance of these same copies.

Clearance from the actual glued Stage-1 necks and from later generic
parallel cores is deliberately not asserted. -/
theorem cdxUltra25B_reserve_halfNormal_copies_before_separator
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (n : Qv.Q.S.κ → ℕ) (sgn : ∀ l, Fin (n l) → Bool) :
    ∃ (α ρ : ∀ l, Fin (n l) → ℝ) (hα : ∀ l i, |α l i| ≤ 1/16)
      (hρ0 : ∀ l i, 0 < ρ l i) (hρ : ∀ l i, ρ l i ≤ 1/32)
      (T : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l (sgn l i)
        (α l i) (ρ l i) (hα l i) (hρ0 l i) (hρ l i)),
      let C := fun l i => (T l i).torusMap '' cdxUltra25B_halfNormalPuncturedModel
      Pairwise (Disjoint on fun a : Σ l, Fin (n l) => C a.1 a.2) ∧
      (∀ l i, IsCompact (C l i) ∧
        InjOn (T l i).torusMap cdxUltra25B_halfNormalPuncturedModel ∧
        Disjoint (C l i) (v0AllCapBdy Qv) ∧
        Disjoint (C l i) (extra05E_crescentUnion Qv) ∧
        Disjoint (C l i) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
        HasControlDiameter r (stage4PieceRadius_A3 η) (C l i)) ∧
      (∀ l i (x : SwarmV5.SwarmStage1ParPunctureIdx S1),
        let b := S1.parTorus_bounds x.1 x.2.1 x.2.2
        Disjoint (C l i) ((SwarmV5.swarmLiftParTorus Qv hLift
          (S1.parTorusLabel x.1 x.2.1 x.2.2) (S1.parTorusSgn x.1 x.2.1 x.2.2)
          b.1 b.2.1 b.2.2).torusMap '' swarmFullThickTorus4D)) ∧
      ∀ {η_cap η_pre η_sep : ControlRadius} {oc : Sub24OutwardCapsGen η_cap η_pre Qv hLift}
        (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre η_sep Qv hLift oc S1) l i m,
        Disjoint (C l i) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  obtain ⟨α,w,hw,hBound,build⟩ := SwarmV5.swarm_twoRound_exists_fresh_parallel_tori_below_stage1
    S1 (fun x => ⟨(hClear.1 x).1,(hClear.1 x).2.1,(hClear.1 x).2.2.1⟩)
    n (fun _ => 1) (fun _ => one_pos)
  obtain ⟨ha,hρ,T,pw,stage,_⟩ := build sgn (fun l _ => w l) (fun l _ => hw l) (fun _ _ => le_rfl)
  have hSub (l : Qv.Q.S.κ) (i : Fin (n l)) :
      (T l i).torusMap '' cdxUltra25B_halfNormalPuncturedModel ⊆
        (T l i).torusMap '' swarmFullThickTorus4D :=
    image_mono cdxUltra25B_halfNormal_sub_full
  refine ⟨α,fun l _ => w l,ha,fun l _ => hw l,hρ,T,
    fun a b h => (pw h).mono (hSub a.1 a.2) (hSub b.1 b.2),?_,
    fun l i x => (stage l i x _ _ _).mono_left (hSub l i),?_⟩
  · intro l i
    obtain ⟨ha0,_,ha200,hw8⟩ := hBound l i
    have hT_eq : (T l i).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift l (sgn l i)
        (ha l i) (hw l) (hρ l i)).torusMap := funext (T l i).torusMap_eq
    have hCres : Disjoint ((T l i).torusMap '' swarmFullThickTorus4D)
        (extra05E_crescentUnion Qv) := by
      rw [hT_eq]
      exact cdx24_liftParTorus_disj_crescentUnion Qv hLift hFull l (sgn l i)
        (ha l i) (hw l) (hρ l i) ha0 ha200 hw8
    exact ⟨cdxUltra25B_halfNormalPuncturedModel_compact.image_of_continuousOn
        ((T l i).htor_cd.continuousOn.mono
          (cdxUltra25B_halfNormal_sub_full.trans (T l i).htor_dom_full)),
      (T l i).htor_inj_full.mono cdxUltra25B_halfNormal_sub_full,
      cdxUltra25B_lift_halfNormal_clear_fullCapBdy hFull ha0 ha200 (hw l) hw8 (T l i),
      hCres.mono_left (hSub l i), (T l i).disjoint_obstacle.mono_left (hSub l i),
      (T l i).small.mono (hSub l i)⟩
  · intro η_cap η_pre η_sep oc sep l i m
    obtain ⟨ha0,_,ha200,hw8⟩ := hBound l i
    apply Disjoint.mono_left (hSub l i)
    rw [show (T l i).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift l (sgn l i)
      (ha l i) (hw l) (hρ l i)).torusMap from funext (T l i).torusMap_eq]
    exact SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift m l
      (sep.M_B1 m) (sep.validMB1.hCollar m) (sgn l i) ha0 ha200 (hw l) hw8
      (sep.validMB1.hCoreDisjPar m l (sgn l i) ha0 ha200 (hw l) hw8).symm

end Actual

#print axioms cdxUltra25B_halfNormalPuncturedModel
#print axioms cdxUltra25B_halfNormalPuncturedModel_compact
#print axioms cdxUltra25B_halfNormalPuncturedModel_sub
#print axioms cdxUltra25B_halfNormal_avoids_both_walls
#print axioms cdxUltra25B_lift_halfNormal_clear_fullCapBdy
#print axioms cdxUltra25B_reserve_halfNormal_copies_before_separator

end Poincare4DModern.Core
