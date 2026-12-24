import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_StageOneLanding4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BaseSurfacePath4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Paths from selected cap crossings to the assigned transverse surfaces.
The paths pass through the receiving Stage 1 and have positive clearance
from the separated old caps and the protected Stage 3 sheets. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1} {ρ_B : Qv.Q.S.κ → ℝ}

private theorem partner_stage_clear_room
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ∃ d > (0 : ℝ), Disjoint (Metric.thickening d
      (Set.range (G.C y).disc.core ∪ (S1.T y.1).stage.toThickened.thickening))
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) := by
  let A (m : Qv.Q.S.κ) := Set.range (sep.M_A1 m).disc.core
  let B (m : Qv.Q.S.κ) := Set.range (sep.M_B1 m).disc.core
  let W := stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, A m ∪ B m
  have hW : IsClosed W := by
    dsimp only [W]
    rw [Set.iUnion_union_distrib]
    exact Qv.Q.S.isClosed_obstacleW.union
      ((((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed).union
        (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed))
  have hcap : Disjoint (Set.range (G.C y).disc.core) W :=
    Disjoint.union_right ((G.C y).disc.disjoint_K.mono_left (G.C y).disc.range_core_subset)
      (disjoint_iUnion_right.mpr (cdxAstra25_mustSeparate_cleared (G := G) y))
  have hstage : Disjoint (S1.T y.1).stage.toThickened.thickening W := by
    refine Disjoint.union_right (S1.T y.1).stage.toThickened.disjoint_K (disjoint_iUnion_right.mpr ?_)
    intro m
    rw [S1.stage1_thickening_eq]
    refine Disjoint.union_left (sep.hM1_clear_retBase m y.1) (disjoint_iUnion_left.mpr fun j => ?_)
    exact (sep.hM1_clear_stage1Tor m y.1 j).mono_right fun _ h => h.imp_right Or.inr
  obtain ⟨d,hd,hsub⟩ := ((isCompact_range (G.C y).disc.core.continuous).union
    (S1.T y.1).stage.toThickened.isCompact_thickening).exists_thickening_subset_open hW.isOpen_compl
    (fun _ hx => disjoint_left.mp (hcap.union_left hstage) hx)
  exact ⟨d,hd,disjoint_left.mpr fun _ hx => hsub hx⟩

private theorem core_join_stage1
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    (S1.t k).torusMap j '' modelPuncturedTorusCore ∪
      (Qv.Q.S.whitney k).core '' {u : ClosedD2 | ∀ i, (S1.δ k).1 i ≤ ‖u.1 - (S1.C k).u i‖} ⊆
      (S1.T k).stage.toThickened.thickening := by
  rw [S1.stage1_thickening_eq]
  rintro _ (⟨_,⟨q,hq,rfl⟩,rfl⟩ | ⟨u,hu,rfl⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨j,_,⟨(q,⟨0,mem_closedBall_self zero_le_one⟩),⟨hq,trivial⟩,rfl⟩,rfl⟩)
  · let p : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
    exact Or.inl ⟨_,⟨p,hu,rfl⟩,S1.B.swarmF_core_eq S1.ρ k u⟩

/-- One donor is assigned to each selected physical crossing. From that crossing
a path follows the partner cap and the receiving stage to its own transverse
Whitney intersection. An ambient neighborhood of the full route clears both
old cap-core families and the protected Stage 3 obstacle. -/
theorem cdxAstra25_pushdown_paths_to_reserved_donors
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1) (cutoff : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cutoff k) :
    ∃ (α ρ : S2BPuncIdx Sel → ℝ) (ha : ∀ p, |α p| ≤ 1/16)
      (hw : ∀ p, 0 < ρ p) (hw' : ∀ p, ρ p ≤ 1/32)
      (T : ∀ p, SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel p)
        false (α p) (ρ p) (ha p) (hw p) (hw' p)),
      (∀ p, 0 < α p ∧ α p ≤ cutoff (cdxAstra25_partnerBase Sel p) ∧ α p ≤ 1/200 ∧ ρ p ≤ α p/8) ∧
      Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      (∀ p (x : SwarmV5.SwarmStage1ParPunctureIdx S1),
        let bds := S1.parTorus_bounds x.1 x.2.1 x.2.2
        Disjoint ((T p).torusMap '' swarmFullThickTorus4D)
          ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
            (S1.parTorusSgn x.1 x.2.1 x.2.2) bds.1 bds.2.1 bds.2.2).torusMap ''
            swarmFullThickTorus4D)) ∧
      ∀ p, let y := (Sel.partner p.1 p.2).1
        let k := y.1
        let e := (T p).torusMap (torusChordMap 0)
        ∃ (z : ClosedD2) (γ : Path ((G.C p.1).disc.core p.2.1) e),
          (Qv.Q.S.whitney k).core z = e ∧
          (∀ i, (S1.δ k).1 i < ‖z.1 - (S1.C k).u i‖) ∧
          IsManifoldTransverseAt 4 (fun q : Euc 2 => (T p).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
            (discCoreMap4D (Qv.Q.S.whitney k)) 0 z.1 ∧
          Set.range γ ⊆ Set.range (G.C y).disc.core ∪ (S1.T k).stage.toThickened.thickening ∧
          ∃ d > (0 : ℝ), Disjoint (Metric.thickening d (Set.range γ))
            (stage3WhitneyObstacle P Qv.Q.S.F' ∪
              ⋃ m, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) := by
  obtain ⟨α,ρ,ha,hw,hw',T,hbound,hpw,hlf,hHits,_,_,hFresh⟩ :=
    cdxAstra25_transfer_copies_at_partner_bases Sel hFull hClear cutoff hcut
  refine ⟨α,ρ,ha,hw,hw',T,hbound,hpw,hlf,hFresh,?_⟩
  intro p y k e
  obtain ⟨z,_,hz,hret,_,htr⟩ := hHits p
  obtain ⟨a,b,ha0,hab,hac,_,_,hbs,_,hb1⟩ := cdxAstra25_pushdown_path_to_stage1_core Plan p
  let C := Set.range (G.C y).disc.core ∪ (S1.T k).stage.toThickened.thickening
  have h₁ : JoinedIn C ((G.C p.1).disc.core p.2.1) (b 0) :=
    ⟨⟨a,ha0,hab⟩,fun s => Or.inl (hac ⟨s,rfl⟩)⟩
  have h₂ : JoinedIn C (b 0) (b 1) := ⟨⟨b,rfl,rfl⟩,fun s => Or.inr (hbs ⟨s,rfl⟩)⟩
  have h₃ := cdxAstra25_torus_core_join_retained_Whitney S1 k
    (s2bParBranchTorusIdx y).2.1 hb1 z (fun i => (hret i).le)
  have hfinal : JoinedIn C (b 1) e := by
    change JoinedIn C (b 1) ((T p).torusMap (torusChordMap 0))
    rw [← hz]
    exact h₃.mono ((core_join_stage1 (S1 := S1) k _).trans subset_union_right)
  obtain ⟨γ,hγ⟩ := (h₁.trans h₂).trans hfinal
  have hsub : Set.range γ ⊆ C := by rintro _ ⟨s,rfl⟩; exact hγ s
  obtain ⟨d,hd,hroom⟩ := partner_stage_clear_room (G := G) y
  exact ⟨z,γ,hz,hret,htr,hsub,d,hd,hroom.mono_left (Metric.thickening_subset_of_subset _ hsub)⟩

#print axioms cdxAstra25_pushdown_paths_to_reserved_donors
end Poincare4DModern.Core
