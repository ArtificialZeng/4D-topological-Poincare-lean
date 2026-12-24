import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_29_ReservedOriginalBody4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_45_WideDirectRound1Closure4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact same-body adapter from the selected literal ChildA/ChildB
packages to the direct wide V3 assembler. The transport uses the
dependent attaching-map equalities, not carrier equality alone. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

theorem cdx25p1_localFillGrope_sub_ext
    (k : Qv.Q.S.κ) :
    s2bLocalFillGropeUnion S1 ⊆ SwarmV5Close.v5cStage1ExtObstacle S1 k := by
  rintro z hz
  obtain ⟨⟨l,j⟩,hj⟩ := mem_iUnion.mp hz
  unfold SwarmV5Close.v5cStage1ExtObstacle
  apply Or.inl
  apply Or.inr
  apply mem_iUnion.mpr
  refine ⟨l,mem_iUnion.mpr ⟨j,?_⟩⟩
  cases hk : S1.kind l j with
  | parallelTorus => simp [hk] at hj
  | localFill _ fill _ _ _ _ _ _ =>
    rw [hk] at hj
    obtain ⟨_,⟨p,hp,rfl⟩,heq⟩ := (union_subset fill.hGA_sub fill.hGB_sub) hj
    exact ⟨_,⟨p,hp.1.le,rfl⟩,heq⟩

private def cdx25p1_cap_cast {K_obs : Set M} {b b' : FramedDiskBoundary M K_obs}
    (h : b = b') (C : SmoothCap4D b) : SmoothCap4D b' := h ▸ C

omit [SecondCountableTopology M] in
private theorem cdx25p1_cap_cast_facts {K_obs : Set M} {b b' : FramedDiskBoundary M K_obs}
    (h : b = b') (C : SmoothCap4D b) :
    (cdx25p1_cap_cast h C).disc.doublePoints = C.disc.doublePoints ∧
    (cdx25p1_cap_cast h C).disc.framing = C.disc.framing := by
  subst b'
  exact ⟨rfl,rfl⟩

private theorem cdx25p1_cap_cast_good
    {b b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (h : b = b') (C : SmoothCap4D b) (hC : CdxUltra25TopCapGood (sep := sep) C) :
    CdxUltra25TopCapGood (sep := sep) (cdx25p1_cap_cast h C) := by
  subst b'
  exact hC

theorem cdx25p1_literal_childA_good
    {Body : Extra05ESub25BodyData G} (A : Extra05ESub25ChildAData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :
    CdxUltra25TopCapGood (sep := sep) (A.CA x j) := by
  refine ⟨extra05E_sub25_childA_small η_fill ?_ (A.hSub_Mcap x j),
    A.hInner_clear_capBdy x j,A.hClear_neckSlab x j,A.hHit_inner x j,A.hHit_transv x j,A.hPair x j⟩
  split_ifs
  · exact sep.hMA1_small _
  · exact sep.validMB1.hSmall _

theorem cdx25p1_literal_childB_good
    {Body : Extra05ESub25BodyData G} (B : Extra05ESub25ChildBData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :
    CdxUltra25TopCapGood (sep := sep) (B.CB x j) :=
  ⟨extra05E_sub25_childB_small η_fill (B.hMer_small x j) (B.hCball_small x j)
      (sep.validMB1.hSmall (B.m_dual x j)) (B.hCM x j) (B.hSdual_sub x j)
      (B.hMerS x j) (B.hSub_merS x j),
    B.hInner_clear_capBdy x j,B.hClear_neckSlab x j,B.hHit_inner x j,B.hHit_transv x j,B.hPair x j⟩

/-- The direct wide-cap package consumes the exact original attaching
maps, control budgets, and actual stage-body avoidance of the two
literal child packages on the selected body. -/
def cdx25p1_wide_direct_caps_of_selected_children
    (D : CdxUltra25SelectedWideBodyData Sel)
    (A : Extra05ESub25ChildAData D.Body) (B : Extra05ESub25ChildBData D.Body) :
    CdxUltra25WideDirectCaps D.B := by
  let e (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (D.B.branch x).g) :=
    (D.f x).symm j
  have ha (x) (j : Fin (D.B.branch x).g) :
      (D.Body.branch x).bA (e x j) = (D.B.branch x).bA j := by
    simpa only [e, Equiv.apply_symm_apply] using (D.hSelected x (e x j)).1
  have hb (x) (j : Fin (D.B.branch x).g) :
      (D.Body.branch x).bB (e x j) = (D.B.branch x).bB j := by
    simpa only [e, Equiv.apply_symm_apply] using (D.hSelected x (e x j)).2.1
  let CA := fun x j => cdx25p1_cap_cast (ha x j) (A.CA x (e x j))
  let CB := fun x j => cdx25p1_cap_cast (hb x j) (B.CB x (e x j))
  have hAf (x) (j : Fin (D.B.branch x).g) := cdx25p1_cap_cast_facts (ha x j) (A.CA x (e x j))
  have hBf (x) (j : Fin (D.B.branch x).g) := cdx25p1_cap_cast_facts (hb x j) (B.CB x (e x j))
  refine {
    CA := CA
    CB := CB
    hFinA := fun x j => (hAf x j).1.symm ▸ A.hFin x (e x j)
    hFinB := fun x j => (hBf x j).1.symm ▸ B.hFin x (e x j)
    hGoodA := fun x j => cdx25p1_cap_cast_good (ha x j) (A.CA x (e x j))
      (cdx25p1_literal_childA_good A x (e x j))
    hGoodB := fun x j => cdx25p1_cap_cast_good (hb x j) (B.CB x (e x j))
      (cdx25p1_literal_childB_good B x (e x j))
    hOpenA_body := fun x j y => ?_
    hOpenB_body := fun x j y => ?_
    hOpenA_stage1 := fun x j l => ?_
    hOpenB_stage1 := fun x j l => ?_
    hOpenA_loc := fun x j => ?_
    hOpenB_loc := fun x j => ?_
    hOpenA_ownCol := fun x j => ?_
    hOpenB_ownCol := fun x j => ?_
    hOpenA_forCol := fun x j l hl => ?_
    hOpenB_forCol := fun x j l hl => ?_
  }
  · rw [(hAf x j).2,← D.hEnv y]
    exact A.hOpen_disj_body x (e x j) y
  · rw [(hBf x j).2,← D.hEnv y]
    exact B.hOpen_disj_body x (e x j) y
  · rw [(hAf x j).2]
    exact A.hOpen_disj_stage1 x (e x j) l
  · rw [(hBf x j).2]
    exact B.hOpen_disj_stage1 x (e x j) l
  · rw [(hAf x j).2]
    exact (A.hOpen_disj_ext x (e x j)).mono_right (cdx25p1_localFillGrope_sub_ext x.1)
  · rw [(hBf x j).2]
    exact (B.hOpen_disj_ext x (e x j)).mono_right (cdx25p1_localFillGrope_sub_ext x.1)
  · rw [(hAf x j).2]
    exact (A.hOpen_disj_ext x (e x j)).mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 x.1)
  · rw [(hBf x j).2]
    exact (B.hOpen_disj_ext x (e x j)).mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 x.1)
  · rw [(hAf x j).2]
    exact (A.hOpen_disj_ext x (e x j)).mono_right (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 hl.symm)
  · rw [(hBf x j).2]
    exact (B.hOpen_disj_ext x (e x j)).mono_right (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 hl.symm)

theorem cdx25p1_round1_of_selected_children
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (A : Extra05ESub25ChildAData D.Body) (B : Extra05ESub25ChildBData D.Body) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) :=
  cdxUltra25_round1_of_wide_direct_caps probe hClear D.B
    (cdx25p1_wide_direct_caps_of_selected_children D A B)

#print axioms cdx25p1_localFillGrope_sub_ext
#print axioms cdx25p1_literal_childA_good
#print axioms cdx25p1_literal_childB_good
#print axioms cdx25p1_wide_direct_caps_of_selected_children
#print axioms cdx25p1_round1_of_selected_children
end Poincare4DModern.Core
