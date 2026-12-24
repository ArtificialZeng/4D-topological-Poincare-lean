import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Clearance of a selected crossing and its retained transverse donor from
the other sheets. The donor argument treats the boundary of each cap as
well as its open disk. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

section ThirdSheets
variable {Idx : Type} {Kobs : Set M} {b : Idx → FramedDiskBoundary M Kobs}
  {C₀ : ∀ x, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
  {Zopen : Set M} {Zcore : Idx → Set M}
  (G : Extra05EGenericCapFamily b C₀ orient Zopen Zcore)
  (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)

/-- Closed cores of all cap labels other than the two incident labels. -/
def cdxAstra25_thirdCores : Set M :=
  ⋃ x : {i : Idx // i ≠ p.1 ∧ i ≠ (Sel.partner p.1 p.2).1}, Set.range (G.C x.1).disc.core

/-- Local finiteness gives a closed smooth trace of third sheets. Uniqueness of
the two preimages at the selected crossing puts the crossing in its complement. -/
theorem cdxAstra25_thirdCores_geometry :
    IsClosed (cdxAstra25_thirdCores G Sel p) ∧ IsSmooth2DTrace (cdxAstra25_thirdCores G Sel p) ∧
    (G.C p.1).disc.core p.2.1 ∉ cdxAstra25_thirdCores G Sel p := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let I := {i : Idx // i ≠ p.1 ∧ i ≠ (Sel.partner p.1 p.2).1}
  let A (x : I) := Set.range (G.C x.1).disc.core
  have hlf : LocallyFinite A :=
    (G.lf.subset (fun x => (G.C x).disc.range_core_subset)).comp_injective Subtype.val_injective
  change IsClosed (⋃ i, A i) ∧ IsSmooth2DTrace (⋃ i, A i) ∧ _ ∉ ⋃ i, A i
  refine ⟨hlf.isClosed_iUnion (fun i => (isCompact_range (G.C i.1).disc.core.continuous).isClosed),?_,?_⟩
  · intro e he K hK hKe
    let fin := hlf.finite_nonempty_inter_compact hK
    obtain ⟨n,u,f,hf,hcover⟩ := (isSmooth2DTrace_biUnion_finset fin.toFinset
      (fun i _ => (G.C i.1).disc.isSmooth2DTrace_core)) e he K hK hKe
    refine ⟨n,u,f,hf,?_⟩
    rintro _ ⟨z,⟨hz,hzK⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hcover ⟨z,⟨mem_biUnion (fin.mem_toFinset.mpr ⟨z,hi,hzK⟩) hi,hzK⟩,rfl⟩
  · intro hb
    obtain ⟨i,w,hw⟩ := mem_iUnion.mp hb
    rcases Sel.partner_unique p.1 p.2 i.1 w ((Sel.partner_hit p.1 p.2).symm.trans hw.symm) with h | h
    · exact i.2.1 (congrArg Prod.fst h)
    · exact i.2.2 (congrArg Prod.fst h)
end ThirdSheets

variable [SecondCountableTopology M] {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift oc S1}
  (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))

private abbrev oldCarrier (S : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (i : SwarmV5.SwarmStage1ParPunctureIdx S) : Set M :=
  let h := S.parTorus_bounds i.1 i.2.1 i.2.2
  (SwarmV5.swarmLiftParTorus Qv hLift (S.parTorusLabel i.1 i.2.1 i.2.2)
    (S.parTorusSgn i.1 i.2.1 i.2.2) h.1 h.2.1 h.2.2).torusMap '' swarmFullThickTorus4D

private theorem oldBoundary (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (q : attachingRegion) : (s2bParBdry x).map q ∈ oldCarrier S1 (s2bParBranchTorusIdx x) := by
  rcases x with ⟨k,⟨j|j,hj⟩⟩ <;> let j' := j.cast (sep.hG_eq k)
  all_goals
    cases hk : S1.kind k j' with
    | localFill => exact False.elim (by
        change S1.isParTorus k j' at hj
        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk] at hj)
    | parallelTorus l sgn α ρ ha hr hr' hA hB =>
      obtain ⟨hl,hs,hα,hρ⟩ := S1.parTorus_eq_of_kind k j' hk hj
      subst l; subst sgn; subst α; subst ρ
      first
      | refine ⟨torusBasisAMap q,modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (torusBasis_mem_and_not_bdry.1 q).1,?_⟩
        exact ((SwarmV5.swarmLiftParTorus Qv hLift _ _ ha hr hr').basisA_eq q).trans (hA q).symm
      | refine ⟨torusBasisBMap q,modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (torusBasis_mem_and_not_bdry.2 q).1,?_⟩
        exact ((SwarmV5.swarmLiftParTorus Qv hLift _ _ ha hr hr').basisB_eq q).trans (hB q).symm

/-- The fresh chord center avoids every closed generic core. An interior
preimage would hit the retained stage-one thickening. A boundary preimage
would be in an old parallel torus carrier. -/
theorem cdxAstra25_retained_donor_avoids_caps {k : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    {ha : |α| ≤ 1/16} {hr : 0 < ρ} {hr' : ρ ≤ 1/32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv k sgn α ρ ha hr hr')
    (hret : T.torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ k)
    (hold : ∀ i : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let h := S1.parTorus_bounds i.1 i.2.1 i.2.2
      Disjoint (T.torusMap '' swarmFullThickTorus4D)
        ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel i.1 i.2.1 i.2.2)
          (S1.parTorusSgn i.1 i.2.1 i.2.2) h.1 h.2.1 h.2.2).torusMap '' swarmFullThickTorus4D))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    T.torusMap (torusChordMap 0) ∉ Set.range (G.C x).disc.core := by
  rintro ⟨w,he⟩
  by_cases hi : w.1 ∈ OpenD2
  · apply G.open_disj x w hi
    rw [he]
    refine Or.inl (Or.inl (mem_iUnion.mpr ⟨k,?_⟩))
    rw [S1.stage1_thickening_eq]
    exact Or.inl hret
  · have hn := mem_closedBall_zero_iff.mp w.2
    have hw : ‖w.1‖ = 1 := hn.antisymm (le_of_not_gt (fun h => hi (mem_ball_zero_iff.mpr h)))
    let q : attachingRegion := ⟨(w,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hw⟩
    have hb : (s2bParBdry x).map q = T.torusMap (torusChordMap 0) :=
      ((G.C x).disc.agrees_boundary q).symm.trans he
    have hz : torusChordMap 0 ∈ swarmFullThickTorus4D := by
      have h0 : euc2ProdToEuc4 ((0 : Euc 2),0) = 0 := euc2ProdToEuc4CLM.map_zero
      rw [← h0]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
    have ho := oldBoundary (sep := sep) x q
    rw [hb] at ho
    exact disjoint_left.mp (hold (s2bParBranchTorusIdx x)) ⟨_,hz,rfl⟩ ho

#print axioms cdxAstra25_thirdCores_geometry
#print axioms cdxAstra25_retained_donor_avoids_caps
end Poincare4DModern.Core
