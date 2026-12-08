import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveChildB4D

/-! Controlled fillings of both child loops at the same actual puncture, in the
complement of the protected Whitney obstacle. Boundary normal sections may vary. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}


private theorem fill_budget (η : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η t ≤
      chainControlRadius (chainControlRadius (cdx25B_directIncomingRadius η) 5 (by omega)) 2 (by omega) t := by
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (chainControlRadius_one_lipschitz _ (by omega)),
    chainControlRadius_eq_div_of_one_lipschitz _ (chainControlRadius_one_lipschitz _ (by omega)),
    cdx25B_directIncomingRadius_eq]
  norm_num
  linarith [cdx25B_native_cap_weight η t,(extra05_r1CapRadius η).pos t]

/-- Small loops fill at the incoming child-cap scale while avoiding the
original boundaries, obstacle, and Stage-3 disk cores. -/
theorem cdxAstra25_stage3_native_loop_fill (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) :
    IsDeltaEtaOneConnected (fun v : {u : M // u ∉ stage3WhitneyObstacle P Qv.Q.S.F'} => r v.1)
      (stage4TwoRoundEta_v4 η_fill) (cdx25B_directIncomingRadius η_fill) := by
  have hp (t : HalfLine) := (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
    (fill_budget η_fill t)
  exact Qv.Q.S.one_connected_compl_cores_of_P
    (fun t => (hp t).trans (chainControlRadius_le_self _ (by omega) t))
    (fun t => (p1aPieceInputRadius_le_piece _ t).trans (hp t))
    (fill_budget η_fill)

private theorem fill_section (b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (w : C(BoundaryS1,ClosedD2))
    (hsize : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (Set.range b.map)) :
    ∃ f : C(ClosedD2,M),
      (∀ z : BoundaryS1, f (boundaryS1ToD2 z) = b.map ⟨(boundaryS1ToD2 z,w z),z.2⟩) ∧
      Disjoint (Set.range f) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (Set.range f) := by
  let Z := stage3WhitneyObstacle P Qv.Q.S.F'
  let q (z : BoundaryS1) : attachingRegion := ⟨(boundaryS1ToD2 z,w z),z.2⟩
  have hq : Continuous q := (continuous_boundaryS1ToD2.prodMk w.continuous).subtype_mk _
  let γ : C(BoundaryS1,{y : M // y ∉ Z}) :=
    ⟨fun z => ⟨b.map (q z),disjoint_left.mp b.disjoint_obstacle ⟨_,rfl⟩⟩,
      (b.isEmbedding.continuous.comp hq).subtype_mk _⟩
  have hγ : HasControlDiameter (fun y : {y : M // y ∉ Z} => r y.1)
      (stage4TwoRoundEta_v4 η_fill) (Set.range γ) := by
    rintro _ ⟨v,rfl⟩ _ ⟨v',rfl⟩
    exact hsize _ ⟨q v,rfl⟩ _ ⟨q v',rfl⟩
  obtain ⟨g,hg,hs⟩ := cdxAstra25_stage3_native_loop_fill Qv γ hγ
  let f : C(ClosedD2,M) := ⟨fun u => (g u).1,continuous_subtype_val.comp g.continuous⟩
  refine ⟨f,fun z => congrArg Subtype.val (hg z),disjoint_left.mpr ?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact (g u).2
  · rintro _ ⟨u,rfl⟩ _ ⟨u',rfl⟩
    exact hs _ ⟨u,rfl⟩ _ ⟨u',rfl⟩

/-- Both full attaching regions share the radius budget of their one torus
chart, including every normal fiber. -/
theorem cdxAstra25_wide_child_boundary_control
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g) :
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill)
      (Set.range ((B.branch x).bA j).map ∪ Set.range ((B.branch x).bB j).map) := by
  let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  have hs := (W.regular p (GN.glued p).sgnV1).2.2.2.2.1
  have hA : Set.range ((B.branch x).bA j).map ⊆ F '' swarmParTorusOpenDom := by
    rintro _ ⟨q,rfl⟩
    rw [(B.branch x).hbA_eq]
    change (GN.glued p).torusMap (B.branch x).ρ_x (torusBasisAMap q) ∈ _
    rw [(GN.glued p).hbasisA_eq (B.branch x).hρx0 (((B.branch x).hρx_le j).trans (GN.hρcap_le_max p))]
    exact ⟨_,s2b_fullThick_sub_openDom (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusBasis_mem_and_not_bdry.1 q).1),rfl⟩
  have hB : Set.range ((B.branch x).bB j).map ⊆ F '' swarmParTorusOpenDom := by
    rintro _ ⟨q,rfl⟩
    rw [(B.branch x).hbB_eq]
    change (GN.glued p).torusMap (B.branch x).ρ_x (torusBasisBMap q) ∈ _
    rw [(GN.glued p).hbasisB_eq (B.branch x).hρx0 (((B.branch x).hρx_le j).trans (GN.hρcap_le_max p))]
    exact ⟨_,s2b_fullThick_sub_openDom (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusBasis_mem_and_not_bdry.2 q).1),rfl⟩
  exact HasControlDiameter.mono (union_subset hA hB) hs

/-- An actual index fixes one handle of one wide body. Both child loops,
with arbitrary continuous boundary normal sections, bound controlled disks
disjoint from the whole Stage-3 Whitney obstacle. The B disk reaches a
strict interior point outside the entire regular torus chart. -/
theorem cdxAstra25_positive_pair_fill
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) (wA wB : C(BoundaryS1,ClosedD2)) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ fA fB : C(ClosedD2,M),
      (∀ z : BoundaryS1, fA (boundaryS1ToD2 z) =
        ((B.branch x).bA j).map ⟨(boundaryS1ToD2 z,wA z),z.2⟩) ∧
      (∀ z : BoundaryS1, fB (boundaryS1ToD2 z) =
        ((B.branch x).bB j).map ⟨(boundaryS1ToD2 z,wB z),z.2⟩) ∧
      Disjoint (Set.range fA) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      Disjoint (Set.range fB) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (Set.range fA) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (Set.range fB) ∧
      ∃ u : ClosedD2, ‖u.1‖ < 1 ∧ fB u ∉ F '' swarmParTorusOpenDom := by
  intro p F
  have hs := cdxAstra25_wide_child_boundary_control B x j
  obtain ⟨fA,ha,haZ,haS⟩ := fill_section ((B.branch x).bA j) wA (HasControlDiameter.mono subset_union_left hs)
  obtain ⟨fB,hb,hbZ,hbS⟩ := fill_section ((B.branch x).bB j) wB (HasControlDiameter.mono subset_union_right hs)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hexit⟩ := cdxAstra25_positive_childB_exit_clearance B x j
  exact ⟨fA,fB,ha,hb,haZ,hbZ,haS,hbS,hexit fB fun u hu =>
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hu⟩
    ⟨wB z,hb z⟩⟩

#print axioms cdxAstra25_stage3_native_loop_fill
#print axioms cdxAstra25_wide_child_boundary_control
#print axioms cdxAstra25_positive_pair_fill
end Poincare4DModern.Core
