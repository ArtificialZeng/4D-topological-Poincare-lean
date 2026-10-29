import GraphPatchRelationCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPatchGluing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualDoublePointPlumbing ActualOriginalIsolatedMixedPlumbing
open ActualOriginalFiniteMixedPlumbing ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalAttachingCollar ActualOriginalOpenWindows ActualOriginalTubeWindows ActualOriginalOpenNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i} {H : SeparatedOriginalCollars D B}
  {L : WindowLocalizedResidualTubes D B H}

lemma cap_zero_physical (L : WindowLocalizedResidualTubes D B H) (z : capResidual J) :
    physical L (capZeroPoint L z)=cap z.val :=
  L.capRef.tube.zero z.val (L.capRef.tube.source_contains z.property)

lemma opposing_zero_physical (L : WindowLocalizedResidualTubes D B H) (z : opposingResidual J) :
    physical L (opposingZeroPoint L z)=g z.val :=
  L.opposingRef.tube.zero z.val (L.opposingRef.tube.source_contains z.property)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma left_axis_representative {f h : ℂ → X} {A Z : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedMixedPlumbing f h A Z x y q) (z : ℂ) (hz : z∈ball x P.plumbing.radius) :
    ∃ v : ActualOriginalOpenNeighborhood.openPolydisk P.plumbing.radius,v.val=(z-x,0) ∧
      P.plumbing.normalForm.chart.symm v.val=f z := by
  have hu : z-x∈ball (0:ℂ) P.plumbing.radius := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hz
  refine ⟨⟨(z-x,0),⟨hu,mem_ball_self P.plumbing.radius_pos⟩⟩,rfl,?_⟩
  change H0 P.plumbing.normalForm (z-x,0)=f z
  have heq : x+(z-x)=z := by abel
  simpa only [heq] using P.plumbing.left_eq (z-x) (ball_subset_closedBall hu)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma right_axis_representative {f h : ℂ → X} {A Z : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedMixedPlumbing f h A Z x y q) (z : ℂ) (hz : z∈ball y P.plumbing.radius) :
    ∃ v : ActualOriginalOpenNeighborhood.openPolydisk P.plumbing.radius,v.val=(0,z-y) ∧
      P.plumbing.normalForm.chart.symm v.val=h z := by
  have hu : z-y∈ball (0:ℂ) P.plumbing.radius := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hz
  refine ⟨⟨(0,z-y),⟨mem_ball_self P.plumbing.radius_pos,hu⟩⟩,rfl,?_⟩
  change H1 P.plumbing.normalForm (z-y,0)=h z
  have heq : y+(z-y)=z := by abel
  simpa only [heq] using P.plumbing.right_eq (z-y) (ball_subset_closedBall hu)

lemma original_foot_representative (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i) :
    ∀ i (z : ℂ),z∈ball (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius →
      ∃ v : ActualOriginalOpenNeighborhood.openPolydisk (cellRadius J i.1),
        v.val=(if i.2 then (0,z-(branchBundle D i (B i)).center) else (z-(branchBundle D i (B i)).center,0)) ∧
        cellInverse J i.1 v.val=(branchBundle D i (B i)).d z := by
  rintro ⟨(p|q|q),b⟩ z hz <;> cases b
  · exact left_axis_representative (J.mixed.localData p) z hz
  · exact right_axis_representative (J.mixed.localData p) z hz
  · exact left_axis_representative (J.capSelf.localData q).localData z hz
  · exact right_axis_representative (J.capSelf.localData q).localData z hz
  · exact left_axis_representative (J.opposingSelf.localData q).localData z hz
  · exact right_axis_representative (J.opposingSelf.localData q).localData z hz

lemma branch_cell_eq (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (i : BranchIndex cap g S C) :
    mixedCell (branchBundle D i (B i)).P=jointCells J.mixed J.capSelf J.opposingSelf i.1 := by
  rcases i with ⟨(p|q|q),b⟩ <;> cases b <;> rfl

lemma inner_cell_iff (L : WindowLocalizedResidualTubes D B H) (i : BranchIndex cap g S C)
    (p : InnerParameters L i) :
    innerMap L i p∈jointCells J.mixed J.capSelf J.opposingSelf i.1 ↔ (p.2.1:ℝ)≤0 := by
  have h := (L.inner i).collar.cell_iff p
  change innerMap L i p∈mixedCell (branchBundle D i (B i)).P ↔ (p.2.1:ℝ)≤0 at h
  simpa only [branch_cell_eq D B i] using h

lemma inner_frontier_iff (L : WindowLocalizedResidualTubes D B H) (i : BranchIndex cap g S C)
    (p : InnerParameters L i) :
    innerMap L i p∈frontier (jointCells J.mixed J.capSelf J.opposingSelf i.1) ↔ (p.2.1:ℝ)=0 := by
  have h := (L.inner i).collar.frontier_iff p
  change innerMap L i p∈frontier (mixedCell (branchBundle D i (B i)).P) ↔ (p.2.1:ℝ)=0 at h
  simpa only [branch_cell_eq D B i] using h

/-- The cell OPEN patch has STRICT t<0; at t=0 it is actual frontier. -/
lemma inner_interior_iff (L : WindowLocalizedResidualTubes D B H) (i : BranchIndex cap g S C)
    (p : InnerParameters L i) :
    innerMap L i p∈interior (jointCells J.mixed J.capSelf J.opposingSelf i.1) ↔ (p.2.1:ℝ)<0 := by
  rw [←self_sdiff_frontier (jointCells J.mixed J.capSelf J.opposingSelf i.1)]
  change (innerMap L i p∈jointCells J.mixed J.capSelf J.opposingSelf i.1 ∧
    innerMap L i p∉frontier (jointCells J.mixed J.capSelf J.opposingSelf i.1)) ↔ (p.2.1:ℝ)<0
  rw [inner_cell_iff L i p,inner_frontier_iff L i p]
  exact lt_iff_le_and_ne.symm

lemma inner_tube_representative (L : WindowLocalizedResidualTubes D B H) (i : BranchIndex cap g S C)
    (p : InnerParameters L i) : ∃ u : tubeSource L (branchIsCap i),
      tubeMap D (branchIsCap i) u.val=innerMap L i p := by
  have hIn := ((L.inner i).image_in (mem_univ p)).2
  change innerMap L i p∈tubeImage L (branchIsCap i) at hIn
  have hRange : innerMap L i p∈range (fun u : tubeSource L (branchIsCap i) => tubeMap D (branchIsCap i) u.val) :=
    (Set.ext_iff.mp (tube_patch_range L (branchIsCap i)) _).mpr hIn
  exact hRange

lemma inner_actual_graph (N : PhysicalOpenNeighborhood D B H L) (i : BranchIndex cap g S C)
    (p : InnerParameters L i) (ht : (p.2.1:ℝ)<0) :
    ∃ (u : tubeSource L (branchIsCap i)) (v : ActualOriginalOpenNeighborhood.openPolydisk (cellRadius J i.1)),
      tubeMap D (branchIsCap i) u.val=innerMap L i p ∧
      cellInverse J i.1 v.val=innerMap L i p ∧
      glueSetoid L (⟨Sum.inl (branchIsCap i),u⟩ : PatchPoint L) ⟨Sum.inr i.1,v⟩ := by
  obtain ⟨u,hu⟩ := inner_tube_representative L i p
  have hCell := (inner_interior_iff L i p).mpr ht
  have hRange : innerMap L i p∈range (fun v : ActualOriginalOpenNeighborhood.openPolydisk (cellRadius J i.1) => cellInverse J i.1 v.val) :=
    (Set.ext_iff.mp (cell_patch_range N i.1) _).mpr hCell
  obtain ⟨v,hv⟩ := hRange
  exact ⟨u,v,hu,hv,tube_cell_related N _ _ _ _ (hu.trans hv.symm)⟩

end Poincare4D.ActualOriginalPatchGluing
#print axioms Poincare4D.ActualOriginalPatchGluing.original_foot_representative
#print axioms Poincare4D.ActualOriginalPatchGluing.inner_actual_graph
