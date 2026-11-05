import ColevelLowerRadius

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelLowerCollar
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ActualAllStrataCellFaceCollar
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

/-- Literal same-cell step; outside the open collar use identity. Only the
restriction to the genuine lower neighborhood will be claimed continuous. -/
def cellStep (T : CutFamily F c ε) (t : unitInterval) (q : T.cells) : T.adjunction :=
  if h : (1:ℝ)/2<cellRadius F c q.1 q.2 then
    T.cellCopy ⟨q.1,(actualCellCollarHomotopy F c q.1 (t,⟨q.2,h⟩)).val⟩
  else T.cellCopy q

/-- Local face fixation proves the actual quotient relation respected. -/
theorem cellStep_face (T : CutFamily F c ε) (t : unitInterval) (q : T.face) :
    cellStep T t q.val=T.lowerCopy (T.attaching q) := by
  have hq : (1:ℝ)/2<cellRadius F c q.val.1 q.val.2 := by
    rw [(onFace_iff_radius F c q.val.1 q.val.2).mp q.property]
    norm_num
  rw [cellStep,dite_eq_left hq,
    actualCellCollarHomotopy_face F c q.val.1 t ⟨q.val.2,hq⟩ q.property]
  exact adjunction_coherence T.inclusion T.attaching q

def adjunctionStep (T : CutFamily F c ε) (t : unitInterval) : T.adjunction→T.adjunction :=
  Quot.lift (Sum.elim (cellStep T t) T.lowerCopy) (by
    rintro x y ⟨q,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact cellStep_face T t q
    · exact (cellStep_face T t q).symm)

theorem adjunctionStep_lower (T : CutFamily F c ε) (t : unitInterval) (x : T.lowerSet) :
    adjunctionStep T t (T.lowerCopy x)=T.lowerCopy x := rfl

theorem adjunctionStep_cell (T : CutFamily F c ε) (t : unitInterval) (j : Index F c)
    (q : cellCollar F c j) :
    adjunctionStep T t (T.cellCopy ⟨j,q.val⟩)=
      T.cellCopy ⟨j,(actualCellCollarHomotopy F c j (t,q)).val⟩ := by
  change cellStep T t ⟨j,q.val⟩=_
  rw [cellStep,dite_eq_left q.property]

/-- Every trajectory stays in the same actual open radius neighborhood. -/
theorem adjunctionStep_mem (T : CutFamily F c ε) (t : unitInterval) (z : T.adjunction) :
    z∈lowerNeighborhood T → adjunctionStep T t z∈lowerNeighborhood T := by
  refine Quot.inductionOn z ?_
  rintro (q|x) hz
  · have hq : (1:ℝ)/2<cellRadius F c q.1 q.2 := hz
    change cellStep T t q∈lowerNeighborhood T
    rw [cellStep,dite_eq_left hq]
    exact (actualCellCollarHomotopy F c q.1 (t,⟨q.2,hq⟩)).property
  · exact lowerCopy_subset_neighborhood T ⟨x,rfl⟩

theorem adjunctionStep_zero (T : CutFamily F c ε) (z : T.adjunction) :
    adjunctionStep T 0 z=z := by
  refine Quot.inductionOn z ?_
  rintro (q|x)
  · change cellStep T 0 q=T.cellCopy q
    by_cases hq : (1:ℝ)/2<cellRadius F c q.1 q.2
    · rw [cellStep,dite_eq_left hq,actualCellCollarHomotopy_zero]
    · rw [cellStep,dite_eq_right hq]
  · rfl

/-- The endpoint enters the SAME original lower copy by actual adjunction
coherence, not by identifying the lower with a larger carrier. -/
theorem adjunctionStep_one_lower (T : CutFamily F c ε) (z : T.adjunction) :
    z∈lowerNeighborhood T → adjunctionStep T 1 z∈range T.lowerCopy := by
  refine Quot.inductionOn z ?_
  rintro (q|x) hz
  · have hq : (1:ℝ)/2<cellRadius F c q.1 q.2 := hz
    let y := actualCellCollarHomotopy F c q.1 (1,⟨q.2,hq⟩)
    have hy : onFace F c q.1 y.val := by
      apply (onFace_iff_radius F c q.1 y.val).mpr
      rw [show cellRadius F c q.1 y.val=(1-(1:unitInterval).val)*cellRadius F c q.1 q.2+(1:unitInterval).val
        from actualCellCollarHomotopy_radius F c q.1 1 ⟨q.2,hq⟩]
      norm_num
    let f : T.face := ⟨⟨q.1,y.val⟩,hy⟩
    refine ⟨T.attaching f,?_⟩
    change T.lowerCopy (T.attaching f)=cellStep T 1 q
    rw [cellStep,dite_eq_left hq]
    exact (adjunction_coherence T.inclusion T.attaching f).symm
  · exact ⟨x,rfl⟩

def lowerHomotopyFunction (T : CutFamily F c ε) :
    unitInterval × lowerNeighborhood T → lowerNeighborhood T :=
  fun p => ⟨adjunctionStep T p.1 p.2.val,adjunctionStep_mem T p.1 p.2.val p.2.property⟩

#print axioms adjunctionStep
#print axioms adjunctionStep_mem
#print axioms adjunctionStep_one_lower
end Poincare4D.ActualColevelLowerCollar
