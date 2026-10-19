import ActualFiniteEndPasting
import AllStrataAdjunction

/-! Codex assistance for DS079: actual compiled CP1/CP2 producers.
This new guidance source does not edit the running DeepSeek worktree.
The definitions retain the original W, A, complete cells and attaching face. -/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.EndAdjunctionStarter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeRegionContainment ActualFiniteEndPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

abbrev EIdx := EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)
abbrev endCells (_A : JointRoundings F c η) :=
  (i : EIdx (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) × cellSpace F c (.inr i)

instance endCells_compact : CompactSpace (endCells A) := by
  let := endIndexFintype (F:=F) (c:=c)
  infer_instance

def endCellMap (q : endCells A) : CappedCylinder (U:Set P) := A.cut.cellMap (.inr q.1) q.2

abbrev endLower := {x : CappedCylinder (U:Set P) | interiorBaseline A x≤c-A.b/4}
abbrev endFace := {q : endCells A // onFace F c (.inr q.1) q.2}
abbrev endInclusion : endFace A→endCells A := Subtype.val

theorem endCellMap_mem_endCell (q : endCells A) : endCellMap A q∈endCell A q.1 := by
  rcases q with ⟨i,z⟩
  rcases i with p|p
  · exact ⟨z,rfl⟩
  · exact ⟨z,rfl⟩

theorem endCellMap_face_iff (q : endCells A) :
    endCellMap A q∈endLower A ↔ onFace F c (.inr q.1) q.2 := by
  have hregion := endCell_subset_region A q.1 (endCellMap_mem_endCell A q)
  change interiorBaseline A (endCellMap A q)≤c-A.b/4 ↔ _
  rw [interiorBaseline_on_region A q.1 _ hregion]
  have h := A.cut.cellMap_lower_iff (.inr q.1) q.2
  simpa only [A.cut_eq,endCellMap] using h

def endAttaching (q : endFace A) : endLower A :=
  ⟨endCellMap A q.val,(endCellMap_face_iff A q.val).mpr q.property⟩

abbrev endAdjunction := AdjunctionSpace (endInclusion A) (endAttaching A)
abbrev endLowerCopy := adjunctionLower (i:=endInclusion A) (endAttaching A)
abbrev endCellCopy := adjunctionCell (endInclusion A) (endAttaching A)

theorem continuous_endCellMap : Continuous (endCellMap A) :=
  continuous_sigma (fun i => (A.cut.cellMap_embedding (.inr i)).continuous)

theorem endCellMap_injective : Injective (endCellMap A) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  change A.cut.cellMap (.inr i) p=A.cut.cellMap (.inr j) q at h
  by_cases hij : i=j
  · subst j
    exact congrArg (Sigma.mk i) ((A.cut.cellMap_embedding (.inr i)).injective h)
  · have hi : (Sum.inr i : Index F c)≠.inr j := fun he => hij (Sum.inr.inj he)
    exact False.elim ((disjoint_left.mp (oldMaps_separated F c hi))
      (A.cut.cellMap_mem_old (.inr i) p) (h.symm ▸ A.cut.cellMap_mem_old (.inr j) q))

theorem range_endCellMap : range (endCellMap A)=⋃i, endCell A i := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    exact mem_iUnion.mpr ⟨q.1,endCellMap_mem_endCell A q⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rcases i with p|p
    · obtain ⟨q,rfl⟩ := hi
      exact ⟨⟨.inl p,q⟩,rfl⟩
    · obtain ⟨q,rfl⟩ := hi
      exact ⟨⟨.inr p,q⟩,rfl⟩

end Poincare4D.EndAdjunctionStarter
