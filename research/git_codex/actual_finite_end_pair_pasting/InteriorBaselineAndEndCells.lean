import NativeCapEnergy
import FiniteClosedRegionPairPasting

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical BigOperators

namespace Poincare4D.ActualFiniteEndPairPasting
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualNativeRegionContainment
open ActualThreeStratumJointPatch ActualJointGlobalRegularFamily

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

/-- The actual baseline with every interior correction retained. Removing the
end corrections does not discard interior critical points or assume them absent. -/
def interiorBaseline (x : CappedCylinder (U : Set P)) : ℝ :=
  let := indexFintype F c
  g x + ∑ i : Index F c, match i with
    | .inl p => correction A (.inl p) (x,0)
    | .inr _ => 0

@[instance_reducible] def endIndexFintype :
    Fintype (EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) := by
  let := indexFintype F c
  exact Fintype.ofInjective (Sum.inr : EndIndex (f₀:=f₀) (f₁:=f₁)
    (u:=u) (v:=v) (c:=c) → Index F c) Sum.inr_injective

/-- The entire original physical cut cell at each original end. -/
def endCell (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    Set (CappedCylinder (U : Set P)) :=
  match i with
  | .inl p => range (fun x : Cell (F.bottom.k p.val) (4-F.bottom.k p.val) =>
      bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
        (parameters (bottomCut A p) x))
  | .inr p => range (fun x : Cell (F.top.k p.val) (4-F.top.k p.val) =>
      topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
        (parameters (topCut A p) x))

def endAttachmentSource : Set (CappedCylinder (U : Set P)) :=
  {x | interiorBaseline A x ≤ c-A.b/4} ∪ ⋃ i, endCell A i

def endAttachmentTarget : Set (CappedCylinder (U : Set P)) :=
  {x | normalizedFamily A (x,0) ≤ 0}

def endLocalSource (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    Set (CappedCylinder (U : Set P)) :=
  (nativeEndRegion A i ∩ {x | g x ≤ c-A.b/4}) ∪ endCell A i

theorem endCell_subset_region
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    endCell A i ⊆ nativeEndRegion A i := by
  rcases i with p|p
  · exact whole_original_bottom_cell_subset_nativeRegion A p
  · exact whole_original_top_cell_subset_nativeRegion A p

theorem interiorBaseline_on_region
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c))
    (x : CappedCylinder (U : Set P)) (hx : x ∈ nativeEndRegion A i) :
    interiorBaseline A x = g x := by
  let := indexFintype F c
  unfold interiorBaseline
  dsimp only
  suffices hz : (∑ j : Index F c, match j with
      | .inl p => correction A (.inl p) (x,0)
      | .inr _ => 0) = 0 by rw [hz,add_zero]
  apply Finset.sum_eq_zero
  intro j _
  rcases j with p|j
  · rcases i with q|q
    · obtain ⟨z,rfl⟩ := hx
      exact nativeBottom_other_correction_zero A q z (.inl p) (by simp) 0
    · obtain ⟨z,rfl⟩ := hx
      exact nativeTop_other_correction_zero A q z (.inl p) (by simp) 0
  · rfl

theorem jointFunction_eq_interiorBaseline
    (x : CappedCylinder (U : Set P))
    (hx : ∀ i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c),
      x ∉ kernel A (.inr i)) :
    jointFunction A (x,0) = interiorBaseline A x := by
  let := indexFintype F c
  unfold jointFunction FiniteJointCorrectionPatch.patch interiorBaseline
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases i with p|i
  · rfl
  · exact correction_off_kernel A (.inr i) x (hx i) 0

theorem source_inter_region_eq_local
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    endAttachmentSource A ∩ nativeEndRegion A i = endLocalSource A i := by
  ext x
  constructor
  · rintro ⟨hx,hxi⟩
    rcases hx with hx|hx
    · change interiorBaseline A x ≤ c-A.b/4 at hx
      exact Or.inl ⟨hxi,by rwa [interiorBaseline_on_region A i x hxi] at hx⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      have hji : j=i := FiniteClosedRegionPairPasting.region_index_unique
        (nativeEndRegions_pairwise_disjoint A) (endCell_subset_region A j hj) hxi
      subst j
      exact Or.inr hj
  · rintro (⟨hxi,hx⟩|hx)
    · refine ⟨Or.inl ?_,hxi⟩
      change interiorBaseline A x ≤ c-A.b/4
      rwa [interiorBaseline_on_region A i x hxi]
    · exact ⟨Or.inr (mem_iUnion.mpr ⟨i,hx⟩),endCell_subset_region A i hx⟩

end Poincare4D.ActualFiniteEndPairPasting
