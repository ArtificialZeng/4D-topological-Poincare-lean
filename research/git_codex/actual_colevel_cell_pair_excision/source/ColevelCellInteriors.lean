import ColevelCellPairComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelCellPairExcision
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
  (T : CutFamily F c ε)

def openCellImage (j : Index F c) : Set T.adjunction :=
  cellIntoAdjunction T j '' cellInterior F c j

theorem actual_attaching_injective : Injective T.attaching := by
  intro a b h
  apply Subtype.ext
  apply T.allCellMap_injective
  exact congrArg (fun z : T.lowerSet => z.val) h

theorem actual_cellCopy_injective : Injective T.cellCopy :=
  DifferentialGeometry.Topology.Manifold.Attachment.adjunctionCell_injective
    T.inclusion T.attaching (actual_attaching_injective T)

theorem cellInterior_copy_ne_lower (j : Index F c) (q : cellSpace F c j)
    (hq : q∈cellInterior F c j) (x : T.lowerSet) :
    cellIntoAdjunction T j q≠T.lowerCopy x := by
  intro h
  obtain ⟨a,ha,_⟩ :=
    (DifferentialGeometry.Topology.Manifold.Attachment.adjunctionCell_eq_lower_iff
      T.inclusion T.attaching Subtype.val_injective ⟨j,q⟩ x).mp h
  have hf := a.property
  change a.val=⟨j,q⟩ at ha
  rw [ha] at hf
  exact hq hf

/-- Exact quotient preimage, proving openness without an open-lower premise. -/
theorem openCellImage_preimage (j : Index F c) :
    (adjunctionMk T.inclusion T.attaching) ⁻¹' openCellImage T j=
      Sum.inl '' (Sigma.mk j '' cellInterior F c j) := by
  ext z
  cases z with
  | inl q =>
    constructor
    · rintro ⟨p,hp,h⟩
      exact ⟨q,⟨p,hp,actual_cellCopy_injective T h⟩,rfl⟩
    · rintro ⟨q',⟨p,hp,rfl⟩,h⟩
      exact ⟨p,hp,congrArg T.cellCopy (Sum.inl.inj h)⟩
  | inr x =>
    constructor
    · rintro ⟨p,hp,h⟩
      exact False.elim (cellInterior_copy_ne_lower T j p hp x h)
    · rintro ⟨q,hq,h⟩
      cases h

theorem isOpen_openCellImage (j : Index F c) : IsOpen (openCellImage T j) := by
  apply (isQuotientMap_adjunctionMk T.inclusion T.attaching).isCoinducing.isOpen_preimage.mp
  rw [openCellImage_preimage]
  exact isOpenMap_inl _ (isOpenMap_sigmaMk _ (isOpen_cellInterior F c j))

theorem openCellImage_pairwise_disjoint : Pairwise (Disjoint on openCellImage T) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,hpz⟩ ⟨q,hq,hqz⟩
  have h : (⟨i,p⟩ : T.cells)=⟨j,q⟩ :=
    actual_cellCopy_injective T (hpz.trans hqz.symm)
  exact hij (congrArg Sigma.fst h)

/-- Every actual adjunction point is in lower or an unchanged cell interior;
this includes the empty index family and all possible cell dimensions. -/
theorem lower_union_openCellImages : range T.lowerCopy∪(⋃j,openCellImage T j)=univ := by
  apply Set.eq_univ_of_forall
  intro z
  induction z using Quot.inductionOn with
  | h z =>
    cases z with
    | inl q =>
      by_cases hf : onFace F c q.1 q.2
      · exact Or.inl ⟨T.attaching ⟨q,hf⟩,(adjunction_coherence T.inclusion T.attaching ⟨q,hf⟩).symm⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨q.1,⟨q.2,hf,rfl⟩⟩)
    | inr x => exact Or.inl ⟨x,rfl⟩

variable [T2Space P]

def adjunctionAmbientMap (hg : Continuous g) : C(T.adjunction,CappedCylinder (U:Set P)) :=
  ⟨fun z => (T.unionHomeomorph hg z).val,
    continuous_subtype_val.comp (T.unionHomeomorph hg).continuous⟩

theorem cellIntoAdjunction_isEmbedding (hg : Continuous g) (j : Index F c) :
    IsEmbedding (cellIntoAdjunction T j) := by
  apply IsEmbedding.of_comp (cellIntoAdjunction T j).continuous (adjunctionAmbientMap T hg).continuous
  exact (T.cellMap_embedding j).isEmbedding

/-- Literal interior inclusion as a homeomorphism onto its actual open image. -/
def cellInteriorHomeomorph (hg : Continuous g) (j : Index F c) :
    cellInterior F c j ≃ₜ openCellImage T j :=
  (cellIntoAdjunction_isEmbedding T hg j).homeomorphImage (cellInterior F c j)

theorem cellInteriorHomeomorph_point (hg : Continuous g) (j : Index F c)
    (q : cellInterior F c j) :
    (cellInteriorHomeomorph T hg j q).val=cellIntoAdjunction T j q.val := rfl

#print axioms isOpen_openCellImage
#print axioms openCellImage_pairwise_disjoint
#print axioms lower_union_openCellImages
#print axioms cellInteriorHomeomorph_point
end Poincare4D.ActualColevelCellPairExcision
