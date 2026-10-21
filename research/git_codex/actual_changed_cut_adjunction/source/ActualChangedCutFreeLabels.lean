import ActualChangedCutSeams

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualChangedCutAdjunction
open ActualHalfhandleAdjunction ActualChangedCutAttachment
  ActualWholeHandleFreeFrontier ActualWholeCalibratedHalfhandle

/-- The COMPLETE remaining normal-cube/roof face of the original whole
domain. It keeps both axial feet and every normal/roof corner. -/
def FreeDomain (r : ℝ) : Set (WholeHalfHandleDomain r) :=
  {q | ‖(q.1.2:Fin 3→ℝ)‖=r ∨ (q.2:ℝ)=1}

instance freeDomainCompact (r : ℝ) : CompactSpace (FreeDomain r) := by
  have h : IsClosed (FreeDomain r) :=
    (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)
  exact isCompact_iff_compactSpace.mp h.isCompact

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  OriginalFinitePi0Augmentation OriginalFiniteProperCollapse ActualPhysicalStageRefinement
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualStrictPhysicalTails
  ActualWholeHalfhandleTailAdjunction ActualNativeHalfhandlePhysicalFaces
  ActualWholeCalibratedHalfhandle ActualStrictHalfhandleInterior ActualChangedCutAttachment
  ActualWholeHalfhandleNativeExtension ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Finite disjoint union of the SAME actual selected full free faces. -/
abbrev FreeLabels (F : CofinalFamily R) (n : ℕ) :=
  Σs : Sum (BottomIndex (F.stage (n+1))) (TopIndex (F.stage (n+1))),
    FreeDomain (handleRadius (physicalFamily (F.stage (n+1))) s)

/-- Original labels are included literally, with no reparametrization. -/
def labelsIntoWhole (F : CofinalFamily R) (n : ℕ) (z : FreeLabels F n) :
    Σs : Sum (BottomIndex (F.stage (n+1))) (TopIndex (F.stage (n+1))),
      WholeHalfHandleDomain (handleRadius (physicalFamily (F.stage (n+1))) s) :=
  ⟨z.1,z.2.val⟩

theorem labelsIntoWhole_injective (F : CofinalFamily R) (n : ℕ) :
    Injective (labelsIntoWhole F n) := by
  rintro ⟨s,z⟩ ⟨t,w⟩ he
  have hst : s=t := congrArg Sigma.fst he
  subst t
  have hzw : z.val=w.val := by simpa only [labelsIntoWhole,Sigma.mk.inj_iff,heq_eq_eq,true_and] using he
  have hz : z=w := Subtype.ext hzw
  subst w
  rfl

/-- Actual original map, restricted to the actual free labels only. -/
def freeMap (F : CofinalFamily R) (n : ℕ) : FreeLabels F n→CappedCylinder (U:Set P) :=
  totalHandleMap (physicalFamily (F.stage (n+1))) ∘ labelsIntoWhole F n

/-- Injection follows from the SAME original whole maps' closed embeddings
and actual pairwise-disjoint full images, as proved for totalHandleMap. -/
theorem freeMap_injective (F : CofinalFamily R) (n : ℕ) : Injective (freeMap F n) := by
  intro z w he
  apply labelsIntoWhole_injective F n
  exact totalHandleMap_injective (physicalFamily (F.stage (n+1))) he

theorem continuous_freeMap (F : CofinalFamily R) (n : ℕ) : Continuous (freeMap F n) :=
  continuous_sigma (fun s=>
    (handleClosedEmbedding (physicalFamily (F.stage (n+1))) s).continuous.comp continuous_subtype_val)

/-- Actual seam coordinates are the original two axial feet ON the complete
remaining free domain. This definition makes no reference to a map kernel. -/
def freeFeet (F : CofinalFamily R) (n : ℕ) : Set (FreeLabels F n) :=
  {z | (z.2.val.1.1:ℝ)=0 ∨ (z.2.val.1.1:ℝ)=1}

/-- The exact literal old/new seam is supplied by the genuine whole-foot
frontier proof. No requested intersection law is left as an assumption. -/
theorem freeMap_mem_retained_iff (F : CofinalFamily R) (n : ℕ) (z : FreeLabels F n) :
    freeMap F n z∈retainedOldCut F n ↔ z∈freeFeet F n := by
  obtain ⟨s,q⟩ := z
  cases s with
  | inl i => exact original_bottom_free_mem_retained_iff_feet F n i q.val q.property
  | inr i => exact original_top_free_mem_retained_iff_feet F n i q.val q.property

/-- The finite label map has precisely the complete actual free-face range. -/
theorem range_freeMap (F : CofinalFamily R) (n : ℕ) :
    range (freeMap F n)=remainingFreeFaces F n := by
  ext x
  constructor
  · rintro ⟨⟨s,q⟩,rfl⟩
    cases s with
    | inl i => exact Or.inl (mem_iUnion.mpr ⟨i,q.val,q.property,rfl⟩)
    | inr i => exact Or.inr (mem_iUnion.mpr ⟨i,q.val,q.property,rfl⟩)
  · intro hx
    rcases hx with hx | hx
    · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hx
      exact ⟨⟨Sum.inl i,⟨q,hq⟩⟩,rfl⟩
    · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hx
      exact ⟨⟨Sum.inr i,⟨q,hq⟩⟩,rfl⟩

/-- No source compactness certificate is an extra original-data input. -/
instance freeLabelsCompact (F : CofinalFamily R) (n : ℕ) : CompactSpace (FreeLabels F n) :=
  inferInstance

/-- The retained OLD piece is also genuinely compact. -/
instance retainedCutCompact (F : CofinalFamily R) (n : ℕ) : CompactSpace (retainedOldCut F n) :=
  isCompact_iff_compactSpace.mp (retainedOldCut_isCompact F n)

end Poincare4D.ActualChangedCutAdjunction
