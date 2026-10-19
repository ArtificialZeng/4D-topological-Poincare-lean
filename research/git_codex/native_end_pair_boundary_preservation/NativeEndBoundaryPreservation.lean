import ActualFiniteEndPasting
import ProductBoundaryInvariance

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeEndPairBoundaryPreservation
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualNativeRegionContainment
open ActualFiniteEndPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

omit [ChartedSpace Euclidean4 P] in
private theorem bottom_iff_height (x : CappedCylinder (U : Set P)) :
    x ∈ range (bottom (U : Set P)) ↔ (x.val.2 : ℝ) = 0 :=
  NativeSuspensionFlow.product_bottom_iff_height U (x,0)

omit [ChartedSpace Euclidean4 P] in
private theorem top_iff_height (x : CappedCylinder (U : Set P)) :
    x ∈ range (top (U : Set P)) ↔ (x.val.2 : ℝ) = 1 :=
  NativeSuspensionFlow.product_top_iff_height U (x,0)

/-- The ORIGINAL bottom physical region is strictly below height one half,
by the original R₂/e bounds. This is derived, not an extra separation input. -/
theorem bottom_region_height_lt_half
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : CappedCylinder (U : Set P)) (hx : x ∈ range (nativeBottomPoint A p)) :
    (x.val.2 : ℝ) < (1 : ℝ)/2 := by
  obtain ⟨z,rfl⟩ := hx
  change z.val.2 < (1 : ℝ)/2
  have h := (bottomRegion_bounds A p z).2
  have he := (F.bottom.e p.val).property.2
  linarith

/-- The ORIGINAL top physical region is strictly above height one half. -/
theorem top_region_height_gt_half
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : CappedCylinder (U : Set P)) (hx : x ∈ range (nativeTopPoint A p)) :
    (1 : ℝ)/2 < (x.val.2 : ℝ) := by
  obtain ⟨z,rfl⟩ := hx
  change (1 : ℝ)/2 < 1-z.val.2
  have h := (topRegion_bounds A p z).2
  have he := (F.top.e p.val).property.2
  linarith

theorem bottom_region_not_top
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : CappedCylinder (U : Set P)) (hx : x ∈ range (nativeBottomPoint A p)) :
    x ∉ range (top (U : Set P)) := by
  rw [top_iff_height]
  have h := bottom_region_height_lt_half A p x hx
  linarith

theorem top_region_not_bottom
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : CappedCylinder (U : Set P)) (hx : x ∈ range (nativeTopPoint A p)) :
    x ∉ range (bottom (U : Set P)) := by
  rw [bottom_iff_height]
  have h := top_region_height_gt_half A p x hx
  linarith

variable [T2Space P]

/-- Each actual local endRegionPair preserves membership in BOTH original
ends. Its own-end equation is the proved native global-pair zero/one-face
iff; its opposite-end exclusion follows from original physical region bounds. -/
theorem endRegionPair_ends_iff
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c))
    (x : (endAttachmentSource A ∩ nativeEndRegion A i : Set _)) :
    (((endRegionPair A i x).val ∈ range (bottom (U : Set P))) ↔
      x.val ∈ range (bottom (U : Set P))) ∧
    (((endRegionPair A i x).val ∈ range (top (U : Set P))) ↔
      x.val ∈ range (top (U : Set P))) := by
  rcases i with p|p
  · constructor
    · rw [bottom_iff_height,bottom_iff_height]
      let y : bottomGlobalSource A p := ⟨x.val,by
        change x.val ∈ endLocalSource A (.inl p)
        rw [←source_inter_region_eq_local]
        exact x.property⟩
      exact nativeBottomGlobalPair_end_iff A p y
    · exact iff_of_false
        (bottom_region_not_top A p _ (endRegionPair A (.inl p) x).property.2)
        (bottom_region_not_top A p _ x.property.2)
  · constructor
    · exact iff_of_false
        (top_region_not_bottom A p _ (endRegionPair A (.inr p) x).property.2)
        (top_region_not_bottom A p _ x.property.2)
    · rw [top_iff_height,top_iff_height]
      let y : topGlobalSource A p := ⟨x.val,by
        change x.val ∈ endLocalSource A (.inr p)
        rw [←source_inter_region_eq_local]
        exact x.property⟩
      exact nativeTopGlobalPair_end_iff A p y

/-- Genuine inverse local pair end membership, derived from the actual
homeomorphism inverse law and the proved forward end iff. -/
theorem endRegionPair_symm_ends_iff
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c))
    (y : (endAttachmentTarget A ∩ nativeEndRegion A i : Set _)) :
    ((((endRegionPair A i).symm y).val ∈ range (bottom (U : Set P))) ↔
      y.val ∈ range (bottom (U : Set P))) ∧
    ((((endRegionPair A i).symm y).val ∈ range (top (U : Set P))) ↔
      y.val ∈ range (top (U : Set P))) := by
  have h := endRegionPair_ends_iff A i ((endRegionPair A i).symm y)
  simpa only [Homeomorph.apply_symm_apply] using And.intro h.1.symm h.2.symm

/-- The existing finite simultaneous attachment homeomorphism preserves
BOTH original end membership predicates on the SAME actual W. Within a
region this consumes the actual local pair; outside every region it uses
the already proved literal identity. No boundary preservation is assumed. -/
theorem endCellPastingHomeomorph_ends_iff (x : endAttachmentSource A) :
    (((endCellPastingHomeomorph A x).val ∈ range (bottom (U : Set P))) ↔
      x.val ∈ range (bottom (U : Set P))) ∧
    (((endCellPastingHomeomorph A x).val ∈ range (top (U : Set P))) ↔
      x.val ∈ range (top (U : Set P))) := by
  by_cases hx : ∃ i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c),
      x.val ∈ nativeEndRegion A i
  · obtain ⟨i,hi⟩ := hx
    rw [endCellPastingHomeomorph_on_region A i x hi]
    exact endRegionPair_ends_iff A i ⟨x.val,x.property,hi⟩
  · have hout : x.val ∉ ⋃ i, interior (nativeEndRegion A i) := by
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hx ⟨i,interior_subset hi⟩
    rw [endCellPastingHomeomorph_outside_interiors A x hout]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem endCellPastingHomeomorph_symm_ends_iff (y : endAttachmentTarget A) :
    ((((endCellPastingHomeomorph A).symm y).val ∈ range (bottom (U : Set P))) ↔
      y.val ∈ range (bottom (U : Set P))) ∧
    ((((endCellPastingHomeomorph A).symm y).val ∈ range (top (U : Set P))) ↔
      y.val ∈ range (top (U : Set P))) := by
  have h := endCellPastingHomeomorph_ends_iff A ((endCellPastingHomeomorph A).symm y)
  simpa only [Homeomorph.apply_symm_apply] using And.intro h.1.symm h.2.symm

end Poincare4D.NativeEndPairBoundaryPreservation
