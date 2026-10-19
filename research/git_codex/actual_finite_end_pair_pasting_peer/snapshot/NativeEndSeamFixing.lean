import InteriorBaselineAndEndCells
import NativeRegionFrontier
import TopNativeRegionFrontier

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFiniteEndPairPasting
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualNativeRegionContainment
open ActualThreeStratumJointPatch ActualJointGlobalRegularFamily EndLocalRounding

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

/-- The already constructed original bottom pair fixes its genuine W-seam. -/
theorem bottomPair_fixes_seam
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) (x : bottomGlobalSource A p)
    (hx : (x : CappedCylinder (U : Set P)) ∉ interior (range (nativeBottomPoint A p))) :
    (nativeBottomGlobalPairHomeomorph A p x).val = x.val := by
  have hm : x.val ∈ range (nativeBottomSourceMap A p) := by
    rw [nativeBottomSourceMap_range_global]
    exact x.property
  obtain ⟨z,hz⟩ := hm
  have hpoint : nativeBottomSourceMap A p z =
      nativeBottomPoint A p ⟨z.1.1,z.2⟩ := rfl
  have henergy : (A.qB p).R₂^2 ≤ morseNorm 4 z.1.1.1^2+2*z.1.1.2 := by
    apply le_of_not_gt
    intro h
    apply hx
    rw [←hz,hpoint]
    exact nativeBottomPoint_mem_interior_range A p ⟨z.1.1,z.2⟩ h
  have heq : x = bottomGlobalSourcePoint A p z := Subtype.ext hz.symm
  rw [heq]
  exact nativeBottomGlobalPair_outer_fixed A p z henergy

theorem topPair_fixes_seam
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) (x : topGlobalSource A p)
    (hx : (x : CappedCylinder (U : Set P)) ∉ interior (range (nativeTopPoint A p))) :
    (nativeTopGlobalPairHomeomorph A p x).val = x.val := by
  have hm : x.val ∈ range (nativeTopSourceMap A p) := by
    rw [nativeTopSourceMap_range_global]
    exact x.property
  obtain ⟨z,hz⟩ := hm
  have hpoint : nativeTopSourceMap A p z =
      nativeTopPoint A p ⟨z.1.1,z.2⟩ := rfl
  have henergy : (A.qT p).R₂^2 ≤ morseNorm 4 z.1.1.1^2+2*z.1.1.2 := by
    apply le_of_not_gt
    intro h
    apply hx
    rw [←hz,hpoint]
    exact NativeTopRegionFrontier.nativeTopPoint_mem_interior_range A p ⟨z.1.1,z.2⟩ h
  have heq : x = topGlobalSourcePoint A p z := Subtype.ext hz.symm
  rw [heq]
  exact nativeTopGlobalPair_outer_fixed A p z henergy

/-- The source and target here are restrictions of the actual global sets;
all original local pair maps and original point values are retained. -/
def endRegionPair
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    (endAttachmentSource A ∩ nativeEndRegion A i : Set _) ≃ₜ
      (endAttachmentTarget A ∩ nativeEndRegion A i : Set _) := by
  rcases i with p|p
  · exact (Homeomorph.setCongr (source_inter_region_eq_local A (.inl p))).trans
      ((nativeBottomGlobalPairHomeomorph A p).trans
        (Homeomorph.setCongr (Set.inter_comm _ _)))
  · exact (Homeomorph.setCongr (source_inter_region_eq_local A (.inr p))).trans
      ((nativeTopGlobalPairHomeomorph A p).trans
        (Homeomorph.setCongr (Set.inter_comm _ _)))

theorem endRegionPair_fixes_seam
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c))
    (x : (endAttachmentSource A ∩ nativeEndRegion A i : Set _))
    (hx : (x : CappedCylinder (U : Set P)) ∉ interior (nativeEndRegion A i)) :
    (endRegionPair A i x).val = x.val := by
  rcases i with p|p
  · apply bottomPair_fixes_seam A p (x := ⟨x.val,?_⟩) hx
    change x.val ∈ endLocalSource A (.inl p)
    rw [←source_inter_region_eq_local]
    exact x.property
  · apply topPair_fixes_seam A p (x := ⟨x.val,?_⟩) hx
    change x.val ∈ endLocalSource A (.inr p)
    rw [←source_inter_region_eq_local]
    exact x.property

end Poincare4D.ActualFiniteEndPairPasting
