import ControlledEndSeams

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ControlledAllStrataAttachment
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualNativeRegionContainment
open ActualThreeStratumJointPatch ActualJointGlobalRegularFamily
open ActualFiniteEndPairPasting ActualNativeInteriorPair FiniteClosedRegionPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

open ActualAllStrataPairPasting ControlledDeepPairScale

/-- Each local map is the actual already-proved original cell comparison,
now on restrictions of the SAME two full global sets. -/
def controlledAllRegionPair (i : Index F c) :
    (allAttachmentSource A∩allRegion A i : Set _) ≃ₜ
      (allAttachmentTarget A∩allRegion A i : Set _) := by
  refine (Homeomorph.setCongr (allSource_inter_region_eq_local A i)).trans ?_
  rcases i with p|(p|p)
  · exact (controlledInteriorLiteralPairHomeomorph A p).trans
      (Homeomorph.setCongr (interiorTarget_eq_global A p))
  · exact (controlledBottomGlobalPairHomeomorph A p).trans
      (Homeomorph.setCongr (Set.inter_comm _ _))
  · exact (controlledTopGlobalPairHomeomorph A p).trans
      (Homeomorph.setCongr (Set.inter_comm _ _))

theorem controlledAllRegionPair_fixes_seam (i : Index F c)
    (x : (allAttachmentSource A∩allRegion A i : Set _))
    (hx : x.val∉interior (allRegion A i)) : (controlledAllRegionPair A i x).val=x.val := by
  rcases i with p|(p|p)
  · apply controlledInteriorLiteralPair_outer_fixed A p (x:=⟨x.val,?_⟩) hx
    change x.val∈allLocalSource A (.inl p)
    rw [←allSource_inter_region_eq_local]
    exact x.property
  · apply controlledBottomPair_fixes_seam A p (x:=⟨x.val,?_⟩) hx
    change x.val∈allLocalSource A (.inr (.inl p))
    rw [←allSource_inter_region_eq_local]
    exact x.property
  · apply controlledTopPair_fixes_seam A p (x:=⟨x.val,?_⟩) hx
    change x.val∈allLocalSource A (.inr (.inr p))
    rw [←allSource_inter_region_eq_local]
    exact x.property

theorem controlledAllRegionPair_deep_fixed (i : Index F c)
    (x : (allAttachmentSource A∩allRegion A i : Set _)) (hx : g x.1≤c-A.b) :
    (controlledAllRegionPair A i x).1=x.1 := by
  have hl : x.1∈allLocalSource A i := (allSource_inter_region_eq_local A i) ▸ x.2
  rcases i with p|(p|p)
  · exact controlledInteriorLiteralPair_deep_fixed A p ⟨x.1,hl⟩ hx
  · exact controlledBottomGlobalPair_deep_fixed A p ⟨x.1,hl⟩ hx
  · exact controlledTopGlobalPair_deep_fixed A p ⟨x.1,hl⟩ hx

theorem controlledAllRegionPair_ends_iff (i : Index F c)
    (x : (allAttachmentSource A∩allRegion A i : Set _)) :
    ((controlledAllRegionPair A i x).1∈range (bottom (U:Set P)) ↔ x.1∈range (bottom (U:Set P))) ∧
    ((controlledAllRegionPair A i x).1∈range (top (U:Set P)) ↔ x.1∈range (top (U:Set P))) := by
  have hl : x.1∈allLocalSource A i := (allSource_inter_region_eq_local A i) ▸ x.2
  rcases i with p|(p|p)
  · exact controlledInteriorLiteralPair_ends_iff A p ⟨x.1,hl⟩
  · constructor
    · rw [NativeSuspensionFlow.product_bottom_iff_height U (_,0),NativeSuspensionFlow.product_bottom_iff_height U (_,0)]
      exact controlledBottomGlobalPair_end_iff A p ⟨x.1,hl⟩
    · rw [NativeSuspensionFlow.product_top_iff_height U (_,0),NativeSuspensionFlow.product_top_iff_height U (_,0)]
      exact controlledBottomGlobalPair_top_iff A p ⟨x.1,hl⟩
  · constructor
    · rw [NativeSuspensionFlow.product_bottom_iff_height U (_,0),NativeSuspensionFlow.product_bottom_iff_height U (_,0)]
      exact controlledTopGlobalPair_bottom_iff A p ⟨x.1,hl⟩
    · rw [NativeSuspensionFlow.product_top_iff_height U (_,0),NativeSuspensionFlow.product_top_iff_height U (_,0)]
      exact controlledTopGlobalPair_end_iff A p ⟨x.1,hl⟩

end Poincare4D.ControlledAllStrataAttachment
