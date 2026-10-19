import AllRegions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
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

theorem normalizedFamily_on_interiorRegion
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : CappedCylinder (U:Set P)) (hx : x∈nativeInteriorRegion A p) :
    normalizedFamily A (x,0)=interiorInitialValue A p x-c+A.b/4 := by
  unfold normalizedFamily
  rw [(jointFunction_eventually_selected_on_oldMap A (.inl p) x
    (nativeInteriorRegion_subset_originalMap A p hx)).self_of_nhds 0]
  change g x+ActualInteriorMorseCorrection.interiorCorrection (D:=A.DI p) (q:=A.qI p) (x,0)
    -c+(A.b/4)*(1-2*0)=interiorInitialValue A p x-c+A.b/4
  dsimp only [interiorInitialValue]
  ring

theorem interiorTarget_eq_global
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    nativeInteriorRegion A p∩{x | interiorInitialValue A p x≤c-A.b/4}=
      allAttachmentTarget A∩allRegion A (.inl p) := by
  ext x
  constructor
  · rintro ⟨hx,hv⟩
    refine ⟨?_,hx⟩
    change normalizedFamily A (x,0)≤0
    rw [normalizedFamily_on_interiorRegion A p x hx]
    change interiorInitialValue A p x≤c-A.b/4 at hv
    linarith
  · rintro ⟨hv,hx⟩
    refine ⟨hx,?_⟩
    change normalizedFamily A (x,0)≤0 at hv
    rw [normalizedFamily_on_interiorRegion A p x hx] at hv
    change interiorInitialValue A p x≤c-A.b/4
    linarith

/-- Each local map is the actual already-proved original cell comparison,
now on restrictions of the SAME two full global sets. -/
def allRegionPair (i : Index F c) :
    (allAttachmentSource A∩allRegion A i : Set _) ≃ₜ
      (allAttachmentTarget A∩allRegion A i : Set _) := by
  refine (Homeomorph.setCongr (allSource_inter_region_eq_local A i)).trans ?_
  rcases i with p|(p|p)
  · exact (nativeInteriorLiteralPairHomeomorph A p).trans
      (Homeomorph.setCongr (interiorTarget_eq_global A p))
  · exact (nativeBottomGlobalPairHomeomorph A p).trans
      (Homeomorph.setCongr (Set.inter_comm _ _))
  · exact (nativeTopGlobalPairHomeomorph A p).trans
      (Homeomorph.setCongr (Set.inter_comm _ _))

theorem allRegionPair_fixes_seam (i : Index F c)
    (x : (allAttachmentSource A∩allRegion A i : Set _))
    (hx : x.val∉interior (allRegion A i)) : (allRegionPair A i x).val=x.val := by
  rcases i with p|(p|p)
  · apply nativeInteriorLiteralPair_outer_fixed A p (x:=⟨x.val,?_⟩) hx
    change x.val∈allLocalSource A (.inl p)
    rw [←allSource_inter_region_eq_local]
    exact x.property
  · apply bottomPair_fixes_seam A p (x:=⟨x.val,?_⟩) hx
    change x.val∈allLocalSource A (.inr (.inl p))
    rw [←allSource_inter_region_eq_local]
    exact x.property
  · apply topPair_fixes_seam A p (x:=⟨x.val,?_⟩) hx
    change x.val∈allLocalSource A (.inr (.inr p))
    rw [←allSource_inter_region_eq_local]
    exact x.property

end Poincare4D.ActualAllStrataPairPasting
