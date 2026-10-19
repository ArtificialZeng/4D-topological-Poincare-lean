import NativeRegionFrontier
import NativeRegionContainment
import NativeCapEnergy
import TopNativeRegionFrontier

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeRegionInteriorConsumer

open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualEndRoundingPatch EndLocalRounding
open ActualNativeRegionContainment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable {A : JointRoundings F c η}

/-- The ORIGINAL bottom correction kernel lies in the interior of the actual
native bottom region image. -/
theorem bottomKernel_subset_interior_range
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    bottomKernel U (F.bottom.D p.val) (F.bottom.e p.val) (A.qB p).R₁ ⊆
      interior (range (nativeBottomPoint A p)) := by
  intro x hx
  obtain ⟨z, hz_eq, hz_strict⟩ := bottomKernel_in_strict_nativeRegion A p x hx
  rw [← hz_eq]
  exact nativeBottomPoint_mem_interior_range A p z hz_strict

/-- The entire ORIGINAL bottom attached cap image lies in the interior of the
actual native bottom region image. -/
theorem bottom_original_cap_subset_interior_range
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : Cell (F.bottom.k p.val) (4 - F.bottom.k p.val)) :
    bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
      (parameters (bottomCut A p) x) ∈ interior (range (nativeBottomPoint A p)) := by
  obtain ⟨z, hz_eq, hz_strict⟩ := bottom_original_cap_strict_nativeRegion A p x
  rw [← hz_eq]
  exact nativeBottomPoint_mem_interior_range A p z hz_strict

/-- Top frontier energy: a frontier point of the native top range saturates the energy. -/
theorem nativeTop_frontier_energy (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qT p).R₂)
    (hz : nativeTopPoint A p z ∈ frontier (range (nativeTopPoint A p))) :
    morseNorm 4 z.val.1 ^ 2 + 2 * z.val.2 = (A.qT p).R₂ ^ 2 := by
  have hle : morseNorm 4 z.val.1 ^ 2 + 2 * z.val.2 ≤ (A.qT p).R₂ ^ 2 := z.property.2
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hint := Poincare4D.NativeTopRegionFrontier.nativeTopPoint_mem_interior_range A p z hlt
    have h2 := hz
    rw [frontier, Set.mem_sdiff] at h2
    exact h2.2 hint
  · exact heq

/-- The ORIGINAL top correction kernel lies in the interior of the actual native
top region image. -/
theorem topKernel_subset_interior_range
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    topKernel U (F.top.D p.val) (F.top.e p.val) (A.qT p).R₁ ⊆
      interior (range (nativeTopPoint A p)) := by
  intro x hx
  obtain ⟨z, hz_eq, hz_strict⟩ := topKernel_in_strict_nativeRegion A p x hx
  rw [← hz_eq]
  exact Poincare4D.NativeTopRegionFrontier.nativeTopPoint_mem_interior_range A p z hz_strict

/-- The entire ORIGINAL top attached cap image lies in the interior of the actual
native top region image. -/
theorem top_original_cap_subset_interior_range
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : Cell (F.top.k p.val) (4 - F.top.k p.val)) :
    topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
      (parameters (topCut A p) x) ∈ interior (range (nativeTopPoint A p)) := by
  obtain ⟨z, hz_eq, hz_strict⟩ := top_original_cap_strict_nativeRegion A p x
  rw [← hz_eq]
  exact Poincare4D.NativeTopRegionFrontier.nativeTopPoint_mem_interior_range A p z hz_strict

end Poincare4D.ActualNativeRegionInteriorConsumer

#print axioms Poincare4D.ActualNativeRegionInteriorConsumer.bottomKernel_subset_interior_range
#print axioms Poincare4D.ActualNativeRegionInteriorConsumer.bottom_original_cap_subset_interior_range

#print axioms Poincare4D.ActualNativeRegionInteriorConsumer.nativeTop_frontier_energy
#print axioms Poincare4D.ActualNativeRegionInteriorConsumer.topKernel_subset_interior_range
#print axioms Poincare4D.ActualNativeRegionInteriorConsumer.top_original_cap_subset_interior_range
