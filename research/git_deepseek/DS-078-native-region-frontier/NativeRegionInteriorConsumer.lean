import NativeRegionFrontier
import NativeRegionContainment
import NativeCapEnergy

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

end Poincare4D.ActualNativeRegionInteriorConsumer

#print axioms Poincare4D.ActualNativeRegionInteriorConsumer.bottomKernel_subset_interior_range
#print axioms Poincare4D.ActualNativeRegionInteriorConsumer.bottom_original_cap_subset_interior_range
