import OriginalMatrixForwardZeroTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.ActualOriginalMatrixForwardZero
open DifferentialGeometry.Topology
open ActualOriginalTwoHandleCollapse ActualOriginalTwoCoreRelativeRead
open ActualAllStrataLocalTwoPair

/-- Fixed genuine target primitive and true singleton relative comparison
turn an ACTUAL value identity into zero equivalence. The original caller must
supply the value internally; this helper never asserts either side is zero. -/
theorem entry_zero_iff_working_class_zero (entry : ℤ)
    (z : integralSingularHomology 2 (OnePoint OpenCore))
    (h : integralAbsoluteToRelative 2 targetPoint z=entry • targetGenerator) :
    entry=0 ↔ z=0 := by
  let : ContractibleSpace targetPoint := targetPoint_contractible
  have ha := (integralAbsoluteToRelativeIsoOfContractible 0 targetPoint).toLinearEquiv.injective
  change Injective (integralAbsoluteToRelative 2 targetPoint) at ha
  have hG:=targetGenerator_primitive.1
  constructor
  · intro he
    apply ha
    rw [h,he,zero_zsmul,map_zero]
  · intro hz
    apply hG
    simpa only [hz,map_zero,zero_zsmul] using h.symm

#print axioms entry_zero_iff_working_class_zero
end Poincare4D.ActualOriginalMatrixForwardZero
