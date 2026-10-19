import ActualJointRoundingContract
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualJointRoundingContract
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open ProperMorseHandleCharts
open NativeCriticalAttachment CommonEndCutProducer HCCommonEndCutContract AllStrataCommonCut
@[reducible] def Tt (b : Bool) : Type := match b with | true => ℕ | false => ℤ
@[instance_reducible] def Ttinst : ∀ b, TopologicalSpace (Tt b)
  | true => inferInstance
  | false => inferInstance
attribute [instance] Ttinst
example (b : Bool) : TopologicalSpace (Tt b) := inferInstance
#check @MorseChart
#check @ModelWithCorners
end Poincare4D.ActualJointRoundingContract
