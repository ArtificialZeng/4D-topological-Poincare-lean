import NativePhysicalEndCharts
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualBoundedEndPair
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperJointHandles ActualJointRoundingContract EndLocalRounding
#check @IsOpen.openPartialHomeomorph
#check @OpenPartialHomeomorph.ofIsOpen
#check @TopologicalSpace.Opens.openPartialHomeomorph
#check @OpenPartialHomeomorph.trans
#check @nativeTopPoint
#check @topRegion_source
#check @topRegion_bounds
end Poincare4D.ActualBoundedEndPair
