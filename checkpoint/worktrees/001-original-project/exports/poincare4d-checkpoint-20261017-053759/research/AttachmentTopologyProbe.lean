import Poincare4D.ActualPlumbingAttachment
import Poincare4D.ChildOuterCollarAbsorption
open DifferentialGeometry.Topology Poincare4D Poincare4D.GlobalSelfPlumbing
#check @instTopologicalSpaceQuot
#synth TopologicalSpace (MappingCylinder (ChildOuterCollarAbsorption.outerMap false))
#synth TopologicalSpace ((MappingCylinder (ChildOuterCollarAbsorption.outerMap false)) ⊕ Space false)
#synth TopologicalSpace (AdjunctionSpace (fun a : OuterTorus => mappingCylinderProduct (ChildOuterCollarAbsorption.outerMap false) (a,1)) (ActualPlumbingAttachment.attachingMap false))
set_option trace.Meta.synthInstance true in
#synth TopologicalSpace ((MappingCylinder (ChildOuterCollarAbsorption.outerMap false)) ⊕ Space false)
