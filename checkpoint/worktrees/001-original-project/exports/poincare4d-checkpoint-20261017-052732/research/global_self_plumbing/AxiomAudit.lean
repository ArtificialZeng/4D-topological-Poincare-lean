import Poincare4D.GlobalSelfPlumbing

#print axioms Poincare4D.GlobalSelfPlumbing.Plane
#print axioms Poincare4D.GlobalSelfPlumbing.Ambient
#print axioms Poincare4D.GlobalSelfPlumbing.portRadius
#print axioms Poincare4D.GlobalSelfPlumbing.normalRadius
#print axioms Poincare4D.GlobalSelfPlumbing.center
#print axioms Poincare4D.GlobalSelfPlumbing.norm_center
#print axioms Poincare4D.GlobalSelfPlumbing.dist_center_of_ne
#print axioms Poincare4D.GlobalSelfPlumbing.outsideBase
#print axioms Poincare4D.GlobalSelfPlumbing.isCompact_outsideBase
#print axioms Poincare4D.GlobalSelfPlumbing.Outside
#print axioms Poincare4D.GlobalSelfPlumbing.Torus
#print axioms Poincare4D.GlobalSelfPlumbing.Ports
#print axioms Poincare4D.GlobalSelfPlumbing.innerPort_mem_outsideBase
#print axioms Poincare4D.GlobalSelfPlumbing.outsidePort
#print axioms Poincare4D.GlobalSelfPlumbing.continuous_outsidePort
#print axioms Poincare4D.GlobalSelfPlumbing.outsidePorts
#print axioms Poincare4D.GlobalSelfPlumbing.continuous_outsidePorts
#print axioms Poincare4D.GlobalSelfPlumbing.injective_outsidePorts
#print axioms Poincare4D.GlobalSelfPlumbing.isClosedEmbedding_outsidePorts
#print axioms Poincare4D.GlobalSelfPlumbing.LocalPatch
#print axioms Poincare4D.GlobalSelfPlumbing.leftOuter
#print axioms Poincare4D.GlobalSelfPlumbing.rightOuter
#print axioms Poincare4D.GlobalSelfPlumbing.continuous_leftOuter
#print axioms Poincare4D.GlobalSelfPlumbing.continuous_rightOuter
#print axioms Poincare4D.GlobalSelfPlumbing.realization_rightOuter
#print axioms Poincare4D.GlobalSelfPlumbing.injective_rightOuter
#print axioms Poincare4D.GlobalSelfPlumbing.isClosedEmbedding_rightOuter
#print axioms Poincare4D.GlobalSelfPlumbing.disjoint_outer
#print axioms Poincare4D.GlobalSelfPlumbing.localPorts
#print axioms Poincare4D.GlobalSelfPlumbing.continuous_localPorts
#print axioms Poincare4D.GlobalSelfPlumbing.injective_localPorts
#print axioms Poincare4D.GlobalSelfPlumbing.isClosedEmbedding_localPorts
#print axioms Poincare4D.GlobalSelfPlumbing.Space
#print axioms Poincare4D.GlobalSelfPlumbing.localInclusion
#print axioms Poincare4D.GlobalSelfPlumbing.outsideInclusion
#print axioms Poincare4D.GlobalSelfPlumbing.isClosedEmbedding_localInclusion
#print axioms Poincare4D.GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion
#print axioms Poincare4D.GlobalSelfPlumbing.innerPort_coherence
#print axioms Poincare4D.GlobalSelfPlumbing.outerCircle_mem_outsideBase
#print axioms Poincare4D.GlobalSelfPlumbing.OuterTorus
#print axioms Poincare4D.GlobalSelfPlumbing.outerMarkOutside
#print axioms Poincare4D.GlobalSelfPlumbing.continuous_outerMarkOutside
#print axioms Poincare4D.GlobalSelfPlumbing.injective_outerMarkOutside
#print axioms Poincare4D.GlobalSelfPlumbing.isClosedEmbedding_outerMarkOutside
#print axioms Poincare4D.GlobalSelfPlumbing.outerMarkOutside_ne_outsidePorts
#print axioms Poincare4D.GlobalSelfPlumbing.outerMark
#print axioms Poincare4D.GlobalSelfPlumbing.isClosedEmbedding_outerMark
#print axioms Poincare4D.GlobalSelfPlumbing.disjoint_outerMark_localInclusion
#print axioms Poincare4D.GlobalSelfPlumbing.markedRegion
#print axioms Poincare4D.GlobalSelfPlumbing.isCompact_markedRegion
#print axioms Poincare4D.GlobalSelfPlumbing.isClosed_markedRegion
#print axioms Poincare4D.GlobalSelfPlumbing.markingHomeomorph

theorem audit_outsideCompact : CompactSpace Poincare4D.GlobalSelfPlumbing.outsideBase := inferInstance
theorem audit_localT2 (negative : Bool) : T2Space (Poincare4D.GlobalSelfPlumbing.LocalPatch negative) := inferInstance
theorem audit_localCompact (negative : Bool) : CompactSpace (Poincare4D.GlobalSelfPlumbing.LocalPatch negative) := inferInstance
theorem audit_spaceT2 (negative : Bool) : T2Space (Poincare4D.GlobalSelfPlumbing.Space negative) := inferInstance
theorem audit_spaceCompact (negative : Bool) : CompactSpace (Poincare4D.GlobalSelfPlumbing.Space negative) := inferInstance
#print axioms audit_outsideCompact
#print axioms audit_localT2
#print axioms audit_localCompact
#print axioms audit_spaceT2
#print axioms audit_spaceCompact
