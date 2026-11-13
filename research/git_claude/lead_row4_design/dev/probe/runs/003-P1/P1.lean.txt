import R34IntersectionDefs
import R34Row3R2
import R34Row4R2
import R3v2Transfer
import R3v2GeometryTopology
import GeometricDualMeridian
open Poincare4D Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 PlacementContractR3
#check @FundamentalGroup.map
#print FundamentalGroup.map
open FundamentalGroup in
#check @FundamentalGroup.map_comp
#check @FundamentalGroup.map_id
#print PlacementContractR2.SmoothEmbedding4
#print complementAmbient
#print identityAmbient
#print Row3Output
#print PlacementContractR3.spinesOfEdges
#check @BlockSpineInstances.blockSpine
#check @r2_spines_eq
#check @r2_lowSpinePi1Target_holds
#check @GeometricDualMeridian.loop_nullhomotopic
#print Poincare4D.Thm51Rows34.restrictSpines
#check @coordinatePlaneIntersections
#print axioms r2_lowSpinePi1Target_holds
