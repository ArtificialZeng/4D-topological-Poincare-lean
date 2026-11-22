import H2NFitR2
import H2NLayoutOf
import H2NA2R2
import H2NChartsR2
import H2NSlabChartsR2
import H2NWallReadR2
import H2NWallChartCore
import H2NWallChartsR2
import H2NModelBridge
import H2NBallModel
import H2NBallCollars
import H2NSlabCollarR2
import H2NSlabBandsR2
import H2NDisjointBands
import H2NDisjointSupply
import H2NSlabSupplyR2
import H2NSlabRolesR2
import H2NChamberPieceR2
import H2NChamberBevelR2
import H2NChamberFacesR2
import H2NFlowCollar
import H2NChamberLocalR2
import H2NChamberDepthR2
import H2NChamberGermR2
import H2NChamberFaceChartsR2

/-! Independent kernel audit of all parent + `t4` + `t5` official modules simultaneously. -/

#check @Poincare4D.H2N.slabTriadR2_collarData_exists
#check @Poincare4D.H2N.ySlabMarksR2_collarData_exists
#check @Poincare4D.H2N.qSlabMarksR2_collarData_exists
#check @Poincare4D.H2N.jointMarkSupplyR2OfChambers
#check @Poincare4D.H2N.a3_on_jointR2_of_chambers
#check @Poincare4D.H2N.yChamber_piece
#check @Poincare4D.H2N.qChamber_piece
#check @Poincare4D.H2N.qChamber_zero_bevel_nonempty
#check @Poincare4D.H2N.collaredFace_of_flow
#check @Poincare4D.H2N.yChamber_flowData
#check @Poincare4D.H2N.qChamber_flowData
#check @Poincare4D.H2N.chamber_faceCharts
#check @Poincare4D.H2N.chamber_side_nonempty

#print axioms Poincare4D.H2N.slabTriadR2_collarData_exists
#print axioms Poincare4D.H2N.a3_on_jointR2_of_chambers
#print axioms Poincare4D.H2N.qChamber_zero_bevel_nonempty
#print axioms Poincare4D.H2N.collaredFace_of_flow
#print axioms Poincare4D.H2N.yChamber_flowData
#print axioms Poincare4D.H2N.qChamber_flowData
#print axioms Poincare4D.H2N.chamber_faceCharts
#print axioms Poincare4D.H2N.chamber_side_nonempty
