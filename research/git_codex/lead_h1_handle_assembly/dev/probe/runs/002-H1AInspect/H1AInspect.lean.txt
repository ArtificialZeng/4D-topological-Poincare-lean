import HTPFlow
import HTP2Center
import HTP2Radial
import HTAShrink
import HTAAdapt
import HLFMain
import HA4Tube
import HTEquivalence
import HCCollar
import HMNeatR21
import HMRetract2
import HGMain
import H1HandleReduceR21
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle
#check @ha_flowRegularityTarget_holds
#check @ha_centerChartTarget_holds
#check @ha_radialFieldTarget_holds
#check @hcCompactLevelCollarsTarget_holds
#check @handleCollarTarget_holds_of_compactLevelCollars
#check @handleTubularTarget_holds
#check @handleTubularTarget_iff_oneCore
#check @handleNeatModelTargetR21_holds
#check @modelRetractTarget_holds
#check @handleGlueTarget_holds
#check @handleModelExistsTargetR21_of_split
#check @handleNeatTargetR2_attach_of_splitR21
#check @improveTargets_of_splitR21
#print axioms Poincare4D.H1.Handle.handleTubularTarget_holds
