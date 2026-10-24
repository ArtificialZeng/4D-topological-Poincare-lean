import PairedCapMain
open Poincare4D
open FiniteBranchingPlumbingTower (LevelTree Vertex)
#print NativeImmersedCap.annulus
#check @ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus
#check @ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit
#check @ThreeStageSmoothAtlas.Incoming.fVal
#print ThreeStageSmoothAtlas.Incoming.fVal
#print ThreeStageSmoothAtlas.Incoming.ieSet
example (T : LevelTree) : T2Space (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion T) := inferInstance
#check @ActualTruncatedThirdCoreIncidence.continuous_thirdCoreTrack
#check @TorusNeighborhood.collarWidth
#print TorusNeighborhood.collarWidth
