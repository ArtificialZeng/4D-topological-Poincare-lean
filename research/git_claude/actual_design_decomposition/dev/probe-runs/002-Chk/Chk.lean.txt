import DesignComplement
open Poincare4D
open FiniteBranchingPlumbingTower (LevelTree Vertex)
#check @ActualDepthDesign.actPath
#check @ActualSignedRamifiedDesignBridge.BoundarySphere
#print ActualSignedRamifiedDesignBridge.BoundarySphere
example (T : LevelTree) : T2Space ↑(ActualSignedRamifiedDesignBridge.BoundarySphere (ActualDepthDesign.rootN T)) := inferInstance
#check @ActualDesignComplement.designFamily
#check @FiniteBranchingPlumbingTower.LevelTree.children
