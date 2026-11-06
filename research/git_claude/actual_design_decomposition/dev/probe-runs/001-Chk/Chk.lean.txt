import DesignComplement
open Poincare4D
open FiniteBranchingPlumbingTower (LevelTree Vertex)
example (T : LevelTree) (D : ℕ) : Finite (Vertex T D) := inferInstance
example (T : LevelTree) : T2Space (ActualDesignComplement.BoundarySphere (ActualDesignComplement.rootN T)) := inferInstance
example : T2Space ActualDepthDesign.Parameters := inferInstance
example : CompactSpace ActualDepthDesign.Parameters := inferInstance
#check @exists_subset_nhds_of_isCompact'
#check @IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
#check @ActualDesignComplement.rootActualEnds
#print ActualDesignComplement.SupportedFamily.exteriorHomeomorph
#check @continuous_quot_lift
