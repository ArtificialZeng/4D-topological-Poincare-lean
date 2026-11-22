import R10FLiftR41

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Topology

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree)
open R10F.Corrected (FramedTower ClosedFrame)

variable {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q}

structure MarkedLiftLeaf {N : Type} [TopologicalSpace N] (F : FramedTower N Q)
    (S : SourceChoice Q hQ) where
  frame : ClosedFrame F
  covers : LiftConditions frame S.source

def MarkedLiftLeaf.mark {N : Type} [TopologicalSpace N] {F : FramedTower N Q}
    (S : SourceChoice Q hQ) (L : MarkedLiftLeaf F S) : Corrected.MarkedStageChoice F :=
  markedStage L.frame S.source L.covers.closed_range

def MarkedLiftLeaf.lift {N : Type} [TopologicalSpace N] {F : FramedTower N Q}
    (S : SourceChoice Q hQ) (L : MarkedLiftLeaf F S) : CollarLift (MarkedLiftLeaf.mark S L).collar S.source :=
  collarLiftOfConditions L.frame S.source L.covers

end Poincare4D.R10F.R41
