import A9XNegativeCylinderTrack4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
open Set Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def bendCylinderBaseline {Q : LevelTree} (a : PortIndex Q 1) :
    C(unitInterval × coreCylinderDomain Q a,Stage Q 2) :=
  if h : Q.sign 1 a.1 a.2 = true then negativeBendCylinderTrack a h
  else (extendedCoreCylinderStage Q a).comp ⟨Prod.snd,continuous_snd⟩

theorem bendCylinderBaseline_negative {Q : LevelTree} (a : PortIndex Q 1)
    (h : Q.sign 1 a.1 a.2 = true) :
    bendCylinderBaseline a = negativeBendCylinderTrack a h :=
  dite_eq_left h

theorem bendCylinderBaseline_positive {Q : LevelTree} (a : PortIndex Q 1)
    (h : Q.sign 1 a.1 a.2 ≠ true) :
    bendCylinderBaseline a = (extendedCoreCylinderStage Q a).comp ⟨Prod.snd,continuous_snd⟩ :=
  dite_eq_right h

end Poincare4D.A9X
