import PinnedPantsRetractions

/-! The boundary relation of the actual compact circular pants. This follows
ClosedTerminalFinitePantsRelations:315--420, excluding its unrelated generation
claim. Actual semicircles, normalized translations and radial half-domain
homotopy equivalences supply the relation internally. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open DifferentialGeometry.Topology
open scoped ContinuousMap Topology unitInterval
namespace Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants

def outerConnector : Path closedPantsBase.1 (closedPantsCircle 0 1) :=
  (preRotateHomotopy (closedPantsCircle 0) pantsQuarter).symm.evalAt 1

theorem outerConnector_marked :
    markedMap (closedPantsCircle 0) 1 outerConnector
      (FundamentalGroup.fromPath ⟦circleLoop⟧) =
      FundamentalGroup.map closedPantsOuter 1 (FundamentalGroup.fromPath ⟦circleLoop⟧) := by
  exact (map_homotopy_transport closedPantsOuter (closedPantsCircle 0)
    (preRotateHomotopy (closedPantsCircle 0) pantsQuarter).symm 1
    (FundamentalGroup.fromPath ⟦circleLoop⟧)).symm

def leftHalfConnector : Path (interToLeft closedPantsLeft closedPantsRight closedPantsBase)
    (closedPantsLeftCircle 1) := PathConnectedSpace.somePath _ _
def rightHalfConnector : Path (interToRight closedPantsLeft closedPantsRight closedPantsBase)
    (closedPantsRightCircle 1) := PathConnectedSpace.somePath _ _

theorem leftHalf_eq_inverse :
    FundamentalGroup.fromPath ⟦closedPantsLoopLeft⟧ =
      (markedMap closedPantsLeftCircle 1 leftHalfConnector
        (FundamentalGroup.fromPath ⟦circleLoop⟧))⁻¹ := by
  apply injective_circleRead closedPantsLeftCircle
    ((closedPantsRetraction 2 (by decide)).comp (subsetToAmbient closedPantsLeft))
    leftHalfConnector (bijective_map_closedPantsLeftCircle 1) leftRetraction_circle
  rw [leftHalf_generator,map_inv,circleRead_marked,leftRetraction_circle,circleRead_id]

theorem rightHalf_eq_inverse :
    FundamentalGroup.fromPath ⟦closedPantsLoopRight⟧ =
      (markedMap closedPantsRightCircle 1 rightHalfConnector
        (FundamentalGroup.fromPath ⟦circleLoop⟧))⁻¹ := by
  apply injective_circleRead closedPantsRightCircle
    ((closedPantsRetraction 1 (by decide)).comp (subsetToAmbient closedPantsRight))
    rightHalfConnector (bijective_map_closedPantsRightCircle 1) rightRetraction_circle
  rw [rightHalf_generator,map_inv,circleRead_marked,rightRetraction_circle,circleRead_id]

/-- Literal mapped half-domain path, with its endpoint transported by the
proved equality of whole boundary maps. -/
def leftMarkedData : { β : Path closedPantsBase.1 (closedPantsCircle 2 1) //
    FundamentalGroup.map (subsetToAmbient closedPantsLeft) _
      (markedMap closedPantsLeftCircle 1 leftHalfConnector
        (FundamentalGroup.fromPath ⟦circleLoop⟧)) =
      markedMap (closedPantsCircle 2) 1 β (FundamentalGroup.fromPath ⟦circleLoop⟧) } := by
  rw [←closedPantsLeftCircle_toAmbient]
  refine ⟨leftHalfConnector.map (subsetToAmbient closedPantsLeft).continuous, ?_⟩
  unfold markedMap
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom]
  rw [changeBasepoint_map]
  change fundamentalGroupChangeBasepoint _
    (FundamentalGroup.map (subsetToAmbient closedPantsLeft) _
      (FundamentalGroup.map closedPantsLeftCircle 1 _)) =
    fundamentalGroupChangeBasepoint _
      (FundamentalGroup.map ((subsetToAmbient closedPantsLeft).comp closedPantsLeftCircle) 1 _)
  rw [fundamentalGroup_map_comp]
  rfl

def rightMarkedData : { β : Path closedPantsBase.1 (closedPantsCircle 1 1) //
    FundamentalGroup.map (subsetToAmbient closedPantsRight) _
      (markedMap closedPantsRightCircle 1 rightHalfConnector
        (FundamentalGroup.fromPath ⟦circleLoop⟧)) =
      markedMap (closedPantsCircle 1) 1 β (FundamentalGroup.fromPath ⟦circleLoop⟧) } := by
  rw [←closedPantsRightCircle_toAmbient]
  refine ⟨rightHalfConnector.map (subsetToAmbient closedPantsRight).continuous, ?_⟩
  unfold markedMap
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom]
  rw [changeBasepoint_map]
  change fundamentalGroupChangeBasepoint _
    (FundamentalGroup.map (subsetToAmbient closedPantsRight) _
      (FundamentalGroup.map closedPantsRightCircle 1 _)) =
    fundamentalGroupChangeBasepoint _
      (FundamentalGroup.map ((subsetToAmbient closedPantsRight).comp closedPantsRightCircle) 1 _)
  rw [fundamentalGroup_map_comp]
  rfl

def holeLeftConnector := leftMarkedData.val
def holeRightConnector := rightMarkedData.val

theorem map_left_marked :
    FundamentalGroup.map (subsetToAmbient closedPantsLeft) _
      (markedMap closedPantsLeftCircle 1 leftHalfConnector (FundamentalGroup.fromPath ⟦circleLoop⟧)) =
      markedMap (closedPantsCircle 2) 1 holeLeftConnector (FundamentalGroup.fromPath ⟦circleLoop⟧) :=
  leftMarkedData.property

theorem map_right_marked :
    FundamentalGroup.map (subsetToAmbient closedPantsRight) _
      (markedMap closedPantsRightCircle 1 rightHalfConnector (FundamentalGroup.fromPath ⟦circleLoop⟧)) =
      markedMap (closedPantsCircle 1) 1 holeRightConnector (FundamentalGroup.fromPath ⟦circleLoop⟧) :=
  rightMarkedData.property

def boundaryConnector : (j : Fin 3) → Path closedPantsBase.1 (closedPantsCircle j 1) :=
  Fin.cases outerConnector (Fin.cases holeRightConnector (Fin.cases holeLeftConnector (fun j => Fin.elim0 j)))

/-- CCW outer circle, CW left and right holes, retaining reference order 0,2,1.
This is a theorem of the actual circular-hole domain, with no boundary word input. -/
theorem closedPants_boundary_relation :
    let x := fun j : Fin 3 => markedMap (closedPantsCircle j) 1 (boundaryConnector j)
      (FundamentalGroup.fromPath ⟦circleLoop⟧)
    x 0*x 2*x 1 = 1 := by
  change (markedMap (closedPantsCircle 0) 1 outerConnector _)*
    (markedMap (closedPantsCircle 2) 1 holeLeftConnector _)*
    (markedMap (closedPantsCircle 1) 1 holeRightConnector _) = 1
  rw [outerConnector_marked,closedPantsOuter_map_circleLoop,
    ←map_closedPantsLoopLeft,←map_closedPantsLoopRight,leftHalf_eq_inverse,rightHalf_eq_inverse,
    map_inv,map_inv,map_left_marked,map_right_marked]
  simp only [id_eq]
  group

end Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants
