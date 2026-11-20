import A9XCoreSupport3
import A9XCoreParam3

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

def actualExtendedCore (Q : LevelTree) (a : PortIndex Q 1) : C(Plane, Complement Q) :=
  corePlaneMap (FiniteKinkPorts.outerRadius_pos _) (extendedCoreDiskStage Q a)
    (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a)
    (extendedCoreDiskStage_off Q a) (fun p hp => extendedCoreCylinderStage_off Q a p.1 p.2 hp)

theorem actualExtendedCore_proper (Q : LevelTree) (a : PortIndex Q 1) :
    IsProperMap (actualExtendedCore Q a) :=
  corePlaneMap_proper (FiniteKinkPorts.outerRadius_pos _) (extendedCoreDiskStage Q a)
    (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a)
    (extendedCoreDiskStage_off Q a) (fun p hp => extendedCoreCylinderStage_off Q a p.1 p.2 hp)
    (extendedCoreCylinderStage_zero Q a)

theorem actualExtendedCore_image (Q : LevelTree) (a : PortIndex Q 1) :
    Subtype.val '' range (actualExtendedCore Q a) = extendedCoreSet Q a := by
  rw [extendedCoreCarrier_eq]
  exact corePlaneMap_range (FiniteKinkPorts.outerRadius_pos _) (extendedCoreDiskStage Q a)
    (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a)
    (extendedCoreDiskStage_off Q a) (fun p hp => extendedCoreCylinderStage_off Q a p.1 p.2 hp)
    (extendedCoreCylinderStage_zero Q a)

theorem actualExtendedCore_contains_cylinder (Q : LevelTree) (a : PortIndex Q 1)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    (t : unitInterval) (ht : 0 < t.val) :
    ∃ p : Plane, (actualExtendedCore Q a p).val = extendedCoreCylinderStage Q a (z,t) := by
  have he : extendedCoreCylinderStage Q a (z,t) ∈ extendedCoreSet Q a := by
    rw [extendedCoreCarrier_eq]
    exact ⟨Or.inr (mem_range_self (z,t)),extendedCoreCylinderStage_off Q a z t ht⟩
  rw [← actualExtendedCore_image] at he
  obtain ⟨p,⟨q,rfl⟩,hq⟩ := he
  exact ⟨q,hq⟩

abbrev unaryTower := SmoothStageLead.unaryTree

private def unaryVertex : FiniteBranchingPlumbingTower.Vertex unaryTower 1 := (0 : Fin 1)

def unaryPort : PortIndex unaryTower 1 := ⟨unaryVertex,(0 : Fin 1)⟩

theorem unaryPort_unique (a : PortIndex unaryTower 1) : a = unaryPort := by
  rcases a with ⟨v,k⟩
  have he : v = unaryVertex := @Subsingleton.elim (Fin 1) inferInstance _ _
  subst v
  have he' : k = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  subst k
  rfl

def unaryCoreBase : Complement unaryTower := actualExtendedCore unaryTower unaryPort 0

def unaryCoreBased (a : PortIndex unaryTower 1) :
    BasedSurface (actualExtendedCore unaryTower a) unaryCoreBase := by
  rw [unaryPort_unique a]
  exact ⟨0,Path.refl _,fun z => Path.segment (0 : ℂ) z⟩

/-- Checks that all constructions here actually specialize to the pinned
positive-kink tower at a specified port. -/
theorem pinnedCoreTorusWitness :
    Nonempty {G : GeometricTower unaryTower 2 // BlockPin G} ∧
      ∃ a : PortIndex unaryTower 1,
        IsProperMap (actualExtendedCore unaryTower a) ∧
        Subtype.val '' range (actualExtendedCore unaryTower a) = extendedCoreSet unaryTower a ∧
        Nonempty (BasedSurface (actualExtendedCore unaryTower a) unaryCoreBase) ∧
        ∃ S : ImmersedSurface
            (complementAmbient (SpinesR3Assembly.finiteSpines unaryTower 2) 1 (nativePortAtlas a))
            (A9A.inwardTorus unaryTower Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds a),
          S.source.regular = univ := by
  exact ⟨Row34R3.pinnedTower_nonempty _ _ (Row34R3.unary_low _),unaryPort,
    actualExtendedCore_proper _ _,actualExtendedCore_image _ _,⟨unaryCoreBased _⟩,
    actualInwardTorusImmersion _ _ _ _ _,rfl⟩

end Poincare4D.A9X
