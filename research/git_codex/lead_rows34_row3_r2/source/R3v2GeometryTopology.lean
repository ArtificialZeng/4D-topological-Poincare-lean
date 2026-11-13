import R3v2Transfer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3

/-- The prescribed torus, with values in the exact revised complement. -/
def r2_torus (T : LevelTree) (a : PortIndex T 1) : C(S1 × S1,Complement T) :=
  ⟨fun p => ⟨distinguishedTorus T 2 1 one_le_two a.1 a.2 p,
      r2_torusOffTarget_holds T a.1 a.2 p⟩,
    (distinguishedTorus T 2 1 one_le_two a.1 a.2).continuous.subtype_mk _⟩

theorem r2_torus_eq (T : LevelTree) (a : PortIndex T 1) (p : S1 × S1) :
    (r2_torus T a p).val = distinguishedTorus T 2 1 one_le_two a.1 a.2 p := rfl

theorem r2_torus_forced {T : LevelTree} (E : Row3Geometry T) (a : PortIndex T 1) :
    E.torus a = r2_torus T a := by
  apply ContinuousMap.ext
  intro p
  exact Subtype.ext (E.torus_eq a p)

/-- The compact geometric support before deletion of the lower spine. -/
def r2_extendedCoreSupport (T : LevelTree) (a : PortIndex T 1) : Set (Stage T 2) :=
  coreIn T 2 2 le_rfl ((T.children 1).symm a) ∪
    range ((blockIn T 2 1 one_le_two a.1).comp
      (connecting (SpinesR3Assembly.finiteSpines T 2) (1 : Fin 2) a))

theorem r2_extendedCoreSupport_compact (T : LevelTree) (a : PortIndex T 1) :
    IsCompact (r2_extendedCoreSupport T a) := by
  apply IsCompact.union
  · exact isCompact_range ((blockIn T 2 2 le_rfl ((T.children 1).symm a)).comp
      (FiniteKinkCore.coreDisk (T.sign 2 ((T.children 1).symm a)))).continuous
  · exact isCompact_range ((blockIn T 2 1 one_le_two a.1).comp
      (connecting (SpinesR3Assembly.finiteSpines T 2) (1 : Fin 2) a)).continuous

theorem r2_extendedCoreSet_eq (T : LevelTree) (a : PortIndex T 1) :
    extendedCoreSet T a = r2_extendedCoreSupport T a \
      lowerSpine (SpinesR3Assembly.finiteSpines T 2) 1 := rfl

/-- The exact extended-core carrier is closed in the revised complement. -/
theorem r2_extendedCore_closed (T : LevelTree) (a : PortIndex T 1) :
    IsClosed {x : Complement T | x.val ∈ extendedCoreSet T a} := by
  have he : {x : Complement T | x.val ∈ extendedCoreSet T a} =
      Subtype.val ⁻¹' r2_extendedCoreSupport T a := by
    ext x
    exact and_iff_left x.property
  rw [he]
  exact (r2_extendedCoreSupport_compact T a).isClosed.preimage continuous_subtype_val

end Poincare4D.Thm51Rows34.R2
