import R3CAssemblyR31

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Thm51Rows34.R2 (BlockPin)
open B7Theorem42Actual
open Row4Design (theorem41Strong)

abbrev unary := SmoothStageLead.unaryTree
abbrev unaryHost := Row34R3.pinnedTower unary 3 (Row34R3.unary_low 3)
def unaryPort : PortIndex unary 0 := ⟨(0 : Fin 1),(0 : Fin 1)⟩

theorem unarySubTower : Nonempty (SubTower (m := 2) (G := unaryHost) unaryPort) :=
  subTowerTarget_holds unary 2 unaryHost (Row34R3.pinnedTower_pin _ _ _) unaryPort

/-- The root piece, chosen before any branch reembedding, is occupied,
embedded, and has exactly the incoming mark on the physical boundary. -/
theorem actual_thinnedRoot_has_mark {Q : LevelTree} (G : GeometricTower Q 3) :
    let K := certifiedCollars Q
    let R := rootMap G K
    IsEmbedding R ∧ range R ∩ physicalBoundary Q 3 = range (rootMark Q 3) ∧
      (range R).Nonempty := by
  dsimp only
  let H := thinnedRoot G (certifiedCollars Q)
  have hp := H.into_embedding (half Q) (half_pos Q) (half_lt_one Q)
  have hm := H.boundary_overlap (half Q) (half_pos Q) (half_lt_one Q)
  refine ⟨hp,hm,?_⟩
  let p : RootTorus Q := (⟨(FiniteKinkPorts.outerRadius
    (CoreCassonTarget.rootKinks Q) : ℂ), by
      rw [mem_sphere_zero_iff_norm]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le]⟩,GlobalPlumbingCore.normalZero)
  have hmem : rootMark Q 3 p ∈ range (rootMap G (certifiedCollars Q)) ∩ physicalBoundary Q 3 :=
    by
      change rootMark Q 3 p ∈ range (H.into (half Q) (half_pos Q) (half_lt_one Q)) ∩ physicalBoundary Q 3
      rw [hm]
      exact mem_range_self p
  exact ⟨_,hmem.1⟩

theorem actual_graft_from_41 {Q : LevelTree} (h41 : theorem41Strong)
    (G : GeometricTower Q 3) (pin : BlockPin G) : Nonempty (Graft h41 G pin) :=
  ⟨actualGraft h41 G pin⟩

end Poincare4D.Row34R31
