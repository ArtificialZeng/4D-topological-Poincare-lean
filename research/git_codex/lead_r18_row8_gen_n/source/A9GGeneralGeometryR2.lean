import A9GCoreDisjoint
import A9GCrossingsAndBase
import A9YPinsR2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Topology

namespace Poincare4D.A9G
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open A9X A9Y

/-! ### T1 Gate Root: General assembly of `Row3GeometryR32 Q S joinSupportR2` -/

/-- **T1 gate root**: general assembly of `Row3GeometryR32 Q S joinSupportR2` for an arbitrary
`LevelTree Q` with a reference port `a₀ : PortIndex Q 1` and `SeamRead S` (no uniqueness or
`LowNonterminal` hypotheses). -/
def generalCollarGeometryR2 {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a₀ : PortIndex Q 1)
    (C : OrientedCharts A9Y.FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular) :
    Row3GeometryR32 Q S joinSupportR2 where
  charts := C
  compatible := hC
  interior_covered := hcover
  base := (collarPortParams S hSeam a₀).collarCore 0
  core a := (collarPortParams S hSeam a).collarCore
  core_proper a := (collarPortParams S hSeam a).collarCore_proper
  core_off_boundary a z := (collarPortParams S hSeam a).collarCore_off_boundary z
  core_disjoint a b hab := collarCore_disjoint S hSeam a b hab
  core_track a := (collarPortParams S hSeam a).collarTrack
  core_track_proper a := (collarPortParams S hSeam a).collarTrack_proper
  core_track_zero a z := (collarPortParams S hSeam a).collarTrack_zero z
  core_track_one a z := (collarPortParams S hSeam a).collarTrack_one z
  bend_closed := joinSupportR2_closed
  core_track_fixed a m z hz := (collarPortParams S hSeam a).collarTrack_fixed m z hz
  core_immersion a := (collarPortParams S hSeam a).collarCoreImmersion C hC hcover
  core_regular _ := rfl
  crossings a := collarCore_normalCrossings_general S hSeam a C hC hcover
  core_based a := collarCore_based S hSeam a₀ a
  torus_radius := Row34R3.witnessedRadius
  torus_radius_mem := Row34R3.witnessedRadius_mem
  torus := joinedTorus
  torus_eq _ _ := rfl
  torus_immersion := joinedTorusImmersion S C hC hcover
  torus_regular _ := rfl
  single a := (collarPortParams S hSeam a).collarCore_transverseSingle C hC hcover
  other_core a b hab := joinedTorus_disjoint_collarCore S hSeam a b hab

/-! ### T2: Universal inhabitant for every tree with a level-1 port, and concrete multi-port witness -/

/-- Canonical stage chosen from `Poincare4D.A9Y.smoothStageWithSeamRead Q 2`. -/
def anyTreeStageR2 (Q : LevelTree) : SmoothStage Q 2 :=
  (smoothStageWithSeamRead Q 2).choose

theorem anyTreeStageR2_seamRead (Q : LevelTree) : SeamRead (anyTreeStageR2 Q) :=
  (smoothStageWithSeamRead Q 2).choose_spec

/-- Canonical oriented root atlas `orientedStageInteriorAtlas` anchored at `a₀`. -/
def anyTreeAtlasR2 (Q : LevelTree) (a₀ : PortIndex Q 1) :
    OrientedCharts A9Y.FourSpace (Handle Q) :=
  orientedStageInteriorAtlas (anyTreeStageR2 Q)
    (stageInteriorReference_actual (anyTreeStageR2 Q) a₀)

/-- Universal inhabitant of `Row3GeometryR32` for EVERY tree `Q : LevelTree` with a level-1 port `a₀`. -/
def anyTreeGeometryR2 (Q : LevelTree) (a₀ : PortIndex Q 1) :
    Row3GeometryR32 Q (anyTreeStageR2 Q) joinSupportR2 :=
  generalCollarGeometryR2 (anyTreeStageR2 Q) (anyTreeStageR2_seamRead Q) a₀
    (anyTreeAtlasR2 Q a₀)
    (orientedStageInteriorAtlas_compatible _ _)
    (orientedStageInteriorAtlas_cover _ _)

/-- Concrete multi-port tree with:
- two depth-1 vertices (`width 1 = 2`);
- two sibling ports on depth-1 vertex `0` of OPPOSITE kink signs (`false` and `true`) with child
  kink counts `2` and `0`;
- a third port on depth-1 vertex `1` of sign `true` with child kink count `1`. -/
def dualSignMultiPortTree : LevelTree where
  width
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | _ + 3 => 3
  width_zero := rfl
  kinkCount
    | 0, _ => 2
    | 1, v => if v.val = 0 then 2 else 1
    | 2, v => if v.val = 0 then 2 else if v.val = 1 then 0 else 1
    | _ + 3, _ => 1
  sign
    | 0, _, _ => false
    | 1, v, k => if v.val = 0 then (if k.val = 0 then false else true) else true
    | 2, _, _ => false
    | _ + 3, _, _ => false
  children
    | 0 =>
      { toFun := fun i => ⟨⟨0, by decide⟩, i⟩
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨v, k⟩ => by fin_cases v; rfl }
    | 1 =>
      { toFun := fun i =>
          if i.val = 0 then ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
          else if i.val = 1 then ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
          else ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
        invFun := fun p =>
          if p.1.val = 0 then (if p.2.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
          else ⟨2, by decide⟩
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨v, k⟩ => by fin_cases v <;> fin_cases k <;> rfl }
    | 2 =>
      { toFun := fun i =>
          if i.val = 0 then ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
          else if i.val = 1 then ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
          else ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
        invFun := fun p =>
          if p.1.val = 0 then (if p.2.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
          else ⟨2, by decide⟩
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨v, k⟩ => by fin_cases v <;> fin_cases k <;> rfl }
    | _ + 3 =>
      { toFun := fun i => ⟨i, ⟨0, Nat.zero_lt_one⟩⟩
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨v, k⟩ => by fin_cases k; rfl }

def multiPortA : PortIndex dualSignMultiPortTree 1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
def multiPortB : PortIndex dualSignMultiPortTree 1 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
def multiPortC : PortIndex dualSignMultiPortTree 1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩

theorem multiPortA_ne_multiPortB : multiPortA ≠ multiPortB := by decide
theorem multiPortA_same_block_B : multiPortA.1 = multiPortB.1 := rfl
theorem multiPortA_diff_block_C : multiPortA.1 ≠ multiPortC.1 := by decide
theorem multiPortA_sign : dualSignMultiPortTree.sign 1 multiPortA.1 multiPortA.2 = false := rfl
theorem multiPortB_sign : dualSignMultiPortTree.sign 1 multiPortB.1 multiPortB.2 = true := rfl
theorem multiPortA_childCount : childCount dualSignMultiPortTree 1 multiPortA = 2 := rfl
theorem multiPortB_childCount : childCount dualSignMultiPortTree 1 multiPortB = 0 := rfl
theorem multiPortC_childCount : childCount dualSignMultiPortTree 1 multiPortC = 1 := rfl

def multiPortStageR2 : SmoothStage dualSignMultiPortTree 2 :=
  anyTreeStageR2 dualSignMultiPortTree

/-- **T2 non-vacuity witness (CLOSED TERM)**: inhabitant of `Row3GeometryR32` on
`dualSignMultiPortTree` using `smoothStageWithSeamRead` and `orientedStageInteriorAtlas`. -/
def multiPortGeometryR2 :
    Row3GeometryR32 dualSignMultiPortTree multiPortStageR2 joinSupportR2 :=
  anyTreeGeometryR2 dualSignMultiPortTree multiPortA

end Poincare4D.A9G
