import B4XNative
import VAACollars
import Nov18SmoothStageClosed
import PlacementSuppliersR3
import R34Instances

/-!
# VAA Row 3 Consumers: emptiness of `MovedCores`, `Row3WhitneyDual`, `Row3AlgebraicDualOutput`
and consequences for frozen Row 3 / Row 4 targets.

Under `LowNonterminal Q 2` (in particular for any `GeometricTower Q 2`), `Row3Geometry Q` is empty
(`B4X.row3Geometry_isEmpty_of_lowNonterminal`). Consequently:
- `MovedCores E`, `Row3WhitneyDual R E`, and `Row3AlgebraicDualOutput R E` are uninhabited for any
  nonterminal 3-stage tower;
- `a9Target`, `torusTransverseOnceTarget`, and `row3AlgebraicDualTarget` are FALSE (refuted on an
  inhabited pinned `GeometricTower linearTree 2`);
- `lemma31MovesTarget`, `lemma31Target`, and `towerNeighbourhoodTarget` hold VACUOUSLY.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.VAA

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (GeometricTower correctedCalibration)
open Thm51Rows34 (LowNonterminal Row3Output linearTree linearTree_lowNonterminal)
open Thm51Rows34.R2
open Row4Design
open Row4Design.B4X (row3Geometry_isEmpty_of_lowNonterminal)

/-- An inhabited pinned 3-stage geometric tower over `linearTree`. -/
def linearTower2 : GeometricTower linearTree 2 where
  nonterminal _ _ := Nat.one_pos
  calibration := correctedCalibration
  spines := SpinesR3Assembly.finiteSpines linearTree 2
  smoothStage := (ParentCollarLead.smoothStageTarget_holds_nov18 linearTree 2).some

theorem linearTower2_blockPin : BlockPin linearTower2 :=
  fun d v => SpinesR3Assembly.finiteSpines_block linearTree 2 d v

/-- `MovedCores E` is empty whenever `LowNonterminal Q 2` holds (since `E : Row3Geometry Q` cannot exist). -/
theorem movedCores_isEmpty_of_lowNonterminal (Q : LevelTree) (hQ : LowNonterminal Q 2)
    (E : Row3Geometry Q) : IsEmpty (MovedCores E) :=
  ⟨fun _ => (row3Geometry_isEmpty_of_lowNonterminal Q hQ).false E⟩

/-- `Row3WhitneyDual R E` is empty whenever `LowNonterminal Q 2` holds. -/
theorem row3WhitneyDual_isEmpty_of_lowNonterminal (Q : LevelTree) (hQ : LowNonterminal Q 2)
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q) :
    IsEmpty (Row3WhitneyDual R E) :=
  ⟨fun _ => (row3Geometry_isEmpty_of_lowNonterminal Q hQ).false E⟩

/-- `Row3AlgebraicDualOutput R E` is empty whenever `LowNonterminal Q 2` holds. -/
theorem row3AlgebraicDualOutput_isEmpty_of_lowNonterminal (Q : LevelTree) (hQ : LowNonterminal Q 2)
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q) :
    IsEmpty (Row3AlgebraicDualOutput R E) :=
  ⟨fun _ => (row3Geometry_isEmpty_of_lowNonterminal Q hQ).false E⟩

/-- Frozen A9 (`Row4Design.a9Target`) is FALSE: it demands `E : Row3Geometry linearTree` for `linearTower2`. -/
theorem not_a9Target : ¬ Row4Design.a9Target := by
  intro h
  obtain ⟨_, E, _⟩ := h linearTree linearTower2 linearTower2_blockPin
  exact (row3Geometry_isEmpty_of_lowNonterminal linearTree (linearTree_lowNonterminal 2)).false E

/-- Frozen `R2.torusTransverseOnceTarget` is FALSE. -/
theorem not_torusTransverseOnceTarget : ¬ R2.torusTransverseOnceTarget := by
  intro h
  obtain ⟨E⟩ := h linearTree
  exact (row3Geometry_isEmpty_of_lowNonterminal linearTree (linearTree_lowNonterminal 2)).false E

/-- Frozen `R2.row3AlgebraicDualTarget` is FALSE. -/
theorem not_row3AlgebraicDualTarget : ¬ R2.row3AlgebraicDualTarget := by
  intro h
  obtain ⟨_, E, _⟩ := h linearTree (linearTree_lowNonterminal 2)
  exact (row3Geometry_isEmpty_of_lowNonterminal linearTree (linearTree_lowNonterminal 2)).false E

/-- Frozen B4a (`Row4Design.lemma31MovesTarget`) is VACUOUSLY TRUE. -/
theorem lemma31MovesTarget_vacuous : Row4Design.lemma31MovesTarget :=
  fun Q hQ _ E _ _ => ((row3Geometry_isEmpty_of_lowNonterminal Q hQ).false E).elim

/-- Frozen B4 (`Row4Design.lemma31Target`) is VACUOUSLY TRUE. -/
theorem lemma31Target_vacuous : Row4Design.lemma31Target :=
  fun Q hQ _ E _ _ => ((row3Geometry_isEmpty_of_lowNonterminal Q hQ).false E).elim

/-- Frozen B5 (`Row4Design.towerNeighbourhoodTarget`) is VACUOUSLY TRUE: `G : GeometricTower Q 2`
implies `LowNonterminal Q 2`, making `E : Row3Geometry Q` uninhabited. -/
theorem towerNeighbourhoodTarget_vacuous : Row4Design.towerNeighbourhoodTarget :=
  fun Q G _ E _ _ =>
    ((row3Geometry_isEmpty_of_lowNonterminal Q (fun d hd v => G.nonterminal ⟨d, by omega⟩ v)).false E).elim

/-- An inhabited pinned 4-stage geometric tower over `linearTree`. -/
def linearTower3 : GeometricTower linearTree 3 where
  nonterminal _ _ := Nat.one_pos
  calibration := correctedCalibration
  spines := SpinesR3Assembly.finiteSpines linearTree 3
  smoothStage := (ParentCollarLead.smoothStageTarget_holds_nov18 linearTree 3).some

theorem linearTower3_blockPin : BlockPin linearTower3 :=
  fun d v => SpinesR3Assembly.finiteSpines_block linearTree 3 d v

/-- Frozen `R2.cleanCollarTarget` is FALSE. -/
theorem not_cleanCollarTarget : ¬ R2.cleanCollarTarget := by
  intro h
  obtain ⟨_, _, I, _, _, _, _, _, ⟨C⟩⟩ := h linearTree linearTower3 linearTower3_blockPin
  exact (immersedCleanCollar_isEmpty_of_lowNonterminal (linearTree_lowNonterminal 3)
    linearTower3.smoothStage I).false C

/-- Frozen `Row4Design.cleanCollarStrong` is FALSE. -/
theorem not_cleanCollarStrong : ¬ Row4Design.cleanCollarStrong := by
  intro h
  obtain ⟨R, _, _, _, ⟨C⟩⟩ := h linearTree linearTower3 linearTower3_blockPin
  exact (immersedCleanCollar_isEmpty_of_lowNonterminal (linearTree_lowNonterminal 3)
    linearTower3.smoothStage R.into).false C

/-- Frozen B8 (`Row4Design.collarChainTarget`) is FALSE. -/
theorem not_collarChainTarget : ¬ Row4Design.collarChainTarget := by
  intro h
  obtain ⟨C⟩ := h linearTree linearTower3 linearTower3_blockPin 0
  exact (collarChain_isEmpty linearTower3 0).false C

end Poincare4D.VAA
