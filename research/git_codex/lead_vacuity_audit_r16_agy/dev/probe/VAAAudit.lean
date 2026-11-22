import VAAInhabitedInputs
import VAAShrinkingInput
import VAANodeBlockResident
import VAACollars
import VAAWedgeAnalytic
import VAARestrictedTower
import VAARow3Consumers
import VAAGraftUnconditional

open Lean Elab Command
open Poincare4D Poincare4D.VAA
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (Handle SmoothStage GeometricTower)
open Poincare4D.Thm51Rows34 (LowNonterminal Row3Output InternalTower zeroTree)
open Poincare4D.Thm51Rows34.R2 (BlockPin FourSpace OrientedCharts RootChartsCompatible
  Row3Geometry Row3AlgebraicDualOutput ImmersedCleanCollar firstPlaneImmersion)
open Poincare4D.Row4Design (NormalCrossings Row3WhitneyDual MovedCores SubTower Graft
  Reembedding RestrictedTower PortCollar CollarChain TriangularStage TerminalTower)

-- Exact-type checks for all settled T2 inputs and vacuity/refutation theorems
example {Q : LevelTree} {m : ℕ} (S : SmoothStage Q m) :
    ∃ charts : OrientedCharts FourSpace (Handle Q), RootChartsCompatible S charts :=
  rootChartsCompatible_inhabited S

example : Nonempty (NormalCrossings firstPlaneImmersion) := normalCrossings_inhabited
example (m n : ℕ) : Nonempty (InternalTower zeroTree m zeroTree n) := internalTower_zeroTree_inhabited m n
example {Q : LevelTree} {m : ℕ} (G : GeometricTower Q m) (pin : BlockPin G) :
    ∃ G' : TerminalTower Q m, G'.Pin := terminalTower_inhabited G pin
example : Nonempty (AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere) :=
  admissibleDiagram_inhabited

example {Q T : LevelTree} (hQ : LowNonterminal Q 3) (S : SmoothStage Q 3) (I : InternalTower Q 3 T 3) :
    IsEmpty (ImmersedCleanCollar S I) := immersedCleanCollar_isEmpty_of_lowNonterminal hQ S I

example {Q' T' Q : LevelTree} (hQ : LowNonterminal Q 3) (S' : SmoothStage Q' 3)
    (I' : InternalTower Q' 3 T' 3) (p : PortIndex Q 3 → PortIndex Q' 3) :
    IsEmpty (PortCollar S' I' Q p) := portCollar_isEmpty_of_lowNonterminal hQ S' I' p

example {Q : LevelTree} (G : GeometricTower Q 3) (w : ℕ) : IsEmpty (CollarChain G w) :=
  collarChain_isEmpty G w

example : Row4Design.collarChainStepTarget := collarChainStepTarget_vacuous
example : Row4Design.triangularStageTarget := triangularStageTarget_vacuous

example (m : ℕ) : IsEmpty (RestrictedTower (linearCanonicalTower m)) :=
  restrictedTower_linearCanonicalTower_isEmpty m

example : ¬ Row4Design.restrictTowerTarget := not_restrictTowerTarget

example (G₃ : RestrictedTower (m := 3) (linearCanonicalTower 3)) :
    IsEmpty (TriangularStage (linearCanonicalTower 3) G₃) :=
  triangularStage_linearCanonicalTower_isEmpty G₃

example (Q : LevelTree) (hQ : LowNonterminal Q 2) (E : Row3Geometry Q) : IsEmpty (MovedCores E) :=
  movedCores_isEmpty_of_lowNonterminal Q hQ E

example (Q : LevelTree) (hQ : LowNonterminal Q 2)
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q) :
    IsEmpty (Row3WhitneyDual R E) := row3WhitneyDual_isEmpty_of_lowNonterminal Q hQ R E

example (Q : LevelTree) (hQ : LowNonterminal Q 2)
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q) :
    IsEmpty (Row3AlgebraicDualOutput R E) := row3AlgebraicDualOutput_isEmpty_of_lowNonterminal Q hQ R E

example : ¬ Row4Design.a9Target := not_a9Target
example : ¬ Thm51Rows34.R2.torusTransverseOnceTarget := not_torusTransverseOnceTarget
example : ¬ Thm51Rows34.R2.row3AlgebraicDualTarget := not_row3AlgebraicDualTarget
example : Row4Design.lemma31MovesTarget := lemma31MovesTarget_vacuous
example : Row4Design.lemma31Target := lemma31Target_vacuous
example : Row4Design.towerNeighbourhoodTarget := towerNeighbourhoodTarget_vacuous
example : ¬ Thm51Rows34.R2.cleanCollarTarget := not_cleanCollarTarget
example : ¬ Row4Design.cleanCollarStrong := not_cleanCollarStrong
example : ¬ Row4Design.collarChainTarget := not_collarChainTarget

example {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m + 1))
    (P : ∀ a : PortIndex Q 0, SubTower G a) (J : ∀ a : PortIndex Q 0, Reembedding (P a).tower m) :
    IsEmpty (Graft G P J) := graft_isEmpty G P J

example : Row4Design.graftPi1Target := graftPi1Target_vacuous
example : Row4Design.addendumSevenTarget := addendumSevenTarget_vacuous

run_cmd do
  let env ← getEnv
  let moduleNames := #[
    `VAAInhabitedInputs, `VAAShrinkingInput, `VAANodeBlockResident, `VAACollars,
    `VAAWedgeAnalytic, `VAARestrictedTower, `VAARow3Consumers, `VAAGraftUnconditional
  ]
  let mut pending : Array Name := #[]
  for mod in moduleNames do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {mod}"
    unless !data.constNames.isEmpty do throwError "Empty module {mod}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected origin for {name}"
      let some info := env.find? name | throwError "Missing owned constant {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned constant {name}"
      pending := pending.push name
    logInfo m!"VAA module {mod}: {data.constNames.size} constants"
  let owned := pending.size
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[
    ``rootChartsCompatible_inhabited, ``normalCrossings_inhabited,
    ``internalTower_zeroTree_inhabited, ``terminalTower_inhabited,
    ``admissibleDiagram_inhabited, ``immersedCleanCollar_isEmpty_of_lowNonterminal,
    ``portCollar_isEmpty_of_lowNonterminal, ``collarChain_isEmpty,
    ``collarChainStepTarget_vacuous, ``triangularStageTarget_vacuous,
    ``restrictedTower_linearCanonicalTower_isEmpty, ``not_restrictTowerTarget,
    ``triangularStage_linearCanonicalTower_isEmpty, ``movedCores_isEmpty_of_lowNonterminal,
    ``row3WhitneyDual_isEmpty_of_lowNonterminal, ``row3AlgebraicDualOutput_isEmpty_of_lowNonterminal,
    ``not_a9Target, ``not_torusTransverseOnceTarget, ``not_row3AlgebraicDualTarget,
    ``lemma31MovesTarget_vacuous, ``lemma31Target_vacuous, ``towerNeighbourhoodTarget_vacuous,
    ``not_cleanCollarTarget, ``not_cleanCollarStrong, ``not_collarChainTarget,
    ``graft_isEmpty, ``graftPi1Target_vacuous, ``addendumSevenTarget_vacuous
  ]
  for name in roots do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do throwError "Unaccepted axioms in {name}: {axioms}"
    logInfo m!"VAA root {name}: {axioms}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing dependency {name}"
      if info.isUnsafe || info.isPartial then throwError "Unaccepted closure constant {name}"
      if info.isAxiom then
        unless allowed.contains name do throwError "Unaccepted closure axiom {name}"
        axioms := axioms.insert name
      let values := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        unless seen.contains dependency do pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          unless seen.contains dependency do pending := pending.push dependency
  logInfo m!"VAA exact types and closure passed: {owned} owned constants, {seen.size} closure constants, axioms {axioms.toArray}"
