import Row3Output
import Lean

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open Poincare4D Poincare4D.Thm51Rows34
open Poincare4D.PlacementContractR3
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

example (T : LevelTree) (hT : LowNonterminal T 2)
    (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) :
    TorusCompression (row3Torus T v k) := row3Compression T hT v k
example (T : LevelTree) (hT : LowNonterminal T 2)
    (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) :
    C(UnitDisk,SpineComplement (carriedSpines T 2) 1) := row3DualCap T hT v k
example (T : LevelTree) (hT : LowNonterminal T 2)
    (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) (w : S1) :
    row3DualCap T hT v k (rim w) = row3Torus T v k (one,w) := row3DualCap_boundary T hT v k w
example : row3OutputTarget := row3OutputTarget_holds
example : secondMeridianNullTarget := row3SecondMeridianNullTarget_holds
example : lowSpinePi1Target := row3LowSpinePi1Target_holds

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`Row3LowNonterminal, `Row3Caps, `Row3Output]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ names
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_CONSTANT {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let walk (roots : Array Name) : CommandElabM (Nat × Array Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    let mut axioms : Array Name := #[]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
        if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_PARTIAL_IN_CLOSURE {n}"
        if ci.isAxiom then
          unless allowed.contains n do throwError "NONSTANDARD_AXIOM {n}"
          axioms := axioms.push n
        pending := pending ++ ci.type.getUsedConstants
        if let some value := ci.value? (allowOpaque := true) then
          pending := pending ++ value.getUsedConstants
        match ci with
        | .inductInfo v => pending := pending ++ v.ctors.toArray
        | .recInfo v =>
          for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
        | _ => pure ()
    return (seen.size,axioms)
  let ns := `Poincare4D.Thm51Rows34
  for short in #[`row3MeridianFilling, `row3SourceMeridianNull,
      `secondMeridianFilling_of_lowNonterminal, `row3SecondMeridianNullTarget_holds,
      `row3SlicePathRigid, `row3CollarFreeGoodBasis, `row3CollarInjObligation,
      `row3LowSpinePi1Source, `lowSpinePi1_of_lowNonterminal, `row3LowSpinePi1Target_holds,
      `firstGenerator_null, `secondGenerator_null, `row3Compression,
      `row3DualCap, `row3DualCap_boundary, `row3OutputTarget_holds] do
    let root := ns ++ short
    unless owned.contains root do throwError "UNOWNED_ROOT {root}"
    let (count,axioms) ← walk #[root]
    unless axioms.size == 3 do throwError "ROOT_STD3_MISMATCH {root}: {axioms}"
    logInfo m!"ROOT_CLOSURE_PASS {root} CONSTANTS {count} AXIOMS {axioms}"
  let (count,axioms) ← walk owned
  unless axioms.size == 3 do throwError "OWNED_STD3_MISMATCH {axioms}"
  logInfo m!"ALL_OWNED_SAFE_STD3_PASS OWNED {owned.size} CLOSURE {count} AXIOMS {axioms}"
  logInfo "ROW3_A6_A7_A3_EXACT_TYPES_PASS; AUXILIARY_NULLHOMOTOPY_OUTPUT; ORIGINAL_POINCARE_INCOMPLETE"
