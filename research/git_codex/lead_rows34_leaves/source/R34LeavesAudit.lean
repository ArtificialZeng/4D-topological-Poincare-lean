import R34SpineConverse
import R34LowSpinePi1
import R34CylinderSphere
import R34ZeroNegligible
import Lean

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.Thm51Rows34 Poincare4D.PlacementContractR3
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree rootVertex)
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion)

example (T : LevelTree) :
    compare T '' ThreeStageMeridian.lowSpine T = Subtype.val '' lowerSpine (carriedSpines T 2) 1 :=
  spine_pushforward T
example (T : LevelTree) :
    compare T '' ThreeStageMeridian.coreImage T 0 (rootVertex T) =
      Subtype.val '' lowerSpine (carriedSpines T 2) 0 := rootSpine_pushforward T
example (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) :
    (lowerSpine (carriedSpines T 2) 1)ᶜ.Nonempty ∧
    ∀ x : SpineComplement (carriedSpines T 2) 1,
      Function.Bijective (FundamentalGroup.map
        (spineInclusion (carriedSpines T 2) (j := 0) (k := 1) (by decide)) x) :=
  lowSpinePi1_of_noTerminal T hT
example : CylinderSphere ≃ₜ CoreReembedding.GeometricDualMeridian.Sphere := cylinderSphereHomeomorph
example (m n : ℕ) (D : Spines zeroTree m) : (zeroInternal m n).Negligible D :=
  zeroInternal_negligible m n D

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`R34SpineConverse, `R34LowSpinePi1, `R34CylinderSphere, `R34ZeroNegligible]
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
  for short in #[`spine_pushforward, `rootSpine_pushforward, `lowSpinePi1_of_noTerminal,
      `cylinderSphereHomeomorph, `zeroInternal_negligible] do
    let root := ns ++ short
    unless owned.contains root do throwError "UNOWNED_ROOT {root}"
    let (count,axioms) ← walk #[root]
    unless axioms.size == 3 do throwError "ROOT_STD3_MISMATCH {root}: {axioms}"
    logInfo m!"ROOT_CLOSURE_PASS {root} CONSTANTS {count} AXIOMS {axioms}"
  let (count,axioms) ← walk owned
  unless axioms.size == 3 do throwError "OWNED_STD3_MISMATCH {axioms}"
  logInfo m!"ALL_OWNED_SAFE_STD3_PASS OWNED {owned.size} CLOSURE {count} AXIOMS {axioms}"
  logInfo "FOUR_LEAVES_EXACT_TYPES_PASS; THEOREM_5_1_OPEN; ORIGINAL_POINCARE_INCOMPLETE"
