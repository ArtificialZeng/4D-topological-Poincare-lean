import H2FOrderedTilesR31
import Lean

namespace Poincare4D.H2F

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2FOrderedBenchmarkR31, `H2FOrderedMarksR31, `H2FOrderedTilesR31]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let origin (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong origin for {n}"
  origin `Poincare4D.H2F.JointB3ModelR31 `H2FOrderedBenchmarkR31
  origin `Poincare4D.H2F.SidedCarrier.SidedOrderedChosenSupplyR31 `H2FOrderedBenchmarkR31
  origin `Poincare4D.H2F.SidedCarrier.sided_ordered_state_R3 `H2FSidedOrderedR3
  origin `Poincare4D.H2F.SidedCarrier.sided_ordered_requires_two_each_R31 `H2FOrderedMarksR31
  origin `Poincare4D.H2F.SidedCarrier.sided_ordered_local_tiles_R31 `H2FOrderedTilesR31
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[i]!.constNames
    if ns.isEmpty then throwError "Missing declarations for {m}"
    owned := owned ++ ns
  for n in owned do
    let some ci := env.find? n | throwError "Missing ordered constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome ||
        (n.toString.splitOn ".").contains "_unsafe_rec" then
      throwError "Forbidden ordered declaration {n}"
  let mut todo := owned
  let mut done : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | throwError "Unknown ordered closure constant {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard ordered axiom {n}"
      axs := axs.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless done.contains c do todo := todo.push c
  for n in #[`Poincare4D.H2F.SidedCarrier.sided_ordered_state_R31,
      `Poincare4D.H2F.SidedCarrier.sided_ordered_local_tiles_R31] do
    let dep ← collectAxioms n
    unless dep.all allowed.contains do throwError "{n} has nonstandard axioms {dep}"
  logInfo m!"H2F R31 ORDERED BENCHMARK AUDIT PASS: {owned.size} owned, {done.size} resolved, axioms {axs}"

end Poincare4D.H2F
