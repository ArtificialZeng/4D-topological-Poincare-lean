import H2FC1UniformR31
import H2FC1ReturnModelR31
import Lean

namespace Poincare4D.H2F

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2FC1ReturnR31, `H2FC1WallTrackR31, `H2FC1UniformR31, `H2FC1ReturnModelR31]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let origin (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong origin for {n}"
  origin `Poincare4D.H2F.C1Target `H2FStatements
  origin `Poincare4D.H1.Handle.I4X.canonical_excision `I4XRelativeCompare
  origin `Poincare4D.H2F.relativeMap_surjective_of_return_R31 `H2FC1ReturnR31
  origin `Poincare4D.H2F.c1_controlled_wall_return_R31 `H2FC1WallTrackR31
  origin `Poincare4D.H2F.c1_shell_surjective_eventually_R31 `H2FC1UniformR31
  origin `Poincare4D.H2F.c1Target_on_chosen_windows_R31 `H2FC1UniformR31
  origin `Poincare4D.H2F.real_pair_shell_lifts_R31 `H2FC1ReturnModelR31
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[i]!.constNames
    if ns.isEmpty then throwError "Missing declarations for {m}"
    owned := owned ++ ns
  for n in owned do
    let some ci := env.find? n | throwError "Missing C1 constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome ||
        (n.toString.splitOn ".").contains "_unsafe_rec" then
      throwError "Forbidden C1 declaration {n}"
  let mut todo := owned
  let mut done : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | throwError "Unknown C1 closure constant {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard C1 axiom {n}"
      axs := axs.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless done.contains c do todo := todo.push c
  for n in #[`Poincare4D.H2F.c1_shell_surjective_eventually_R31,
      `Poincare4D.H2F.c1Target_on_chosen_windows_R31,
      `Poincare4D.H2F.real_pair_shell_lifts_R31] do
    let dep ← collectAxioms n
    unless dep.all allowed.contains do throwError "{n} has nonstandard axioms {dep}"
  logInfo m!"H2F C1 R31 UNIFORM AUDIT PASS: {owned.size} owned, {done.size} resolved, axioms {axs}"

end Poincare4D.H2F
