import H2FNativeFootR3
import Lean

set_option autoImplicit false

namespace Poincare4D.H2F

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2FBirthLocalityR3, `H2FOrderedBirthsR3, `H2FNativeValuesR3,
    `H2FNativeCellR3, `H2FNativeWindowsR3, `H2FNativeFootR3]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let origin (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong origin for {n}: {env.header.moduleNames[i.toNat]!}, expected {m}"
  origin `Poincare4D.H2F.native_birth_chart_regions_R3 `H2FBirthLocalityR3
  origin `Poincare4D.H2F.ordered_two_births_R3 `H2FOrderedBirthsR3
  origin `Poincare4D.H2F.ordered_native_state_with_intermediate_critical_R3 `H2FNativeValuesR3
  origin `Poincare4D.H2F.native_two_three_cells_with_intermediate_critical_R3 `H2FNativeCellR3
  origin `Poincare4D.H2F.ordered_native_windows_R3 `H2FNativeWindowsR3
  origin `Poincare4D.H2F.ordered_native_cells_with_feet_R3 `H2FNativeFootR3
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[i]!.constNames
    if ns.isEmpty then throwError "Missing declarations for {m}"
    owned := owned ++ ns
  for n in owned do
    let some ci := env.find? n | throwError "Missing R3 constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden R3 declaration {n}"
  let mut todo := owned
  let mut done : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | throwError "Unknown R3 closure constant {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard R3 axiom {n}"
      axs := axs.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless done.contains c do todo := todo.push c
  for n in #[`Poincare4D.H2F.ordered_native_state_with_intermediate_critical_R3,
      `Poincare4D.H2F.native_two_three_cells_with_intermediate_critical_R3,
      `Poincare4D.H2F.ordered_native_windows_R3,
      `Poincare4D.H2F.ordered_native_cells_with_feet_R3,
      `Poincare4D.H2F.native_product_side_empty_R3] do
    let dep ← collectAxioms n
    unless dep.all allowed.contains do throwError "{n} has nonstandard axioms {dep}"
  logInfo m!"H2F NATIVE R3 AUDIT PASS: {owned.size} owned declarations, {done.size} resolved constants, axioms {axs}"

end Poincare4D.H2F
