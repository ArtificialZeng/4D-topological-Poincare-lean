import ComplexTwoOpenInverseMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualComplexTwoOpenInverse

theorem checked_frozen_raw : complexTwoOpenInverseTarget := actual_complex_two_open_inverse

end Poincare4D.ActualComplexTwoOpenInverse

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ComplexTwoOpenInverseCore,`ComplexTwoOpenInverseMain,`ComplexTwoOpenInverseTarget,`AuditComplexTwoOpenInverse]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditComplexTwoOpenInverse
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producer := `Poincare4D.ActualComplexTwoOpenInverse.actual_complex_two_open_inverse
  let target := `Poincare4D.ActualComplexTwoOpenInverse.complexTwoOpenInverseTarget
  let literal := `Poincare4D.ActualComplexTwoOpenInverse.actual_complex_two_open_inverse_literal
  let some ci := env.find? producer | throwError "Missing actual ALL-strata degree-three basis producer"
  unless ci.type == mkConst target do throwError "Changed exact frozen C3 producer type"
  let some (.defnInfo ti) := env.find? target | throwError "Missing exact frozen C3 raw"
  let some li := env.find? literal | throwError "Missing complete C3 literal"
  unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed complete C3 literal"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"LITERAL {literal} {target}"
  let roots : Array Name := #[producer,literal]

  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {imp}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualComplexTwoOpenInverse.complexTwoOpenInverseTarget_holds,
    `ContDiffAt.toOpenPartialHomeomorph,
    `ContDiffAt.mem_toOpenPartialHomeomorph_source,
    `OpenPartialHomeomorph.restr,
    `OpenPartialHomeomorph.contDiffAt_symm,
    `ContinuousLinearEquiv.nhds,
    `ContDiffAt.continuousAt_fderiv]
  for n in required do
    unless seen.contains n do throwError "Missing actual cell-pair supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["IPlane","PartialDiffeomorph"]
  for suffix in suffixes do
    let found := seen.toArray.filter fun n => n.toString == suffix || n.toString.endsWith ("." ++ suffix)
    unless found.size == 1 do throwError "Actual plane/model supplier ambiguous or absent {suffix}: {found}"
    let n := found[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  if seen.contains `Poincare4D.ActualDoublePointNormalForm.smooth_inverse_on_open then
    throwError "Old Ambient4D-only supplier unexpectedly used as complex2 proof"
  liftIO <| IO.println "REAL_COMPLEX_TWO_ARBITRARY_X_OPEN_V_TRUE_NORMED_INVERSE_SOURCE_SUBSET_V_FULL_FORWARD_IDENTITY_FULL_OPEN_TARGET_SMOOTH_INVERSE"
  liftIO <| IO.println "DISTINCT_COMPLEX2_SUPPLIER_OLD_AMBIENT4D_SMOOTHINVERSE_CONTEXT_UNCHANGED_NOT_USED_NO_NEW_PROVIDER_NO_GLOBAL_TOPOLOGICAL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
