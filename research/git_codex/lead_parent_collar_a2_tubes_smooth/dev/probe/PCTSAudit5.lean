import PCTSFinal
import Lean

/-! Throwing cumulative audit of the exact injectivity-only and three-case A2 compositions.
Only author compilation and reused upstream objects are asserted, not an independent dependency rebuild. -/
open Lean Elab Command in
run_cmd do
  let check ← liftIO <| IO.Process.output {
    cmd := "python3", args := #["/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_parent_collar_a2_tubes_smooth/dev/check_receipts5.py"] }
  unless check.exitCode == 0 do throwError "Source/object/receipt binding failed: {check.stdout} {check.stderr}"
  logInfo m!"{check.stdout}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PCTSOffTubesComponent, `PCTSOffTubesChosen, `PCTSOffTubesReduction, `PCTSSmooth, `PCTSMain, `PCTSSmoothCharts, `PCTSSmoothOutside, `PCTSSmoothAngles, `PCTSSmoothOutAngles, `PCTSSmoothDischarge, `PCTSSmoothRadial, `PCTSSmoothLocalAnalytic, `PCTSSmoothLocal, `PCTSSmoothGlue, `PCTSEndpoint, `PCTSEdgePreflight, `PCTSEdgeSmooth, `PCTSEdgeDeriv, `PCTSEdgeCoords, `PCTSEdgeMembership, `PCTSEdgeFormula, `PCTSPortInverse, `PCTSEdgeInvertible, `PCTSEdgeCompat, `PCTSInteger, `PCTSOutsideEdge, `PCTSConeBoth, `PCTSPiecePackages, `PCTSSmoothAll, `PCTSMain4, `PCTSFinal]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ names
    unless found do throwError "Missing owned module {m}"
  let finals : Array (Name × Nat) := #[
    (`Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2_of_injectivity, 1),
    (`Poincare4D.ParentCollarLead.pcollA2TargetR2_of_injectivity, 1),
    (`Poincare4D.ParentCollarLead.fundamentalInjectivityProduced_of_remaining, 1),
    (`Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2_of_remaining, 1),
    (`Poincare4D.ParentCollarLead.pcollA2TargetR2_of_remaining, 1),
    (`Poincare4D.ParentCollarLead.remainingInjectionCases_of_three, 3),
    (`Poincare4D.ParentCollarLead.fundamentalInjectivityProduced_of_three_cases, 3),
    (`Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2_of_three_cases, 3),
    (`Poincare4D.ParentCollarLead.pcollA2TargetR2_of_three_cases, 3)]
  for (n, arity) in finals do
    let some ci := env.find? n | throwError "Missing final theorem {n}"
    unless ci.isTheorem do throwError "Final declaration is not a theorem {n}"
    let mut ty := ci.type
    let mut count := 0
    while ty.isForall do
      count := count + 1
      ty := ty.bindingBody!
    unless count == arity do throwError "Unexpected hypothesis arity {n}: {count}"
    logInfo m!"PCTS5_FINAL_TYPE {n} : {ci.type}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    if ci.isTheorem then theorems := theorems + 1
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial closure constant {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless axioms.size == 3 do throwError "Expected exactly three standard axioms, found {axioms}"
  if seen.contains `Poincare4D.ParentCollarLead.PCA2.UniformAssemblyAvailable then
    throwError "Forbidden superseded universal-preparation assembly assumption in proof closure"
  logInfo m!"PCTS5_AUDIT_INJECTIVITY_ONLY_GLUE_PASS modules={modules.size} owned={owned.size} theorems={theorems} closure={seen.size} axioms={axioms}"

noncomputable section
set_option autoImplicit false
open Poincare4D.ParentCollarLead

example : PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds →
    pcollA2CertifiedTargetR2 := pcollA2CertifiedTargetR2_of_injectivity
example : PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds →
    pcollA2TargetR2 := pcollA2TargetR2_of_injectivity
example : PCA2.RemainingInjectionCases junctionSmallTarget_holds →
    PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds :=
  fundamentalInjectivityProduced_of_remaining

open Lean Elab Command in
run_cmd logInfo "CERTIFIED_AND_ORDINARY_A2_FROM_ACTUAL_INJECTIVITY_PROVED; OUTSIDE_FIELD_DISCHARGED; THREE_INJECTION_FAMILIES_EXPLICIT; ORIGINAL_POINCARE_INCOMPLETE"
