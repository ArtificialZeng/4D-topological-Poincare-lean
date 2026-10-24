import OriginalAmbientExtensionMain
import Lean
set_option autoImplicit false
theorem Poincare4D.ActualOriginalDiskFoldback.freeze_gate : Poincare4D.ActualOriginalDiskFoldback.originalAmbientExtensionTarget :=
  Poincare4D.ActualOriginalDiskFoldback.originalAmbientExtensionTarget_holds

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`DiskFoldbackTarget, `DiskFoldbackCore, `DiskFoldbackMain, `OriginalAmbientExtensionTarget, `OriginalAmbientExtensionMain, `AuditDiskFoldback]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditDiskFoldback
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      if isPrivateName n then privCount := privCount + 1
      if n.isInternalDetail then genCount := genCount + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  -- the TRANSITIVE constant closure of the producer
  let roots : Array Name := #[`Poincare4D.ActualOriginalDiskFoldback.originalAmbientExtensionTarget_holds, `Poincare4D.ActualOriginalDiskFoldback.originalAmbientExtension_raw, `Poincare4D.ActualOriginalDiskFoldback.compactDiskExtension_raw]
  for r in roots do
    unless env.contains r do throwError "Missing producer {r}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  let mut implBy : Nat := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        if ci.isUnsafe then throwError "Unsafe constant in the producer closure: {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then implBy := implBy + 1
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => throwError "Unknown constant in the producer closure: {n}"
  -- efficiency clause: no import whitelist or supplier census; only the DIRECT suppliers must be used
  let required : Array Name := #[
    `Poincare4D.ActualOriginalDiskFoldback.compactDiskExtensionTarget_holds,
    `Poincare4D.ActualOriginalDiskFoldback.originalDiskExtensionTarget_holds,
    `Poincare4D.ActualOriginalDiskFoldback.norm_foldbackMap_le,
    `Poincare4D.ActualOriginalDiskFoldback.continuous_diskFoldback,
    `Poincare4D.ActualOriginalDiskFoldback.diskFoldback_self,
    `Poincare4D.ActualOriginalDiskFoldback.diskFoldback_zero_of_norm,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskSourceTarget_holds,
    `Poincare4D.ThreeStageSmoothAtlas.lIsInteriorPoint]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualOriginalDiskFoldback.compactDiskExtensionTarget_holds,
     `Poincare4D.ActualOriginalDiskFoldback.compactDiskExtensionTarget),
    (`Poincare4D.ActualOriginalDiskFoldback.originalDiskExtensionTarget_holds,
     `Poincare4D.ActualOriginalDiskFoldback.originalDiskExtensionTarget),
    (`Poincare4D.ActualOriginalDiskFoldback.originalAmbientExtensionTarget_holds,
     `Poincare4D.ActualOriginalDiskFoldback.originalAmbientExtensionTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
