import AnnularCollarGluing
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealHandleModel
  let owned : Array Name := #[`MajorantTransport,`ControlledPaste,`PuncturedGluing,`AnnularCollarGluing]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut names : Array Name := #[]
  for m in owned do
    let mut seen := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        seen := true
        let ns := env.header.moduleData[i]!.constNames
        names := names ++ ns
        liftIO <| IO.println s!"OWNED\t{m}\t{ns.size}"
    unless seen do throwError "Missing owned module {m}"
  for n in names do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard transitive axioms {n}: {axs}"
  for (p,t) in #[(N ++ `majorantTransport_holds,N ++ `majorantTransportTarget),
      (N ++ `annularCollarGluing_holds,N ++ `annularCollarGluingTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "Not the exact frozen type: {p}"
    unless names.contains p do throwError "Proof not enumerated as owned: {p}"
    let some idx := env.getModuleIdxFor? t | throwError "Missing target {t}"
    unless env.header.moduleNames[idx.toNat]! == `IdealHandleTargets do
      throwError "Target did not come from IdealHandleTargets: {t}"
  let frozen := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model"
  let actual ← liftIO <| Lean.findOLean `IdealHandleTargets
  let expected := frozen ++ "/objects/IdealHandleTargets.olean"
  unless actual.toString == expected do throwError "Target object resolved outside frozen scope: {actual}"
  for (p,hash) in #[(frozen ++ "/source/IdealHandleTargets.lean","38f7b7e023d1f5a37cfc5ecac4f5763ee04e08454f3d31ad2ce65f8f15ff3c49"),
      (expected,"e15562bcaca45d5ec9c3b48622f49dc23b775af44ad22d316d7ee77001584ce6")] do
    let o ← liftIO <| IO.Process.output {cmd := "/usr/bin/shasum",args := #["-a","256",p]}
    unless o.exitCode == 0 && o.stdout.startsWith (hash ++ " ") do
      throwError "Frozen target source/object hash mismatch: {p}"
  liftIO <| IO.println s!"OWNED_TOTAL\t{names.size}"
  liftIO <| IO.println "EXACT_FROZEN_TYPES_ORIGINS_HASHES_ALL_OWNED_SAFE_STD3_PASS"

#print axioms Poincare4D.IdealHandleModel.majorantTransport_holds
#print axioms Poincare4D.IdealHandleModel.annularCollarGluing_holds
