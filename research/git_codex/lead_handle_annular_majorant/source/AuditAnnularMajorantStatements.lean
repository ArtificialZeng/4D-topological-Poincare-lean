import IdealTheorem81ReductionR2Target
import Lean

open Set
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking.Whitehead (Ambient)

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealHandleModel
  let ann := N ++ `annularMajorantTarget
  let old := N ++ `idealTheorem81ReductionTarget
  let r2 := N ++ `idealTheorem81ReductionR2Target
  let body (n : Name) : CommandElabM Expr := do
    match env.find? n with
    | some (.defnInfo v) => pure v.value
    | _ => throwError "Expected a proposition definition, not a proof or axiom: {n}"
  let annBody ← body ann
  let expected ← liftTermElabM do
    let e ← Term.elabTerm (← `(idealStepThreeTarget →
      ∀ (P : List Bool → Set (List Step))
        (θ : List Bool → List Step → ℝ × ℝ → ℝ),
        AdmissibleDesign P θ →
        ∀ {Z : Type} [MetricSpace Z] (qa : Ambient → Z),
          IsAmbientMinusQuotient P θ qa →
          MajorantNearHomeomorphismRel
            (imageRestriction qa annularDomain)
            (Subtype.val ⁻¹' coreUᶜ))) (some (mkSort .zero))
    instantiateMVars e
  unless annBody == expected do throwError "Annular statement differs from its specified exact body"
  let oldBody ← body old
  let newBody ← body r2
  let mut oldArgs : Array Expr := #[]
  let mut newArgs : Array Expr := #[]
  let mut oldTail := oldBody
  let mut newTail := newBody
  for _ in [0:32] do
    match oldTail with
    | .forallE _ dom tail _ => oldArgs := oldArgs.push dom; oldTail := tail
    | _ => break
  for _ in [0:32] do
    match newTail with
    | .forallE _ dom tail _ => newArgs := newArgs.push dom; newTail := tail
    | _ => break
  unless oldArgs.size == 11 && newArgs.size == 11 do throwError "Expected eleven premises"
  unless oldTail == mkConst (N ++ `idealTheorem81Target) && newTail == oldTail do
    throwError "Reduction conclusion changed"
  for i in [0:11] do
    if i == 7 then
      unless oldArgs[i]! == mkConst (N ++ `majorantOpenRestrictionTarget) &&
          newArgs[i]! == mkConst ann do throwError "Wrong replacement slot or proposition"
    else
      unless oldArgs[i]! == newArgs[i]! do throwError "Another premise changed: index {i}"
  for (n,m) in #[(ann,`AnnularMajorantTarget),(r2,`IdealTheorem81ReductionR2Target),
      (old,`IdealHandleTargets),(N ++ `idealTheorem81Target,`IdealHandleTargets)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing module origin {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong module origin: {n}"
  let mut owned : Array Name := #[]
  for m in #[`AnnularMajorantTarget,`IdealTheorem81ReductionR2Target] do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        owned := owned ++ ns
        liftIO <| IO.println s!"OWNED\t{m}\t{ns.size}"
    unless found do throwError "Missing owned module {m}"
  for (n,_) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone && !owned.contains n then owned := owned.push n
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError "Nonstandard transitive axiom at {n}: {axs}"
    if ci.type == mkConst ann || ci.type == mkConst r2 then
      throwError "A target proof was attempted during this statement-only run: {n}"
  for n in #[N ++ `annularMajorant_holds,N ++ `idealTheorem81ReductionR2_holds] do
    if env.contains n then throwError "Unrequested target proof exists: {n}"
  for e in #[annBody,newBody] do
    let used := e.getUsedConstants
    if used.contains (N ++ `majorantOpenRestrictionTarget) ||
        used.contains `Poincare4D.HandleMajorantRestriction.OrdinaryManifoldMSP then
      throwError "General restriction principle appears in replacement body"
  let frozen := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model"
  let actual ← liftIO <| Lean.findOLean `IdealHandleTargets
  let expectedPath := frozen ++ "/objects/IdealHandleTargets.olean"
  unless actual.toString == expectedPath do throwError "Old target module shadowed: {actual}"
  for (p,h) in #[(frozen ++ "/source/IdealHandleTargets.lean",
      "38f7b7e023d1f5a37cfc5ecac4f5763ee04e08454f3d31ad2ce65f8f15ff3c49"),
      (expectedPath,"e15562bcaca45d5ec9c3b48622f49dc23b775af44ad22d316d7ee77001584ce6")] do
    let o ← liftIO <| IO.Process.output {cmd := "/usr/bin/shasum",args := #["-a","256",p]}
    unless o.exitCode == 0 && o.stdout.startsWith (h ++ " ") do
      throwError "Old frozen source/object changed: {p}"
  liftIO <| IO.println s!"OWNED_TOTAL\t{owned.size}"
  liftIO <| IO.println "STATEMENT_ONLY_EXACT_ANNULAR_BODY_R2_SINGLE_REPLACEMENT_SAFE_STD3_PASS"
  liftIO <| IO.println "BOTH_TARGETS_UNPROVED_STOP_FOR_INDEPENDENT_REVIEW"
