import PrefixComparisonProof
import Lean
set_option autoImplicit false
open Poincare4D Poincare4D.FiniteBranchingPlumbingTower
open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_corrected_prefix_comparison"
  let targetFreeze ← liftIO <| IO.FS.readFile (root ++ "/TARGET_FREEZE.sha256")
  unless targetFreeze == "1b141c51c09b77619200bab1f172d44674995af2e9d637be053d59b30a013689  source/PrefixComparisonTarget.lean\n" do
    throwError "Frozen target manifest changed"
  for manifest in #["TARGET_FREEZE.sha256", "PROOF_FREEZE.sha256"] do
    let result ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", root ++ "/" ++ manifest], cwd := some root }
    unless result.exitCode == 0 do throwError "Frozen bytes changed: {result.stdout} {result.stderr}"
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.CorrectedPrefixComparison.prefixComparisonTarget_holds
    unless main.isTheorem do throwError "Target producer is no longer a theorem"
    unless ← Meta.isDefEq main.type (mkConst `Poincare4D.CorrectedPrefixComparison.prefixComparisonTarget) do
      throwError "Frozen target exact type mismatch"
    let expected ← Term.elabType (← `(∀ (T : LevelTree) (m : ℕ),
      ActualCorrectedInfiniteCasson.Stage T m ≃ₜ PlacementContractR3.Stage T m))
    let h ← getConstInfo `Poincare4D.CorrectedPrefixComparison.homeomorph
    unless ← Meta.isDefEq h.type expected do throwError "Homeomorphism exact type mismatch"
    let expected ← Term.elabType (← `(∀ (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d)
      (p : FiniteKinkPlumbing.Space (T.sign d v)),
      CorrectedPrefixComparison.homeomorph T m (ActualCorrectedInfiniteCasson.stageBlock T m d hd v p) =
        PlacementContractR3.blockIn T m d hd v p))
    let h ← getConstInfo `Poincare4D.CorrectedPrefixComparison.homeomorph_block
    unless ← Meta.isDefEq h.type expected do throwError "Whole block exact type mismatch"
    let expected ← Term.elabType (← `(∀ (T : LevelTree) (m : ℕ) (a : PlacementContractR3.RootTorus T),
      CorrectedPrefixComparison.homeomorph T m (ActualCorrectedInfiniteCasson.stageRootMark T m a) =
        PlacementContractR3.rootMark T m a))
    let h ← getConstInfo `Poincare4D.CorrectedPrefixComparison.homeomorph_root
    unless ← Meta.isDefEq h.type expected do throwError "Whole root exact type mismatch"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`CorrectedFiniteStagesTarget, `CorrectedFiniteStagesCore,
    `CorrectedStageSystem, `CorrectedColimit, `CorrectedWindowComparison, `CorrectedFiniteConsumers,
    `FiniteSpinesTarget, `SpineRestrictions, `GeneratorPositive, `FiniteSpinesInstances,
    `PrefixComparisonTarget, `PrefixComparisonCore, `PrefixComparisonProof]
  let mut owned : Array Name := #[]
  let mut rows : Array String := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ names
        for n in names do
          let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
          rows := rows.push s!"{m}\t{n}\t{reprStr ci.type}\n"
    unless found do throwError "Missing owned module {m}"
  let frozenTypes ← liftIO <| IO.FS.readFile (root ++ "/FROZEN_TYPES.txt")
  unless frozenTypes == String.join rows.toList do throwError "Frozen declaration types changed"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut privateCount := 0
  let mut generatedCount := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
    if isPrivateName n then privateCount := privateCount + 1
    if n.isInternalDetail then generatedCount := generatedCount + 1
  let suppliers : Array Name := #[
    `Poincare4D.EdgeCalibration.edgeCalibrationOneOneCorrected_holds,
    `Poincare4D.EdgeCalibration.correctedHomeomorph,
    `Poincare4D.EdgeCalibration.correctedHomeomorph_outer,
    `Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair,
    `Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair_outer,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.cap_trace,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.node_trace,
    `Poincare4D.PlacementContractR3.correctedCalibration,
    `Poincare4D.ActualCorrectedInfiniteCasson.complete_corrected_seam,
    `Poincare4D.ActualCorrectedInfiniteCasson.rootStageHomeomorph,
    `Poincare4D.ActualCorrectedInfiniteCasson.stageRootMark,
    `Poincare4D.CorrectedPresentation.correctedUnionTarget_holds,
    `Poincare4D.CorrectedPresentation.rootMarkTarget_holds]
  let roots := owned ++ suppliers
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial closure constant {n}"
      if roots.contains n && (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Root implementation substitution {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  unless axioms.size == 3 do throwError "Unexpected standard axiom inventory {axioms.size}"
  liftIO <| IO.println s!"PREFIX_EXACT_TYPES_SAFE_STD3_PASS owned={owned.size} private={privateCount} generated={generatedCount}"
  liftIO <| IO.println s!"PREFIX_EXPLICIT_UNKNOWN_THROWING_CLOSURE_PASS roots={roots.size} reached={seen.size} axioms={axioms.size}"
  liftIO <| IO.println "FINITE_CORRECTED_PREFIX_COMPARISON_PROVED; ORIGINAL_POINCARE_INCOMPLETE"
