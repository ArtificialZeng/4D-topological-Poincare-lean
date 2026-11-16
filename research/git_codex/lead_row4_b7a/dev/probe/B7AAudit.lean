import B7AReduce
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`B7ATree, `B7AMap, `B7ASpines, `B7AReduce]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        owned := owned ++ env.header.moduleData[i]!.constNames
    unless found do throwError "Missing B7A module {m}"
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Forbidden recursive auxiliary {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden transitive axioms {n}: {axs}"
    if ci.isTheorem then theorems := theorems + 1
  let ns := `Poincare4D.B7A
  let input := ns ++ `SubTowerSmoothInput
  let some info := getStructureInfo? env input | throwError "Missing smooth input"
  unless info.fieldNames.map Name.getString! == #["smoothStage", "smooth"] do
    throwError "Unexpected smooth-input fields {info.fieldNames}"
  for n in #[`tree, `into, `into_embedding, `into_range, `root_eq, `spine_eq,
      `tower_pin, `subTower_of_smoothInput, `subTowerTarget_of_smoothInput] do
    unless owned.contains (ns ++ n) do throwError "Missing required result {n}"
  let mut pending := owned
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if (n.toString.splitOn "sorryAx").length > 1 then
        throwError "Forbidden dependency {n}"
      if (n.toString.splitOn "_unsafe_rec").length > 1 then
        throwError "Forbidden recursive dependency {n}"
      let mut uses := ci.type.getUsedConstants
      match ci with
      | .defnInfo v => uses := uses ++ v.value.getUsedConstants
      | .thmInfo v => uses := uses ++ v.value.getUsedConstants
      | _ => pure ()
      for u in uses do
        unless seen.contains u do pending := pending.push u
  let frozen := "/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_row4_design/source/R4DStatements.lean"
  let hash ← liftIO <| IO.Process.output { cmd := "/usr/bin/shasum", args := #["-a", "256", frozen] }
  unless hash.exitCode == 0 && hash.stdout.startsWith
      "25b5ce6751e65bd6fd5eebb92639abeb5d0872f78819d1c9ba9637317ee335a7 " do
    throwError "Frozen R4DStatements bytes changed"
  logInfo m!"B7A_AUDIT_PASS owned={owned.size} theorems={theorems} closure={seen.size} smooth_fields=2"
  logInfo "Allowed transitive axioms: propext, Classical.choice, Quot.sound"
  logInfo "Frozen target hash verified; no smooth producer or unconditional subTowerTarget asserted"
