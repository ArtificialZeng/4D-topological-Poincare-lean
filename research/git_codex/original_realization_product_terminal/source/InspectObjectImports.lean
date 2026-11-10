import Lean

open Lean Elab Command in
run_cmd do
  for p in #[
    "/Users/zeng/Lean4D-worktrees/deepseek/.lake/collaboration/DS-026-REG-CONTRACT2/20261018T211327Z/objects/Contract.olean",
    "/Users/zeng/Lean4D-worktrees/deepseek/.lake/collaboration/DS-026-CONTRACT/20261018T211115Z/objects/Contract.olean",
    "/Users/zeng/Lean4D-worktrees/deepseek/.lake/collaboration/DS-026-REG-FINAL/20261018T211918Z/objects/Contract.olean",
    "/Users/zeng/Lean4D-worktrees/deepseek/.lake/collaboration/DS-027-RELATIVE/20261018T213826Z/objects/RelativeAgree.olean"] do
    let (d, _) ← liftIO <| readModuleData p
    liftIO <| IO.println s!"CANDIDATE\t{p}\t{d.imports.map (·.module)}\t{d.constNames}"
  let mut todo : Array (Name × Array Name) := #[( `OriginalCountableMorseDecomposition, #[]),
    (`PoincareUniverseLift, #[]), (`BoundaryEndAdapter, #[])]
  let mut seen : Std.HashSet Name := {}
  for _ in [:20000] do
    if todo.isEmpty then break
    let (n, trace) := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if ["Init", "Lean", "Std", "Mathlib", "Batteries", "Qq", "Aesop",
        "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient"].contains n.getRoot.toString then
      continue
    let p ← liftIO <| findOLean n
    let (d, _) ← liftIO <| readModuleData p
    liftIO <| IO.println s!"IMPORTS\t{n}\t{p}\t{d.imports.map (·.module)}"
    if n.toString.endsWith "DerivedHandleLink" || n == `RelativeAgree then
      liftIO <| IO.println s!"TRACE\t{trace.push n}"
    for i in d.imports do
      todo := todo.push (i.module, trace.push n)
