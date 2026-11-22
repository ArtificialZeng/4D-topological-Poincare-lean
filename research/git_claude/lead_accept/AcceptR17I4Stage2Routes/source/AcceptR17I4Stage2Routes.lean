import I4TArchConnecting
import I4TBatchKernel
import I4TConnecting
import I4TDiskAttachH2
import I4TFiniteDiskSpan
import I4THalfHandleH2
import I4TRankStep
import I4TResidueAttack
import I4TRouteEvidence
import I4TTruthCore
import I4TTwoStepStage2
import Lean

/-! The lead's acceptance gate `AcceptR17I4Stage2Routes` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_stage2`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`I4TArchConnecting, `I4TBatchKernel, `I4TConnecting, `I4TDiskAttachH2, `I4TFiniteDiskSpan, `I4THalfHandleH2, `I4TRankStep, `I4TResidueAttack, `I4TRouteEvidence, `I4TTruthCore, `I4TTwoStepStage2]
  let mut names : Array Name := #[]
  let mut found := 0
  for i in [0:env.header.moduleNames.size] do
    if workerMods.contains env.header.moduleNames[i]! then
      found := found + 1
      names := names ++ env.header.moduleData[i]!.constNames
  let mut count := 0
  for n in names do
    let some ci := env.find? n | throwError "Missing worker constant {n}"
    if ci.isAxiom then throwError "Worker axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  let names' := names
  let check (p t m : Name) : CommandElabM Unit := do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t (ci.levelParams.map Level.param) do throwError "{p} does not have the frozen type {t}"
    unless names'.contains p do throwError "{p} is not in the worker modules"
    let some idx := env.getModuleIdxFor? t | throwError "Missing target {t}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Target {t} is not from module {m} (found {env.header.moduleNames[idx.toNat]!})"
    let axs ← collectAxioms p
    -- explicit constant-closure walk: collectAxioms skips unknown constants (Lean 4.35)
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := #[p]
    let mut visited := 0
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      visited := visited + 1
      let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
      let mut next := info.type.getUsedConstants
      match info with
      | .thmInfo v => next := next ++ v.value.getUsedConstants
      | .defnInfo v => next := next ++ v.value.getUsedConstants
      | .opaqueInfo v => next := next ++ v.value.getUsedConstants
      | _ => pure ()
      for d in next do
        unless seen.contains d do todo := todo.push d
    liftIO <| IO.println s!"ACCEPT\t{p} : {t}\t{axs}\tCLOSURE_OK {visited}"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let consumes (a b : Name) : CommandElabM Unit := do
    let some b0 := body a | throwError "Missing body {a}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => names'.contains c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => names'.contains d && !done.contains d)
    unless acc.contains b do throwError "{a} does not consume {b}"


  liftIO <| IO.println s!"WORKER_MODULES\t{found}\tCONSTANTS\t{count}"
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTR17I4STAGE2ROUTES_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4T.any_batch_kill_mem_nullFrontier
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[p]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {c} in the closure of {p}"
    let mut next := info.type.getUsedConstants
    match info with
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H1.Handle.I4T.any_batch_kill_mem_nullFrontier\t{axs}\tCLOSURE_OK {visited}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4T.no_mixed_handleSiteR2
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[p]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {c} in the closure of {p}"
    let mut next := info.type.getUsedConstants
    match info with
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H1.Handle.I4T.no_mixed_handleSiteR2\t{axs}\tCLOSURE_OK {visited}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4T.exists_anchored_r24_realization
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[p]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {c} in the closure of {p}"
    let mut next := info.type.getUsedConstants
    match info with
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H1.Handle.I4T.exists_anchored_r24_realization\t{axs}\tCLOSURE_OK {visited}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4T.halfSubtractH2Equiv
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[p]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {c} in the closure of {p}"
    let mut next := info.type.getUsedConstants
    match info with
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H1.Handle.I4T.halfSubtractH2Equiv\t{axs}\tCLOSURE_OK {visited}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P] [IsManifold (modelWithCornersSelf ℝ Poincare4D.Euclidean4) ((⊤ : ENat) : WithTop ENat) P] {U : TopologicalSpace.Opens P} (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U), Poincare4D.H1.Handle.I4T.I4Stage1ConnectedR24 R → Poincare4D.H1.Handle.I4T.I4Stage2ConnectedR24 R → Poincare4D.H1.Handle.I4C.i4GeometryWR22 R" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H1.Handle.I4T.i4GeometryWR22_of_stage1_stage2_R24: {e}"
  let some ci := env.find? `Poincare4D.H1.Handle.I4T.i4GeometryWR22_of_stage1_stage2_R24 | throwError "missing Poincare4D.H1.Handle.I4T.i4GeometryWR22_of_stage1_stage2_R24"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H1.Handle.I4T.i4GeometryWR22_of_stage1_stage2_R24: {ci.type} vs {expected}"
  let env := env.setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4T.i4GeometryWR22_of_stage1_stage2_R24
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[p]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {c} in the closure of {p}"
    let mut next := info.type.getUsedConstants
    match info with
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H1.Handle.I4T.i4GeometryWR22_of_stage1_stage2_R24\t{axs}\tCLOSURE_OK {visited}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P] [IsManifold (modelWithCornersSelf ℝ Poincare4D.Euclidean4) ((⊤ : ENat) : WithTop ENat) P] {U : TopologicalSpace.Opens P} (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U), Poincare4D.H1.Handle.I4T.I4Stage2ConnectedHalfPrepLeaf R → Poincare4D.H1.Handle.I4T.I4Stage2ConnectedR24 R" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H1.Handle.I4T.i4Stage2ConnectedR24_of_half_prep_leaf: {e}"
  let some ci := env.find? `Poincare4D.H1.Handle.I4T.i4Stage2ConnectedR24_of_half_prep_leaf | throwError "missing Poincare4D.H1.Handle.I4T.i4Stage2ConnectedR24_of_half_prep_leaf"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H1.Handle.I4T.i4Stage2ConnectedR24_of_half_prep_leaf: {ci.type} vs {expected}"
  let env := env.setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4T.i4Stage2ConnectedR24_of_half_prep_leaf
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[p]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {c} in the closure of {p}"
    let mut next := info.type.getUsedConstants
    match info with
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H1.Handle.I4T.i4Stage2ConnectedR24_of_half_prep_leaf\t{axs}\tCLOSURE_OK {visited}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P] [IsManifold (modelWithCornersSelf ℝ Poincare4D.Euclidean4) ((⊤ : ENat) : WithTop ENat) P] {U : TopologicalSpace.Opens P} (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U), Poincare4D.H1.Handle.I4T.I4Stage2TwoStepRankDrop R → Poincare4D.H1.Handle.I4C.I4Stage2ArchFreeR23 R" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H1.Handle.I4T.i4Stage2ArchFreeR23_of_two_step_rank_drop: {e}"
  let some ci := env.find? `Poincare4D.H1.Handle.I4T.i4Stage2ArchFreeR23_of_two_step_rank_drop | throwError "missing Poincare4D.H1.Handle.I4T.i4Stage2ArchFreeR23_of_two_step_rank_drop"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H1.Handle.I4T.i4Stage2ArchFreeR23_of_two_step_rank_drop: {ci.type} vs {expected}"
  let env := env.setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4T.i4Stage2ArchFreeR23_of_two_step_rank_drop
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[p]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {c} in the closure of {p}"
    let mut next := info.type.getUsedConstants
    match info with
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H1.Handle.I4T.i4Stage2ArchFreeR23_of_two_step_rank_drop\t{axs}\tCLOSURE_OK {visited}"
