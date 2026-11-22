import I4UBandReflect
import I4UDisk1Straighten
import I4UDisk2Lift
import I4UFrontierRelPi1
import I4UFrontierRelPi1Half
import I4UHalfCorePreserve
import I4UHalfPrepR2
import I4UHalfPrepRetract
import I4UHomotopicHalfArc
import I4UInteriorDiskPush
import I4UPairedSquareClass
import I4UPathSubdiv
import I4UStage1R24
import Lean

/-! The lead's acceptance gate `AcceptR17I4R24OneLeaf` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_r24`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`I4UBandReflect, `I4UDisk1Straighten, `I4UDisk2Lift, `I4UFrontierRelPi1, `I4UFrontierRelPi1Half, `I4UHalfCorePreserve, `I4UHalfPrepR2, `I4UHalfPrepRetract, `I4UHomotopicHalfArc, `I4UInteriorDiskPush, `I4UPairedSquareClass, `I4UPathSubdiv, `I4UStage1R24]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTR17I4R24ONELEAF_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4U.exists_anchored_r24_homotopic_half_arc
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H1.Handle.I4U.exists_anchored_r24_homotopic_half_arc\t{axs}\tCLOSURE_OK {visited}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_half_prep_leaf_R2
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H1.Handle.I4U.i4GeometryWR22_of_half_prep_leaf_R2\t{axs}\tCLOSURE_OK {visited}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P] [IsManifold (modelWithCornersSelf ℝ Poincare4D.Euclidean4) ((⊤ : ENat) : WithTop ENat) P] {U : TopologicalSpace.Opens P} (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U), Poincare4D.H1.Handle.I4T.I4Stage1ConnectedR24 R" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H1.Handle.I4U.i4Stage1ConnectedR24_holds: {e}"
  let some ci := env.find? `Poincare4D.H1.Handle.I4U.i4Stage1ConnectedR24_holds | throwError "missing Poincare4D.H1.Handle.I4U.i4Stage1ConnectedR24_holds"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H1.Handle.I4U.i4Stage1ConnectedR24_holds: {ci.type} vs {expected}"
  let env := env.setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4U.i4Stage1ConnectedR24_holds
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

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H1.Handle.I4U.i4Stage1ConnectedR24_holds\t{axs}\tCLOSURE_OK {visited}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P] [IsManifold (modelWithCornersSelf ℝ Poincare4D.Euclidean4) ((⊤ : ENat) : WithTop ENat) P] {U : TopologicalSpace.Opens P} (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U), Poincare4D.H1.Handle.I4U.I4HomotopicHalfArcLeaf R → Poincare4D.H1.Handle.I4C.i4GeometryWR22 R" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_homotopic_half_arc: {e}"
  let some ci := env.find? `Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_homotopic_half_arc | throwError "missing Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_homotopic_half_arc"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_homotopic_half_arc: {ci.type} vs {expected}"
  let env := env.setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_homotopic_half_arc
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

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H1.Handle.I4U.i4GeometryWR22_of_homotopic_half_arc\t{axs}\tCLOSURE_OK {visited}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P] [IsManifold (modelWithCornersSelf ℝ Poincare4D.Euclidean4) ((⊤ : ENat) : WithTop ENat) P] {U : TopologicalSpace.Opens P} (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U), Poincare4D.H1.Handle.I4T.I4Stage2ConnectedHalfPrepLeaf R → Poincare4D.H1.Handle.I4C.i4GeometryWR22 R" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_half_prep_leaf: {e}"
  let some ci := env.find? `Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_half_prep_leaf | throwError "missing Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_half_prep_leaf"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_half_prep_leaf: {ci.type} vs {expected}"
  let env := env.setExporting false
  let p : Name := `Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_half_prep_leaf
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

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H1.Handle.I4U.i4GeometryWR22_of_half_prep_leaf\t{axs}\tCLOSURE_OK {visited}"
