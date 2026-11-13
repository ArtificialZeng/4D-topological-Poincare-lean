import SmoothStageSanity
import Lean

/-!
# LEAD-CL-SMOOTH-STAGE: throwing audit

Throws unless: the frozen bytes of `SmoothStageTargets.lean` are unchanged; every owned declaration is safe; the
constant closure of EVERY owned declaration (types, bodies, constructors, recursor rules) contains no unknown
constant, no unsafe/partial constant and exactly the axioms `propext`, `Classical.choice`, `Quot.sound`; the open
targets are `Prop`-valued definitions with no owned inhabitant; the reduction has exactly its frozen type.
-/

noncomputable section ExactTypes
open Poincare4D Poincare4D.SmoothStageLead Poincare4D.PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree Vertex)
example : smoothStageOfSeamsTarget := smoothStage_of_seams
example : stageBaseTarget → singleSeamRoundingTarget → smoothStageTarget := smoothStage_of_targets
example (T : LevelTree) (m : ℕ) (B : StageBase T m) (R : ∀ s : SeamIndex T m, RoundedSeam B s) :
    SmoothStage T m := smoothStageOf B R
example (T : LevelTree) (B : StageBase T 0) : Nonempty (SmoothStage T 0) := smoothStage_zero_of_base B
example (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    Topology.IsOpenEmbedding (interiorMap T m d hd v) := isOpenEmbedding_interiorMap T m d hd v
example (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) (d' : ℕ) (hd' : d' ≤ m) (v' : Vertex T d')
    (i' : Option (FiniteKinkPorts.Label (T.kinkCount d' v'))) :
    Compat (canonChart T m d hd v i) (canonChart T m d' hd' v' i') := canon_compat T m d hd v i d' hd' v' i'
example : ¬ ∀ (T : LevelTree) (m : ℕ) (s : SeamIndex T m), closedSeam T m s ⊆ interiorRegion T m :=
  false_variant_refuted
example : SeamIndex unaryTree 1 := unarySeam
example : 0 < unarySeam.delta := unarySeam_delta_pos
end ExactTypes

open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage"
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", root ++ "/TARGET_FREEZE.sha256"], cwd := some root }
  unless check.exitCode == 0 do throwError "Frozen bytes changed: {check.stdout} {check.stderr}"
  let manifest ← liftIO <| IO.FS.readFile (root ++ "/TARGET_FREEZE.sha256")
  unless (manifest.splitOn "source/SmoothStageTargets.lean").length == 2 do
    throwError "Freeze manifest does not list source/SmoothStageTargets.lean exactly once"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`StageInterior, `ChartFamily, `CanonCharts, `SmoothStageTargets,
    `SmoothStageReduction, `SmoothStageSanity]
  let mut owned : Array Name := #[]
  let mut frozenOwned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ ns
        if m == `SmoothStageTargets then frozenOwned := ns
    unless found do throwError "Missing owned module {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    if ci.isTheorem then theorems := theorems + 1
  -- the frozen file proves nothing
  for n in frozenOwned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isTheorem then
      -- the only theorems of the frozen file are Prop-valued structure fields and auto-generated structure lemmas
      -- (`_proof_i` are the elaborator's auxiliary proofs of numerals and index bounds inside definitions)
      unless isStructure env n.getPrefix || isStructure env n.getPrefix.getPrefix || n.isInternalDetail do
        throwError "The frozen file contains a hand-written theorem {n}"
  -- full constant closure of every owned declaration; unknown constants THROW
  let mut pending : Array Name := owned
  let mut seen : Std.HashSet Name := {}
  let mut ax : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial closure constant {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        ax := ax.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless ax.size == 3 do throwError "Expected exactly the three standard axioms, found {ax}"
  let ns := `Poincare4D.SmoothStageLead
  -- the proved reduction has exactly the frozen type
  match env.find? (ns ++ `smoothStage_of_seams) with
  | some (.thmInfo v) =>
    unless v.type == mkConst (ns ++ `smoothStageOfSeamsTarget) do
      throwError "smoothStage_of_seams does not have the frozen type"
  | _ => throwError "smoothStage_of_seams is not a theorem"
  -- open targets: Prop-valued definitions; no owned declaration has one of them as its type
  let openTargets : Array Name := #[`stageBaseTarget, `singleSeamRoundingTarget, `smoothStageTarget]
  let allTargets := openTargets.push `smoothStageOfSeamsTarget
  for short in allTargets do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo v) =>
      unless v.type.isProp do throwError "Target is not a Prop {n}"
    | _ => throwError "Target changed declaration kind {n}"
  for short in openTargets do
    let n := ns ++ short
    for o in owned do
      let some ci := env.find? o | throwError "UNKNOWN_OWNED_CONSTANT {o}"
      if ci.type == mkConst n then throwError "An owned declaration inhabits the open target {n}: {o}"
      -- the only owned declaration whose type mentions an open target is the conditional implication
      if o != n && o != ns ++ `smoothStage_of_targets && ci.type.getUsedConstants.contains n then
        throwError "An owned declaration mentions the open target {n} in its type: {o}"
    logInfo m!"OPEN_TARGET_DEF {n}"
  for o in owned do
    if (o.toString.endsWith "Target") && o.getPrefix == ns then
      unless allTargets.contains (o.replacePrefix ns .anonymous) do throwError "Unlisted target {o}"
  -- no owned declaration produces the open records for any tree
  for short in #[`StageBase, `SeamCollar] do
    let n := ns ++ short
    unless isStructure env n do throwError "Missing record {n}"
    logInfo m!"RECORD {n} FIELDS {getStructureFields env n}"
    for o in owned do
      let some ci := env.find? o | throwError "UNKNOWN_OWNED_CONSTANT {o}"
      if !(n.isPrefixOf o) && ci.type.getForallBody.getAppFn == mkConst n then
        throwError "An owned declaration produces the open record {n}: {o}"
  unless isStructure env (ns ++ `RoundedSeam) do throwError "Missing record RoundedSeam"
  logInfo m!"RECORD {ns ++ `RoundedSeam} FIELDS {getStructureFields env (ns ++ `RoundedSeam)}"
  -- the frozen revision-3 objects are really used
  for (decl, deps) in #[
      (ns ++ `smoothStageOf, #[`Poincare4D.PlacementContractR3.SmoothStage]),
      (ns ++ `smoothStageTarget, #[]),
      (ns ++ `stageBlockMap, #[`Poincare4D.ThreeStageSmoothAtlas.blockSrc])] do
    let some ci := env.find? decl | throwError "Missing {decl}"
    for dep in deps do
      unless env.contains dep do throwError "UNKNOWN carrier constant {dep}"
      unless ci.type.getUsedConstants.contains dep do throwError "{decl} type does not mention {dep}"
  for (decl, deps) in #[
      (ns ++ `nodeBlock_eq_of_interior,
        #[`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.evaluation_eq_iff_generated]),
      (ns ++ `stageBlockMap, #[`Poincare4D.ThreeStageSmoothAtlas.blockMap,
        `Poincare4D.PlacementContractR3.blockIn]),
      (ns ++ `ReadsBoundary, #[`Poincare4D.PlacementContractR3.physicalBoundary]),
      (ns ++ `smoothStageTarget, #[`Poincare4D.PlacementContractR3.SmoothStage]),
      (ns ++ `smoothStageOfSeamsTarget, #[`Poincare4D.PlacementContractR3.SmoothStage, ns ++ `StageBase,
        ns ++ `RoundedSeam]),
      (ns ++ `smoothStageOf, #[ns ++ `chartedOf, ns ++ `isManifoldOf, ns ++ `boundaryOf,
        ns ++ `AmbientPatch.diffeoOf, ns ++ `atlas_compat]),
      (ns ++ `canon_compat_same, #[`Poincare4D.ThreeStageSmoothAtlas.blockFamily]),
      (ns ++ `parentMark_eq_childMark,
        #[`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff])] do
    let some ci := env.find? decl | throwError "Missing {decl}"
    let some _ := ci.value? (allowOpaque := true) | throwError "No body {decl}"
    -- constants used by the body, through the elaborator's auxiliary constants `decl._proof_i` etc.
    let mut used : Std.HashSet Name := {}
    let mut todo : Array Name := #[decl]
    let mut done : Std.HashSet Name := {}
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      unless done.contains c do
        done := done.insert c
        let some cc := env.find? c | throwError "UNKNOWN_CONSTANT_IN_BODY {c}"
        if let some v := cc.value? (allowOpaque := true) then
          for u in v.getUsedConstants do
            used := used.insert u
            if decl.isPrefixOf u && u != decl then todo := todo.push u
    for dep in deps do
      unless env.contains dep do throwError "UNKNOWN supplier {dep}"
      unless used.contains dep do throwError "{decl} does not use {dep}"
  liftIO <| IO.println s!"SMOOTH_STAGE_OWNED {owned.size}; THEOREMS {theorems}; CLOSURE {seen.size}; AXIOMS {ax}"
  liftIO <| IO.println "FREEZE_SAFE_CLOSURE_STD3_PASS; REDUCTION_PROVED_AT_FROZEN_TYPE; THREE_OPEN_TARGET_DEFS"
  liftIO <| IO.println "SMOOTH_STAGE_NOT_CONSTRUCTED; ORIGINAL_POINCARE_THEOREM_INCOMPLETE"
