import R34Transfer
import Lean

/-!
# LEAD-CL-THM51-R34: throwing audit

Throws unless: the frozen bytes are unchanged; every owned declaration is safe; the constant closure of
EVERY owned declaration contains no unknown constant, no unsafe/partial constant and no axiom other than
`propext`, `Classical.choice`, `Quot.sound`; every open target is a `Prop`-valued definition without any
owned inhabitant; every delivered instance has exactly its announced type.
-/

noncomputable section ExactTypes
open Poincare4D Poincare4D.Thm51Rows34 Poincare4D.PlacementContractR3
example (m n : ℕ) : InternalTower zeroTree m zeroTree n := zeroInternal m n
example (m n : ℕ) : ∃ x : Stage zeroTree m, x ∉ Set.range (zeroInternal m n).into := zeroInternal_proper m n
example (m n : ℕ) (D : Spines zeroTree m) (D' : Spines zeroTree n) :
    (zeroInternal m n).Agreement D D' 0 (Nat.zero_le _) (Nat.zero_le _) := zeroInternal_agreement m n D D'
example (m : ℕ) : TorusCompression (zeroTorus m) := zeroCompression m
example (m : ℕ) : DiskFilling (zeroLongitude m) := zeroDiskFilling m
example (m : ℕ) : C(CylinderSphere,SpineComplement (carriedSpines zeroTree m) 0) := zeroSphere m
example : Row3Output (carriedSpines zeroTree 2) := zeroRow3Output
example {T : FiniteBranchingPlumbingTower.LevelTree} {m : ℕ} (D : Spines T m) (j : Fin (m+1)) (d : ℕ)
    (hd : d ≤ m) (v : FiniteBranchingPlumbingTower.Vertex T d) : RelativeCoreMove D j d hd v :=
  constantMove D j d hd v
example (m n d : ℕ) (hd : d ≤ m) : CleanCollar (zeroInternal m n) d hd := zeroCleanCollar m n d hd
example (T : FiniteBranchingPlumbingTower.LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : FiniteBranchingPlumbingTower.Vertex T 1) :
    Nonempty (CircleFilling (carriedSpines T 2) 1 (linkingCircle T 2 1 one_le_two v)) :=
  secondMeridianFilling T hT v
example : CircleFilling (carriedSpines linearTree 2) 1 (linkingCircle linearTree 2 1 one_le_two (0 : Fin 1)) :=
  linearFilling
example : CircleFilling (carriedSpines linearTree 5) 1
    (linkingCircle linearTree 5 1 (by norm_num) (0 : Fin 1)) := linearFillingSix
end ExactTypes

open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34"
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", root ++ "/TARGET_FREEZE.sha256"], cwd := some root }
  unless check.exitCode == 0 do throwError "Frozen bytes changed: {check.stdout} {check.stderr}"
  let manifest ← liftIO <| IO.FS.readFile (root ++ "/TARGET_FREEZE.sha256")
  for f in #["source/R34Carrier.lean", "source/R34Row3.lean", "source/R34Row4.lean"] do
    unless (manifest.splitOn f).length == 2 do throwError "Freeze manifest does not list {f} exactly once"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`R34Carrier, `R34Row3, `R34Row4, `R34Instances, `R34Transfer]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ ns
    unless found do throwError "Missing owned module {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ownedSet : Std.HashSet Name := owned.foldl (fun s n => s.insert n) {}
  let mut theorems := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    if ci.isTheorem then theorems := theorems + 1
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
  -- open targets: Prop-valued definitions, never inhabited by an owned declaration
  let ns := `Poincare4D.Thm51Rows34
  let openTargets : Array Name := #[`secondMeridianNullTarget, `lowSpinePi1Target, `torusOffTarget,
    `torusMeetsOnceTarget, `row3OutputTarget, `theorem41Target, `theorem42Target, `theorem43Target,
    `theorem44Target, `cleanCollarTarget]
  for short in openTargets do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo v) =>
      unless v.type.isProp do throwError "Open target is not a Prop {n}"
    | _ => throwError "Open target changed declaration kind {n}"
    for o in owned do
      let some ci := env.find? o | throwError "UNKNOWN_OWNED_CONSTANT {o}"
      if o != n && ci.type.getUsedConstants.contains n then
        throwError "An owned declaration mentions the open target {n} in its type: {o}"
    logInfo m!"OPEN_TARGET_DEF {n}"
  -- every target of the frozen modules is in the list (no hidden target)
  for o in owned do
    if (o.toString.endsWith "Target") && o.getPrefix == ns then
      unless openTargets.contains (o.replacePrefix ns .anonymous) do throwError "Unlisted target {o}"
  -- the new records: fields are listed for the reviewer
  for short in #[`DiskFilling, `CircleFilling, `TorusCompression, `Row3Output, `InternalTower,
      `RelativeCoreMove, `CleanAnnulus, `CleanCollar] do
    let n := ns ++ short
    unless isStructure env n do throwError "Missing record {n}"
    logInfo m!"RECORD {n} FIELDS {getStructureFields env n}"
  -- the corrected carrier is really used; the transfer really uses the earlier theorem
  for (decl, deps) in #[
      (ns ++ `secondMeridianFilling, #[`Poincare4D.ThreeStageMeridian.lemma41_meridian_filling]),
      (ns ++ `carriedSpines, #[`Poincare4D.PlacementContractR3.spinesOfEdges]),
      (ns ++ `spine_pullback, #[ns ++ `connecting_track]),
      (ns ++ `lowerSpine_zero_coords, #[`Poincare4D.Reembedding44.ZeroKinkCoreComplement.mem_core_iff])] do
    let some ci := env.find? decl | throwError "Missing {decl}"
    let some value := ci.value? (allowOpaque := true) | throwError "No body {decl}"
    for dep in deps do
      unless env.contains dep do throwError "UNKNOWN supplier {dep}"
      unless value.getUsedConstants.contains dep do throwError "{decl} does not use {dep}"
  for (decl, deps) in #[
      (ns ++ `InternalTower.mk, #[`Poincare4D.PlacementContractR3.Stage,
        `Poincare4D.PlacementContractR3.physicalBoundary, `Poincare4D.PlacementContractR3.rootMark]),
      (ns ++ `Row3Output.mk, #[`Poincare4D.PlacementContractR3.lowerSpine, ns ++ `distinguishedTorus,
        ns ++ `linkingCircle])] do
    let some ci := env.find? decl | throwError "Missing {decl}"
    for dep in deps do
      unless env.contains dep do throwError "UNKNOWN carrier constant {dep}"
      unless ci.type.getUsedConstants.contains dep do throwError "{decl} type does not mention {dep}"
  for inst in #[`zeroInternal, `zeroCompression, `zeroDiskFilling, `zeroRow3Output, `constantMove,
      `zeroCleanCollar, `linearFilling, `linearFillingSix] do
    unless ownedSet.contains (ns ++ inst) do throwError "Missing honest instance {inst}"
  liftIO <| IO.println s!"R34_OWNED {owned.size}; THEOREMS {theorems}; CLOSURE {seen.size}; AXIOMS {ax}"
  liftIO <| IO.println "R34_FREEZE_SAFE_CLOSURE_STD3_PASS; TEN_OPEN_TARGET_DEFS; NO_OWNED_TARGET_PRODUCER"
  liftIO <| IO.println "DESIGN_ONLY; THEOREM_5_1_OPEN; ORIGINAL_POINCARE_THEOREM_INCOMPLETE"
