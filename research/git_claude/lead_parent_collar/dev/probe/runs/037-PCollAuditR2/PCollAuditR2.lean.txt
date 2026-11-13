import PCollSanity
import PCollConeModel
import PCollR2Sanity
import Lean

/-!
# LEAD-CL-PARENT-COLLAR: throwing audit, revision 2

Throws unless: the frozen bytes of `PCollStatements.lean` (`STATEMENT_FREEZE.sha256`) and of
`PCollStatementsR2.lean` (`STATEMENT_FREEZE_R2.sha256`) are unchanged; every owned
declaration is safe; the constant closure of EVERY owned declaration (types, bodies, constructors, recursor
rules) contains no unknown constant, no unsafe/partial constant and exactly the axioms `propext`,
`Classical.choice`, `Quot.sound`; the frozen file contains no hand-written theorem; the proved targets are
proved at exactly their frozen types; the open targets are `Prop`-valued definitions with no owned inhabitant and
no owned declaration produces a `ParentCollar` or a `ParentCollarR2`. The revision-1 targets
`pcollA2Target`, `pcollA3JunctionTarget`, `pcollParentHalfTarget` are SUPERSEDED (review F1–F3) and stay unproved.
-/

noncomputable section ExactTypes
open Poincare4D Poincare4D.ParentCollarLead
example : pcollEstimateTarget := pcollEstimate_holds
example : pcollInjTarget := pcollInj_holds
example : pcollCornerHomeoTarget := pcollCornerHomeo_holds
example (negative : Bool) (p : (ℝ × ℂ) × ℝ) (hD : 0 ≤ p.2) :
    collarRealR negative (fun _ => 0) p = ThreeStageSmoothAtlas.collarReal negative p := collarRealR_zero negative p hD
example (negative j : Bool) (q : ℂ × ℂ) (h : q.1.im ≤ 0) :
    jPolarR negative j (fun _ => 0) q = ThreeStageSmoothAtlas.jPolarC negative j q := jPolarR_zero negative j q h
example {W : ℝ} (hW : 0 < W) : StrictAnti (coneModel (1 / 2) (3 / 2) W) := coneModel_pos hW
example {W : ℝ} (hW : 0 < W) : StrictAnti (coneModel (2 * Real.pi + 1 / 2) (3 / 2) W) := coneModel_neg hW
example (negative j : Bool) (lam : ℝ → ℝ) {δ L κ : ℝ} (hp : IsProfile lam δ L κ) (η₀ : ℝ) (q : ℂ × ℂ)
    (hD : q.1.im ≤ 0) (hζ : ‖q.2‖ ≤ δ) :
    jPolarR2 negative j lam η₀ q = ThreeStageSmoothAtlas.jPolarC negative j q := jPolarR2_core negative j lam hp η₀ q hD hζ
end ExactTypes

open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_parent_collar"
  for (file, man) in #[("source/PCollStatements.lean", "/STATEMENT_FREEZE.sha256"),
      ("source/PCollStatementsR2.lean", "/STATEMENT_FREEZE_R2.sha256")] do
    let check ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", root ++ man], cwd := some root }
    unless check.exitCode == 0 do throwError "Frozen bytes changed: {check.stdout} {check.stderr}"
    let manifest ← liftIO <| IO.FS.readFile (root ++ man)
    unless (manifest.splitOn file).length == 2 do throwError "Freeze manifest {man} does not list {file} exactly once"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PCollStatements, `PCollEstimate, `PCollInj, `PCollHomeo, `PCollSanity,
    `PCollConeModel, `PCollStatementsR2, `PCollR2Sanity]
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
        if m == `PCollStatements || m == `PCollStatementsR2 then frozenOwned := frozenOwned ++ ns
    unless found do throwError "Missing owned module {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    if ci.isTheorem then theorems := theorems + 1
  for n in frozenOwned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isTheorem then
      unless isStructure env n.getPrefix || isStructure env n.getPrefix.getPrefix || n.isInternalDetail do
        throwError "The frozen file contains a hand-written theorem {n}"
  -- full constant closure; unknown constants THROW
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
  let ns := `Poincare4D.ParentCollarLead
  -- proved targets at exactly their frozen types
  for (thm, tgt) in #[(`pcollEstimate_holds, `pcollEstimateTarget), (`pcollInj_holds, `pcollInjTarget),
      (`pcollCornerHomeo_holds, `pcollCornerHomeoTarget)] do
    match env.find? (ns ++ thm) with
    | some (.thmInfo v) =>
      unless v.type == mkConst (ns ++ tgt) do throwError "{thm} does not have the frozen type {tgt}"
    | _ => throwError "{thm} is not a theorem"
  let provedTargets : Array Name := #[`pcollEstimateTarget, `pcollInjTarget, `pcollCornerHomeoTarget]
  let openTargets : Array Name := #[`pcollA2Target, `pcollCornerSmoothTarget, `pcollA3OutsideTarget,
    `pcollA3JunctionTarget, `pcollParentHalfTarget, `pcollA2TargetR2, `pcollA3JunctionTargetR2,
    `pcollParentHalfTargetR2]
  let allTargets := provedTargets ++ openTargets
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
      if o != n && ci.type.getUsedConstants.contains n then
        throwError "An owned declaration mentions the open target {n} in its type: {o}"
    logInfo m!"OPEN_TARGET_DEF {n}"
  for o in owned do
    if (o.toString.endsWith "Target") && o.getPrefix == ns then
      unless allTargets.contains (o.replacePrefix ns .anonymous) do throwError "Unlisted target {o}"
  -- no owned declaration produces a ParentCollar / ParentCollarR2
  for pc in #[ns ++ `ParentCollar, ns ++ `ParentCollarR2] do
    unless isStructure env pc do throwError "Missing record {pc}"
    for o in owned do
      let some ci := env.find? o | throwError "UNKNOWN_OWNED_CONSTANT {o}"
      if !(pc.isPrefixOf o) && ci.type.getForallBody.getAppFn == mkConst pc then
        throwError "An owned declaration produces the open record {pc}: {o}"
  logInfo m!"RECORD ParentCollarR2 FIELDS {getStructureFields env (ns ++ `ParentCollarR2)}"
  -- the suppliers are really used
  for (decl, deps) in #[
      (ns ++ `collarCoordR, #[`Poincare4D.ThreeStageSmoothAtlas.collarBase,
        `Poincare4D.ThreeStageSmoothAtlas.collarAngle]),
      (ns ++ `collarRealR, #[`Poincare4D.ThreeStageSmoothAtlas.collarRadius1]),
      (ns ++ `cornerInv, #[`Poincare4D.ThreeStageSmoothAtlas.collarAngleInv,
        `Poincare4D.ThreeStageSmoothAtlas.collarBaseInv]),
      (ns ++ `jPolarR, #[`Poincare4D.ThreeStageSmoothAtlas.jOut]),
      (ns ++ `pcollParentHalfTarget, #[`Poincare4D.SmoothStageLead.SeamIndex.parentMark,
        `Poincare4D.SmoothStageLead.parentPiece, `Poincare4D.PlacementContractR3.blockIn]),
      (ns ++ `ParentCollar, #[]),
      (ns ++ `pcollEstimateTarget, #[ns ++ `cornerInv]),
      (ns ++ `jPolarR2, #[ns ++ `jLocalR2, ns ++ `jWeightR, `Poincare4D.ThreeStageSmoothAtlas.jOut]),
      (ns ++ `jLocalR2, #[ns ++ `jCut, ns ++ `regDepth, ns ++ `jLocalR]),
      (ns ++ `pcollA3JunctionTargetR2, #[ns ++ `jPolarR2, ns ++ `jBoxR2, ns ++ `IsProfile]),
      (ns ++ `ParentCollarR2, #[]),
      (ns ++ `pcollParentHalfTargetR2, #[ns ++ `ParentCollarR2, `Poincare4D.SmoothStageLead.SeamIndex.parentMark])] do
    let some ci := env.find? decl | throwError "Missing {decl}"
    let mut used : Std.HashSet Name := {}
    for u in ci.type.getUsedConstants do used := used.insert u
    if let some v := ci.value? (allowOpaque := true) then
      for u in v.getUsedConstants do used := used.insert u
    for dep in deps do
      unless env.contains dep do throwError "UNKNOWN supplier {dep}"
      unless used.contains dep do throwError "{decl} does not use {dep}"
  liftIO <| IO.println s!"PCOLL_OWNED {owned.size}; THEOREMS {theorems}; CLOSURE {seen.size}; AXIOMS {ax}"
  liftIO <| IO.println "FREEZE_SAFE_CLOSURE_STD3_PASS; ESTIMATE_INJ_HOMEO_PROVED_AT_FROZEN_TYPES; EIGHT_OPEN_TARGET_DEFS (THREE R1 SUPERSEDED)"
  liftIO <| IO.println "CONE_MODEL_STRICT_ANTI_BOTH_SIGNS; R2_CORE_PRESERVED; PARENT_COLLAR_NOT_CONSTRUCTED; ORIGINAL_POINCARE_THEOREM_INCOMPLETE"
