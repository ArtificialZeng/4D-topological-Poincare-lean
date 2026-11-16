import PCTSMain4
import Lean

/-! Throwing cumulative audit of the EXACT smoothness producer and reduced A2 assembly.
Only author compilation and reused upstream objects are asserted, not an independent dependency rebuild. -/
open Lean Elab Command in
run_cmd do
  let check ← liftIO <| IO.Process.output {
    cmd := "python3", args := #["/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_parent_collar_a2_tubes_smooth/dev/check_receipts4.py"] }
  unless check.exitCode == 0 do throwError "Source/object/receipt binding failed: {check.stdout} {check.stderr}"
  logInfo m!"{check.stdout}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PCTSOffTubesComponent, `PCTSOffTubesChosen, `PCTSOffTubesReduction, `PCTSSmooth, `PCTSMain, `PCTSSmoothCharts, `PCTSSmoothOutside, `PCTSSmoothAngles, `PCTSSmoothOutAngles, `PCTSSmoothDischarge, `PCTSSmoothRadial, `PCTSSmoothLocalAnalytic, `PCTSSmoothLocal, `PCTSSmoothGlue, `PCTSEndpoint, `PCTSEdgePreflight, `PCTSEdgeSmooth, `PCTSEdgeDeriv, `PCTSEdgeCoords, `PCTSEdgeMembership, `PCTSEdgeFormula, `PCTSPortInverse, `PCTSEdgeInvertible, `PCTSEdgeCompat, `PCTSInteger, `PCTSOutsideEdge, `PCTSConeBoth, `PCTSPiecePackages, `PCTSSmoothAll, `PCTSMain4]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ names
    unless found do throwError "Missing owned module {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    if ci.isTheorem then theorems := theorems + 1
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial closure constant {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless axioms.size == 3 do throwError "Expected exactly three standard axioms, found {axioms}"
  if seen.contains `Poincare4D.ParentCollarLead.PCA2.UniformAssemblyAvailable then
    throwError "Forbidden superseded universal-preparation assembly assumption in proof closure"
  logInfo m!"PCTS4_AUDIT_SMOOTHNESS_PRODUCER_PASS modules={modules.size} owned={owned.size} theorems={theorems} closure={seen.size} axioms={axioms}"

noncomputable section
set_option autoImplicit false
open Poincare4D.ParentCollarLead

-- Exact requested producer: no assumed smoothness or endpoint predicate.
example (hJ : junctionSmallTarget) (hI : PCA2.FundamentalInjectivityProduced hJ) :
    PCA2.SmoothNegProduced hJ := smoothNegProduced_of_inj hJ hI

-- Exact reduced A2: no independent annulus or smoothness assumption.
example (hJ : junctionSmallTarget) (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ) : pcollA2TargetR2 :=
  pcollA2TargetR2_of_junctionSmall_inj_emb hJ hI hE

open Lean Elab Command in
run_cmd logInfo "SMOOTHNEG_PRODUCED_FROM_HJ_HI_PROVED; A2_FROM_HJ_HI_HE_PROVED; NO_ORIGINAL_POINCARE_COMPLETION"
