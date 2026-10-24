import PairedCapMain
import Lean

/-! Strict all-owned gate for CL-ACTUAL-C3-PAIRED-CAP-LEDGER.

It audits ALL declarations of the owned modules `PairedCapTarget`, `PairedCapCore`, `PairedCapMain` and this gate,
private and generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a retention theorem not of the exact type `originalC3PairedCapLedgerTarget → originalC3NativeUnitTarget`;
- a direct supplier that the producer does not actually use.

The direct suppliers:
- root's original-data sphere producer `actualTwoLiftCompressionTarget_holds` (ONE call);
- `signed_pair_from_cap_markings`, `actual_cap_pair_paths_null` and `jointCap_smooth`;
- `capIncidenceHomeomorph`, `capIncidenceHomeomorph_parameters`, `reflect_lower_iff`, `reflect_ne_of_mem` and
  `reflect_involutive`;
- the ledger helpers `exists_transition_annulus_avoiding_opposing`, `unique_central_opposite_hit` and
  `native_opposing_transverse_from_central`;
- the native unit `native_transverse_unit` (`8f2e2d618`);
- the germ `original_chart_germ` / `native_transverse_congr_germ` and the native track `thirdCoreNativeTarget_holds`;
- the chart `c3LocalSourceChartTarget_holds`, the canonical incidence `truncC3Map_single_torus_incidence`, and the
  literal `truncC3Map`.

NOT claimed: cap finiteness or transversality, genericity, avoidance, the track remainder, the oriented surface or seam,
Whitney disks, DET. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3PairedCapLedgerGate
open Poincare4D.ActualC3PairedCapLedger

/-- The gate's own restatement of the supplied target (so the owned audit covers this gate). -/
theorem gate_pairedCapLedger : originalC3PairedCapLedgerTarget := originalC3PairedCapLedgerTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @originalC3PairedCapLedgerExactRaw originalC3PairedCapLedgerTarget_holds

/-- The retention check, applied to the real producer. -/
example : ActualOriginalC3TransverseAssembly.originalC3NativeUnitTarget :=
  pairedCapLedger_retains_nativeUnit originalC3PairedCapLedgerTarget_holds

end Poincare4D.ActualC3PairedCapLedgerGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PairedCapTarget, `PairedCapCore, `PairedCapMain, `AuditPairedCap]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditPairedCap
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      if isPrivateName n then privCount := privCount + 1
      if n.isInternalDetail then genCount := genCount + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  -- the TRANSITIVE constant closure of the producer
  let roots : Array Name := #[`Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget_holds,
    `Poincare4D.ActualC3PairedCapLedger.paired_cap_incidence_opposite_signs]
  for r in roots do
    unless env.contains r do throwError "Missing producer {r}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  let mut implBy : Nat := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        if ci.isUnsafe then throwError "Unsafe constant in the producer closure: {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then implBy := implBy + 1
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => throwError "Unknown constant in the producer closure: {n}"
  -- efficiency clause: no import whitelist or supplier census; only the DIRECT suppliers must be used
  let required : Array Name := #[`Poincare4D.ActualPhaseLiftCompression.actualTwoLiftCompressionTarget_holds,
    `Poincare4D.ActualPhaseLiftCompression.signed_pair_from_cap_markings,
    `Poincare4D.ActualPhaseLiftCompression.actual_cap_pair_paths_null,
    `Poincare4D.ActualIncomingJointCollar.jointCap_smooth,
    `Poincare4D.ActualCompressionCapPairing.capIncidenceHomeomorph,
    `Poincare4D.ActualCompressionCapPairing.capIncidenceHomeomorph_parameters,
    `Poincare4D.ActualCompressionCapPairing.reflect_lower_iff,
    `Poincare4D.ActualCompressionCapPairing.reflect_ne_of_mem,
    `Poincare4D.ActualCompressionCapPairing.reflect_involutive,
    `Poincare4D.ActualPhaseLiftCompression.exists_transition_annulus_avoiding_opposing,
    `Poincare4D.ActualPhaseLiftCompression.unique_central_opposite_hit,
    `Poincare4D.ActualPhaseLiftCompression.native_opposing_transverse_from_central,
    `Poincare4D.ActualOriginalC3TransverseAssembly.native_transverse_unit,
    `Poincare4D.ActualOriginalC3TransverseAssembly.original_chart_germ,
    `Poincare4D.ActualOriginalC3TransverseAssembly.native_transverse_congr_germ,
    `Poincare4D.ActualThirdCoreTrack.thirdCoreNativeTarget_holds,
    `Poincare4D.ActualC3LocalSourceChart.c3LocalSourceChartTarget_holds,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget_holds,
      `Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget),
    (`Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedger_exact,
      `Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  -- the retention theorem has EXACTLY the type `new target → root native-unit target`
  match env.find? `Poincare4D.ActualC3PairedCapLedger.pairedCapLedger_retains_nativeUnit with
  | some ci =>
    let want := Expr.forallE `h (mkConst `Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget)
      (mkConst `Poincare4D.ActualOriginalC3TransverseAssembly.originalC3NativeUnitTarget) .default
    unless ci.type.eqv want do throwError "pairedCapLedger_retains_nativeUnit has the wrong type"
    liftIO <| IO.println s!"RETAINS\toriginalC3PairedCapLedgerTarget → originalC3NativeUnitTarget"
  | none => throwError "Missing retention theorem"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
