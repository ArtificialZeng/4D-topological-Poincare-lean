import FullTrackMain
import Lean

/-! Strict all-owned gate for CL-ACTUAL-C3-FULL-TRACK-CONTROL.

It audits ALL declarations of the owned modules `FullTrackTarget`, `TailAnnulus`, `FullTrackCore`, `FullTrackMain` and
this gate, private and generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a retention theorem not of the exact type `originalC3FullTrackTarget → originalC3PairedCapLedgerTarget`;
- a direct supplier that the producers do not actually use.

The direct suppliers:
- Stage 1: root's track incidence `thirdCoreTrackTarget_holds` (`724f370fc`); my `continuous_thirdCoreTrack`; the
  marked chart `incoming_marked_chart_annulus` / `incoming_marked_chart_unit`; `exists_annulus_subset`; and the EXISTING
  ambient Hausdorff instance `instT2SpaceBlockUnion_torusCollar`.
- Stage 2: the ONE producer `actualTwoLiftCompressionTarget_holds`; root's `two_lift_chart_or_cap`; the paired-cap
  suppliers (`capIncidenceHomeomorph`, `actual_cap_pair_paths_null`, `reflect_law_of_signed_pairs`); the native unit;
  the chart, germ and canonical incidence; the literal `truncC3Map`.

NOT claimed: cap avoidance or genericity, finite counts, other cores, the oriented surface or seam, Whitney disks, DET. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3FullTrackControlGate
open Poincare4D.ActualC3FullTrackControl

/-- The gate's own restatements of the supplied targets (so the owned audit covers this gate). -/
theorem gate_tailAvoidingAnnulus : tailAvoidingAnnulusTarget := tailAvoidingAnnulusTarget_holds
theorem gate_fullTrack : originalC3FullTrackTarget := originalC3FullTrackTarget_holds

/-- The REAL producers through the FROZEN literal raw consumers. -/
example := @tailAvoidingAnnulusExactRaw tailAvoidingAnnulusTarget_holds
example := @originalC3FullTrackExactRaw originalC3FullTrackTarget_holds

/-- The retention check, applied to the real producer. -/
example : ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget :=
  fullTrack_retains_pairedCapLedger originalC3FullTrackTarget_holds

end Poincare4D.ActualC3FullTrackControlGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FullTrackTarget, `TailAnnulus, `FullTrackCore, `FullTrackMain, `AuditFullTrack]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditFullTrack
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
  let roots : Array Name := #[`Poincare4D.ActualC3FullTrackControl.originalC3FullTrackTarget_holds,
    `Poincare4D.ActualC3FullTrackControl.tailAvoidingAnnulusTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualThirdCoreTrack.thirdCoreTrackTarget_holds,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.continuous_thirdCoreTrack,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit,
    `Poincare4D.ActualCompressionWholeImage.exists_annulus_subset,
    `Poincare4D.TorusNeighborhood.instT2SpaceBlockUnion_torusCollar,
    `Poincare4D.ActualC3FullTrackControl.tailAvoidingAnnulusTarget_holds,
    `Poincare4D.ActualC3FullTrackControl.compactLocalFullTrack,
    `Poincare4D.ActualPhaseLiftCompression.actualTwoLiftCompressionTarget_holds,
    `Poincare4D.ActualPhaseLiftCompression.two_lift_chart_or_cap,
    `Poincare4D.ActualCompressionCapPairing.capIncidenceHomeomorph,
    `Poincare4D.ActualPhaseLiftCompression.actual_cap_pair_paths_null,
    `Poincare4D.ActualC3PairedCapLedger.reflect_law_of_signed_pairs,
    `Poincare4D.ActualOriginalC3TransverseAssembly.native_transverse_unit,
    `Poincare4D.ActualOriginalC3TransverseAssembly.original_chart_germ,
    `Poincare4D.ActualThirdCoreTrack.thirdCoreNativeTarget_holds,
    `Poincare4D.ActualC3LocalSourceChart.c3LocalSourceChartTarget_holds,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualC3FullTrackControl.tailAvoidingAnnulusTarget_holds,
      `Poincare4D.ActualC3FullTrackControl.tailAvoidingAnnulusTarget),
    (`Poincare4D.ActualC3FullTrackControl.tailAvoidingAnnulus_exact,
      `Poincare4D.ActualC3FullTrackControl.tailAvoidingAnnulusTarget),
    (`Poincare4D.ActualC3FullTrackControl.originalC3FullTrackTarget_holds,
      `Poincare4D.ActualC3FullTrackControl.originalC3FullTrackTarget),
    (`Poincare4D.ActualC3FullTrackControl.originalC3FullTrack_exact,
      `Poincare4D.ActualC3FullTrackControl.originalC3FullTrackTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  -- the retention theorem has EXACTLY the type `new target → paired cap ledger target`
  match env.find? `Poincare4D.ActualC3FullTrackControl.fullTrack_retains_pairedCapLedger with
  | some ci =>
    let want := Expr.forallE `h (mkConst `Poincare4D.ActualC3FullTrackControl.originalC3FullTrackTarget)
      (mkConst `Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget) .default
    unless ci.type.eqv want do throwError "fullTrack_retains_pairedCapLedger has the wrong type"
    liftIO <| IO.println s!"RETAINS\toriginalC3FullTrackTarget → originalC3PairedCapLedgerTarget"
  | none => throwError "Missing retention theorem"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
