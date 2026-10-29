import OriginalMarkedBoundarySolidTorusMain
import MarkedBoundarySolidTorusAudit
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundarySolidTorusGate
open ActualOriginalMarkedBoundarySolidTorus
theorem original_only : originalMarkedBoundarySolidTorusPairTarget := originalMarkedBoundarySolidTorusPairTarget_holds
theorem preserve_same_witness : originalMarkedBoundarySolidTorusForgetTarget := originalMarkedBoundarySolidTorusForgetTarget_holds
end Poincare4D.ActualOriginalMarkedBoundarySolidTorusGate
#print axioms Poincare4D.ActualOriginalMarkedBoundarySolidTorusGate.original_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalMarkedBoundarySolidTorusTarget, `OriginalMarkedBoundarySolidTorusAssembly, `OriginalMarkedBoundarySolidTorusMain, `AuditOriginalMarkedBoundarySolidTorus, `MarkedBoundarySolidTorusTarget, `MarkedBoundarySolidTorusCore, `MarkedBoundarySolidTorusMain, `MarkedBoundarySolidTorusAudit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalMarkedBoundarySolidTorus
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale NativeInterior alias imported"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairTarget_holds, `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairForgetTarget_holds, `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusForgetTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusFromReady_of_geometry,
    `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPair_of_geometry,
    `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusForget,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget_holds,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorus_exists,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundary_uniform_source,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.marked_product_smooth_of_self,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.marked_product_local_diffeomorphism_of_self,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundaryAnnulus_radial,
    `Poincare4D.ActualOriginalCanonicalBoundaryJet.originalCanonicalBoundaryJetPairTarget_holds,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,
    `Exists.imp,
    `And.imp_right]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[(`Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget_holds, `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget),
    (`Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusFromReadyTarget_holds, `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusFromReadyTarget),
    (`Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairTarget_holds, `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairTarget),
    (`Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusForgetTarget_holds, `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusForgetTarget),
    (`Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairForgetTarget_holds, `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
