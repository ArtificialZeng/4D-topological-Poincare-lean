import MarkedBoundarySolidTorusMain
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualMarkedBoundarySolidTorusGate
theorem solid_torus_only : ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget :=
  ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget_holds
end Poincare4D.ActualMarkedBoundarySolidTorusGate
#print axioms Poincare4D.ActualMarkedBoundarySolidTorusGate.solid_torus_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`MarkedBoundarySolidTorusTarget,`MarkedBoundarySolidTorusCore,`MarkedBoundarySolidTorusMain,`MarkedBoundarySolidTorusAudit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `MarkedBoundarySolidTorusAudit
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
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown proof-closure declaration {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure declaration {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundary_uniform_source,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundaryAnnulus_radial,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundaryShift_eq,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.marked_product_smooth_of_self,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.marked_product_local_diffeomorphism_of_self,
    `PartialDiffeomorph.open_source,`PartialDiffeomorph.contMDiffOn,
    `PartialDiffeomorph.isLocalDiffeomorphAt,`Diffeomorph.isLocalDiffeomorph,
    `IsLocalDiffeomorphAt.comp,`ContMDiffOn.comp,`Topology.IsOpenEmbedding.of_comp,
    `Continuous.isClosedEmbedding,`isCompact_range,`IsCompact.exists_thickening_subset_open,
    `abs_norm_sub_norm_le,`chartedSpaceSelf_prod,`modelWithCornersSelf_prod] do
    unless seen.contains n do throwError "Actual supplier absent from proof closure {n}"
    liftIO <| IO.println s!"USES {n}"
  let main := `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget_holds
  let target := `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget
  let some ci := env.find? main | throwError "Missing solid torus factory"
  unless ci.type == mkConst target do throwError "Frozen full-parameter solid torus target type changed"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected native interior alias imported"
  liftIO <| IO.println "NO_REJECTED_NATIVE_INTERIOR_ALIAS"
  liftIO <| IO.println s!"SUPPLIED {main} {target}"
  liftIO <| IO.println "SCOPE entire marked parameter collar and closed solid torus; no Whitney framing or full original consumer claimed"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
