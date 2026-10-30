import FinitePlanarClosedDiskMain
import PlanarReferenceAuditA
import PlanarReferenceAuditB
import PlanarMotionAudit
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualFinitePlanarClosedDiskMotionGate
theorem exact_frozen_target : ActualOriginalFiniteSourceFootNormalization.finitePlanarClosedDiskTarget :=
  ActualFinitePlanarClosedDiskMotion.finitePlanarClosedDiskTarget_holds
end Poincare4D.ActualFinitePlanarClosedDiskMotionGate
#print axioms Poincare4D.ActualFinitePlanarClosedDiskMotionGate.exact_frozen_target

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `FinitePlanarClosedDiskAudit
    if m == `FinitePlanarClosedDiskAudit then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard gate axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted final-gate declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  if count == 0 then throwError "Missing exact target gate"
  let main := `Poincare4D.ActualFinitePlanarClosedDiskMotion.finitePlanarClosedDiskTarget_holds
  let target := `Poincare4D.ActualOriginalFiniteSourceFootNormalization.finitePlanarClosedDiskTarget
  let some mainCI := env.find? main | throwError "Missing actual whole-disk producer"
  unless mainCI.type == mkConst target do throwError "Exact frozen target type changed"
  let axs ← collectAxioms main
  unless axs.all allowed.contains do throwError "Nonstandard actual producer axioms: {axs}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[main]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure declaration {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure declaration {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.ActualFinitePlanarClosedDiskMotion.whole_disks_compact_motion,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.uniform_translation_radius,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.finite_ball_scaling,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.protected_ball_collar,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.finite_centers_translation_germs,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.parking_centers,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.disjoint_centers_translation_germs,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.fixed_germ_of_compact,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.finite_point_translation_motion,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.translation_motion_of_preconnected,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.TranslationMotion.trans,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.TranslationMotion.symm,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.local_translation_motion,
    `Poincare4D.ActualFinitePlanarClosedDiskMotion.finite_point_room_preconnected,
    `DifferentialGeometry.Analysis.exists_compact_diffeomorph_translate_on_closedBall,
    `DifferentialGeometry.Analysis.exists_compact_diffeomorph_scale_at,
    `Set.Countable.isPathConnected_compl_of_one_lt_rank,
    `OpenPartialHomeomorph.univBall,
    `IsCompact.exists_thickening_subset_open,
    `thickening_closedBall,
    `Infinite.natEmbedding,
    `Complex.conjCLE,
    `Homeomorph.smulOfNeZero,
    `Homeomorph.trans] do
    unless seen.contains n do throwError "Actual supplier absent from proof closure {n}"
    liftIO <| IO.println s!"USES {n}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected native interior alias imported"
  liftIO <| IO.println "NO_REJECTED_NATIVE_INTERIOR_ALIAS"
  liftIO <| IO.println s!"SUPPLIED {main} {target}"
  liftIO <| IO.println "SCOPE literal full closed labelled disk formulas and conjugating exterior; empty labels included; no original G assembly or finite-block standardness claim"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
