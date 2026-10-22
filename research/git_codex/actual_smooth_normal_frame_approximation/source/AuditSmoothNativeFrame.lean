import SmoothNormalFrameConsumer
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SmoothNormalFrameTarget, `ConvexSectionApproximation,
    `NativePullbackSmooth, `NativeFrameOnCompact, `BundleFrameOpenness,
    `SmoothNormalFrameFinal, `SmoothNormalFrameConsumer]
  let upstream : Array Name := #[`Mathlib.Geometry.Manifold.VectorBundle.Pullback]
  let modules := owned ++ upstream
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if modules.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "New axiom declaration: {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  let mut ownedCount : Nat := 0
  let mut upstreamCount : Nat := 0
  for moduleName in modules do
    let count := counts.getD moduleName 0
    if count == 0 then throwError "No audited declarations in {moduleName}"
    if owned.contains moduleName then
      ownedCount := ownedCount + count
      liftIO <| IO.println s!"OWNED_MODULE\t{moduleName}\t{count}"
    else
      upstreamCount := upstreamCount + count
      liftIO <| IO.println s!"UPSTREAM_MODULE\t{moduleName}\t{count}"
  liftIO <| IO.println s!"OWNED_COUNT\t{ownedCount}"
  liftIO <| IO.println s!"UPSTREAM_COUNT\t{upstreamCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print axioms Poincare4D.ActualSmoothNormalFrameApproximation.exists_smooth_section_coordinate_approx
#print axioms Poincare4D.ActualSmoothNormalFrameApproximation.native_smooth_of_pullback_section
#print axioms Poincare4D.ActualSmoothNormalFrameApproximation.smooth_native_frame_on_compact
#print axioms Poincare4D.ActualSmoothNormalFrameApproximation.actualSmoothNormalFrameTarget_holds
#print axioms Poincare4D.ActualSmoothNormalFrameApproximation.original_smooth_native_frame_consumer
