import InteriorPairGeometry
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`InteriorModelFace, `NativeInteriorCharts,
    `NativeInteriorValues, `OriginalInteriorCell, `NativeInteriorPair, `InteriorPairGeometry]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{axs}"
  if count < 30 then throwError "Expected at least thirty owned declarations, found {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.ActualNativeInteriorPair.nativeInteriorLiteralPairHomeomorph
set_option pp.universes true in
#check @Poincare4D.ActualNativeInteriorPair.nativeInteriorLiteralPair_outer_fixed
set_option pp.universes true in
#check @Poincare4D.ActualNativeInteriorPair.whole_original_interior_cell_subset_interiorRegion

#print axioms Poincare4D.ActualNativeInteriorPair.nativeInteriorLiteralPairHomeomorph
#print axioms Poincare4D.ActualNativeInteriorPair.nativeInteriorLiteralPair_outer_fixed
#print axioms Poincare4D.ActualNativeInteriorPair.whole_original_interior_cell_subset_interiorRegion
