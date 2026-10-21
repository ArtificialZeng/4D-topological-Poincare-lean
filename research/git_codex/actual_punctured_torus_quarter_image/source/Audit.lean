import ActualQuarterFloorImage
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualQuarterBandSigns, `ActualQuarterBandImage, `ActualQuarterFloorImage]
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"


#print axioms Poincare4D.ActualPuncturedTorusQuadrant.bandPt_re_nonneg_iff

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.bandPt_snd_im

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.bandPt_quadrant_iff

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.band_positive_has_lift

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.band_lift_has_positive_point

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.quarter_lift_has_positive_floor

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.positive_floor_has_quarter_lift

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.image_positive_floor

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.mem_floorDomain_iff_exists_quarter_lift

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.range_quarterMap

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.quarterLiftHomeomorph

#print axioms Poincare4D.ActualPuncturedTorusQuadrant.quarterLiftHomeomorph_val

#check Poincare4D.ActualPuncturedTorusQuadrant.mem_floorDomain_iff_exists_quarter_lift

#check Poincare4D.ActualPuncturedTorusQuadrant.range_quarterMap

#check Poincare4D.ActualPuncturedTorusQuadrant.quarterLiftHomeomorph_val
