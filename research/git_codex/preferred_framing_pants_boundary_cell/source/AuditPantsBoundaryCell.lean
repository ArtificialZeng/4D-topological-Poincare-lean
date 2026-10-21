import ActualPantsBoundaryCell
import PantsBoundaryTarget
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PinnedRoundPants, `PinnedPantsGeometry, `ActualPantsBoundaryMaps,
    `ActualPantsBoundaryTransport, `PinnedPantsSemicircles, `PinnedPantsCircleTransport,
    `PinnedPantsCircleInversion, `PinnedPantsRetractions, `PinnedPantsBoundaryRelation,
    `PantsBasedComposition, `ActualPantsBoundaryCell]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{idx.toNat}\t{moduleName}\t{n}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c == 0 then throwError "Empty coverage: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"


namespace Poincare4D.PreferredFramingPantsBoundaryCell
open DifferentialGeometry.Topology

/-- Exact terminal consumer: no successful boundary, degree, framing, ambient
extension or group presentation hypothesis is supplied. -/
theorem exact_original_source_and_corrected_consumer (s : Bool) :
    ActualCorrectedLongitudeAbelianNull.SourceBoundaryAbelianNull s ∧
      Abelianization.of (PreferredFramingTraceObligation.correctedLongitudeElement s)=1 :=
  ⟨sourceBoundary_abelian_null s,correctedLongitude_abelian_null s⟩
end Poincare4D.PreferredFramingPantsBoundaryCell

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let names := #[
    `Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants.closedPants_boundary_relation,
    `Poincare4D.PreferredFramingPantsBoundaryCell.sourceBoundary_abelian_null,
    `Poincare4D.PreferredFramingPantsBoundaryCell.correctedLongitude_abelian_null,
    `Poincare4D.PreferredFramingPantsBoundaryCell.exact_original_source_and_corrected_consumer]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in names do
    let ci ← getConstInfo n
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Terminal nonstandard axioms: {n}: {axs}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden terminal declaration: {n}"
    liftIO <| IO.println s!"EXACT_STD3_SAFETY\t{n}\t{axs}"
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    liftIO <| IO.println s!"EXACT_TERMINAL_TYPE\t{n}\n{ty}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_SOURCE_ABNULL_AND_ACTUAL_CORRECTED_LONGITUDE_PROVED_PARENT_TRACE_EXTENSION_NOT_CLAIMED"

#print Poincare4D.ActualCorrectedLongitudeAbelianNull.SourceBoundaryAbelianNull
#print Poincare4D.ActualCorrectedLongitudeAbelianNull.sourceBoundaryElement
#print Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants.planarModel
#print Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants.planarCircleMap
#print Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants.closedPants_boundary_relation
#print axioms Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants.closedPants_boundary_relation
#print axioms Poincare4D.PreferredFramingPantsBoundaryCell.sourceBoundary_abelian_null
#print axioms Poincare4D.PreferredFramingPantsBoundaryCell.correctedLongitude_abelian_null
#check @Poincare4D.PreferredFramingPantsBoundaryCell.exact_original_source_and_corrected_consumer
