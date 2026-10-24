import WholeImageIncidence
import ControlledImageMain
import AmbientIncidence
import Lean
set_option autoImplicit false
namespace Poincare4D.ActualCompressionWholeImage
example : actualWholeImageTarget := exact_consumer
example : controlledWholeImageTarget := controlled_exact_consumer
example : ambientWholeImageTarget := ambient_exact_consumer
#print axioms exists_annulus_subset
#print axioms original_annulus_in_ambient_neighborhood
#print axioms ambientWholeImageTarget_holds
#print axioms compact_opposing_piece_incidence_pairing
#print axioms controlledRoundedTarget_holds
#print axioms controlledWholeImageTarget_holds
#print axioms whole_chart_or_cap
#print axioms signed_pair_from_original_markings
#print axioms actualWholeImageTarget_holds
#print axioms original_outside_incidence_involution
end Poincare4D.ActualCompressionWholeImage

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`WholeImageTarget, `WholeImageRaw, `WholeImageGeometry, `WholeImageSigns, `WholeImageMain, `WholeImageIncidence, `ControlledImageTarget, `ControlledRounding, `ControlledImageMain, `AmbientImageTarget, `AnnulusNeighborhood, `AmbientImageMain, `AmbientIncidence, `AuditAmbientImage]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut stack : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditAmbientImage
    if owned.contains m then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      stack := stack.push n
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"OWNED\t{m}\t{n}"
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | none => throwError "Unknown proof dependency: {n}"
      | some ci =>
        if ci.isUnsafe then throwError "Unsafe dependency: {n}"
        if ci.isAxiom then
          unless allowed.contains n do throwError "Nonstandard transitive axiom: {n}"
          axs := axs.insert n
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
        for e in vals.push ci.type do
          for dep in e.getUsedConstants do
            unless seen.contains dep do stack := stack.push dep
  for required in #[`Poincare4D.ActualIncomingJointCollar.actualRoundedCompressionSphereTarget_holds,
      `Poincare4D.CanonicalSphereArcNormal.cell_sphere_inclusion_range,
      `Poincare4D.ActualCompressionHemisphereRank.original_capCoord_native_derivative,
      `Poincare4D.ActualIntersectionSign.localSign_first_reversing,
      `Poincare4D.ActualCompressionCapSign.closed_ball_native_jet,
      `Poincare4D.ActualCompressionWholeImage.actualWholeImageTarget_holds,
      `Poincare4D.ActualCompressionWholeImage.whole_chart_or_cap,
      `Poincare4D.ActualRoundedRetainedTorus.cylinderVector_norm,
      `Poincare4D.ActualCompressionWholeImage.original_outside_incidence_involution,
      `Poincare4D.ActualCompressionWholeImage.controlledRoundedTarget_holds,
      `Poincare4D.ActualCompressionWholeImage.controlledWholeImageTarget_holds,
      `Poincare4D.ActualCompressionWholeImage.exists_annulus_subset,
      `Poincare4D.ActualCompressionWholeImage.original_annulus_in_ambient_neighborhood,
      `Poincare4D.ActualCompressionWholeImage.ambientWholeImageTarget_holds,
      `Poincare4D.ActualCompressionWholeImage.compact_opposing_piece_incidence_pairing] do
    unless seen.contains required do throwError "Missing actual supplier: {required}"
  for m in owned do
    if m != `AuditAmbientImage && counts.getD m 0 == 0 then
      throwError "Missing owned mathematical module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println s!"UNION_CLOSURE\t{seen.size}\tAXIOMS\t{axs.toArray}"
  liftIO <| IO.println "ACTUAL_AMBIENT_NEIGHBORHOOD_COMPACT_PIECE_INCIDENCE_STD3_SAFETY_RAW_PASS; TRANSVERSE_PERTURBATION_PI1_LABELS_GEOMETRIC_DUAL_NOT_CLAIMED"
