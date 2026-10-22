import CompressionHemisphereRankRawConsumers
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CompressionHemisphereRankTarget, `CompressionCoordinateDifferentials,
    `CompressionHemisphereRankMain, `CompressionHemisphereRankRawConsumers, `AuditCompressionHemisphereRank]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditCompressionHemisphereRank
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditCompressionHemisphereRank
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditCompressionHemisphereRank then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualCompressionHemisphereRank.original_sh_smooth,`Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3_val_smooth),
    (`Poincare4D.ActualCompressionHemisphereRank.original_sxy_smooth,`Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3_val_smooth),
    (`Poincare4D.ActualCompressionHemisphereRank.original_capCoord_smooth,`Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3_val_smooth),
    (`Poincare4D.ActualCompressionHemisphereRank.projection_native_derivative,`mfderiv_comp),
    (`Poincare4D.ActualCompressionHemisphereRank.original_sxy_native_derivative,`Poincare4D.ActualCompressionHemisphereRank.projection_native_derivative),
    (`Poincare4D.ActualCompressionHemisphereRank.original_capCoord_native_derivative,`Poincare4D.ActualCompressionHemisphereRank.projection_native_derivative),
    (`Poincare4D.ActualCompressionHemisphereRank.original_capCoord_derivative_kernel,`Poincare4D.ActualCompressionHemisphereRank.original_capCoord_native_derivative),
    (`Poincare4D.ActualCompressionHemisphereRank.original_capCoord_derivative_kernel,`Poincare4D.CanonicalSphereArcNormal.cell_sphere_inclusion_range),
    (`Poincare4D.ActualCompressionHemisphereRank.original_capCoord_derivative_kernel,`Poincare4D.CanonicalSphereArcNormal.cell_sphere_inclusion_injective),
    (`Poincare4D.ActualCompressionHemisphereRank.original_capCoord_derivative_kernel,`Poincare4D.CanonicalSphereArcNormal.real_inner_dot),
    (`Poincare4D.ActualCompressionHemisphereRank.compressionHemisphereRankTarget_holds,`Poincare4D.ActualCompressionHemisphereRank.original_capCoord_derivative_kernel),
    (`Poincare4D.ActualCompressionHemisphereRank.exact_raw_compression_coordinates_smooth,`Poincare4D.ActualCompressionHemisphereRank.compressionCoordinatesSmoothTarget_holds),
    (`Poincare4D.ActualCompressionHemisphereRank.exact_raw_compression_hemisphere_rank,`Poincare4D.ActualCompressionHemisphereRank.compressionHemisphereRankTarget_holds),
    (`Poincare4D.ActualCompressionHemisphereRank.exact_raw_closed_cap_region_rank,`Poincare4D.ActualCompressionHemisphereRank.original_closed_cap_region_derivative_injective),
    (`Poincare4D.ActualCompressionHemisphereRank.original_pole_derivative_injective,`Poincare4D.CompressionSphere.sphere_eq)] do
    let mut pending := #[n]
    let mut seen : Std.HashSet Name := {}
    let mut found := false
    while !pending.isEmpty do
      let k := pending.back!
      pending := pending.pop
      unless seen.contains k do
        seen := seen.insert k
        let some ci := env.find? k | throwError "Missing declaration {k}"
        let value := match ci with
          | .thmInfo i => some i.value
          | .defnInfo i => some i.value
          | _ => none
        if let some value := value then
          for d in value.getUsedConstants do
            if d == c then found := true
            let m := match env.getModuleIdxFor? d with
              | some idx => env.header.moduleNames[idx.toNat]!
              | none => `AuditCompressionHemisphereRank
            if owned.contains m && !seen.contains d then pending := pending.push d
    unless found do throwError "Missing actual supplier edge through owned generated proofs {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_COMPRESSION_COORDINATES_SMOOTH_AND_HEMISPHERE_RANK_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ORIGINAL_COORDINATES_TRUE_RADIAL_TANGENT_RANGE_POLES_INCLUDED_NO_GLOBAL_INJECTIVITY_OR_WHOLE_COMPRESSION_CLAIM"
