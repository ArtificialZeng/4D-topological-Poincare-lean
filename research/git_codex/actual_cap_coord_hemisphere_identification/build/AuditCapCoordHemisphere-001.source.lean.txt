import CapCoordHemisphereMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCapCoordHemisphereIdentification

theorem checked_frozen_raw : capCoordHemisphereTarget := actual_cap_coord_hemisphere_identification

end Poincare4D.ActualCapCoordHemisphereIdentification

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`CapCoordHemisphereCore,`CapCoordHemisphereMain,`CapCoordHemisphereTarget,`AuditCapCoordHemisphere]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCapCoordHemisphere
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producer := `Poincare4D.ActualCapCoordHemisphereIdentification.actual_cap_coord_hemisphere_identification
  let target := `Poincare4D.ActualCapCoordHemisphereIdentification.capCoordHemisphereTarget
  let literal := `Poincare4D.ActualCapCoordHemisphereIdentification.actual_cap_coord_hemisphere_identification_literal
  let some ci := env.find? producer | throwError "Missing actual hemisphere homeomorphism producer"
  unless ci.type == mkConst target do throwError "Changed exact frozen hemisphere producer type"
  let some (.defnInfo ti) := env.find? target | throwError "Missing exact frozen hemisphere raw"
  let some li := env.find? literal | throwError "Missing full hemisphere literal"
  unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed full hemisphere literal"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"LITERAL {literal} {target}"
  let roots : Array Name := #[producer,literal]

  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {imp}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualCapCoordHemisphereIdentification.capCoordHemisphereTarget_holds,
    `Poincare4D.ActualCapCoordHemisphereIdentification.capCoord_lower_surjective,
    `Poincare4D.ActualCapCoordHemisphereIdentification.lower_capCoord_injective,
    `Poincare4D.ActualCapCoordHemisphereIdentification.lowerProjection_bijective,
    `Poincare4D.ActualCapCoordHemisphereIdentification.lowerHomeomorph,
    `Poincare4D.ActualCapCoordHemisphereIdentification.capReflectionHomeomorph,
    `Poincare4D.ActualCapCoordHemisphereIdentification.upperHomeomorph,
    `Poincare4D.ActualCapCoordHemisphereIdentification.hemisphere_inverse_strict,
    `Poincare4D.ActualCapCoordHemisphereIdentification.hemisphere_inverse_native_rank,
    `Poincare4D.ActualCompactDiskSphereCover.sphere_projection_covers_closedBall,
    `Poincare4D.ActualCompressionHemisphereRank.original_capCoord_derivative_injective,
    `Poincare4D.ActualCompressionCapPairing.reflect_capCoord,
    `Poincare4D.ActualCompressionCapPairing.reflect_involutive,
    `Poincare4D.CompressionSphere.norm_capCoord_sq,
    `isHomeomorph_iff_continuous_bijective]
  for n in required do
    unless seen.contains n do throwError "Missing actual hemisphere supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_CLOSED_LOWER_UPPER_CAPCOORD_HOMEOMORPHISMS_SAME_Z_REFLECTION_INTERIOR_STRICT_HEIGHT_OLD_NATIVE_RANK"
  liftIO <| IO.println "EXISTING_FULL_SPHERE_COVER_AND_NATIVE_RANK_REUSED_NOT_NEW_SQRT_COVER_NOT_DISTINCT_PERTURBED_PHYSICAL_ENDPOINT_REFLECTION_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
