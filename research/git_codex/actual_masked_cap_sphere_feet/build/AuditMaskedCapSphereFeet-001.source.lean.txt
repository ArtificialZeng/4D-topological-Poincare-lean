import MaskedCapSphereFeetMain
import Lean

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff
namespace Poincare4D.ActualMaskedCapSphereFeet
open ManifoldRelativeImmersion (JFour)
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem checked_frozen_raw : maskedCapSphereFeetTarget (X:=X) := actual_masked_cap_sphere_feet

end Poincare4D.ActualMaskedCapSphereFeet

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`MaskedCapSphereFeetCore,`MaskedCapSphereFeetMain,`MaskedCapSphereFeetTarget,`AuditMaskedCapSphereFeet]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditMaskedCapSphereFeet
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
  let producer := `Poincare4D.ActualMaskedCapSphereFeet.actual_masked_cap_sphere_feet
  let target := `Poincare4D.ActualMaskedCapSphereFeet.maskedCapSphereFeetTarget
  let literal := `Poincare4D.ActualMaskedCapSphereFeet.actual_masked_cap_sphere_feet_literal
  let some ci := env.find? producer | throwError "Missing actual masked sphere feet producer"
  let some expected := env.find? `Poincare4D.ActualMaskedCapSphereFeet.checked_frozen_raw |
    throwError "Missing exact intended manifold-context raw check"
  unless (← liftTermElabM <| Meta.isDefEq ci.type expected.type) do
    throwError "Changed parameterized frozen masked-feet producer type"
  let some (.defnInfo _ti) := env.find? target | throwError "Missing exact frozen masked-feet raw"
  let some li := env.find? literal | throwError "Missing full masked-feet full literal"
  unless (← liftTermElabM <| Meta.isDefEq li.type ci.type) do throwError "Changed full masked-feet full literal"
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
    `Poincare4D.ActualMaskedCapSphereFeet.maskedCapSphereFeetTarget_holds,
    `Poincare4D.ActualMaskedCapSphereFeet.selected_foot_deep,
    `Poincare4D.ActualMaskedCapSphereFeet.jointCap_deep_value,
    `Poincare4D.ActualMaskedCapSphereFeet.selectedSphere_lower_value,
    `Poincare4D.ActualMaskedCapSphereFeet.selectedSphere_upper_value,
    `Poincare4D.ActualMaskedCapSphereFeet.continuous_negParameter,
    `Poincare4D.ActualMaskedCapSphereFeet.parameter_ne_neg,
    `Poincare4D.ActualCapCoordHemisphereIdentification.lowerHomeomorph,
    `Poincare4D.ActualCapCoordHemisphereIdentification.upperHomeomorph,
    `Poincare4D.ActualCapCoordHemisphereIdentification.lowerHomeomorph_inverse_coordinate,
    `Poincare4D.ActualCapCoordHemisphereIdentification.upperHomeomorph_inverse_coordinate,
    `Poincare4D.ActualCapCoordHemisphereIdentification.hemisphere_inverse_strict,
    `Poincare4D.ActualCapCoordHemisphereIdentification.hemisphere_inverse_native_rank,
    `Poincare4D.ActualOriginalMixedHitApplication.mem_protectedSource_iff,
    `Poincare4D.ActualIncomingJointCollar.roundedCompression_lower_mark,
    `Poincare4D.ActualRoundedCompressionProfiles.phaseClock_high,
    `Poincare4D.ActualRoundedCompressionProfiles.radialProfile_outer,
    `Poincare4D.ActualIncomingJointCollar.jointCap,
    `Poincare4D.ActualTwoCapCompressionSphere.twoCapCompressionMap]
  for n in required do
    unless seen.contains n do throwError "Missing actual masked-feet supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_SELECTED_CHI_ETA_E_FIXED_PROFILES_DEEP_FEET_TRUE_LOWER_UPPER_SPHERICAL_SOURCES_JOINT_CONTINUITY_LITERAL_CHANGED_CAP_VALUES_SOURCE_SUM_INJECTIVE"
  liftIO <| IO.println "ACTUAL_NONZERO_PARAMETER_PHYSICAL_SUM_INJECTIVITY_NOT_ZERO_PARAMETER_SEPARATION_NOT_NONCAP_UNIT_LEDGER_OR_RESERVED_AVOIDANCE_SIGNS_WHITNEY_OR_ORIGINAL_ONLY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
