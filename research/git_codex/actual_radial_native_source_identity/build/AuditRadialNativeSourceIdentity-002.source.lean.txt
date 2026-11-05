import RadialNativeSourceIdentityMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRadialNativeSourceIdentity
theorem checked_raw : Poincare4D.ActualRadialNativeSourceIdentity.nativeThreeInverseSourceIdentityTarget := Poincare4D.ActualRadialNativeSourceIdentity.actual_native_three_inverse_source_identity
end Poincare4D.ActualRadialNativeSourceIdentity

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`RadialNativeSourceIdentityTarget,`RadialNativeSourceIdentityCore,`RadialNativeSourceIdentityMain,`AuditRadialNativeSourceIdentity]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditRadialNativeSourceIdentity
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
  let producers : Array Name := #[`Poincare4D.ActualRadialNativeSourceIdentity.actual_radial_zero_source_identity,`Poincare4D.ActualRadialNativeSourceIdentity.actual_native_three_inverse_source_identity]
  let targets : Array Name := #[`Poincare4D.ActualRadialNativeSourceIdentity.radialZeroSourceIdentityTarget,`Poincare4D.ActualRadialNativeSourceIdentity.nativeThreeInverseSourceIdentityTarget]
  let literals : Array Name := #[`Poincare4D.ActualRadialNativeSourceIdentity.actual_radial_zero_source_identity_literal,`Poincare4D.ActualRadialNativeSourceIdentity.actual_native_three_inverse_source_identity_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        let some i := env.getModuleIdxFor? n | throwError "Unowned implementation mapping {n}"
        let m := env.header.moduleNames[i.toNat]!
        unless m.toString.startsWith "Init." || m.toString.startsWith "Lean." do
          throwError "Replaced mathematical closure {m} {n} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {m} {n} {imp}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualRadialNativeSourceIdentity.cast_zero_negative,`Poincare4D.ActualRadialNativeSourceIdentity.radialZeroSourceIdentityTarget_holds,`Poincare4D.ActualRadialNativeSourceIdentity.nativeThreeInverseSourceIdentityTarget_holds,`Poincare4D.ActualRadialNativeSourceIdentity.zeroOpenCore,`Poincare4D.ActualRadialReadNormalProduct.radialOutgoingPoint,`Poincare4D.ActualModelZeroCocoreAxis.positiveDirection,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedCellParameters,`Poincare4D.ActualOriginalSelectedCellCollapse.handleIndexHomeomorph,`Poincare4D.ActualOriginalTwoHandleCollapse.closedCore,`Poincare4D.ActualJointRoundingContract.JointRoundings.sameI,`Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.cocycle,`Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.maps,`Poincare4D.ActualOriginalSphereIdentification.originalAttachingFamily,`Poincare4D.FramedSphereTransport.bandAttachingSphere]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["attachingSphereAt","cellBoundary3Sphere"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let some (.defnInfo rr) := env.find? `Poincare4D.ActualRadialReadNormalProduct.radialOutgoingPoint | throwError "Missing actual radial point"
  for n in #[`Poincare4D.ActualOriginalSelectedCellCollapse.selectedCellParameters,
      `Poincare4D.ActualJointRoundingContract.JointRoundings.DI,
      `Poincare4D.ActualJointRoundingContract.JointRoundings.qI] do
    unless rr.value.getUsedConstants.contains n do throwError "Radial point lost original physical ingredient {n}"
  let some (.defnInfo ss) := env.find? `Poincare4D.ActualOriginalSphereIdentification.originalAttachingFamily | throwError "Missing literal original attaching family"
  unless ss.value.getUsedConstants.contains `Poincare4D.FramedSphereTransport.bandAttachingSphere do
    throwError "Original attaching family lost SAME-B physical source"
  liftIO <| IO.println "INTRINSIC_SAME_ORIGINAL_RADIAL_CHART_PARAMETERS_AND_NATIVE_ATTACHING_MAP_NOT_DEFINED_FROM_DESIRED_COEFFICIENT"
  liftIO <| IO.println "ACTUAL_SAME_ANGLE_RADIAL_ZERO_ORIGINAL_CHI_AND_SAME_B_NATIVE_THREE_INVERSE_POINTWISE_NO_ROLE_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
