import MaskedTwoCapSphereMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMaskedTwoCapSphereGate
theorem checked_raw : Poincare4D.ActualMaskedTwoCapSphere.maskedTwoCapSphereTarget :=
  Poincare4D.ActualMaskedTwoCapSphere.actual_masked_two_cap_sphere
end Poincare4D.ActualMaskedTwoCapSphereGate
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`MaskedTwoCapSphereTarget,`MaskedTwoCapSphereGeometry,`MaskedTwoCapSphereLiteral,`MaskedTwoCapSphereCore,`MaskedTwoCapSphereMain,`AuditMaskedTwoCapSphere]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditMaskedTwoCapSphere
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producer := `Poincare4D.ActualMaskedTwoCapSphere.actual_masked_two_cap_sphere
  let target := `Poincare4D.ActualMaskedTwoCapSphere.maskedTwoCapSphereTarget
  let lit := `Poincare4D.ActualMaskedTwoCapSphere.actual_masked_two_cap_sphere_literal
  let some pc := env.find? producer | throwError "Missing actual producer"
  unless pc.type == mkConst target do throwError "Changed exact frozen closed ambient raw"
  let some (.defnInfo raw) := env.find? target | throwError "Missing frozen raw"
  let some lc := env.find? lit | throwError "Missing full literal"
  unless (←liftTermElabM <| Meta.isDefEq lc.type raw.value) do throwError "Changed entire literal"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"LITERAL {lit} {target}"
  let some (.defnInfo sphere) := env.find? `Poincare4D.ActualMaskedTwoCapSphere.maskedTwoCapSphere | throwError "Missing literal sphere map"
  let sphereConsts := sphere.value.getUsedConstants
  for n in #[`Poincare4D.ActualTwoCapCompressionSphere.twoCapCompressionMap,`Poincare4D.ActualSameGMixedHitContinuation.maskedParallel,`Neg.neg] do
    unless sphereConsts.contains n do throwError "Changed SAME-G positive/negative cap sphere definition {n}"
  liftIO <| IO.println "INTRINSIC_SAME_G_CHI_POSITIVE_AND_NEGATIVE_CAPS_SAME_ORIGINAL_SPHERE_CLOCK_AND_RADIAL_DEFINITION"
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[producer,lit]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial actual closure {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let runtime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless runtime.contains n do throwError "Mathematical implementedBy actual closure {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_RUNTIME_MAPPING {n} {impl}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualMaskedTwoCapSphere.maskedTwoCapSphereTarget_holds,`Poincare4D.ActualMaskedTwoCapSphere.mask_zero_on_protectedSource,`Poincare4D.ActualMaskedTwoCapSphere.maskedParallel_literal_collar,`Poincare4D.ActualMaskedTwoCapSphere.masked_neg_mem,`Poincare4D.ActualMaskedTwoCapSphere.masked_joint_positive,`Poincare4D.ActualMaskedTwoCapSphere.masked_joint_negative,`Poincare4D.ActualMaskedTwoCapSphere.time_parameter_mem,`Poincare4D.ActualSameGMixedHitContinuation.actual_masked_parallel_family,`Poincare4D.ActualSameGMixedHitContinuation.maskedParallel_zero,`Poincare4D.ActualSameGMixedHitContinuation.maskedParallel_joint_smooth,`Poincare4D.ActualSameGMixedHitContinuation.maskedParallel_rank,`Poincare4D.ActualSameGMixedHitContinuation.maskedParallel_normal_mem,`Poincare4D.ActualOriginalMixedHitApplication.original_annulus_in_protectedSource,`Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_shouldered,`Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_joint_family,`Poincare4D.ActualTwoCapCompressionSphere.actual_fixed_profile_cap_rank,`Poincare4D.ActualTwoCapCompressionSphere.fixedProfile_scalar_margin,`Poincare4D.ActualTwoCapCompressionSphere.jointCap_family_continuous,`Poincare4D.ActualTwoCapCompressionSphere.roundedCompression_family_continuous,`Poincare4D.ActualTwoCapCompressionSphere.two_cap_family_paste,`Poincare4D.ActualIncomingJointCollar.roundedCompressionMap_rank_middle,`Poincare4D.ActualIncomingJointCollar.roundedCompressionMap_rank_cap,`Poincare4D.ActualCompressionHemisphereRank.original_capCoord_derivative_injective]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_FIXED_G_CHI_PROTECTED_SOURCE_LITERAL_COLLAR_ONE_PROFILE_PAIR_BEFORE_ALL_V_TRUE_JOINT_S_ZERO_SAMECAP_TWOLIFT_LITERAL_TV_H_ENDPOINTS_FIXED_CENTRAL_CYLINDER_NO_WHOLE_U_EMBEDDING_OR_ORIGINAL_F_EQUALITY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
