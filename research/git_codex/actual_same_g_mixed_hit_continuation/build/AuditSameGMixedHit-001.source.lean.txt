import SameGMixedHitMain
import AuditSameGMixedHitLeaves
import Lean

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff
namespace Poincare4D.ActualSameGMixedHitGate
open ManifoldRelativeImmersion
theorem checked_raw (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] :
    ActualSameGMixedHitContinuation.sameGMixedHitContinuationTarget (X := X) :=
  ActualSameGMixedHitContinuation.actual_same_g_mixed_hit_continuation
end Poincare4D.ActualSameGMixedHitGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SameGMixedHitTarget,`SameGMixedHitFamily,`SameGMixedHitMask,
    `SameGMixedHitCompact,`SameGMixedHitChart,`SameGMixedHitNative,`SameGMixedHitLiteral,
    `SameGMixedHitLocal,`SameGMixedHitFinite,`SameGMixedHitMain,`AuditSameGMixedHitLeaves,`AuditSameGMixedHit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSameGMixedHit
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
    unless modules.getD m 0 > 0 do throwError "Missing actual owned module {m}"
  let producers : Array Name := #[
    `Poincare4D.ActualSameGMixedHitContinuation.actual_same_g_mixed_hit_continuation,
    `Poincare4D.ActualSameGMixedHitContinuation.actual_same_g_mixed_local_branch,
    `Poincare4D.ActualSameGMixedHitContinuation.actual_finite_mixed_continuation_assembly,
    `Poincare4D.ActualSameGMixedHitContinuation.actual_masked_parallel_family]
  let targets : Array Name := #[
    `Poincare4D.ActualSameGMixedHitContinuation.sameGMixedHitContinuationTarget,
    `Poincare4D.ActualSameGMixedHitContinuation.sameGMixedLocalBranchTarget,
    `Poincare4D.ActualSameGMixedHitContinuation.finiteMixedContinuationAssemblyTarget,
    `Poincare4D.ActualSameGMixedHitContinuation.maskedParallelFamilyTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualSameGMixedHitContinuation.actual_same_g_mixed_hit_continuation_literal,
    `Poincare4D.ActualSameGMixedHitContinuation.actual_same_g_mixed_local_branch_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer {producers[i]!}"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing exact raw {targets[i]!}"
    let expected ←liftTermElabM <| Meta.forallTelescope ti.type fun xs _ =>
      Meta.mkForallFVars xs (mkAppN (mkConst targets[i]!) xs)
    unless (←liftTermElabM <| Meta.isDefEq ci.type expected) do
      throwError "Changed EXACT complete parameterized raw producer type {producers[i]!}"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    if i < literals.size then
      let some li := env.find? literals[i]! | throwError "Missing complete literal"
      let literalExpected ←liftTermElabM <| Meta.forallTelescope ti.type fun xs _ =>
        Meta.mkForallFVars xs (mkAppN ti.value xs)
      unless (←liftTermElabM <| Meta.isDefEq li.type literalExpected) do
        throwError "Changed FULL native/source/parameter literal {literals[i]!}"
      liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let roots : Array Name := #[producers[0]!,literals[0]!]
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Unproved actual closure axiom {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Mathematical implementedBy {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_RUNTIME_MAPPING {n} {impl}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualSameGMixedHitContinuation.sameGMixedHitContinuationTarget_holds,
    `Poincare4D.ActualSameGMixedHitContinuation.actual_finite_mixed_continuation_assembly,
    `Poincare4D.ActualSameGMixedHitContinuation.actual_same_g_mixed_local_branch,
    `Poincare4D.ActualSameGMixedHitContinuation.same_g_projection_inverse,
    `Poincare4D.ActualSameGMixedHitContinuation.same_g_normal_projection_data,
    `Poincare4D.ActualSameGMixedHitContinuation.same_g_normal_derivative_surjective,
    `Poincare4D.ActualSameGMixedHitContinuation.plane_mixed_surjective_of_native_chart,
    `Poincare4D.ActualSameGMixedHitContinuation.same_g_zero_inverse_chart,
    `Poincare4D.ActualSameGMixedHitContinuation.protected_mixed_hit_mask,
    `Poincare4D.ActualSameGMixedHitContinuation.uniform_mixed_hit_exhaustion,
    `Poincare4D.ActualSameGMixedHitContinuation.uniform_compact_family_image,
    `Poincare4D.ActualSameGMixedHitContinuation.actual_masked_parallel_family,
    `Poincare4D.ActualComplexTwoOpenInverse.actual_complex_two_open_inverse,
    `Poincare4D.ActualGlobalPlumbingCompatibility.triangular_of_axis_fixing,
    `Poincare4D.ActualDoublePointNormalForm.smooth_inverse_on_open,
    `exists_contMDiffMap_zero_one_nhds_of_isClosed,
    `generalized_tube_lemma]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "FULL_SAME_CAP_G_P_G_Q_K_U_ACTUAL_ALL_PARAMETER_MIXED_SOURCE_EQUIVALENCES_AND_PHYSICAL_INJECTIVITY_NATIVE_TRANSVERSALITY_PROTECTED_LITERAL_HOMOTOPY_LOCAL_PREMISE_DISCHARGED_NOT_ORIGINAL_ONLY_OR_GLOBAL_EMBEDDING_WHITNEY_DET_CASSON_CANCELLATION_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {producers.size} FULL_LITERALS {literals.size} FINAL_GENERIC_TARGETS 1 ORIGINAL_TARGETS 0 STD3 {allowed}"
