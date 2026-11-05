import SameGMixedHitFamily
import SameGMixedHitMask
import SameGMixedHitCompact
import SameGMixedHitChart
import Lean

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff
namespace Poincare4D.ActualSameGMixedHitLeavesGate
open ManifoldRelativeImmersion
/-- A formal exact auxiliary type check; this is NOT the full mixed-hit
continuation target and contains no local/finite/final producer claim. -/
theorem checked_family (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] :
    ActualSameGMixedHitContinuation.maskedParallelFamilyTarget (X := X) :=
  ActualSameGMixedHitContinuation.actual_masked_parallel_family
end Poincare4D.ActualSameGMixedHitLeavesGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SameGMixedHitTarget,`SameGMixedHitFamily,`SameGMixedHitMask,
    `SameGMixedHitCompact,`SameGMixedHitChart,`AuditSameGMixedHitLeaves]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSameGMixedHitLeaves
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
  let roots : Array Name := #[
    `Poincare4D.ActualSameGMixedHitContinuation.actual_masked_parallel_family,
    `Poincare4D.ActualSameGMixedHitContinuation.protected_mixed_hit_mask,
    `Poincare4D.ActualSameGMixedHitContinuation.uniform_mixed_hit_exhaustion,
    `Poincare4D.ActualSameGMixedHitContinuation.uniform_compact_family_image,
    `Poincare4D.ActualSameGMixedHitContinuation.same_g_zero_inverse_chart]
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
    `exists_contMDiffMap_zero_one_nhds_of_isClosed,
    `generalized_tube_lemma,
    `Poincare4D.ActualDoublePointNormalForm.smooth_inverse_on_open,
    `DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let some family := env.find? roots[0]! | throwError "Missing family"
  let some checked := env.find? `Poincare4D.ActualSameGMixedHitLeavesGate.checked_family | throwError "Missing checked type"
  unless (←liftTermElabM <| Meta.isDefEq family.type checked.type) do throwError "Changed exact auxiliary family type"
  liftIO <| IO.println "LEAF_ONLY_ACTUAL_MASK_JOINT_SMOOTH_RANK_HOMOTOPY_WHOLE_SOURCE_COMPACT_CONTROL_SAME_G_INVERSE_CHART_NOT_LOCAL_BRANCH_OR_FINITE_ASSEMBLY_OR_FULL_TARGET"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} ROOTS {roots.size} SUPPLIERS {required.size} EXACT_AUXILIARY_TYPES 1 FINAL_TARGETS 0 STD3 {allowed}"
