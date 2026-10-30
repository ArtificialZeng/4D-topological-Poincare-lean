import CommonReflectedRadialCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootRadialGate
open ActualOriginalFiniteSourceFootNormalization
theorem actual_common_radial : commonReflectedRadialTarget := commonReflectedRadialTarget_holds
end Poincare4D.ActualOriginalFiniteSourceFootRadialGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ActualFiniteSourceFootTarget, `CommonReflectedRadialTarget, `CommonReflectedRadialCore, `AuditCommonReflectedRadial]
  let mut count := 0
  let mut gen := 0
  let mut priv := 0
  for (n,ci) in env.constants.toList do
    let module := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCommonReflectedRadial
    if owned.contains module then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if n.isInternalDetail then gen := gen+1
      if isPrivateName n then priv := priv+1
      liftIO <| IO.println s!"AUDIT {module} {n} {axs}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalFiniteSourceFootNormalization.commonReflectedRadialTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      let values : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in values.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.RadialThreshold.radialThresholdTarget_holds,
    `Poincare4D.RadialThreshold.thresholdMap,
    `Poincare4D.TwoRadiusRadial.outputRadius_le_inner_iff,
    `Poincare4D.TwoRadiusRadial.outputRadius_le_outer_iff,
    `Poincare4D.TwoRadiusRadial.slope_mul_denom] do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let some ci := env.find? `Poincare4D.ActualOriginalFiniteSourceFootNormalization.commonReflectedRadialTarget_holds | throwError "Missing actual placement producer"
  unless ci.type == mkConst `Poincare4D.ActualOriginalFiniteSourceFootNormalization.commonReflectedRadialTarget do
    throwError "Changed frozen placement raw type"
  liftIO <| IO.println "SUPPLIED commonReflectedRadialTarget"
  liftIO <| IO.println "FINITE_PLANAR_MOTION_AND_WHOLE_UNIT_CUT_NOT_SUPPLIED_BY_COMMON_RADIAL_LEAF"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}; COMMON_RADIAL_LEAF_ONLY"
