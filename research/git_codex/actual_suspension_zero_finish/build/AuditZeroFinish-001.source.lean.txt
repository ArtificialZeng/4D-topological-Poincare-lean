import ZeroFinishHomotopy
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSuspensionZeroFinish
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open ProperCobordism NativeComparisonTransport NativeJointSuspension
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

theorem literal_zero_finish :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U : Set P) × ℝ → ℝ) (ε : ℝ)
    (S : GeneralComparisonSuspension U H ε)
    (x : CappedCylinder (U : Set P)) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      H (x,s)=0 → ∀t ∈ Icc (0 : ℝ) (1-s),
        (S.dynamics.flow (x,s) t).2=s+t ∧ H (S.dynamics.flow (x,s) t)=0 :=
  actual_zero_finish

theorem literal_axis_finish_homotopy :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U : Set P) × ℝ → ℝ) (ε : ℝ)
    (S : GeneralComparisonSuspension U H ε)
    (X : Type) [TopologicalSpace X]
    (γ : C(unitInterval × X,CappedCylinder (U : Set P)))
    (_hγ : ∀s x, H (γ (s,x),(s : ℝ))=0),
    ∃ f₀ f₁ : C(X,{y : CappedCylinder (U : Set P) | H (y,1)=0}),
      (∀x, (f₀ x).val=S.endpointHomeomorph (γ (0,x))) ∧
      (∀x, (f₁ x).val=γ (1,x)) ∧
      ∃ K : f₀.Homotopy f₁,
        ∀s x, (K (s,x)).val=
          (S.dynamics.flow (γ (s,x),(s : ℝ)) (1-(s : ℝ))).1 :=
  actual_axis_finish_homotopy

end Poincare4D.ActualSuspensionZeroFinish

namespace Poincare4D.ActualSuspensionZeroFinish
theorem checked_raw : Poincare4D.ActualSuspensionZeroFinish.zeroFinishTarget := Poincare4D.ActualSuspensionZeroFinish.actual_zero_finish
end Poincare4D.ActualSuspensionZeroFinish

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ZeroFinishTarget,`ZeroFinishCore,`ZeroFinishHomotopy,`AuditZeroFinish]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditZeroFinish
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
  let producers : Array Name := #[`Poincare4D.ActualSuspensionZeroFinish.actual_zero_finish,`Poincare4D.ActualSuspensionZeroFinish.actual_axis_finish_homotopy]
  let targets : Array Name := #[`Poincare4D.ActualSuspensionZeroFinish.zeroFinishTarget,`Poincare4D.ActualSuspensionZeroFinish.axisFinishHomotopyTarget]
  let literals : Array Name := #[`Poincare4D.ActualSuspensionZeroFinish.literal_zero_finish,`Poincare4D.ActualSuspensionZeroFinish.literal_axis_finish_homotopy]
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
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualSuspensionZeroFinish.time_from_bounds,`Poincare4D.ActualSuspensionZeroFinish.active_of_zero,`Poincare4D.ActualSuspensionZeroFinish.time_from_active,`Poincare4D.ActualSuspensionZeroFinish.zero_from,`Poincare4D.ActualSuspensionZeroFinish.axisFinishHomotopyProperty_holds,`Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.dynamics,`Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.time_derivative,`Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.active_iff,`Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.continuous,`Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.initial,`Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.χ_one,`Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.time_bounds,`Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.time_unit_active,`Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.level_rate_zero,`Poincare4D.NativeSuspensionFlow.scalar_zero_of_band_derivative]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #[]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_SAME_SUSPENSION_ARBITRARY_START_ZERO_FINISH_AND_FULL_CONTINUOUS_AXIS_HOMOTOPY_LITERAL_FINAL_ZERO_LEVEL_NOT_ORIGINAL_AXIS_OR_NATIVE_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
