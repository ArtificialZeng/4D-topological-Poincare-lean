import AnnularJetMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAnnularNormalJetIsotopyGate
theorem actual_raw : ActualAnnularNormalJetIsotopy.annularNormalJetTarget :=
  ActualAnnularNormalJetIsotopy.annularNormalJetTarget_holds
end Poincare4D.ActualAnnularNormalJetIsotopyGate
#print axioms Poincare4D.ActualAnnularNormalJetIsotopyGate.actual_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AnnularJetTarget, `AnnularJetAlgebra,
    `AnnularJetSmooth, `AnnularJetMain, `AuditAnnularJet]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditAnnularJet
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualAnnularNormalJetIsotopy.annularNormalJetTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualAnnularNormalJetIsotopy.normal_invertible,
    `Poincare4D.ActualAnnularNormalJetIsotopy.whole_derivative_apply,
    `Poincare4D.ActualAnnularNormalJetIsotopy.triangularMap_invertible,
    `Poincare4D.ActualAnnularNormalJetIsotopy.annular_native_jet,
    `Poincare4D.ActualAnnularNormalJetIsotopy.annular_joint_smooth,
    `Poincare4D.ActualNativeNormalLinearization.native_horizontal_jet,
    `Poincare4D.ActualNativeNormalLinearization.native_derivative_smooth,
    `Poincare4D.ActualNativeNormalLinearization.native_linear_hasFDeriv,
    `Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds,
    `ContinuousLinearMap.IsInvertible.of_inverse]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let some ci := env.find? `Poincare4D.ActualAnnularNormalJetIsotopy.annularNormalJetTarget_holds
    | throwError "Missing producer"
  unless ci.type == mkConst `Poincare4D.ActualAnnularNormalJetIsotopy.annularNormalJetTarget do
    throwError "Changed exact frozen raw type"
  liftIO <| IO.println "SUPPLIED Poincare4D.ActualAnnularNormalJetIsotopy.annularNormalJetTarget_holds Poincare4D.ActualAnnularNormalJetIsotopy.annularNormalJetTarget"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
