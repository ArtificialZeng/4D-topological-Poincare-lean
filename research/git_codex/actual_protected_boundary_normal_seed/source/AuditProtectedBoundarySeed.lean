import ProtectedBoundarySeedMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedBoundaryNormalSeedGate
theorem actual_seed : ActualProtectedBoundaryNormalSeed.protectedBoundarySeedTarget :=
  ActualProtectedBoundaryNormalSeed.protectedBoundarySeedTarget_holds
end Poincare4D.ActualProtectedBoundaryNormalSeedGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ProtectedBoundarySeedTarget, `ProtectedBoundarySeedCutoff,
    `ProtectedBoundarySeedExtension, `ProtectedBoundarySeedMain, `AuditProtectedBoundarySeed]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditProtectedBoundarySeed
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
  let producer := `Poincare4D.ActualProtectedBoundaryNormalSeed.protectedBoundarySeedTarget_holds
  let target := `Poincare4D.ActualProtectedBoundaryNormalSeed.protectedBoundarySeedTarget
  let some ci := env.find? producer | throwError "Missing actual seed producer"
  unless ci.type == mkConst target do throwError "Changed exact frozen seed raw type"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let some (.defnInfo raw) := env.find? target | throwError "Missing frozen primitive raw body"
  let rawUses := raw.value.getUsedConstants
  unless rawUses.contains `ContDiffOn do throwError "Raw lost actual local-germ smoothness"
  if rawUses.contains `ContDiff then throwError "Raw requires a globally smooth germ"
  let urysohn := `exists_contMDiffMap_zero_one_nhds_of_isClosed
  let some i := env.getModuleIdxFor? urysohn | throwError "Missing actual Urysohn supplier"
  unless env.header.moduleNames[i.toNat]! == `Mathlib.Geometry.Manifold.PartitionOfUnity do
    throwError "Urysohn supplier did not come from existing Mathlib PartitionOfUnity"
  liftIO <| IO.println "LOCAL_GERM_ONLY ContDiffOn O; NO_GLOBAL_SMOOTH_F_INPUT; EXISTING_MATHLIB_SMOOTH_URYSOHN"
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[producer]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some info := env.find? n | throwError "Unknown closure constant {n}"
      if info.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push info.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualProtectedBoundaryNormalSeed.exists_boundary_foot_cutoff,
    `Poincare4D.ActualProtectedBoundaryNormalSeed.cutoff_foot_zero,
    `Poincare4D.ActualProtectedBoundaryNormalSeed.maskedGerm,
    `Poincare4D.ActualProtectedBoundaryNormalSeed.masked_germ_smooth,
    `Poincare4D.ActualProtectedBoundaryNormalSeed.masked_germ_bound,
    `exists_contMDiffMap_zero_one_nhds_of_isClosed,
    `notMem_tsupport_iff_eventuallyEq,
    `ContDiffAt.congr_of_eventuallyEq,
    `IsCompact.image_of_continuousOn,
    `Bornology.IsBounded.exists_pos_norm_le,
    `Complex.norm_real,
    `norm_smul]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
