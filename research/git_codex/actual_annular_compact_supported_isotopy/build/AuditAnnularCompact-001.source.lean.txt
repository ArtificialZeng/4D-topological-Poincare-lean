import AnnularCompactMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAnnularCompactGate
open ActualAnnularCompactSupportedIsotopy
theorem actual_supported_isotopy : annularCompactSupportedTarget := annularCompactSupportedTarget_holds
end Poincare4D.ActualAnnularCompactGate
#print axioms Poincare4D.ActualAnnularCompactGate.actual_supported_isotopy

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AnnularCompactTarget, `AnnularAugmentedCore, `AnnularReflectingChartCore, `AnnularCompactMain, `AuditAnnularCompact]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditAnnularCompact
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale NativeInterior alias imported"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualAnnularCompactSupportedIsotopy.annularCompactSupportedTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualAnnularCompactSupportedIsotopy.augmented_linear_invertible,
    `Poincare4D.ActualAnnularCompactSupportedIsotopy.augmented_family_native_invertible,
    `Poincare4D.ActualAnnularCompactSupportedIsotopy.reflecting_annular_chart,
    `Poincare4D.ActualAnnularCompactSupportedIsotopy.ReflectingAnnularChart.reflects_axis,
    `Poincare4D.ActualAnnularNormalJetIsotopy.annularNormalJetTarget_holds,
    `Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.augmented_injective,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.image_in,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.zero,
    `Poincare4D.ActualAnnularNormalJetIsotopy.AnnularNormalJetData.jet_invertible,
    `DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn,
    `DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv,
    `PartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers_of_fixed,
    `Diffeomorph.exists_contDiff_compact_isotopy_eqOn_integralCurve_of_mem_submodule]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let p := `Poincare4D.ActualAnnularCompactSupportedIsotopy.annularCompactSupportedTarget_holds
  let t := `Poincare4D.ActualAnnularCompactSupportedIsotopy.annularCompactSupportedTarget
  let some ci := env.find? p | throwError "Missing actual producer"
  unless ci.type == mkConst t do throwError "Changed exact frozen raw type"
  liftIO <| IO.println s!"SUPPLIED {p} {t}"

  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
