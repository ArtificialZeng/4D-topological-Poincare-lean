import OriginalKFootForget
import AuditKZeroLeaf
import AuditZeroFamilyRoom
import AuditFootIsotopyAnnular
import AuditKIsotopyNative
import AuditKIsotopyPhysicalAssembly
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFootProductIsotopyGate
open Poincare4D.ActualFootProductIsotopy
theorem gate_original : originalKFootPairTarget := originalKFootPairTarget_holds
example : Poincare4D.ActualFootProductIsotopy.kZeroJetTarget := Poincare4D.ActualFootProductIsotopy.kZeroJetTarget_holds
example : Poincare4D.ActualFootProductIsotopy.footProductIsotopyTarget := Poincare4D.ActualFootProductIsotopy.footProductIsotopyTarget_holds
example : Poincare4D.ActualFootProductIsotopy.allOriginalKFootIsotopiesTarget := Poincare4D.ActualFootProductIsotopy.allOriginalKFootIsotopiesTarget_holds
example : Poincare4D.ActualFootProductIsotopy.originalKFootFromReadyTarget := Poincare4D.ActualFootProductIsotopy.originalKFootFromReadyTarget_holds
example : Poincare4D.ActualFootProductIsotopy.originalKFootPairTarget := Poincare4D.ActualFootProductIsotopy.originalKFootPairTarget_holds
example : Poincare4D.ActualFootProductIsotopy.originalKFootForgetTarget := Poincare4D.ActualFootProductIsotopy.originalKFootForgetTarget_holds
example : Poincare4D.ActualFootProductIsotopy.originalKFootPairForgetTarget := Poincare4D.ActualFootProductIsotopy.originalKFootPairForgetTarget_holds
example : Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget := Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds
example : Poincare4D.ActualFootIsotopyAnnularControl.footIsotopyAnnularControlTarget := Poincare4D.ActualFootIsotopyAnnularControl.footIsotopyAnnularControlTarget_holds
example : Poincare4D.ActualKIsotopyNativeZeroJet.kIsotopyNativeZeroJetTarget := Poincare4D.ActualKIsotopyNativeZeroJet.kIsotopyNativeZeroJetTarget_holds
example : Poincare4D.ActualKIsotopyPhysicalAssembly.kIsotopyPhysicalAssemblyTarget := Poincare4D.ActualKIsotopyPhysicalAssembly.kIsotopyPhysicalAssemblyTarget_holds
end Poincare4D.ActualFootProductIsotopyGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AuditKZeroLeaf, `FootIsotopyTarget, `FootProductIsotopyMain, `KZeroJetCore, `OriginalKFootCore, `OriginalKFootForget, `OriginalKFootForgetTarget, `OriginalKFootMain, `OriginalKFootReadyCore, `OriginalKFootReadyTarget, `OriginalKFootTarget, `AuditOriginalKFoot, `AuditZeroFamilyRoom, `ZeroFamilyJetCore, `ZeroFamilyRoomCore, `ZeroFamilyRoomTarget, `AuditFootIsotopyAnnular, `FootIsotopyAnnularCore, `FootIsotopyAnnularTarget, `FootIsotopyClosedCollar, `AuditKIsotopyNative, `KIsotopyNativeMain, `KIsotopyNativeTarget, `KPlateauSmoothCore, `KTriangularJetCore, `AuditKIsotopyPhysicalAssembly, `KIsotopyPhysicalAssemblyCore, `KIsotopyPhysicalAssemblyTarget]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalKFoot
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count+1
      if isPrivateName n then privateCount := privateCount+1
      if n.isInternalDetail then generated := generated+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualFootProductIsotopy.originalKFootPairTarget_holds, `Poincare4D.ActualFootProductIsotopy.originalKFootPairForgetTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe in transitive closure: {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualFootProductIsotopy.k_normal_formula,
    `Poincare4D.ActualFootProductIsotopy.k_center_normal,
    `Poincare4D.ActualFootProductIsotopy.k_horizontal,
    `Poincare4D.ActualFootProductIsotopy.k_zero_invertible,
    `Poincare4D.ActualFootProductIsotopy.k_derivative_smooth,
    `Poincare4D.ActualFootProductIsotopy.k_normal_smooth,
    `Poincare4D.ActualFootProductIsotopy.k_shear_smooth,
    `Poincare4D.ActualFootProductIsotopy.radial_source_ball,
    `Poincare4D.ActualFootProductIsotopy.produce_k_zero_jet,
    `Poincare4D.ActualFootProductIsotopy.footProductIsotopyTarget_holds,
    `Poincare4D.ActualFootProductIsotopy.isotopy_slice_smooth,
    `Poincare4D.ActualFootProductIsotopy.isotopy_slice_native,
    `Poincare4D.ActualFootProductIsotopy.isotopy_physical_native,
    `Poincare4D.ActualFootProductIsotopy.produce_original_k_foot_branch,
    `Poincare4D.ActualFootProductIsotopy.allOriginalKFootIsotopiesTarget_holds,
    `Poincare4D.ActualFootProductIsotopy.originalKFootFromReadyTarget_holds,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_joint_smooth,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_zero,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_start,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_finish,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_horizontal,
    `Poincare4D.ActualKIsotopyNativeZeroJet.triangularJet_invertible,
    `Poincare4D.ActualKIsotopyNativeZeroJet.coefficient_apply_zero_hasFDeriv,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_jet_path_zero_hasFDeriv,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_radial_normal_invertible,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_early_zero_jet,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_late_zero_jet,
    `Poincare4D.ActualKIsotopyNativeZeroJet.produce_k_isotopy_native_zero_jet,
    `Poincare4D.ActualKIsotopyNativeZeroJet.actual_k_isotopy_native_zero_jet,
    `Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds,
    `Poincare4D.ActualUniformZeroFamilyRoom.zero_family_joint_zero_fderiv,
    `Poincare4D.ActualUniformZeroFamilyRoom.zero_family_augmented_zero_hasFDeriv,
    `Poincare4D.ActualKIsotopyPhysicalAssembly.actual_expanded_foot_contains,
    `Poincare4D.ActualKIsotopyPhysicalAssembly.actual_physical_caller_open,
    `Poincare4D.ActualKIsotopyPhysicalAssembly.actual_zero_foot_in_physical_caller,
    `Poincare4D.ActualKIsotopyPhysicalAssembly.actual_uniform_physical_embedding,
    `Poincare4D.ActualKIsotopyPhysicalAssembly.actual_uniform_physical_zero,
    `Poincare4D.ActualKIsotopyPhysicalAssembly.kIsotopyPhysicalAssemblyTarget_holds,
    `Poincare4D.ActualFootIsotopyAnnularControl.produce_foot_isotopy_annular_control,
    `Poincare4D.ActualFootIsotopyAnnularControl.produce_closed_foot_isotopy_annular_control,
    `Poincare4D.ActualEmbeddedNormalNeighborhood.compact_injection_room,
    `generalized_tube_lemma,
    `Poincare4D.ActualOriginalFootProduct.product_native_smooth,
    `Poincare4D.ActualOriginalFootProduct.product_native_derivative,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.smooth_on,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.FullFootRoom.product_in_tube,
    `Poincare4D.ActualOriginalFiniteCollars.branchBundle,
    `Poincare4D.ActualNativeCellCollapse.originalCellCrossPairTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualFootProductIsotopy.kZeroJetTarget_holds,
        `Poincare4D.ActualFootProductIsotopy.kZeroJetTarget),
      (`Poincare4D.ActualFootProductIsotopy.footProductIsotopyTarget_holds,
        `Poincare4D.ActualFootProductIsotopy.footProductIsotopyTarget),
      (`Poincare4D.ActualFootProductIsotopy.allOriginalKFootIsotopiesTarget_holds,
        `Poincare4D.ActualFootProductIsotopy.allOriginalKFootIsotopiesTarget),
      (`Poincare4D.ActualFootProductIsotopy.originalKFootFromReadyTarget_holds,
        `Poincare4D.ActualFootProductIsotopy.originalKFootFromReadyTarget),
      (`Poincare4D.ActualFootProductIsotopy.originalKFootPairTarget_holds,
        `Poincare4D.ActualFootProductIsotopy.originalKFootPairTarget),
      (`Poincare4D.ActualFootProductIsotopy.originalKFootForgetTarget_holds,
        `Poincare4D.ActualFootProductIsotopy.originalKFootForgetTarget),
      (`Poincare4D.ActualFootProductIsotopy.originalKFootPairForgetTarget_holds,
        `Poincare4D.ActualFootProductIsotopy.originalKFootPairForgetTarget),
      (`Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds,
        `Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget),
      (`Poincare4D.ActualFootIsotopyAnnularControl.footIsotopyAnnularControlTarget_holds,
        `Poincare4D.ActualFootIsotopyAnnularControl.footIsotopyAnnularControlTarget),
      (`Poincare4D.ActualKIsotopyNativeZeroJet.kIsotopyNativeZeroJetTarget_holds,
        `Poincare4D.ActualKIsotopyNativeZeroJet.kIsotopyNativeZeroJetTarget),
      (`Poincare4D.ActualKIsotopyPhysicalAssembly.kIsotopyPhysicalAssemblyTarget_holds,
        `Poincare4D.ActualKIsotopyPhysicalAssembly.kIsotopyPhysicalAssemblyTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
