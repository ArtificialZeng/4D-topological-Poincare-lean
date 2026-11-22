import H2FB3SuppliesR3
import H2FSidedPresentationR3
import H2FC1FixedShellR3
import H2FC1KernelBasisR3
import Lean

namespace Poincare4D.H2F

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2FB3AfterR3, `H2FB3BenchmarkR3, `H2FB3ComponentR3, `H2FB3ExpHeightR3,
    `H2FB3OpeningR3, `H2FB3RegularHeightR3, `H2FB3SuppliesR3, `H2FC1CompactLiftR3,
    `H2FC1KernelBasisR3, `H2FC1SelectionR3, `H2FC1WindowsR3, `H2FSidedCarrierR3,
    `H2FSidedCoreR3, `H2FSidedPieceR3, `H2FSidedCollarTransportR3, `H2FSidedFacesR3,
    `H2FSidedDescentR3, `H2FSidedCurvesR3, `H2FSidedPresentationR3, `H2FC1FixedShellR3]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let origin (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong origin for {n}"
  origin `Poincare4D.H2F.B3aTargetR3 `H2FStatementsR3
  origin `Poincare4D.H2F.B3bTargetR3 `H2FStatementsR3
  origin `Poincare4D.H2F.C1Target `H2FStatements
  origin `Poincare4D.H2F.no_joint_B3_on_R3_product_carrier `H2FB3BenchmarkR3
  origin `Poincare4D.H2F.b3aTargetR3_iff_sided_after `H2FB3AfterR3
  origin `Poincare4D.H2F.B3a_rejects_index_zero_R3 `H2FB3SuppliesR3
  origin `Poincare4D.H2F.universal_B3b_iff_empty_R3 `H2FB3SuppliesR3
  origin `Poincare4D.H2F.SidedCarrier.sidedCarrierPiece `H2FSidedPieceR3
  origin `Poincare4D.H2F.SidedCarrier.sidedSideCollar `H2FSidedFacesR3
  origin `Poincare4D.H2F.SidedCarrier.sided_B3b `H2FSidedPresentationR3
  origin `Poincare4D.H2F.SidedCarrier.sided_bad_B3b `H2FSidedPresentationR3
  origin `Poincare4D.H2F.c1Target_iff_fixed_shell_surjective_R3 `H2FC1FixedShellR3
  origin `Poincare4D.H2F.c1_shell_lift_mono_R3 `H2FC1SelectionR3
  origin `Poincare4D.H2F.c1Target_iff_fixed_window_threshold_R3 `H2FC1SelectionR3
  origin `Poincare4D.H2F.c1_select_windows_of_tail_basis_R3 `H2FC1SelectionR3
  origin `Poincare4D.H2F.finite_kernel_basis_model_R3 `H2FC1KernelBasisR3
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[i]!.constNames
    if ns.isEmpty then throwError "Missing declarations for {m}"
    owned := owned ++ ns
  for n in owned do
    let some ci := env.find? n | throwError "Missing H2 leaf constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome ||
        (n.toString.splitOn ".").contains "_unsafe_rec" then
      throwError "Forbidden H2 leaf declaration {n}"
  let mut todo := owned
  let mut done : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | throwError "Unknown H2 leaf closure constant {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard H2 leaf axiom {n}"
      axs := axs.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless done.contains c do todo := todo.push c
  for n in #[`Poincare4D.H2F.no_joint_B3_on_R3_product_carrier,
      `Poincare4D.H2F.b3aTargetR3_iff_sided_after, `Poincare4D.H2F.universal_B3b_iff_empty_R3,
      `Poincare4D.H2F.c1Target_iff_fixed_window_threshold_R3] do
    let dep ← collectAxioms n
    unless dep.all allowed.contains do throwError "{n} has nonstandard axioms {dep}"
  logInfo m!"H2F R3 LEAVES AUDIT PASS: {owned.size} owned, {done.size} resolved, axioms {axs}"

end Poincare4D.H2F
