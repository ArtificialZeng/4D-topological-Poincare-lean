import B2SEuclideanDiskAssembly
import Lean

namespace Poincare4D.B2S

example : ∀ D : DiskInput (ℂ × ℂ), Nonempty (EuclideanNormalDisk D) :=
  euclidean_normal_filling

example : ∀ D : DiskInput (ℂ × ℂ), Nonempty (RadialDisk D) :=
  euclidean_radial_disk

#check euclidean_normal_filling
#check euclidean_radial_disk
#print EuclideanNormalFillingInput
#print B2S5Disk
#print B2S5Extend
#print axioms euclidean_normal_filling
#print axioms euclidean_radial_disk

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let normal := ns ++ `euclidean_normal_filling
  let radial := ns ++ `euclidean_radial_disk
  let boundary := ns ++ `exists_euclidean_boundary_rank_disk
  let avoid := ns ++ `euclidean_disk_curve_avoidance
  let interior := ns ++ `exists_euclidean_rank_disk_with_protected_annulus
  let doubles := ns ++ `euclidean_normal_disk_of_protected_annulus
  let separate := ns ++ `euclidean_radial_of_normal_filling
  let shift := ns ++ `finite_source_shift
  for (n,m) in #[
      (boundary,`B2SBoundaryRank), (avoid,`B2SDiskCurveAvoidance), (interior,`B2SInteriorRank),
      (doubles,`B2SDiskSelfFinite), (separate,`B2SFiniteSourceShift), (shift,`B2SFiniteSourceShift),
      (ns ++ `DiskInput,`B2SLocalStatements), (ns ++ `RadialDisk,`B2SLocalStatements),
      (ns ++ `EuclideanNormalFillingInput,`B2SDiskReparam),
      (ns ++ `euclidean_radial_of_suppliers,`B2SDiskAssembly)] do
    let some idx := env.getModuleIdxFor? n | throwError "EUCLIDEAN_DISK_MISSING_BINDING {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "EUCLIDEAN_DISK_WRONG_BINDING {n}"
  for (n, deps) in #[(normal, #[boundary, avoid, interior, doubles]), (radial, #[normal, separate])] do
    let some ci := env.find? n | throwError "EUCLIDEAN_DISK_MISSING_PROOF {n}"
    let some proof := ci.value? (allowOpaque := true) | throwError "EUCLIDEAN_DISK_MISSING_TERM {n}"
    for dep in deps do
      unless proof.getUsedConstants.contains dep do
        throwError "EUCLIDEAN_DISK_MISSING_DIRECT_SUPPLIER {n} {dep}"
      logInfo m!"EUCLIDEAN_DISK_DIRECT_DEPENDENCY {n} {dep}"
  let some idx := env.header.moduleNames.idxOf? `B2SEuclideanDiskAssembly
    | throwError "EUCLIDEAN_DISK_MISSING_OWNED_MODULE"
  let owned := env.header.moduleData[idx]!.constNames
  unless owned.contains normal && owned.contains radial do
    throwError "EUCLIDEAN_DISK_MISSING_TERMINALS"
  for n in owned do
    let some ci := env.find? n | throwError "EUCLIDEAN_DISK_UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "EUCLIDEAN_DISK_DISALLOWED_OWNED {n}"
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "EUCLIDEAN_DISK_UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "EUCLIDEAN_DISK_UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "EUCLIDEAN_DISK_NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for n in #[boundary, avoid, interior, doubles, separate, shift, ns ++ `euclidean_radial_of_suppliers] do
    unless seen.contains n do throwError "EUCLIDEAN_DISK_MISSING_CLOSURE_SUPPLIER {n}"
  logInfo "EUCLIDEAN_DISK_FROZEN_TYPES_AND_FIVE_SUPPLIERS_PASS"
  logInfo m!"EUCLIDEAN_DISK_ALL_OWNED_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
