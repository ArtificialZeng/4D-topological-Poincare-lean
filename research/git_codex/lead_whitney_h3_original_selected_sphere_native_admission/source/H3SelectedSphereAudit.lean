import H3SelectedSphereConsumer
import Lean

open Lean Elab Command Meta
open Poincare4D.H3.OriginalImmersedLens

#check original_ascending_eq
#check original_descending_eq
#check original_first_interior_into_seventh
#check original_Casson_preserves_first_interior
#check original_selected_spheres_interior
#check original_first_into_seventh_ambient_smooth
#check native_sheet_smoothAt_of_diskAdmission
#check native_sheet_smoothOn_admitted_open_disk
#print OriginalSelectedFactorGerms
#check selectedSphereAdmission_of_native_germs
#check selectedSphereAdmission_of_fixed_factor_germs
#check original_mixed_compact_contact_window
#check original_mixed_on_chosen_collar_of_sheet_germs
#check original_protected_mixed_of_fixed_factor_germs

run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.H3.OriginalImmersedLens
  let here (s : String) := Name.str ns s
  let incidence := `DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
  let mixed := here "original_mixed_on_chosen_collar"
  let protectedMixed := here "original_protected_mixed_transversality_holds"
  for (n,m) in #[
      (incidence,`DifferentialGeometry.Topology.InvarianceOfDomainManifold),
      (mixed,`H3OriginalProtectedMixed),(protectedMixed,`H3OriginalProtectedMixed),
      (here "SelectedSphereAdmission",`H3OriginalMixedRaw),
      (here "NoSelfTriplesLensRead",`H3OriginalNoTriplesRaw),
      (`Poincare4D.H3.BSystem.d_eq,`H3Target),(`Poincare4D.H3.BSystem.a_eq,`H3Target),
      (`Poincare4D.Section10Skeleton.Relative23.ascending_tube_emb,`Section10Geometry),
      (`Poincare4D.Section10Skeleton.Relative23.descending_tube_emb,`Section10Geometry),
      (`Poincare4D.Section10Skeleton.SmoothFourPiece.inclusion_smooth,`Section10Geometry),
      (`Poincare4D.Section10SkeletonR2.AmbientIsotopyR2.map,`Section10GeometryR2),
      (`Poincare4D.H2R5PortBridge.RawMiddle.Nnested,`H2R5PortPostPassRaw),
      (`Poincare4D.H3.OriginalMiddleEdge.DiskAdmission,`H3MiddleDiskAdmission)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing provider {n}"
    unless env.header.moduleNames[ix.toNat]! == m do throwError "Wrong provider {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for (n,required) in #[
      (here "interior_of_equal_dim_injection",#[incidence]),
      (here "original_ascending_eq",#[`Poincare4D.H3.BSystem.a_eq]),
      (here "original_descending_eq",#[`Poincare4D.H3.BSystem.d_eq,here "originalCassonOnFirst"]),
      (here "original_ascending_interior",#[here "original_ascending_eq",
        `Poincare4D.Section10Skeleton.Relative23.ascending_tube_emb]),
      (here "original_descending_interior",#[here "original_descending_eq",
        here "original_Casson_preserves_first_interior",
        `Poincare4D.Section10Skeleton.Relative23.descending_tube_emb]),
      (here "original_mixed_on_chosen_collar_of_sheet_germs",#[mixed,here "selectedSphereAdmission_of_native_germs"]),
      (here "original_protected_mixed_of_fixed_factor_germs",#[protectedMixed,here "selectedSphereAdmission_of_fixed_factor_germs"])] do
    let some (.thmInfo ci) := env.find? n | throwError "Missing theorem {n}"
    unless required.all (fun m => ci.value.getUsedConstants.contains m) do
      throwError "Changed direct dependencies of {n}"
    logInfo m!"DIRECT_USES_PASS {n}"

  let mut roots : Array Name := #[]
  for module in #[`H3SelectedSphereTopology,`H3SelectedSphereNative,
      `H3SelectedSphereSmooth,`H3SelectedSphereConsumer] do
    let some ix := env.getModuleIdx? module | throwError "Missing module {module}"
    let some mod := env.header.moduleData[ix.toNat]? | throwError "Missing module data {module}"
    unless !mod.constNames.isEmpty do throwError "No owned declarations in {module}"
    for n in mod.constNames do
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some ix.toNat do
        throwError "Wrong owned origin for {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
      roots := roots.push n
    logInfo m!"OWNED_MODULE {module} declarations={mod.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let runtime := #[
    (`Lean.Name.anonymous,`Lean.Name.anonymous._override),
    (`Lean.Name.str,`Lean.Name.str._override),
    (`Lean.Name.num,`Lean.Name.num._override),
    (`Nat.repr,`Nat.reprFast),
    (`List.attachWith, Name.str (Name.str (Name.num `_private.Init.Data.List.Attach 0) "List") "attachWithImpl"),
    (`Array.foldlM,`Array.foldlMUnsafe)]
  let mut overrides : Array (Name × Name) := #[]
  let mut selfAnnotations : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let some ix := env.getModuleIdxFor? n | throwError "Unowned implementation {n}"
        unless env.header.moduleNames[ix.toNat]!.toString.startsWith "Init." do
          throwError "Unexpected implementation override {n} → {impl}"
        if n == impl then
          selfAnnotations := selfAnnotations.push n
        else
          unless runtime.contains (n,impl) || impl == Name.str n "_override" do
            throwError "Unexpected implementation override {n} → {impl}"
          overrides := overrides.push (n,impl)
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo info => #[info.value]
        | .defnInfo info => #[info.value]
        | .opaqueInfo info => #[info.value]
        | .recInfo info => info.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo info => info.all ++ info.ctors
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all ++ info.rules.map RecursorRule.ctor
        | _ => []
      for name in structural do
        unless seen.contains name do pending := pending.push name
      for expr in values.push ci.type do
        for name in expr.getUsedConstants do
          unless seen.contains name do pending := pending.push name
  for (n, impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} cited in the kernel closure of {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  logInfo m!"INIT_RUNTIME_OVERRIDE_PASS {overrides}"
  logInfo m!"INIT_IDENTITY_ANNOTATIONS {selfAnnotations}"
  logInfo m!"AUDIT PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms original_selected_spheres_interior
#print axioms original_mixed_on_chosen_collar_of_sheet_germs
#print axioms original_mixed_compact_contact_window

run_cmd do
  let env ← getEnv
  for m in #[`H3OriginalProtectedMixed,`H3OriginalMixedRaw,`H3OriginalNoTriplesRaw,
      `H3Target,`Section10Geometry,`Section10GeometryR2,`H2R5PortPostPassRaw,
      `H3MiddleDiskAdmission,`DifferentialGeometry.Topology.InvarianceOfDomainManifold] do
    let p ← Lean.findOLean m
    liftIO <| IO.println s!"PROVIDER {m} {p}"
  liftIO <| IO.println (String.intercalate "\n" (env.header.moduleNames.map
    (fun m => s!"IMPORT_MODULE {m}")).toList)
