import H2R5PortReductions
import H2R5PortTransport
import Lean

/-! LEAD-CL-H2-EXPORT-R5 throwing audit of the GENERATED re-indexed request bridge and H6.
These modules only type-check the re-indexing; they prove nothing new.

SUPPLIER DEFECT, pinned exactly: the loaded environment contains dangling references.
`PlacementContractR2.FiniteFraming` (module `PlacementGeometryR2`) refers to three
constants of `Poincare4D.PlacementContract` that no loaded module defines. The closure
walk below throws on every unknown constant EXCEPT exactly these three, throws if they
are referred to from any module other than `PlacementGeometryR2`, and throws if they
are not reached (so the exception cannot outlive the defect). -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`H2R5PortPostPassRaw,`H2R5PortPostPassTower,
    `H2R5PortBridgeTarget,`H2R5PortBridge,`H2R5PortTransport,`H2R5PortOneChunk,
    `H2R5PortTrajectory,`H2R5PortReductions]
  let oldExport : Array Name := #[`Poincare4D.Section10SkeletonR3.BlueprintR3,
    `Poincare4D.Section10SkeletonR3.PresentationExportR3,
    `Poincare4D.Section10SkeletonR3.CanonicalPresentationR3,
    `Poincare4D.CompactTriadInterface.CompactTriad,
    `Poincare4D.S10R4.BlueprintR4, `Poincare4D.S10R4.CanonicalPresentationR4]
  let dangling : Array Name := #[`Poincare4D.PlacementContract.EdgeFilled,
    `Poincare4D.PlacementContract.EdgeFillSource, `Poincare4D.PlacementContract.edgeFillRel]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let moduleOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => env.mainModule
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := moduleOf n
    if ownedModules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Owned axioms rejected: {n}: {axs}"
      let used := ci.type.getUsedConstants ++
        (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
      for o in oldExport do
        if used.contains o then throwError "Old export read by re-indexed declaration {n}: {o}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  for m in ownedModules do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  liftIO <| IO.println s!"REINDEXED_BRIDGE_AND_H6_FREE_OF_OLD_EXPORT PASS ({roots.size} declarations)"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut hit : Std.HashSet Name := {}
  for root in roots do
    let mut pending : List (Name × Name) := [(root,root)]
    while !pending.isEmpty do
      let (name,parent) := pending.head!
      pending := pending.tail!
      match env.find? name with
      | none =>
        unless dangling.contains name do
          throwError "Unknown constant in closure of {root}: {name}"
        unless moduleOf parent == `PlacementGeometryR2 do
          throwError "Pinned dangling constant {name} referred to from {parent}"
        hit := hit.insert name
      | some ci =>
        unless seen.contains name do
          seen := seen.insert name
          let add (l : List Name) := l.map (fun x => (x,name))
          pending := add ci.type.getUsedConstants.toList ++ pending
          if let some value := ci.value? (allowOpaque := true) then
            pending := add value.getUsedConstants.toList ++ pending
          match ci with
          | .inductInfo v => pending := add (v.all ++ v.ctors) ++ pending
          | .ctorInfo v => pending := (v.induct,name) :: pending
          | .recInfo v =>
            pending := add v.all ++ pending
            for rule in v.rules do
              pending := (rule.ctor,name) :: (add rule.rhs.getUsedConstants.toList ++ pending)
          | .axiomInfo _ =>
            unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
            axioms := axioms.insert name
          | _ => pure ()
  unless dangling.all hit.contains do
    throwError "Pinned supplier defect no longer reached: remove the exception ({hit.toArray})"
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println s!"SUPPLIER_DANGLING_CONSTANTS_PINNED {dangling} (referrer module PlacementGeometryR2 only)"
  liftIO <| IO.println "PORT_CLOSURE_KNOWN_EXCEPT_PINNED_SUPPLIER_DEFECT PASS"
