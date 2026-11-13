import OneChunkReductions
import OneChunkSanity
import Lean

/-! LEAD-CL-H6-CHUNK throwing audit. Every owned declaration is checked, and the
constant closure of every owned root is walked; an unknown constant throws. -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do throwError "exact type mismatch: {n}"
    check `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds
      (← `(Poincare4D.Section10H6.chunkTrajectoryBridgeTarget))
    check `Poincare4D.Section10H6.Sanity.inheritedCarrierVariant_false
      (← `(¬ Poincare4D.Section10H6.Sanity.inheritedCarrierVariant))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name :=
    #[`TopChunkTarget,`OneChunkTarget,`ChunkTrajectoryBridge,`OneChunkReductions,`OneChunkSanity]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  -- Frozen statements must be definitions, never theorems, axioms or opaque constants.
  for n in #[`Poincare4D.Section10H6.cancellationProductTarget,
      `Poincare4D.Section10H6.oneChunkExchangeTarget,
      `Poincare4D.Section10H6.oneChunkProductTarget,
      `Poincare4D.Section10H6.oneChunkTarget,
      `Poincare4D.Section10H6.finiteChunksTarget,
      `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget,
      `Poincare4D.Section10H6.h6ToH7Target] do
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
  -- The open statements must not have acquired a proof under the usual name.
  for n in #[`Poincare4D.Section10H6.cancellationProductTarget_holds,
      `Poincare4D.Section10H6.oneChunkExchangeTarget_holds,
      `Poincare4D.Section10H6.oneChunkProductTarget_holds,
      `Poincare4D.Section10H6.oneChunkTarget_holds,
      `Poincare4D.Section10H6.finiteChunksTarget_holds] do
    if (env.find? n).isSome then throwError "Unexpected proof of an open statement: {n}"
  liftIO <| IO.println "FROZEN_DEFINITIONS_AND_OPEN_STATUS PASS"
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if ownedModules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Owned axioms rejected: {n}: {axs}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
      liftIO <| IO.println s!"OWNED {m} {n} {axs}"
  for m in ownedModules do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  liftIO <| IO.println s!"AUDIT_MODULE_CONSTANTS {counts.getD env.mainModule 0}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown constant in closure of {root}: {name}"
      unless seen.contains name do
        seen := seen.insert name
        pending := ci.type.getUsedConstants.toList ++ pending
        if let some value := ci.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
        match ci with
        | .inductInfo v => pending := v.all ++ v.ctors ++ pending
        | .ctorInfo v => pending := v.induct :: pending
        | .recInfo v =>
          pending := v.all ++ pending
          for rule in v.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
          axioms := axioms.insert name
        | _ => pure ()
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"

#print axioms Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds
#print axioms Poincare4D.Section10H6.h6ToH7Target_holds
#print axioms Poincare4D.Section10H6.Sanity.inheritedCarrierVariant_false
#print axioms Poincare4D.Section10H6.Sanity.sphere_instance
