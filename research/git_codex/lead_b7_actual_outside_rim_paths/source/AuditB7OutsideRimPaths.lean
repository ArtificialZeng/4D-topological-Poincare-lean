import B7OutsideMarkedPaths
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped unitInterval

namespace Poincare4D.B7PositiveRoot
open Lean Elab Command Set Metric
open GlobalSelfPlumbing (Plane normalRadius portRadius)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"
  check ``isPathConnected_puncturedOutsideDisk `B7OutsidePuncturedDisk (← `(
    ∀ (n : ℕ), IsPathConnected (puncturedOutsideDisk n)))
  check ``pushOutsideHoles_fixed `B7OutsideRadialPush (← `(
    ∀ (n : ℕ), EqOn (pushOutsideHoles n) id (FiniteKinkPorts.outsideBase n)))
  check ``image_pushOutsideHoles `B7OutsideRadialPush (← `(
    ∀ (n : ℕ), pushOutsideHoles n '' puncturedOutsideDisk n = FiniteKinkPorts.outsideBase n))
  check ``outsideRim_pathConnected `B7OutsideMarkedPaths (← `(
    ∀ (n : ℕ), PathConnectedSpace (OutsideRim n)))
  check ``outsideMarkedPath `B7OutsideMarkedPaths (← `(
    ∀ {n : ℕ} (a b : BoundaryTrace n), Path (attachOutside a) (attachOutside b)))
  check ``outsideSamePhasePath_normal `B7OutsideMarkedPaths (← `(
    ∀ {n : ℕ} (a b : FiniteKinkPorts.Label n)
      (z w : sphere (0 : Plane) portRadius) (v : sphere (0 : Plane) normalRadius) (t : I),
      (outsideSamePhasePath a b z w v t).2 = v))
  check ``positiveOutsidePhaseConnector `B7OutsideMarkedPaths (← `(
    ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n)
      (z : sphere (0 : Plane) portRadius) (v : sphere (0 : Plane) normalRadius),
      Path (outsideToPositive s (attachOutside ⟨(k,false),(z,v)⟩))
        (outsideToPositive s (attachOutside ⟨(k,true),(z,v)⟩))))
  check ``positiveOutsidePhaseConnector_in_outside `B7OutsideMarkedPaths (← `(
    ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n)
      (z : sphere (0 : Plane) portRadius) (v : sphere (0 : Plane) normalRadius),
      range (positiveOutsidePhaseConnector s k z v) ⊆ range (outsideToPositive s)))

  let owned := #[`B7OutsidePuncturedDisk, `B7OutsideRadialPush, `B7OutsideMarkedPaths]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for (m,n) in #[
      (`Poincare4D.FiniteKinkPorts, ``FiniteKinkPorts.center_separation),
      (`Poincare4D.FiniteKinkPorts, ``FiniteKinkPorts.port_base_norm_le),
      (`Poincare4D.FiniteKinkPorts, ``FiniteKinkPorts.port_base_dist_ge),
      (`Poincare4D.FiniteKinkPorts, ``FiniteKinkPorts.outsidePort),
      (`B7PositiveBoundaryAdjunction, ``attachOutside),
      (`B7PositiveBoundaryAdjunction, ``outsideToPositive),
      (`B7PositiveBoundaryAdjunction, ``continuous_outsideToPositive)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"B7_OUTSIDE_RIM_PATHS_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B7PositiveRoot
