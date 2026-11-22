import B7VerticalEndRelation
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped unitInterval

namespace Poincare4D.B7PositiveRoot
open Lean Elab Command Set Metric CategoryTheory
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContract (PositiveBoundary)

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
  check ``verticalEndPort_false_coordinates `B7VerticalEndGeometry (← `(
    ∀ (b : Bool) (q : TorusPhases),
      (((verticalEndPort b false q).1 : Plane), ((verticalEndPort b false q).2 : Plane)) =
        (portRadius • (q.1 : Plane), normalRadius • (q.2 : Plane))))
  check ``verticalEndPort_true_coordinates `B7VerticalEndGeometry (← `(
    ∀ (b : Bool) (q : TorusPhases),
      (((verticalEndPort b true q).1 : Plane), ((verticalEndPort b true q).2 : Plane)) =
        (portRadius • KinkyPlumbing.planeTwist b (q.2 : Plane),
          normalRadius • KinkyPlumbing.planeTwist b (q.1 : Plane))))
  check ``cylinderEnd_verticalEndPort `B7VerticalEndGeometry (← `(
    ∀ (b e : Bool) (q : TorusPhases),
      cylinderEnd b e (verticalEndPort b e q) = (q, endTime e)))
  check ``verticalEndMap_eq_cell `B7VerticalEndGeometry (← `(
    ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) (e : Bool) (q : TorusPhases),
      verticalEndMap s k e q = cellToPositive s ⟨k,(q,endTime e)⟩))
  check ``actualVerticalEndPath_apply `B7VerticalEndGeometry (← `(
    ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) (q : TorusPhases) (t : I),
      actualVerticalEndPath s k q t = cellToPositive s ⟨k,(q,t)⟩))
  check ``verticalEndLoop_apply `B7VerticalEndRelation (← `(
    ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) (e : Bool)
      {q : TorusPhases} (p : Path q q) (t : I),
      verticalEndLoop s k e p t = outsideToPositive s (attachOutside
        ⟨(k,e),verticalEndPort (s k) e (p t)⟩)))
  check ``verticalEndSquare `B7VerticalEndRelation (← `(
    ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) {q : TorusPhases} (p : Path q q),
      ((verticalEndLoop s k false p).trans (actualVerticalEndPath s k q)).Homotopic
        ((actualVerticalEndPath s k q).trans (verticalEndLoop s k true p))))
  check ``matchingVerticalOutsideConnector_apply `B7VerticalEndRelation (← `(
    ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) (z : Phase) (t : I),
      let p := verticalEndPort (s k) false (matchingVerticalPhase (s k) z)
      matchingVerticalOutsideConnector s k z t = positiveOutsidePhaseConnector s k p.1 p.2 t))
  check ``verticalReturnClass `B7VerticalEndRelation (← `(
    ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) {q : TorusPhases}
      (c : Path (verticalEndMap s k false q) (verticalEndMap s k true q)),
      (FundamentalGroupoid.mk (verticalEndMap s k false q) :
        FundamentalGroupoid (PositiveBoundary s)) ⟶ FundamentalGroupoid.mk (verticalEndMap s k false q)))
  check ``originalVerticalEndBasedRelation `B7VerticalEndRelation (← `(
    ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) {q : TorusPhases} (p : Path q q),
      let c := verticalOutsideConnector s k q
      markedPathClass (verticalEndLoop s k false p) =
        verticalReturnClass s k c ≫
          (markedPathClass c ≫ markedPathClass (verticalEndLoop s k true p) ≫ inv (markedPathClass c)) ≫
          inv (verticalReturnClass s k c)))
  check ``matchingVerticalEndBasedRelation `B7VerticalEndRelation (← `(
    ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) (z : Phase)
      (p : Path (matchingVerticalPhase (s k) z) (matchingVerticalPhase (s k) z)),
      let c := matchingVerticalOutsideConnector s k z
      markedPathClass (verticalEndLoop s k false p) =
        verticalReturnClass s k c ≫
          (markedPathClass c ≫ markedPathClass (verticalEndLoop s k true p) ≫ inv (markedPathClass c)) ≫
          inv (verticalReturnClass s k c)))

  let owned := #[`B7VerticalEndGeometry, `B7VerticalEndRelation]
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
      (`Poincare4D.KinkyPlumbing, ``KinkyPlumbing.planeTwist),
      (`B7SignedRimCylinder, ``cylinderEnd),
      (`B7SignedRimCylinder, ``signedLocalCylinder),
      (`B7PositiveBoundaryAdjunction, ``boundary_coherence),
      (`B7PositiveBoundaryAdjunction, ``attachOutside),
      (`B7OutsideMarkedPaths, ``outsideMarkedPath),
      (`B7OutsideMarkedPaths, ``positiveOutsidePhaseConnector),
      (`Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps, ``Path.Homotopic.map_trans_evalAt)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"B7_VERTICAL_END_RELATION_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B7PositiveRoot
