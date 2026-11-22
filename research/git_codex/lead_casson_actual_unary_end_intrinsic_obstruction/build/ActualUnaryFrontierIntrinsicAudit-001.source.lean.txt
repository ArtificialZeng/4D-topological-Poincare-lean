import ActualUnaryFrontierIntrinsicObstruction
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier
open Lean Elab Command Set Topology
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open CassonDesignRealization.ArbitraryTree (actualRegions)
open ActualDesignDatum
open ActualDesignComplement (standardEnds)
open ActualDesignComponents (componentRel)
open HalfSpaceCollar (E3)
open CoreCassonTarget (NoTerminalVertices)
open ActualStableStage (definingData)
open CorrectedPresentation (actualRegularLocus)
open ActualSignedRamifiedDesignBridge (Parameters)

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

  check ``not_mem_unaryFrontier_three_chart `ActualUnaryFrontierIntrinsicObstruction (← `(
    ∀ {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ},
      (∀ n, a ∈ signedTube T b n) → UnarySignedTail T b d →
      (∀ (s : Bool) (k : ℤ), actualOuterMeridian s ^ k = 1 → k = 0) →
      ∀ c : OpenPartialHomeomorph (StandardFrontier T) E3,
        Quot.mk (componentRel (standardEnds T)) a ∉ c.source))
  check ``exists_persistent_markedLongitude_in_any_open `ActualUnaryFrontierIntrinsicObstruction (← `(
    ∀ {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ}
      (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d),
      (∀ (s : Bool) (k : ℤ), actualOuterMeridian s ^ k = 1 → k = 0) →
      ∀ {U : Set (StandardFrontier T)}, IsOpen U →
        Quot.mk (componentRel (standardEnds T)) a ∈ U →
        ∃ (k : ℕ) (hdk : d < k),
          (∀ t, signedPuncturedMarkedLongitude ha hu hdk t ∈
            U \ {Quot.mk (componentRel (standardEnds T)) a}) ∧
          ¬ ∃ H : (signedPuncturedMarkedLongitude ha hu hdk).Homotopy (.refl _),
            ∀ t, H t ∈ signedPuncturedNeighborhood T b d a))
  let owned := #[`ActualUnaryFrontierIntrinsicObstruction]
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
      (`ActualUnaryShellVanKampen, ``unaryClosedShellBasedPushout),
      (`ActualUnaryShellPathConnected, ``signedFiniteShell_pathConnected),
      (`ActualUnaryPuncturedInjection, ``signedClosedShell_pi1_injective_in_puncturedNeighborhood),
      (`ActualUnaryTailShellInterface, ``signedClosedShellInnerMark_pi1_injective),
      (`ActualEndThreeChartPuncture, ``exists_puncturedThreeChartNeighborhood),
      (`ActualEndStandardTubeBasis, ``signedFrontierNeighborhood_cofinal),
      (`ActualWhiteheadPeripheralMatrixReads, ``oldCore_longitude_winding)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ACTUAL_UNARY_FRONTIER_INTRINSIC_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms not_mem_unaryFrontier_three_chart
#print axioms exists_persistent_markedLongitude_in_any_open

end Poincare4D.ActualFrontier
