import B2CCancellationReduction
import B2CDualReduction
import B2CSeedObstruction
import B2CTradeGeometry
import Lean

set_option autoImplicit false

open TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton

example : B2S4 := literal_b2s4
example : B2S5Disk := literal_b2s5_disk
example : B2S5Extend := b2s5Extend_holds
example : B2S5 := b2s5_holds

example : ∃ (Z : RelTriad (⊤ : Opens Euclidean4)) (D : BoundaryData Z), ¬ B2S1 D :=
  exists_not_b2s1

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U}

example (D : BoundaryData Z) : B2COrderedOneTrade D → B2S6 D :=
  b2s6_of_ordered_one_trade D

example (D : BoundaryData Z) : B2S2 D → B2CTradeCrossingSupply D → B2S6 D :=
  b2s6_of_ordering_and_crossing_supply D

example (D : BoundaryData Z) : B2CCancellationClearance D → B2S7 D :=
  b2s7_of_clearance D

example : (∀ D : BoundaryData Z, B2S7 D) ↔
    (∀ (D : BoundaryData Z) (S : MorseState D) (C : NativePair S), IsEmpty (OneCrossing C)) :=
  universal_b2s7_iff_no_crossing

example (D : BoundaryData Z) :
    B2S2 (reversedBoundaryData D) → B2S3 (reversedBoundaryData D) →
    B2S6 (reversedBoundaryData D) → B2S7 (reversedBoundaryData D) → B2S8 D :=
  b2s8_of_reversed_leaves D

example (D : BoundaryData Z) :
    (∀ (Q : RelTriad U) (B : BoundaryData Q), B2S2 B) →
    (∀ (Q : RelTriad U) (B : BoundaryData Q), B2S3 B) →
    (∀ (Q : RelTriad U) (B : BoundaryData Q), B2S6 B) →
    (∀ (Q : RelTriad U) (B : BoundaryData Q), B2S7 B) → B2S8 D :=
  b2s8_of_universal_leaves D

#print axioms literal_b2s4
#print axioms b2s5_holds
#print axioms exists_not_b2s1
#print axioms b2s6_of_ordering_and_crossing_supply
#print axioms universal_b2s7_iff_no_crossing
#print axioms b2s7_of_clearance
#print axioms b2s8_of_reversed_leaves

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let modules := #[`B2CSeedObstruction, `B2CTradeIteration, `B2CTradeGeometry,
    `B2CCancellationReduction, `B2CDualReduction]
  let mut roots : Array Name := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "No declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration owner {n}"
      let some ci := env.find? n | throwError "Unresolved declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
    roots := roots ++ data.constNames

  let suppliers := #[
    (`Poincare4D.B2S.B2S1, `B2SStatements),
    (`Poincare4D.B2S.B2S2, `B2SStatements),
    (`Poincare4D.B2S.B2S3, `B2SStatements),
    (`Poincare4D.B2S.B2S4, `B2SLocalStatements),
    (`Poincare4D.B2S.B2S5, `B2SLocalStatements),
    (`Poincare4D.B2S.B2S6, `B2SStatements),
    (`Poincare4D.B2S.B2S7, `B2SStatements),
    (`Poincare4D.B2S.B2S8, `B2SStatements),
    (`Poincare4D.B2S.literal_b2s4, `B2SLiteralLocalBirth),
    (`Poincare4D.B2S.literal_b2s5_disk, `B2S5OriginalDisk),
    (`Poincare4D.B2S.b2s5Extend_holds, `B2SAmbientFlowExtension),
    (`Poincare4D.B2S.b2s5_holds, `B2S5LiteralAssembly),
    (`Poincare4D.B2S.b2_of_leaves, `B2SReduce),
    (`Poincare4D.B2S.literal_b2s8_reverse, `B2SOriginalDualBoundary),
    (`Poincare4D.B2S.expandedCollarCounterexample_holds, `B2SCollarRebase),
    (`Poincare4D.B2S.original_pairRemoval_of_cleared_defect_and_survivor_centers,
      `B2SSurvivorLocalizedPairRemoval)]
  for (n, m) in suppliers do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected supplier owner for {n}"
    roots := roots.push n

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Array Name := #[]
  let mut pending := roots
  let mut visited : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless visited.contains n do
      visited := visited.insert n
      let some ci := env.find? n | throwError "Unresolved dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do
          pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"B2CAudit passed for {roots.size} roots and {visited.size} declarations. Axioms {axioms}"
