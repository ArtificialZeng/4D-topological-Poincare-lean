import B2SOriginalDualHighIndex
import Lean

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} (D : BoundaryData Z)

#check (unreversedMorseState : MorseState (reversedBoundaryData D) → MorseState D)
#check crit_unreversedMorseState
#check index_unreversedMorseState
#check unreversedMorseState_reversed
#check changeWitness_unreversedMorseState_iff
#check jointSupportWitness_unreversedMorseState_iff
#check original_dual_low_sequence
#check original_dual_high_index
#check b2s8Eliminate_of_universal_low_suppliers

example (T : MorseState (reversedBoundaryData D)) :
    (unreversedMorseState T).f = fun x => 1 - T.f x := rfl

example (T : MorseState (reversedBoundaryData D)) (x : W U) :
    (unreversedMorseState T).V x = -T.V x := rfl

example (T : MorseState (reversedBoundaryData D)) (x : W U) (hx : x ∈ Z.carrier)
    (hc : IsCriticalPointAt nativeModel (unreversedMorseState T).f x) :
    (unreversedMorseState T).chart x hx hc = (reversedMorseState T).chart x hx hc := rfl

example (S : MorseState D) (T : MorseState (reversedBoundaryData D)) :
    Changes (reversedMorseState S) T ↔ Changes S (unreversedMorseState T) :=
  changes_unreversedMorseState_iff S T

example : B2S8Eliminate D =
    (B2S2 D → B2S3 D → B2S4 → B2S5 → B2S6 D → B2S7 D →
      Pi1Data Z → ∀ S : MorseState D, Allowed S {k | 2 ≤ k} →
      ∃ T : MorseState D, Changes S T ∧ Allowed T {2,3}) := rfl

example (h2 : B2S2 (reversedBoundaryData D)) (h3 : B2S3 (reversedBoundaryData D))
    (h6 : B2S6 (reversedBoundaryData D)) (h7 : B2S7 (reversedBoundaryData D))
    (hπ : Pi1Data Z) (S : MorseState D) (hS : Allowed S {k | 2 ≤ k}) :
    ∃ T : MorseState (reversedBoundaryData D),
      Changes (reversedMorseState S) T ∧ Allowed T {2,3} ∧
      countIndex T 4 = countIndex (reversedMorseState S) 4 ∧
      countIndex T 5 = countIndex (reversedMorseState S) 5 :=
  original_dual_low_sequence h2 h3 h6 h7 hπ S hS

example (h2 : B2S2 (reversedBoundaryData D)) (h3 : B2S3 (reversedBoundaryData D))
    (h6 : B2S6 (reversedBoundaryData D)) (h7 : B2S7 (reversedBoundaryData D))
    (hπ : Pi1Data Z) (S : MorseState D) (hS : Allowed S {k | 2 ≤ k}) :
    ∃ T : MorseState D, Changes S T ∧ Allowed T {2,3} :=
  original_dual_high_index h2 h3 h6 h7 hπ S hS

#print axioms unreversedMorseState
#print axioms unreversedMorseState_reversed
#print axioms original_dual_low_sequence
#print axioms original_dual_high_index
#print axioms b2s8Eliminate_of_universal_low_suppliers

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let source := ns ++ `reversedMorseState
  let state := ns ++ `MorseState
  let ret := ns ++ `unreversedMorseState
  let retId := ns ++ `unreversedMorseState_reversed
  let changes := ns ++ `changes_unreversedMorseState_iff
  let chart := mkPrivateNameCore `B2SOriginalReturnState (ns ++ `reflectedChart_twice)
  let sequence := ns ++ `original_dual_low_sequence
  let terminal := ns ++ `original_dual_high_index
  let transpose := ns ++ `pi1Data_reversedTriad
  let compose := mkPrivateNameCore `B2SOriginalDualHighIndex (ns ++ `changes_compose)
  let trade := ns ++ `b2s6_apply
  let b4 := ns ++ `literal_b2s4
  let b5 := ns ++ `b2s5_holds
  let disk := ns ++ `literal_b2s5_disk
  let extension := ns ++ `b2s5Extend_holds
  let universal := ns ++ `b2s8Eliminate_of_universal_low_suppliers
  let originalModules := #[(source,`B2SOriginalMorseReversal),(state,`B2SData),
    (ns ++ `Changes,`B2SData), (ns ++ `Allowed,`B2SData),
    (ns ++ `B2S8Eliminate,`B2SStatements), (ns ++ `countIndex,`B2SStatements),
    (ns ++ `reversedBoundaryData,`B2SOriginalDualBoundary),
    (transpose,`B2SOriginalDualTriad), (trade,`B2S5LiteralAssembly),
    (b4,`B2SLiteralLocalBirth), (b5,`B2S5LiteralAssembly),
    (disk,`B2S5OriginalDisk), (extension,`B2SAmbientFlowExtension),
    (ret,`B2SOriginalReturnState), (terminal,`B2SOriginalDualHighIndex)]
  for (name, m) in originalModules do
    let some idx := env.getModuleIdxFor? name | throwError "Missing original declaration {name}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Wrong owner for {name}, expected {m}, got {env.header.moduleNames[idx.toNat]!}"
  for (name, deps) in #[(ret, #[source,state ++ `chart,state ++ `model,state ++ `joint_support]),
      (retId, #[chart]), (sequence, #[transpose,source,trade,compose,ns ++ `countIndex]),
      (terminal, #[sequence,ret,changes,ns ++ `index_unreversedMorseState]),
      (universal, #[terminal]), (trade, #[b4,b5]), (b5, #[disk,extension])] do
    let some ci := env.find? name | throwError "Missing declaration {name}"
    let some value := ci.value? (allowOpaque := true) | throwError "Missing proof {name}"
    let home := env.getModuleIdxFor? name
    let mut pending := value.getUsedConstants
    let mut used : Std.HashSet Name := {}
    while !pending.isEmpty do
      let dep := pending.back!
      pending := pending.pop
      unless used.contains dep do
        used := used.insert dep
        if env.getModuleIdxFor? dep == home then
          if let some localValue := (env.find? dep).bind (·.value? (allowOpaque := true)) then
            pending := pending ++ localValue.getUsedConstants
    for dep in deps do
      unless used.contains dep do throwError "Missing proof dependency {dep} in {name}"
  let mut owned : Array Name := #[]
  for m in #[`B2SOriginalReturnState,`B2SOriginalDualHighIndex] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"B2S8_RETURN_OWNED {m} {names.size}"
  for name in owned do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Forbidden owned declaration {name}"
  let allow := #[`propext,`Classical.choice,`Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Missing transitive declaration {name}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial dependency {name}"
      if ci.isAxiom then
        unless allow.contains name do throwError "Forbidden transitive axiom {name}"
        axioms := axioms.insert name
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  unless allow.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo "B2S8_RETURN_EXACT_TYPES_AND_BINDINGS_PASS"
  logInfo m!"B2S8_RETURN_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
