import B2CCollarRegularR2
import B2CDualR2
import B2COrderUnderClearWindows
import B2COrderFromHeightMoves
import B2CRelativeTrajectorySwap
import B2CAdmissibilityFromCollar
import B2COrderObstruction
import Lean

set_option autoImplicit false

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton

example : AdmissibleInput productTriadR2 productBoundaryR2 := productAdmissibleR2
example : Nonempty (MorseState productBoundaryR2) := productSeedExistsR2
example : B2S4 := literal_b2s4
example : B2S5 := b2s5_holds

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

example (p : W U) : ¬ AdmissibleInput (singletonSeedTriad p) (singletonSeedBoundary p) :=
  singletonSeed_not_admissibleR2 p

example (D : BoundaryData Z) : B2S7R2 D := b2s7R2_holds D

example (D : BoundaryData Z) : B2S7R2 D =
    (∀ (S : MorseState D) (C : NativePair S) (X : OneCrossing C),
      B2CCrossingClearance D X → PairRemoval C) := rfl

example (D : BoundaryData Z) : B2S1R2 D =
    (AdmissibleInput Z D → Nonempty (MorseState D)) := rfl

example (D : BoundaryData Z) (S : MorseState D) (A : AdmissibleInput Z D) :
    Disjoint (Crit S) (closure D.N) := critical_disjoint_closed_collarR2 A S

example (D : BoundaryData Z) :
    B2S1R2 D → B2S2 D → B2S3R2 D → B2S4 → B2S5 →
    B2S6R2 D → B2S7R2 D → B2S8R2 D → B2R2 D :=
  b2R2_of_leaves D

example (D : BoundaryData Z) :
    B2R2 D = (AdmissibleInput Z D → Pi1Data Z → RelativeMorse23 D) := rfl

example (D : BoundaryData Z) :
    B2S2 (reversedBoundaryData D) → B2S3R2 (reversedBoundaryData D) →
    B2S6R2 (reversedBoundaryData D) → B2S8R2 D :=
  b2s8R2_of_reversed_leaves D

example (D : BoundaryData Z) :
    B2CSplitCriticalHeights D → B2CAdjacentInversionSwap D → B2S2 D :=
  b2s2_of_split_and_adjacent D

example (D : BoundaryData Z) :
    B2CSplitCriticalHeights D → B2CNativeWindowSupply D → B2CNativeMoveStateSupply D → B2S2 D :=
  b2s2_of_native_suppliers D

example [SigmaCompactSpace (W U)] (D : BoundaryData Z) :
    AdmissibleInput Z D → B2CNativeWindowSupply D → B2S2 D :=
  b2s2_of_clear_native_windows D

example (D : BoundaryData Z) : B2S1 D →
    ∀ x ∈ frontier Z.carrier,
      DifferentialGeometry.Topology.dfV ProperMorseHandleCharts.fiveModel D.base D.Vref x < 0 :=
  fun h _ hx => seed_forces_frontier_descent D h hx

example [SigmaCompactSpace (W U)] (D : BoundaryData Z) :
    AdmissibleInput Z D → B2CRelativeAdjacentHeightSupply D → B2S2 D :=
  b2s2_of_relative_height_supply D

example [SigmaCompactSpace (W U)] (D : BoundaryData Z) :
    AdmissibleInput Z D → B2CMarkedTrajectoryCutoffSupply D → B2S2 D :=
  b2s2_of_marked_trajectory_cutoffs D

#print axioms b2s2_of_marked_trajectory_cutoffs
#print axioms b2s2_of_relative_height_supply
#print axioms no_full_strip_window_with_side
#print axioms b2s2_of_clear_native_windows
#print axioms exists_buffered_admissible_boundary_avoiding
#print axioms b2R2_of_leaves
#print axioms productNonvacuityR2
#print axioms b2s7R2_holds
#print axioms b2s8R2_of_reversed_leaves
#print axioms b2s2_of_native_suppliers
#print axioms not_b2s2_of_fixed_inversion

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let modules := #[`B2CStatementsR2, `B2CProductSeedR2, `B2CSanityR2, `B2CDualR2,
    `B2CCollarRegularR2, `B2CAdmissibilityFromCollar, `B2COrderSorting,
    `B2CNativeSwapAdapter, `B2CRebuildLocal, `B2CRebuildState,
    `B2CCriticalHeightSplit, `B2CNativeWindowOrderR2, `B2COrderUnderClearWindows,
    `B2COrderFromHeightMoves, `B2COrderObstruction, `B2CRelativeSwapSupport,
    `B2CRelativeTrajectorySwap]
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
    (`Poincare4D.B2S.B2S2, `B2SStatements),
    (`Poincare4D.B2S.B2S4, `B2SLocalStatements),
    (`Poincare4D.B2S.B2S5, `B2SLocalStatements),
    (`Poincare4D.B2S.literal_b2s4, `B2SLiteralLocalBirth),
    (`Poincare4D.B2S.b2s5_holds, `B2S5LiteralAssembly),
    (`Poincare4D.B2S.original_pairRemoval_of_cleared_defect_and_survivor_centers,
      `B2SSurvivorLocalizedPairRemoval),
    (`Poincare4D.NativeRelativeCriticalSwap.exists_original_native_relative_swap,
      `OriginalNativeRelativeSwap),
    (`Poincare4D.ActualNativeCriticalValueShift.eventually_exists_local_bump_shift,
      `LocalBumpShift)]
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
  logInfo m!"B2CAuditR2 passed for {roots.size} roots and {visited.size} declarations. Axioms {axioms}"
