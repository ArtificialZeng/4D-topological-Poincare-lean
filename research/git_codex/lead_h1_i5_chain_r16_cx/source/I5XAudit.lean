import I5XAssembly
import I5XContourRank
import I5XBoundaryTransport
import I5XRegularGerms
import H1I2Status
import Lean

set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X.Audit

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type: {n}"
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do
        throwError "Exact type mismatch: {n}
Actual: {info.type}
Expected: {expected}"
    check ``i5GeometryW_of_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        compactFrontierFGTarget U → interiorLoopFamilyTarget U → initialDiskFamilyTarget U →
        rankedTradeTarget U → frontierTradePi1Target U → tailTradePi1Target U →
        inv123TradeTarget U → inv4TradeTarget U →
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    check ``i5GeometryW_of_remaining_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        compactFrontierFGTarget U → interiorInitialDiskFamilyTarget U →
        rankedTradeCostAtLeastTwoTarget U → twoDiskAdjunctionTarget → threeDiskAdjunctionTarget →
        relativeTripleVanishingTarget → tradeExcisionTarget U → tradeTraceLowHomologyTarget U →
        i5GeometryW R))
    check ``i5GeometryW_of_disk_trade_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        interiorInitialDiskFamilyTarget U → rankedTradeCostAtLeastTwoTarget U →
        twoDiskAdjunctionTarget → threeDiskAdjunctionTarget → relativeTripleVanishingTarget →
        tradeExcisionTarget U → tradeTraceLowHomologyTarget U → i5GeometryW R))
    check ``compactFrontierFGTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}, compactFrontierFGTarget U))
    check ``ambientContractionsTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ambientContractionsTarget R))
    check ``interiorLoopFamilyTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}, interiorLoopFamilyTarget U))
    check ``inv123TradeTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}, inv123TradeTarget U))
    check ``rankedTradeTarget_of_costAtLeastTwo
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        rankedTradeCostAtLeastTwoTarget U → rankedTradeTarget U))
    check ``initialDiskFamilyTarget_of_interior
      (← `(∀ {P : Type} [TopologicalSpace P] {U : Opens P} [T2Space P]
        [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P],
        interiorInitialDiskFamilyTarget U → initialDiskFamilyTarget U))
    check ``frontierTradePi1Target_of_diskAdjunctions
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        twoDiskAdjunctionTarget → threeDiskAdjunctionTarget → frontierTradePi1Target U))
    check ``tailTradePi1Target_of_diskAdjunctions
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        twoDiskAdjunctionTarget → threeDiskAdjunctionTarget → tailTradePi1Target U))
    check ``inv4TradeTarget_of_triangle
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        relativeTripleVanishingTarget → tradeExcisionTarget U → tradeTraceLowHomologyTarget U →
        inv4TradeTarget U))
    check ``H1I2.improveTargets_of_geometry
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        i2GeometryW R → i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
        stagesMeetFrontier R → ∀ k, k < 5 → improveTarget R k))
  liftIO <| IO.println "I5X_EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`I5XStatements, `I5XEndControl, `I5XReduction, `I5XDiskSites,
    `I5XRankOne, `I5XPathClasses, `I5XSideInvariants, `I5XNoncompact, `I5XRetractPi1,
    `I5XDiskAdjunction, `I5XTailAdjunction, `I5XRelativeH2, `I5XInteriorFill,
    `I5XFrontierPush, `I5XFiniteLoopFamily, `I5XInteriorLoops, `I5XAssembly,
    `I5XCompactCover, `I5XCoverGenerators, `I5XHalfSpace, `I5XFrontierFG, `I5XClearContours,
    `I5XContourRank, `I5XBoundaryTransport, `I5XRegularGerms]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module: {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "No owned constants: {m}"
    owned := owned ++ names
  for n in owned do
    let some ci := env.find? n | throwError "No owned declaration: {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Owned declaration rejected: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let roots := owned ++ #[``i5GeometryW, ``handleNeatTargetR2_holds, ``H1I2.improveTargets_of_geometry]
  let mut pending := roots.toList
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless seen.contains name do
      let some ci := env.find? name | throwError "Missing closure constant: {name}"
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
  liftIO <| IO.println s!"I5X_CLOSURE PASS: {roots.size} roots, {seen.size} constants, axioms {axioms.toArray}"

end Poincare4D.H1.Handle.I5X.Audit
