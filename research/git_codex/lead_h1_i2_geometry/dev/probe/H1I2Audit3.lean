import H1I2R3Routing
import H1I2NetFrontier
import H1I2NetSupports
import H1I2EndpointCollars
import H1I2CompactFrontier
import H1I2FiniteComponents
import Lean

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.Audit3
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
      unless ← Meta.isDefEq info.type expected do throwError "Exact type mismatch: {n}"
    check `Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        i2GeometryW R → i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
        stagesMeetFrontier R → ∀ k, k < 5 → improveTarget R k))
    check `Poincare4D.H1.Handle.H1I2.i2GeometryW_of_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ArcSiteLeaf U → NetworkLeaf R → ComponentTransferLeaf U → i2GeometryW R))
    check `Poincare4D.H1.Handle.H1I2.componentTransferLeaf_of_graphReplacement
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        GraphReplacementLeaf U → ComponentTransferLeaf U))
    check `Poincare4D.H1.Handle.H1I2.i2GeometryW_of_arc_network_graph
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ArcSiteLeaf U → NetworkLeaf R → GraphReplacementLeaf U → i2GeometryW R))
    check `Poincare4D.H1.Handle.H1I2.invUpTo_two_core_to_tail
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
        (n : ℕ) (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U))
        (Res : HandleResultR2 X N .attach S O),
        InvUpTo 2 n (X ∪ ⋃ i, (S i).disk) → InvUpTo 2 n Res.tail))
    check `Poincare4D.H1.Handle.H1I2.graphReplacementLeaf_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, GraphReplacementLeaf U))
    check `Poincare4D.H1.Handle.H1I2.componentTransferLeaf_holds_unconditional
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, ComponentTransferLeaf U))
    check `Poincare4D.H1.Handle.H1I2.neat_locallyPathConnected
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)},
        NeatFrontier U X → LocallyPathConnectedSpace X))
    check `Poincare4D.H1.Handle.H1I2.i2GeometryW_of_arc_and_injectiveRouting
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ArcSiteLeaf U → NetInjectiveRouting R → i2GeometryW R))
    check `Poincare4D.H1.Handle.H1I2.networkLeaf_of_injectiveRouting
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        NetInjectiveRouting R → NetworkLeaf R))
    check `Poincare4D.H1.Handle.H1I2.netInjectiveRouting_of_disjointPaths
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        DisjointPaths U → NetInjectiveRouting R))
    check `Poincare4D.H1.Handle.H1I2.networkLeaf_holds'
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        DisjointPaths U → NetworkLeaf R))
    check `Poincare4D.H1.Handle.H1I2.i2GeometryW_of_arc_disjointPaths
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ArcSiteLeaf U → DisjointPaths U → i2GeometryW R))
    check `Poincare4D.H1.Handle.H1I2.neat_all_joined
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
        {X : Set (W U)} (N : NeatFrontier U X), Inv1 X → ∀ h : ℕ,
        {w | R.inputs.level h ≤ R.function w} ⊆ X → ∀ x y : X, Joined x y))
  liftIO <| IO.println "H1I2_AUDIT3_EXACT_TYPES_ROUTING_REDUCED_TO_DISJOINT_PATHS PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`H1I2Status, `H1I2Statements, `H1I2Reduction,
    `H1I2Prelim, `H1I2Components, `H1I2EndpointCollars, `H1I2CompactFrontier,
    `H1I2FiniteComponents, `H1I2TracePaths, `H1I2CoreMap, `H1I2Noncompact,
    `H1I2CoreTransfer, `H1I2GraphStatements, `H1I2GraphReduction,
    `H1I2LocalRetract, `H1I2LocalNeat, `H1I2NetComponents, `H1I2NetSurjective,
    `H1I2NetFrontier, `H1I2NetGlue, `H1I2NetPairMaps, `H1I2NetAttachMaps,
    `H1I2NetComparison, `H1I2NetInvariantMaps, `H1I2NetCoreFacts, `H1I2NetComposite,
    `H1I2NetGraph, `H1I2NetAugment, `H1I2NetRouting, `H1I2NetSupports,
    `H1I2R3SidePaths, `H1I2R3Exterior, `H1I2R3FiniteBand, `H1I2R3LocalStrata,
    `H1I2R3Pullback, `H1I2R3Connected, `H1I2R3SideLocal, `H1I2R3FiniteFrontier,
    `H1I2R3SideFinite, `H1I2R3GenericBand, `H1I2R3DisjointPaths,
    `H1I2R3Representatives, `H1I2R3NetworkPaths, `H1I2R3Routing]
  let finalRoots : Array Name := #[
    `Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry,
    `Poincare4D.H1.Handle.H1I2.i2GeometryW_of_leaves,
    `Poincare4D.H1.Handle.H1I2.i2GeometryR2_of_leaves,
    `Poincare4D.H1.Handle.H1I2.global_core_map,
    `Poincare4D.H1.Handle.H1I2.invUpTo_two_core_to_tail,
    `Poincare4D.H1.Handle.H1I2.componentTransferLeaf_of_graphReplacement,
    `Poincare4D.H1.Handle.H1I2.i2GeometryW_of_arc_network_graph,
    `Poincare4D.H1.Handle.H1I2.graphReplacementLeaf_holds,
    `Poincare4D.H1.Handle.H1I2.componentTransferLeaf_holds_unconditional,
    `Poincare4D.H1.Handle.H1I2.neat_locallyPathConnected,
    `Poincare4D.H1.Handle.H1I2.neat_frontier_band_finite,
    `Poincare4D.H1.Handle.H1I2.neat_end_surjective,
    `Poincare4D.H1.Handle.H1I2.i2GeometryW_of_arc_and_injectiveRouting,
    `Poincare4D.H1.Handle.H1I2.netInjectiveRouting_of_disjointPaths,
    `Poincare4D.H1.Handle.H1I2.networkLeaf_holds',
    `Poincare4D.H1.Handle.H1I2.neat_all_joined,
    `Poincare4D.H1.Handle.H1I2.finite_side_branches,
    `Poincare4D.H1.Handle.H1I2.i2GeometryW_of_arc_disjointPaths]
  for m in #[`H1I2Arc, `H1I2Network, `H1I2Transfer] do
    if env.header.moduleNames.contains m then throwError "Excluded module imported: {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if ownedModules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected: {n}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  for m in ownedModules do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  for n in finalRoots do
    unless roots.contains n do throwError "Missing final root: {n}"
  for n in #[`Poincare4D.H1.Handle.H1I2.arcSiteLeaf_holds,
      `Poincare4D.H1.Handle.H1I2.networkLeaf_holds,
      `Poincare4D.H1.Handle.H1I2.componentTransferLeaf_holds,
      `Poincare4D.H1.Handle.H1I2.netInjectiveRouting_holds,
      `Poincare4D.H1.Handle.H1I2.disjointPaths_holds] do
    if (env.find? n).isSome then throwError "Unexpected claimed open leaf: {n}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown dependency of {root}: {name}"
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
  liftIO <| IO.println "H1I2_AUDIT3_ALL_OWNED_SAFE_STD3_EXCLUSIONS_PASS"
end Poincare4D.H1.Handle.H1I2.Audit3
