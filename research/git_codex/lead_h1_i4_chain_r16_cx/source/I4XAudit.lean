import I4XFinal
import I4XCorePair
import H1I2Status
import Lean

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X.Audit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

example {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U) :
    i4GeometryWR21 R = improvementGeometryIf R 3
      (fun n X => ComponentsMeetFrontier U (minusSide n) X) (seqProg (stepW i4Allowed)) :=
  rfl

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        CollarExcisionLeaf R → CompactSideExcisionLeaf R → CompactPairFiniteLeaf R →
        DiskGenerationLeaf R → BatchRealizationLeaf R → CorePairH1Leaf R →
        TracePushLeaf R → SurgeryExcisionLeaf R → PreserveLeaf R → i4GeometryWR21 R :=
  i4GeometryWR21_of_leaves

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        CompactSideBufferLeaf R → CompactSideAbsoluteFiniteLeaf R →
        AbsoluteDiskImageLeaf R → ConnectingDiskImageLeaf R → BatchRealizationLeaf R →
        CorePairH1Leaf R → CocoreRemovalPreserveLeaf R → i4GeometryWR21 R :=
  i4GeometryWR21_of_remaining_leaves

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
        (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X),
        TailInput R d m n h X →
        Bijective (integralRelativeHomologyMap 2 (singularSubspaceInclusion X)
          (minusBoundary_maps n X)) :=
  collarExcisionLeaf_holds

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
        {m n b h : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
        (res : BatchResult B), h ≤ b → originalTail R h ⊆ X →
        Bijective (integralRelativeHomologyMap 2 (inc res.tail X res.nested)
          (result_maps_traceBase res)) :=
  controlledSurgeryExcisionLeaf_holds

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
        {m n b h : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
        (res : BatchResult B), h ≤ b → originalTail R h ⊆ X →
        Bijective (enlargeMap 2 (coreBase_subset_traceBase res)) :=
  controlledTracePushLeaf_holds

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        CompactSideBufferLeaf R → CompactSideExcisionLeaf R :=
  compactSideExcisionLeaf_of_buffer

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        CompactSideAbsoluteFiniteLeaf R → CompactPairFiniteLeaf R :=
  compactPairFinite_of_absolute

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        AbsoluteDiskImageLeaf R → ConnectingDiskImageLeaf R → DiskGenerationLeaf R :=
  diskGeneration_of_pair_images

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        CocoreRemovalPreserveLeaf R → PreserveLeaf R :=
  preserveLeaf_of_cocore_removal

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        i2GeometryW R → i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
        stagesMeetFrontier R → ∀ k, k < 5 → improveTarget R k :=
  H1I2.improveTargets_of_geometry

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (mode : Mode),
        handleNeatTargetR2 U mode :=
  handleNeatTargetR2_holds

example {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U) :
    CorePairAttachmentExcisionLeaf R → CorePairH1Leaf R :=
  corePairH1Leaf_of_attachment_excision R

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array String := #["I4XStatements", "I4XGeneration", "I4XCoreQuotient",
    "I4XReduction", "I4XRelativeCompare", "I4XBufferReduction", "I4XFrontierFlow",
    "I4XCollar", "I4XDiskGeneration", "I4XSurgeryExcision", "I4XTraceGlue",
    "I4XTracePush", "I4XControlledReduction", "I4XSkeleton", "I4XPreservation",
    "I4XCompactSide", "I4XCompactFinite", "I4XCoreBoundary", "I4XLocalCoreHomology",
    "I4XCorePair", "I4XFinal"]
  let mut roots : Array Name := #[``i4GeometryWR21, ``H1I2.improveTargets_of_geometry,
    ``handleNeatTargetR2_holds]
  let scopeNamespace := `Poincare4D.H1.Handle.I4X
  let mut sharedNames := 0
  for mod in owned do
    let file ← liftIO <| Lean.findOLean (Name.mkSimple mod)
    let (data, _) ← liftIO <| Lean.readModuleData file
    if data.constants.isEmpty then throwError "Empty module: {mod}"
    for recorded in data.constants do
      let name := recorded.name
      let some info := env.find? name | throwError "Missing owned declaration: {name}"
      let some modIndex := env.getModuleIdxFor? name | throwError "Missing module of {name}"
      if env.header.moduleNames[modIndex.toNat]!.toString != mod then
        let userName := (privateToUserName? name).getD name
        if scopeNamespace.isPrefixOf userName then throwError "Unexpected module of {name}"
        sharedNames := sharedNames + 1
      if recorded.isAxiom || recorded.isUnsafe || recorded.isPartial ||
          info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Owned declaration rejected: {name}"
      roots := roots.push name
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    for name in ← Lean.collectAxioms root do
      unless allowed.contains name do throwError "Nonstandard closure axiom of {root}: {name}"
      axioms := axioms.insert name
  liftIO <| IO.println s!"I4X_AUDIT PASS. ROOTS {roots.size}. SHARED NAMES {sharedNames}. TRANSITIVE AXIOMS {axioms.toArray}"

end Poincare4D.H1.Handle.I4X.Audit
