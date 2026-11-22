import I3AProvedChain
import H1I2Status
import Lean

/-!
# H1 Improvement 3 — Final Kernel & Exact-Type Audit (`I3AAudit`)

Verifies:
* Frozen target `i3GeometryW` and `i3GeometryR2` types and upstream module ownership.
* Exact types of `i3GeometryW_of_leaves`, `i3GeometryR2_of_leaves`,
  `embeddedTransverseDiskFamily_of_split`, `markedStripGermLeaf_holds`,
  `original_marked_annulus_unconditional`, `collaredDisk_unconditional`,
  `twoHandleInv2PreservationLeaf_holds`, `i3GeometryW_of_remaining_leaves`,
  `i3GeometryR2_of_remaining_leaves`, and `improveTarget_two_of_remaining_leaves`.
* Transitive kernel closure across every owned `I3A*` module: no sorry/admit/unsafe/partial,
  only standard axioms `[propext, Classical.choice, Quot.sound]`, no runtime override bodies.
-/
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3AAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3Collar I3DiskSource I3AttachingAnnulus I3RelativeNormal I3A
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n, m) in #[
    (``i3GeometryW, `H1HandleTargetR2),
    (``i3GeometryR2, `H1HandleTargetR2),
    (``improveTarget, `H1Target),
    (``H1I2.improveTargets_of_geometry, `H1I2Status),
    (``finite_original_side_homotopies_in_band, `H1I3FiniteDeformation),
    (``original_marked_normal_field, `H1I3OriginalMarkedNormalField),
    (``OriginalMarkedAnnulus.fill_original_marked_disk, `H1I3OriginalMarkedAnnulusFilling),
    (``i3GeometryW_of_leaves, `I3AReduction),
    (``i3GeometryR2_of_leaves, `I3AReduction),
    (``embeddedTransverseDiskFamily_of_split, `I3AL3Split),
    (``markedStripGermLeaf_holds, `I3AMarkedStripGerm),
    (``original_marked_annulus_unconditional, `I3AMarkedStripGerm),
    (``collaredDisk_unconditional, `I3AMarkedStripGerm),
    (``twoHandleInv2PreservationLeaf_holds, `I3AInv2Subtract),
    (``i3GeometryW_of_remaining_leaves, `I3AProvedChain),
    (``i3GeometryR2_of_remaining_leaves, `I3AProvedChain),
    (``improveTarget_two_of_remaining_leaves, `I3AProvedChain)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing import identity at {n}"
    let owner := env.header.moduleNames[ix.toNat]!
    unless owner == m do throwError "Wrong owner for {n}: {owner} instead of {m}"
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let ty ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let ty ← instantiateMVars ty
      let ci ← getConstInfo n
      unless !ty.hasMVar && (← isDefEq ci.type ty) do
        throwError "Exact type mismatch at {n}: {ci.type}"
    check ``markedStripGermLeaf_holds (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}, MarkedStripGermLeaf U))
    check ``twoHandleInv2PreservationLeaf_holds (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}, TwoHandleInv2PreservationLeaf U))
    check ``i3GeometryW_of_leaves (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        FiniteRelPi1GenLeaf R → EmbeddedTransverseDiskFamilyLeaf R →
        InnermostSubdiskSiteLeaf R → TwoHandleInv2PreservationLeaf U →
        TwoHandleRelPi1TransportLeaf U → i3GeometryW R))
    check ``i3GeometryW_of_remaining_leaves (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        FiniteRelPi1GenLeaf R → RelativeDiskInteriorEmbeddingLeaf R →
        DiskFrontierTransversalityLeaf R → InnermostSubdiskSiteLeaf R →
        TwoHandleRelPi1TransportLeaf U → i3GeometryW R))
    check ``improveTarget_two_of_remaining_leaves (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        FiniteRelPi1GenLeaf R → RelativeDiskInteriorEmbeddingLeaf R →
        DiskFrontierTransversalityLeaf R → InnermostSubdiskSiteLeaf R →
        TwoHandleRelPi1TransportLeaf U → improveTarget R 2))
  logInfo "I3A exact terminal types and module ownership PASS"

  let mut roots : Array Name := #[]
  for module in #[
    `I3AStatements, `I3AReduction, `I3AL3Split,
    `I3ALocalParameterIFT, `I3AChartVectors, `I3ALocalAmbientExtension,
    `I3AFiniteFieldGluing, `I3AAmbientField, `I3ADoubleField,
    `I3AFlowStrip, `I3ALocalImmersion, `I3AMarkedStripGerm,
    `I3AInv2Helpers, `I3AInv2Preservation, `I3AInv2Subtract,
    `I3AProvedChain] do
    let some ix := env.getModuleIdx? module | throwError "Missing module {module}"
    let some mod := env.header.moduleData[ix.toNat]? | throwError "Missing module data {module}"
    unless !mod.constNames.isEmpty do throwError "No owned declarations in {module}"
    for n in mod.constNames do
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some ix.toNat do
        throwError "Wrong owned origin for {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
      roots := roots.push n
    logInfo m!"OWNED_MODULE {module} declarations={mod.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let runtime := #[
    (`Lean.Name.anonymous, `Lean.Name.anonymous._override),
    (`Lean.Name.str, `Lean.Name.str._override),
    (`Lean.Name.num, `Lean.Name.num._override),
    (`Nat.repr, `Nat.reprFast),
    (`List.attachWith, Name.str (Name.str (Name.num `_private.Init.Data.List.Attach 0) "List") "attachWithImpl"),
    (`Array.foldlM, `Array.foldlMUnsafe)]
  let mut overrides : Array (Name × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let some ix := env.getModuleIdxFor? n | throwError "Unowned implementation {n}"
        unless (runtime.contains (n, impl)) && env.header.moduleNames[ix.toNat]!.toString.startsWith "Init." do
          throwError "Unexpected implementation override {n} → {impl}"
        overrides := overrides.push (n, impl)
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo info => #[info.value]
        | .defnInfo info => #[info.value]
        | .opaqueInfo info => #[info.value]
        | .recInfo info => info.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo info => info.all ++ info.ctors
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all ++ info.rules.map RecursorRule.ctor
        | _ => []
      for name in structural do
        unless seen.contains name do pending := pending.push name
      for expr in values.push ci.type do
        for name in expr.getUsedConstants do
          unless seen.contains name do pending := pending.push name
  for (n, impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} cited in the kernel closure of {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  logInfo m!"INIT_RUNTIME_OVERRIDE_PASS {overrides}"
  logInfo m!"AUDIT PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms i3GeometryW_of_leaves
#print axioms i3GeometryR2_of_leaves
#print axioms embeddedTransverseDiskFamily_of_split
#print axioms markedStripGermLeaf_holds
#print axioms original_marked_annulus_unconditional
#print axioms collaredDisk_unconditional
#print axioms twoHandleInv2PreservationLeaf_holds
#print axioms i3GeometryW_of_remaining_leaves
#print axioms i3GeometryR2_of_remaining_leaves
#print axioms improveTarget_two_of_remaining_leaves

end Poincare4D.H1.Handle.I3AAudit
