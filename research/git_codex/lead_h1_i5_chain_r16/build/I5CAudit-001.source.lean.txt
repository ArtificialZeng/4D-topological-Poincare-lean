import I5CStatus
import Lean

/-!
# §10 H1 Improvement 5 (`I5C`) — Exact-Type & Std3 Closure-Axiom Audit
-/
open Set Function Topology TopologicalSpace Metric CategoryTheory
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C.Audit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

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
    check `Poincare4D.H1.Handle.I5C.i5GeometryW_of_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        FrontierPi1FGLeaf U → FiniteFrontierNullHomotopyLeaf R →
        TransverseDiskApproximationLeaf U → InnermostDiskPeelingLeaf U →
        InteriorTwoHandlePi1Leaf U → InteriorTwoHandleInv123Leaf U →
        InteriorTwoHandleInv4Leaf U → i5GeometryW R))
    check `Poincare4D.H1.Handle.I5C.i5GeometryR2_of_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        FrontierPi1FGLeaf U → FiniteFrontierNullHomotopyLeaf R →
        TransverseDiskApproximationLeaf U → InnermostDiskPeelingLeaf U →
        InteriorTwoHandlePi1Leaf U → InteriorTwoHandleInv123Leaf U →
        InteriorTwoHandleInv4Leaf U → i5GeometryR2 R))
    check `Poincare4D.H1.Handle.I5C.i5GeometryW_of_open_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        FrontierPi1FGLeaf U → FrontierEmbeddedGeneratorsLeaf U →
        SmoothEmbeddedDisksLeaf U → DisjointInteriorTransversalityLeaf U →
        InnermostSubdiskLeaf U → InteriorTwoHandlePi1Leaf U →
        InteriorTwoHandleInv123Leaf U → InteriorTwoHandleInv4Leaf U → i5GeometryW R))
    check `Poincare4D.H1.Handle.I5C.improveTargets_of_i5_open_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        i2GeometryW R → i3GeometryW R → i4GeometryWR21 R → stagesMeetFrontier R →
        FrontierPi1FGLeaf U → FrontierEmbeddedGeneratorsLeaf U →
        SmoothEmbeddedDisksLeaf U → DisjointInteriorTransversalityLeaf U →
        InnermostSubdiskLeaf U → InteriorTwoHandlePi1Leaf U →
        InteriorTwoHandleInv123Leaf U → InteriorTwoHandleInv4Leaf U →
        ∀ k, k < 5 → improveTarget R k))
    check `Poincare4D.H1.Handle.I5C.finiteFrontierNullHomotopyLeaf_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        FiniteFrontierNullHomotopyLeaf R))
    check `Poincare4D.H1.Handle.I5C.transverseDiskApproximationLeaf_of_subleaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        FrontierEmbeddedGeneratorsLeaf U → SmoothEmbeddedDisksLeaf U →
        DisjointInteriorTransversalityLeaf U → TransverseDiskApproximationLeaf U))
    check `Poincare4D.H1.Handle.I5C.interiorMeetComps_finite
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
        {X B : Set (W U)} {N : NeatFrontier U X} (D : TransverseInteriorDisk X N B),
        (interiorMeetComps X D).Finite))
    check `Poincare4D.H1.Handle.I5C.innermostDiskPeelingLeaf_of_subdisk
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        InnermostSubdiskLeaf U → InnermostDiskPeelingLeaf U))
    check `Poincare4D.H1.Handle.I5C.simplyConnectedSpace_cd2Sphere
      (← `(SimplyConnectedSpace (sphere (0 : CD 2) 1)))
    check `Poincare4D.H1.Handle.I5C.vanKampen_left_injective
      (← `(∀ {C : Type*} [TopologicalSpace C]
        (U₁ U₂ : Set C), IsOpen U₁ → IsOpen U₂ → U₁ ∪ U₂ = univ →
        ∀ (c₀ : C) (hc₀ : c₀ ∈ U₁ ∩ U₂)
          [PathConnectedSpace U₁] [SimplyConnectedSpace U₂] [SimplyConnectedSpace (↑(U₁ ∩ U₂))],
        Injective (VanKampen.fundamentalGroupLeftToAmbient U₁ c₀ hc₀.1).hom))
  liftIO <| IO.println "I5C_EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[
    `I5CStatements, `I5COuterSite, `I5CNeatTransverse, `I5CPeelStep,
    `I5CReduction, `I5CNullHomotopy, `I5CDiskApproxReduce, `I5CPeelFinite,
    `I5CPi1Disk, `I5CPi1DiskSubdiv, `I5CPi1Sphere, `I5CStatus]
  let finalRoots : Array Name := #[
    `Poincare4D.H1.Handle.I5C.i5GeometryW_of_leaves,
    `Poincare4D.H1.Handle.I5C.i5GeometryR2_of_leaves,
    `Poincare4D.H1.Handle.I5C.i5GeometryW_of_open_leaves,
    `Poincare4D.H1.Handle.I5C.i5GeometryR2_of_open_leaves,
    `Poincare4D.H1.Handle.I5C.improveTargets_of_i5_open_leaves,
    `Poincare4D.H1.Handle.I5C.finiteFrontierNullHomotopyLeaf_holds,
    `Poincare4D.H1.Handle.I5C.transverseDiskApproximationLeaf_of_subleaves,
    `Poincare4D.H1.Handle.I5C.interiorMeetComps_finite,
    `Poincare4D.H1.Handle.I5C.innermostDiskPeelingLeaf_of_subdisk,
    `Poincare4D.H1.Handle.I5C.DiskAttachment.pi1_surjective,
    `Poincare4D.H1.Handle.I5C.simplyConnectedSpace_cd2Sphere,
    `Poincare4D.H1.Handle.I5C.vanKampen_left_injective]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for m in ownedModules do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module: {m}"
    let cnames := env.header.moduleData[idx.toNat]!.constNames
    if cnames.isEmpty then throwError "Empty owned module: {m}"
    for n in cnames do
      let some ci := env.find? n | throwError "Missing constant {n} in {m}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected: {n}"
      roots := roots.push n
    liftIO <| IO.println s!"MODULE {m} {cnames.size}"
  for n in finalRoots do
    unless roots.contains n do throwError "Missing final root: {n}"
  for n in #[
      `Poincare4D.H1.Handle.I5C.frontierPi1FGLeaf_holds,
      `Poincare4D.H1.Handle.I5C.transverseDiskApproximationLeaf_holds,
      `Poincare4D.H1.Handle.I5C.innermostDiskPeelingLeaf_holds,
      `Poincare4D.H1.Handle.I5C.interiorTwoHandlePi1Leaf_holds,
      `Poincare4D.H1.Handle.I5C.interiorTwoHandleInv123Leaf_holds,
      `Poincare4D.H1.Handle.I5C.interiorTwoHandleInv4Leaf_holds,
      `Poincare4D.H1.Handle.I5C.i5GeometryW_holds] do
    if (env.find? n).isSome then throwError "Unexpected claimed open leaf: {n}"
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let axs ← Lean.collectAxioms root
    for ax in axs do
      unless allowed.contains ax do throwError "Nonstandard closure axiom in {root}: {ax}"
      axioms := axioms.insert ax
  liftIO <| IO.println s!"ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "I5C_ALL_OWNED_SAFE_STD3_CLOSURE_AND_OPEN_BOUNDARY PASS"

end Poincare4D.H1.Handle.I5C.Audit
