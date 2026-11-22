import I5XPlanarSmoothing
import I5XBoundaryWitness
import I5XRelativeScalarSard
import H1I2Status
import Lean

set_option autoImplicit false

open Set Topology TopologicalSpace Metric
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
    check ``twoDiskAdjunctionTarget_holds (← `(twoDiskAdjunctionTarget))
    check ``threeDiskAdjunctionTarget_holds (← `(threeDiskAdjunctionTarget))
    check ``relativeTripleVanishingTarget_holds (← `(relativeTripleVanishingTarget))
    check ``tradeTraceLowHomologyTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}, tradeTraceLowHomologyTarget U))
    check ``rankCostAtLeastTwo_of_paired_subdisk
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}, I5C.InnermostSubdiskLeaf U → rankedTradeCostAtLeastTwoTarget U))
    check ``interiorInitialDiskFamilyTarget_of_marked_circles
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        markedFrontierEmbeddedCirclesLeaf U → I5C.SmoothEmbeddedDisksLeaf U →
        I5C.DisjointInteriorTransversalityLeaf U → interiorInitialDiskFamilyTarget U))
    check ``i5GeometryW_of_disk_trade_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        interiorInitialDiskFamilyTarget U → rankedTradeCostAtLeastTwoTarget U →
        twoDiskAdjunctionTarget → threeDiskAdjunctionTarget → relativeTripleVanishingTarget →
        tradeExcisionTarget U → tradeTraceLowHomologyTarget U →
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    check ``i5GeometryW_of_initial_disks_and_innermost_subdisk
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        interiorInitialDiskFamilyTarget U → I5C.InnermostSubdiskLeaf U →
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    check ``i5GeometryW_of_marked_continuation_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        markedFrontierEmbeddedCirclesLeaf U → I5C.SmoothEmbeddedDisksLeaf U →
        I5C.DisjointInteriorTransversalityLeaf U → I5C.InnermostSubdiskLeaf U →
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    check ``smoothPlaneSchoenfliesLeaf
      (← `(Prop))
    check ``innermostSubdiskLeaf_of_smoothPlaneSchoenflies
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        smoothPlaneSchoenfliesLeaf → I5C.InnermostSubdiskLeaf U))
    check ``rankCostAtLeastTwo_of_smoothPlaneSchoenflies
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        smoothPlaneSchoenfliesLeaf → rankedTradeCostAtLeastTwoTarget U))
    check ``disjointInteriorTransversalityLeaf_of_single
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        I5C.InteriorTransversalityLeaf U → I5C.DisjointInteriorTransversalityLeaf U))
    check ``i5GeometryW_of_paired_disk_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        I5C.TransverseDiskApproximationLeaf U → I5C.InnermostSubdiskLeaf U →
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    check ``i5GeometryW_of_disk_approximation_and_smoothPlaneSchoenflies
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        I5C.TransverseDiskApproximationLeaf U → smoothPlaneSchoenfliesLeaf →
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    check ``not_smoothEmbeddedDisksLeaf_on_standard_cylinder
      (← `(¬ I5C.SmoothEmbeddedDisksLeaf witnessU))
    check ``tradeExcision_of_compact_frontiers
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (n : ℕ)
        {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
        (M : TradeMove B X N mode) (Res : M.Result)
        (hX : IsCompact (frontier X)) (hY : IsCompact (frontier Res.tail)),
        let S := paritySection n X
        let T := trace mode X Res.tail
        match mode with
        | .attach => Nonempty (CategoryTheory.Iso (relH 2 X (frontier X ∪ S)) (relH 2 Res.tail (T ∪ S)))
        | .subtract => Nonempty (CategoryTheory.Iso (relH 2 Res.tail (frontier Res.tail ∪ S)) (relH 2 X (T ∪ S)))))
    let hSmooth ← Term.elabTerm (← `(∀ (γ : AddCircle (1 : ℝ) → Disk 2),
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Disk 2) ∞ γ →
      ∃ Φ : Disk 2 ≃ₘ[ℝ] Disk 2, Φ '' sphere 0 1 = range γ)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    unless ← Meta.isDefEq (mkConst ``smoothPlaneSchoenfliesLeaf) (← instantiateMVars hSmooth) do
      throwError "Frozen planar boundary-image proposition changed"
  liftIO <| IO.println "I5X_AUDIT2_TYPES PASS"
  let env ← getEnv
  let modules := env.header.moduleNames.filter (fun m => m.toString.startsWith "I5X")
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
  let roots := owned ++ #[``i5GeometryW, ``handleNeatTargetR2_holds, ``H1I2.improveTargets_of_geometry,
    ``I5C.DiskAttachment.pi1_surjective, ``I5C.interiorMeetComps_finite,
    ``I4C.integralTripleShortComplex_shortExact, ``I4C.i4SubtractionExcision_holds]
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
  liftIO <| IO.println s!"I5X_AUDIT2_CLOSURE PASS: {roots.size} roots, {seen.size} constants, axioms {axioms.toArray}"


end Poincare4D.H1.Handle.I5X.Audit
