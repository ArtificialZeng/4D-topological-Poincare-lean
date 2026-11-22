import I5XCircleActual6
import Lean

set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X.Audit6

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let expect (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then throwError "Unresolved type for {n}"
      let ci ← getConstInfo n
      unless ← Meta.withTransparency .all (Meta.isDefEq ci.type e) do
        throwError "Exact type mismatch for {n}: {ci.type} versus {e}"
    expect ``i5InteriorCircleGermApproximationLeaf_holds (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        I5InteriorCircleGermApproximationLeaf U))
    expect ``i5GeneratorCollarLeaf_holds (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, DGP.I5GeneratorCollarLeaf U))
    expect ``transverseDiskApproximationLeaf_holds (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, I5C.TransverseDiskApproximationLeaf U))
    expect ``i5GeometryW_holds (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    expect ``anchored_i5_collared_generator_family (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        let S := H1F.anchoredOriginalRealization R
        ∃ b k : ℕ, 4 ≤ b ∧ 0 < k ∧
          Nonempty (DGP.I5CollaredGenerators (originalNeat S 4) (band S 0 b) k)))
    expect ``anchored_i5_transverse_disk_family (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        let S := H1F.anchoredOriginalRealization R
        let X := originalTail S 4
        let N := originalNeat S 4
        ∃ b k : ℕ, 4 ≤ b ∧ 0 < k ∧
          ∃ D : Fin k → I5C.TransverseInteriorDisk X N (band S 0 b),
            Pairwise (fun i j => Disjoint (D i).disk (D j).disk) ∧
            I5C.GeneratesPi1Normal (fun i => (D i).boundaryBase) (fun i => (D i).boundaryLoop)))
    expect ``anchored_i5_two_constant_circle_germs (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        let S := H1F.anchoredOriginalRealization R
        let X := originalTail S 4
        ∃ (b : ℕ) (_ : 4 ≤ b) (p : frontier X)
          (A : Fin 2 → I5RegularCircleGerm X (band S 0 b)),
          p.val ∈ band S 0 b ∩ interiorStratum U ∧
          Pairwise (fun i j => Disjoint ((A i).read '' sphere 0 1) ((A j).read '' sphere 0 1)) ∧
          ∀ i, ∃ H : (ContinuousMap.const CollarCircle p).Homotopy (A i).frontierRead,
            ∀ z, (H z).val ∈ band S 0 b))
  liftIO <| IO.println "I5X_AUDIT6_TYPES PASS"

  let env ← getEnv
  let own := #[`I5XCircleWindows, `I5XCircleControl, `I5XCircleNearHomotopy, `I5XLevelNearHomotopy,
    `I5XPeriodicDescent, `I5XCircleRadialPhase, `I5XPeriodicGerm, `I5XSmoothCircleTrack,
    `I5XLevelTranslation, `I5XLevelCrossStep, `I5XLevelCrossAtlas, `I5XCircleAvoidTrack,
    `I5XCircleFamily, `I5XCircleClosure, `I5XCircleActual6]
  let mut roots := #[``i5GeometryW_holds, ``anchored_i5_two_constant_circle_germs,
    ``anchored_i5_collared_generator_family, ``anchored_i5_transverse_disk_family]
  for m in own do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing I5 module {m}"
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | throwError "Unknown declaration {n} from {m}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden declaration {n} from {m}"
      roots := roots.push n

  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots.toList
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    unless seen.contains n do
      let some ci := env.find? n | throwError "Unknown proof dependency {n}"
      if n == `sorryAx then throwError "Proof contains a placeholder"
      seen := seen.insert n
      pending := ci.type.getUsedConstants.toList ++ pending
      if let some value := ci.value? (allowOpaque := true) then
        pending := value.getUsedConstants.toList ++ pending
      match ci with
      | .inductInfo i => pending := i.all ++ i.ctors ++ pending
      | .ctorInfo i => pending := i.induct :: pending
      | .recInfo i =>
        pending := i.all ++ pending
        for rule in i.rules do
          pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      | _ => pure ()
  for n in #[``DGP.diskGeneralPosition_holds,``DGP.relative_disk_general_position_complex,
      ``DGP.smooth_disk_by_finite_charts,``DGP.embed_compact_region_by_finite_charts,
      ``DGP.compact_pairs_stay_disjoint,``DifferentialGeometry.Topology.PlanarJordan.smooth_schoenflies,
      ``frontier_circle_homotopy_control,``avoid_finite_periodic_level_curves] do
    unless seen.contains n do throwError "Expected dependency absent: {n}"
  liftIO <| IO.println s!"I5X_AUDIT6_CLOSURE PASS: {roots.size} roots, {seen.size} constants, {axioms.toArray}"

end Poincare4D.H1.Handle.I5X.Audit6
