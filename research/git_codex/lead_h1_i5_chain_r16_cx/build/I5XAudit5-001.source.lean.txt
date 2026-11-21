import I5XCollarExports
import I5XCollarRoundWitness
import Lean

set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap

namespace Poincare4D.H1.Handle.I5X.Audit5

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let elaborateExpected (stx : TSyntax `term) : TermElabM Expr := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved audit type: {stx}"
      return expected
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← elaborateExpected stx
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do
        throwError "Exact type mismatch for {n}\nActual: {info.type}\nExpected: {expected}"
    let frozen ← elaborateExpected (← `(
      fun {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] (U : Opens P) =>
      ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
        ∀ (B : Set (W U)), IsOpen B →
          ∀ (k : ℕ) (base : Fin k → frontier X) (loop : ∀ i, Path (base i) (base i)),
            I5C.GeneratesPi1Normal base loop →
            (∀ i, ∃ F : ((loop i).map continuous_subtype_val).Homotopy (Path.refl (base i).val),
              ∀ z, F z ∈ B) →
            Nonempty (DGP.I5CollaredGenerators N B k)))
    let actualFrozen ← elaborateExpected (← `(
      fun {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] (U : Opens P) => DGP.I5GeneratorCollarLeaf U))
    unless ← Meta.withTransparency .all (Meta.isDefEq actualFrozen frozen) do
      throwError "The frozen I5 collar proposition changed"
    let residual ← elaborateExpected (← `(
      fun {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] (U : Opens P) =>
      ∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)), IsOpen B →
        ∀ (k : ℕ) (f : Fin k → C(CollarCircle,frontier X)),
          I5C.GeneratesPi1Normal (fun i => f i (collarTurn 0)) (fun i => readCollarLoop (f i)) →
          (∀ i q, (f i q).val ∈ B ∩ interiorStratum U) →
          (∀ i, ∃ F : (ambientCollarLoop (f i)).Homotopy (Path.refl (f i (collarTurn 0)).val),
            ∀ z, F z ∈ B ∩ interiorStratum U) →
          ∃ C : Fin k → I5MarkedRegularCircle X B,
            Pairwise (fun i j => Disjoint ((C i).circle.map '' sphere 0 1)
              ((C j).circle.map '' sphere 0 1)) ∧
            ∀ i, ∃ H : (f i).Homotopy (C i).frontierRead, ∀ z, (H z).val ∈ B))
    let actualResidual ← elaborateExpected (← `(
      fun {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] (U : Opens P) => I5InteriorMarkedCircleApproximationLeaf U))
    unless ← Meta.withTransparency .all (Meta.isDefEq actualResidual residual) do
      throwError "The residual circle approximation proposition changed"
    check ``i5GeneratorCollarLeaf_of_interiorMarkedCircleApproximation (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        I5InteriorMarkedCircleApproximationLeaf U → DGP.I5GeneratorCollarLeaf U))
    check ``transverseDiskApproximationLeaf_of_diskGeneralPosition' (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        DGP.DiskGeneralPosition U → I5InteriorMarkedCircleApproximationLeaf U →
          I5C.TransverseDiskApproximationLeaf U))
    check ``i5GeometryW_of_diskGeneralPosition (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        DGP.DiskGeneralPosition U → I5InteriorMarkedCircleApproximationLeaf U →
          improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    check ``i5CollaredGenerators_round_by_assembly
      (← `(Nonempty (DGP.I5CollaredGenerators boundaryWitnessNeat univ 1)))
    check ``i5CollaredGenerators_round_witness
      (← `(Nonempty (DGP.I5CollaredGenerators boundaryWitnessNeat univ 1)))
    check ``anchored_i5_interiorCircle_actual_input (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        let S := H1F.anchoredOriginalRealization R
        let X := originalTail S 4
        ∃ b k : ℕ, 4 ≤ b ∧ 0 < k ∧ IsOpen (band S 0 b) ∧
          ∃ f : Fin k → C(CollarCircle,frontier X),
            I5C.GeneratesPi1Normal (fun i => f i (collarTurn 0)) (fun i => readCollarLoop (f i)) ∧
            (∀ i q, (f i q).val ∈ band S 0 b ∩ interiorStratum U) ∧
            ∀ i, ∃ F : (ambientCollarLoop (f i)).Homotopy (Path.refl (f i (collarTurn 0)).val),
              ∀ z, F z ∈ band S 0 b ∩ interiorStratum U))
  liftIO <| IO.println "I5X_AUDIT5_TYPES PASS"

  let env ← getEnv
  let modules := env.header.moduleNames.filter (fun n => n.toString.startsWith "I5XCollar")
  let mut roots := #[``i5GeometryW_of_diskGeneralPosition, ``anchored_i5_interiorCircle_actual_input]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Absent collar module: {m}"
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | throwError "Unknown collar declaration: {m}.{n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden collar declaration: {m}.{n}"
      roots := roots.push n

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut reached : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots.toList
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless reached.contains name do
      let some ci := env.find? name | throwError "Unknown constant in closure: {name}"
      if name == `sorryAx then throwError "Placeholder in closure: {name}"
      reached := reached.insert name
      pending := ci.type.getUsedConstants.toList ++ pending
      if let some value := ci.value? (allowOpaque := true) then
        pending := value.getUsedConstants.toList ++ pending
      match ci with
      | .inductInfo info => pending := info.all ++ info.ctors ++ pending
      | .ctorInfo info => pending := info.induct :: pending
      | .recInfo info =>
        pending := info.all ++ pending
        for rule in info.rules do
          pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
      | .axiomInfo _ =>
        unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
        axioms := axioms.insert name
      | _ => pure ()
  for n in #[``DGP.transverseDiskApproximationLeaf_of_diskGeneralPosition,
      ``marked_circle_seed_with_radial, ``H1F.anchoredOriginalRealization,
      ``DifferentialGeometry.Topology.PlanarJordan.smooth_schoenflies] do
    unless reached.contains n do throwError "Expected dependency missing from closure: {n}"
  liftIO <| IO.println s!"I5X_AUDIT5_CLOSURE PASS: {modules.size} modules, {roots.size} roots, {reached.size} constants, axioms {axioms.toArray}"

end Poincare4D.H1.Handle.I5X.Audit5
