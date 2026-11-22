import I5XAudit5
import I5XCollarGermApproximation
import I5XCollarAnchoredDisk
import I5XCollarLocalAvoidance
import I5XCollarPeriodicSlice

set_option autoImplicit false

open Set Metric Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap

namespace Poincare4D.H1.Handle.I5X.Audit5Germ

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let read (stx : TSyntax `term) : TermElabM Expr := do
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then throwError "Unresolved germ audit type: {stx}"
      return e
    let expected ← read (← `(
      fun {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] (U : Opens P) =>
      ∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)), IsOpen B →
        ∀ (k : ℕ) (f : Fin k → C(CollarCircle,frontier X)),
          I5C.GeneratesPi1Normal (fun i => f i (collarTurn 0)) (fun i => readCollarLoop (f i)) →
          (∀ i q, (f i q).val ∈ B ∩ interiorStratum U) →
          (∀ i, ∃ F : (ambientCollarLoop (f i)).Homotopy (Path.refl (f i (collarTurn 0)).val),
            ∀ z, F z ∈ B ∩ interiorStratum U) →
          ∃ A : Fin k → I5RegularCircleGerm X B,
            Pairwise (fun i j => Disjoint ((A i).read '' sphere 0 1) ((A j).read '' sphere 0 1)) ∧
            ∀ i, ∃ H : (f i).Homotopy (A i).frontierRead, ∀ z, (H z).val ∈ B))
    let actual ← read (← `(
      fun {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] (U : Opens P) => I5InteriorCircleGermApproximationLeaf U))
    unless ← Meta.withTransparency .all (Meta.isDefEq actual expected) do
      throwError "The circle germ premise changed"
    let target ← read (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        DGP.DiskGeneralPosition U → I5InteriorCircleGermApproximationLeaf U →
          improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    let witness ← read (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        let S := H1F.anchoredOriginalRealization R
        let X := originalTail S 4
        let N := originalNeat S 4
        ∃ (b : ℕ) (_ : 4 ≤ b) (C : I5MarkedRegularCircle X (band S 0 b))
          (Q : DGP.AdmittedDisk N (band S 0 b) (band S 0 b ∩ interiorStratum U) (Disk 2)),
          EqOn Q.seed C.circle.map (sphere 0 1) ∧
          ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ Q.seed {z | Q.r < ‖z‖} ∧
          ∀ z ∈ sphere (0 : Disk 2) 1, fderiv ℝ (N.ρ ∘ Q.seed) z z ≠ 0))
    unless ← Meta.isDefEq (← getConstInfo ``anchored_i5_radial_disk_witness).type witness do
      throwError "The actual anchored radial disk witness changed"
    let info ← getConstInfo ``i5GeometryW_of_diskGeneralPosition_and_circleGerms
    unless ← Meta.isDefEq info.type target do
      throwError "The final germ reduction changed"
  liftIO <| IO.println "I5X_AUDIT5_GERM_TYPES PASS"
  let env ← getEnv
  let mut pending := [``i5GeometryW_of_diskGeneralPosition_and_circleGerms,
    ``anchored_i5_interiorCircle_actual_input, ``anchored_i5_radial_disk_witness,
    ``i5InteriorCircleGermApproximation_iff_marked,
    ``small_level_translation_avoids_coincident_segments,
    ``anchored_i5_embedded_periodic_slice]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut reached : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    unless reached.contains n do
      let some ci := env.find? n | throwError "Unknown constant in germ proof closure: {n}"
      if n == `sorryAx then throwError "Placeholder in germ proof closure: {n}"
      reached := reached.insert n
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
        unless allowed.contains n do throwError "Nonstandard axiom in germ proof closure: {n}"
        axioms := axioms.insert n
      | _ => pure ()
  for n in #[``marked_circle_of_null_germ, ``DGP.smooth_disk_by_finite_charts,
      ``DGP.transverseDiskApproximationLeaf_of_diskGeneralPosition,
      ``DifferentialGeometry.Topology.PlanarJordan.smooth_schoenflies] do
    unless reached.contains n do throwError "Expected germ dependency missing from closure: {n}"
  liftIO <| IO.println s!"I5X_AUDIT5_GERM_CLOSURE PASS: {reached.size} constants, axioms {axioms.toArray}"

end Poincare4D.H1.Handle.I5X.Audit5Germ
