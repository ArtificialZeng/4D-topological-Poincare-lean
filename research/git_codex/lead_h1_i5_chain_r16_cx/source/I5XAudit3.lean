import I5XSublevelProvider
import I5XSublevelSurface
import I5XCarrierRecognition
import I5XContourExample
import I5XBoundaryWitness
import I5XRelativeScalarSard
import H1I2Status
import Lean

set_option autoImplicit false

open Set Topology TopologicalSpace Metric Function
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X.Audit3

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open DifferentialGeometry.Topology.Handle

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let elaborateType (stx : TSyntax `term) : TermElabM Expr := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type: {stx}"
      return expected
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← elaborateType stx
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do
        throwError "Exact type mismatch: {n}\nActual: {info.type}\nExpected: {expected}"
    let checkDef (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← elaborateType stx
      unless ← Meta.isDefEq (mkConst n) expected do
        throwError "Exact definition mismatch: {n}\nExpected: {expected}"
    checkDef ``contourLevel (← `(fun g : Disk 2 → ℝ => ball 0 1 ∩ g ⁻¹' {0}))
    checkDef ``innermostContourLeaf (← `(
      ∀ (g : Disk 2 → ℝ), ContDiff ℝ ∞ g → IsCompact (contourLevel g) →
        (contourLevel g).Nonempty → (∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0) →
        ∃ e : Disk 2 → Disk 2, ContDiff ℝ ∞ e ∧
          InjOn e (closedBall 0 1) ∧
          (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ e z)) ∧
          e '' closedBall 0 1 ⊆ ball 0 1 ∧
          e '' sphere 0 1 ⊆ contourLevel g ∧ Disjoint (e '' ball 0 1) (contourLevel g)))
    checkDef ``regularSublevelDiskCarrierLeaf (← `(
      ∀ (f : Disk 2 → ℝ), ContDiff ℝ ∞ f → IsCompact {x | f x ≤ 1/2} →
        (∀ x, f x = 0 → fderiv ℝ f x ≠ 0) →
        ∀ F : Disk 2 ≃ₜ Disk 2,
          {x | f x ≤ 0} = F '' closedBall 0 1 → {x | f x = 0} = F '' sphere 0 1 →
          ∃ (r : ℝ) (e : Disk 2 → Disk 2), 1 < r ∧ ContDiffOn ℝ ∞ e (ball 0 r) ∧
            InjOn e (closedBall 0 1) ∧
            (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ e z)) ∧
            e '' sphere 0 1 ⊆ {x | f x = 0} ∧ e '' ball 0 1 ⊆ {x | f x < 0}))
    checkDef ``regularSublevelClosedCellLeaf (← `(
      ∀ (f : Disk 2 → ℝ), ContDiff ℝ ∞ f →
        ∀ d : ℝ, 0 < d → IsCompact {x | f x ≤ d} →
        ∀ Y : Disk 2 → Disk 2, ContDiff ℝ ∞ Y →
          (∀ x, f x ∈ Icc 0 d → 0 < fderiv ℝ f x (Y x)) →
          ∀ φ : ClosedCell 2 → Disk 2, Continuous φ → Injective φ →
            range φ = {x | f x ≤ 0} → range (φ ∘ cellBoundaryInclusion 2) = {x | f x = 0} →
            ∃ b : ClosedCell 2 → Disk 2, Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ b ∧
              range b = {x | f x ≤ 0} ∧ range (b ∘ cellBoundaryInclusion 2) = {x | f x = 0}))
    check ``paired_contour_input (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {B X : Set (W U)} {N : NeatFrontier U X}
        (D : I5C.TransverseInteriorDisk X N B),
        (I5C.interiorMeet X D).Nonempty →
        let g : Disk 2 → ℝ := fun z => N.ρ (D.map z) - N.c
        ContDiff ℝ ∞ g ∧ IsCompact (contourLevel g) ∧
          (contourLevel g).Nonempty ∧ (∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0)))
    check ``scalar_contour_as_regular_sublevel (← `(
      ∀ (g : Disk 2 → ℝ), ContDiff ℝ ∞ g → IsCompact (contourLevel g) →
        (contourLevel g).Nonempty → (∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0) →
          ∃ (F : Disk 2 ≃ₜ Disk 2) (f : Disk 2 → ℝ),
            ContDiff ℝ ∞ f ∧ IsCompact {x | f x ≤ 1 / 2} ∧
            (∀ x, f x = 0 → fderiv ℝ f x ≠ 0) ∧
            {x | f x ≤ 0} = F '' closedBall 0 1 ∧ {x | f x = 0} = F '' sphere 0 1 ∧
            F '' closedBall 0 1 ⊆ ball 0 1 ∧
            F '' sphere 0 1 ⊆ contourLevel g ∧ Disjoint (F '' ball 0 1) (contourLevel g)))
    check ``regular_sublevel_closedCell_input (← `(
      ∀ (f : Disk 2 → ℝ), ContDiff ℝ ∞ f → IsCompact {x | f x ≤ 1/2} →
        (∀ x, f x = 0 → fderiv ℝ f x ≠ 0) →
        ∀ F : Disk 2 ≃ₜ Disk 2,
          {x | f x ≤ 0} = F '' closedBall 0 1 → {x | f x = 0} = F '' sphere 0 1 →
          ∃ (d : ℝ) (Y : Disk 2 → Disk 2) (φ : ClosedCell 2 → Disk 2),
            0 < d ∧ IsCompact {x | f x ≤ d} ∧ ContDiff ℝ ∞ Y ∧
            (∀ x, f x ∈ Icc 0 d → 0 < fderiv ℝ f x (Y x)) ∧
            Continuous φ ∧ Injective φ ∧
            range φ = {x | f x ≤ 0} ∧ range (φ ∘ cellBoundaryInclusion 2) = {x | f x = 0}))
    check ``innermostContourLeaf_iff_regularSublevelDiskCarrier (← `(
      innermostContourLeaf ↔ regularSublevelDiskCarrierLeaf))
    check ``regularSublevelDiskCarrierLeaf_of_regularSublevelClosedCell (← `(
      regularSublevelClosedCellLeaf → regularSublevelDiskCarrierLeaf))
    check ``innermostSubdiskLeaf_of_innermostContour (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        innermostContourLeaf → I5C.InnermostSubdiskLeaf U))
    check ``rankCostAtLeastTwo_of_innermostContour (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        innermostContourLeaf → rankedTradeCostAtLeastTwoTarget U))
    check ``innermostContourLeaf_of_regularSublevelDiskCarrier (← `(
      regularSublevelDiskCarrierLeaf → innermostContourLeaf))
    check ``regularSublevelDiskCarrierLeaf_of_smoothPlaneSchoenflies (← `(
      smoothPlaneSchoenfliesLeaf → regularSublevelDiskCarrierLeaf))
    check ``i5GeometryW_of_disk_approximation_and_innermostContour (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        I5C.TransverseDiskApproximationLeaf U → innermostContourLeaf →
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    check ``i5GeometryW_of_disk_approximation_and_regularSublevelDiskCarrier (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        I5C.TransverseDiskApproximationLeaf U → regularSublevelDiskCarrierLeaf →
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
    check ``i5GeometryW_of_disk_approximation_and_regularSublevelClosedCell (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        I5C.TransverseDiskApproximationLeaf U → regularSublevelClosedCellLeaf →
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
  liftIO <| IO.println "I5X_AUDIT3_TYPES PASS"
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
  let roots := owned ++ #[``i5GeometryW, ``handleNeatTargetR2_holds,
    ``H1I2.improveTargets_of_geometry, ``I5C.DiskAttachment.pi1_surjective,
    ``I5C.interiorMeetComps_finite, ``I4C.integralTripleShortComplex_shortExact,
    ``I4C.i4SubtractionExcision_holds, ``Schoenflies.jordan_curve_theorem]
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
  liftIO <| IO.println s!"I5X_AUDIT3_CLOSURE PASS: {modules.size} modules, {roots.size} roots, {seen.size} constants, axioms {axioms.toArray}"

end Poincare4D.H1.Handle.I5X.Audit3
