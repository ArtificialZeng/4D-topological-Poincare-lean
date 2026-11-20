import B1XResidual
import Lean

noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B1X

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H2F
open DifferentialGeometry.Topology A2X B2S

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (t : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm t none
      unless ← Meta.isDefEq (← getConstInfo n).type expected do
        throwError "Exact type mismatch for {n}"
    check `Poincare4D.B1X.raw_Y_groups (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        {O : AnchoredOutput seed} {w : Windows O} (h : E1SelectionR2 w) (i : ℕ)
        (y : w.Y i), Subsingleton (FundamentalGroup (w.Y i) y)))
    check `Poincare4D.B1X.exposed_Y_frontier (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        {O : AnchoredOutput seed} {w : Windows O} (h : E1SelectionR2 w) (i : ℕ),
        (frontier ((a2Layout h).Yplus i).carrier \ ((a2Layout h).Yplus i).boundary).Nonempty))
    check `Poincare4D.B1X.actual_upper_escapes_slab_region (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        {O : AnchoredOutput seed} {w : Windows O} (h : E1SelectionR2 w) (i : ℕ),
        ¬ range (actualUpperPushed h i) ⊆ (actualUpperSlabRet h i).region))
    check `Poincare4D.B1X.actual_face_maps_iff_minimal (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        {O : AnchoredOutput seed} {w : Windows O} (h : E1SelectionR2 w) (i : ℕ),
      Nonempty (SlabFaceMapsR2 (actualSlabPush h (a2Layout h) i)) ↔
        (∃ R : CornerRetractionR2 ((a2Layout h).Yplus i) ((a2Layout h).Yplus i).lower
          ((a2Layout h).Yplus i).lower_in, R.region = actualLowerRegion h i) ∧
        (∃ R : CornerRetractionR2 ((a2Layout h).Yplus i) ((a2Layout h).Yplus i).upper
          ((a2Layout h).Yplus i).upper_in, R.region = actualUpperRegion h i)))
    check `Poincare4D.B1X.actual_B1_exists_iff (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        {O : AnchoredOutput seed} {w : Windows O} (h : E1SelectionR2 w),
        (∃ I : ∀ i, SlabFaceMapsR2 (actualSlabPush h (a2Layout h) i),
          B1TargetR2 (a2Layout h) I) ↔
          (∀ i, Nonempty (SlabFaceMapsR2 (actualSlabPush h (a2Layout h) i))) ∧
          (∀ i, Pi1Data ((a2Layout h).Yplus i) ∧ Pi1Data ((a2Layout h).Qplus i))))
  let env := (← getEnv).setExporting false
  let origin (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? n | throwError "Missing constant {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Unexpected origin for {n}"
  origin `Poincare4D.H2F.B1TargetR2 `H2FStatementsR2
  origin `Poincare4D.H2F.CornerRetractionR2 `H2FCollarsR2
  origin `Poincare4D.H2F.SlabFaceMapsR2 `H2FCollarsR2
  origin `Poincare4D.B2S.Pi1Data `B2SData
  origin `Poincare4D.A2X.actualA2_at `A2XActual
  origin `Poincare4D.A2X.a2Layout `A2XLayout
  origin `Poincare4D.B1X.actualA2_no_A3 `B1XMarks
  origin `Poincare4D.B1X.OnActualSlabs.lower `B1XCorner
  origin `Poincare4D.B1X.OnActualSlabs.upper `B1XCorner
  origin `Poincare4D.B1X.raw_Y_groups `B1XRawGroups
  origin `Poincare4D.B1X.actual_B1_exists_iff `B1XResidual
  origin `DifferentialGeometry.Topology.VanKampen.seifertVanKampen
    `DifferentialGeometry.Topology.VanKampen.FullGroupoid
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`B1XMarks, `B1XGroups, `B1XCorner, `B1XLevel, `B1XVanKampen,
    `B1XCutBands, `B1XCoverComponents, `B1XThicken, `B1XRawGroups, `B1XFaceDomains, `B1XResidual]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Missing owned declarations for {m}"
    owned := owned ++ names
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
  let mut todo := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Unknown dependency {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard axiom {n}"
      axioms := axioms.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless seen.contains c do todo := todo.push c
  logInfo m!"B1X AUDIT PASS, exact actual marks, raw group clause, and frozen reductions, {owned.size} owned declarations, {seen.size} resolved constants, axioms {axioms}"

end Poincare4D.B1X
