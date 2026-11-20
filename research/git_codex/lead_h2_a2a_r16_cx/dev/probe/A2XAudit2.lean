import A2XActual
import Lean

noncomputable section

set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.A2X

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H2F
open DifferentialGeometry.Topology

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

section CollarIdentity
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O}

example (h : E1SelectionR2 w) :
    (actualSlabLayout h (a2Layout h)).collar = boundaryCollar U := rfl

example (h : E1SelectionR2 w) (i : ℕ) :
    SlabPushR2 (actualSlabLayout h (a2Layout h)) i :=
  actualSlabPush h (a2Layout h) i

end CollarIdentity

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (type : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm type none
      unless ← Meta.isDefEq (← getConstInfo n).type expected do
        throwError "Exact type mismatch for {n}"
    check `Poincare4D.A2X.actualSlabPush (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        {O : AnchoredOutput seed} {w : Windows O} (h : E1SelectionR2 w) (L : Layout w) (i : ℕ),
        SlabPushR2 (actualSlabLayout h L) i))
    check `Poincare4D.A2X.actualA2_holds (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        {O : AnchoredOutput seed} {w : Windows O} (h : E1SelectionR2 w),
        A2TargetR2 (a2Layout h) (actualSlabLayout h (a2Layout h))
          (actualSlabPush h (a2Layout h))))
    check `Poincare4D.A2X.actualA2_at (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed),
        ∃ w : Windows O, E1SelectionR2 w ∧ H6ConsecutiveWindows w ∧
          ∃ (L : Layout w) (S : SlabLayout L) (E : ∀ i, SlabPushR2 S i),
            S.collar = boundaryCollar U ∧ A2TargetR2 L S E))
  let env := (← getEnv).setExporting false
  let origin (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? n | throwError "Missing constant {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Unexpected origin for {n}"
  origin `Poincare4D.H2R5.BoundaryCollar `H2R5TargetR21
  origin `Poincare4D.H2R5.CarvedSlab `H2R5TargetR21
  origin `Poincare4D.H2F.SlabLayout `H2FData
  origin `Poincare4D.H2F.SlabPushR2 `H2FCollarsR2
  origin `Poincare4D.H2F.A2TargetR2 `H2FStatementsR2
  origin `Poincare4D.H2F.e1R2_arithmetic_exists `H2FSanityR2
  origin `Poincare4D.A2X.boundaryCollar `A2XCollar
  origin `Poincare4D.A2X.actualSlabPush `A2XLayout
  origin `Poincare4D.A2X.actualA2_holds `A2XActual
  origin `Poincare4D.A2X.actualA2_at `A2XActual
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`A2XPush, `A2XSlabs, `A2XSide, `A2XPatches, `A2XWindowPatches,
    `A2XBand, `A2XFitted, `A2XLayout, `A2XActual]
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
  logInfo m!"A2X AUDIT 2 PASS, exact frozen A2 types and accepted collar, {owned.size} owned declarations, {seen.size} resolved constants, axioms {axioms}"

end Poincare4D.A2X
