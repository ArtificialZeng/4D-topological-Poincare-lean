import A2XSmooth
import H2FFrameR2
import Lean

set_option autoImplicit false

open Set Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

namespace Poincare4D.A2X

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H2F
open DifferentialGeometry.Topology

local instance : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

local notation "I₅" => ModelWithCorners.prod (𝓘(ℝ, Euclidean4)) (𝓡∂ 1)

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (type : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm type none
      unless ← Meta.isDefEq (← getConstInfo n).type expected do
        throwError "Exact type mismatch for {n}"
    check `Poincare4D.A2X.boundaryCollar (← `(∀ {P : Type} [TopologicalSpace P] (U : Opens P),
      BoundaryCollar U))
    check `Poincare4D.A2X.boundaryCollar_nonempty (← `(∀ {P : Type} [TopologicalSpace P] (U : Opens P),
      Nonempty (BoundaryCollar U)))
    check `Poincare4D.A2X.bottomStrip_smooth (← `(∀ {P : Type} [TopologicalSpace P]
      [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] (U : Opens P),
      ContMDiff I₅ I₅ ∞ (bottomStrip U)))
    check `Poincare4D.A2X.topStrip_smooth (← `(∀ {P : Type} [TopologicalSpace P]
      [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] (U : Opens P),
      ContMDiff I₅ I₅ ∞ (topStrip U)))
    check `Poincare4D.A2X.boundaryCollar_smooth (← `(∀ {P : Type} [TopologicalSpace P]
      [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] (U : Opens P),
      ContMDiff I₅ I₅ ∞ ((boundaryCollar U).map : (P ⊕ U) × WidthTwo → W U)))
    check `Poincare4D.A2X.bottomStrip_split (← `(∀ {P : Type} [TopologicalSpace P]
      [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] (U : Opens P)
      (z : P × WidthTwo), IsDiffImmersionAt I₅ I₅ (bottomStrip U) z))
    check `Poincare4D.A2X.topStrip_split (← `(∀ {P : Type} [TopologicalSpace P]
      [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] (U : Opens P)
      (z : U × WidthTwo), IsDiffImmersionAt I₅ I₅ (topStrip U) z))
    discard <| Term.elabTerm (← `(fun {P : Type} [TopologicalSpace P] [T2Space P]
        [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
        {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O}
        (L : Layout w) =>
      (SlabLayout.mk (boundaryCollar U) :
        (ℕ → SlabPair (boundaryCollar U)) →
        (ℕ → SlabPair (boundaryCollar U)) → SlabLayout L))) none
    discard <| Term.elabTerm (← `(fun {P : Type} [TopologicalSpace P] [T2Space P]
        [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
        {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O}
        (L : Layout w) (Yslabs Qslabs : ℕ → SlabPair (boundaryCollar U)) (i : ℕ)
        (E : SlabPushR2 (show SlabLayout L from
          SlabLayout.mk (boundaryCollar U) Yslabs Qslabs) i) =>
      (E.fixed : ∀ (t : unitInterval) (x : w.whole i),
        x.val ∉ range (boundaryCollar U).map → E.push (t,x) = x.val))) none
  let env := (← getEnv).setExporting false
  let origin (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing constant {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Unexpected origin for {n}"
  origin `Poincare4D.H2R5.BoundaryCollar `H2R5TargetR21
  origin `Poincare4D.H2R5.CarvedSlab `H2R5TargetR21
  origin `Poincare4D.H2F.SlabLayout `H2FData
  origin `Poincare4D.H2F.SlabPushR2 `H2FCollarsR2
  origin `Poincare4D.H2F.A2TargetR2 `H2FStatementsR2
  origin `Poincare4D.H2F.h2Target_of_leaves_R2 `H2FFrameR2
  origin `Poincare4D.A2X.boundaryCollar `A2XCollar
  origin `Poincare4D.A2X.bottomStrip_smooth `A2XSmooth
  origin `Poincare4D.A2X.topStrip_smooth `A2XSmooth
  origin `Poincare4D.A2X.boundaryCollar_smooth `A2XSmooth
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in #[`A2XCollar, `A2XSmooth] do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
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
  logInfo m!"A2X AUDIT PASS, exact frozen type and SlabLayout input checked, {owned.size} owned declarations, {seen.size} resolved constants, axioms {axioms}"

end Poincare4D.A2X
