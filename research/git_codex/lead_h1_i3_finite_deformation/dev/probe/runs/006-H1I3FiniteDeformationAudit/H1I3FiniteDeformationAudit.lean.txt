import H1I3FiniteDeformation
import Lean

open Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.Section10Skeleton
  Poincare4D.OriginalCountableMorseDecomposition Poincare4D.H1.Handle
open DifferentialGeometry.Topology

example :
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
      (R : OriginalRealization U) (m h : ℕ) {ι : Type*} [Finite ι]
      (s : ι → Side) (p q : ι → W U) (γ : ∀ i, Path (p i) (q i)),
      (∀ i, p i ∈ sideSet U (s i)) →
      (∀ i, q i ∈ sideSet U (s i)) →
      (∀ i t, R.inputs.level (m + 1) < R.function (γ i t)) →
      ∃ b : ℕ, h ≤ b ∧
        ∃ δ : ∀ i, Path (p i) (q i), ∃ Δ : ∀ i, (γ i).Homotopy (δ i),
          (∀ i t, δ i t ∈ sideSet U (s i)) ∧
          (∀ i z, Δ i z ∈ H1.band R m b) ∧
          (∀ i z, Δ i z = match s i with
            | .bottom => R.bottom_deformation (z.1, γ i z.2)
            | .top => R.top_deformation (z.1, γ i z.2)) :=
  @finite_original_side_homotopies_in_band

#print axioms Poincare4D.H1.Handle.finite_original_side_homotopies_in_band

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owner := `H1I3FiniteDeformation
  let target := `Poincare4D.H1.Handle.finite_original_side_homotopies_in_band
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some idx := env.getModuleIdx? owner
    | throwError "Missing proof module {owner}"
  let data := env.header.moduleData[idx.toNat]!
  unless data.constNames.contains target do
    throwError "The exact target was not found in the proof module"
  for info in data.constants do
    let name := info.name
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Nonstandard axioms for {name}: {axioms}"
    if info.isAxiom || info.isUnsafe || info.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Disallowed declaration: {name}"
    logInfo m!"Audited {name}: {axioms}"
  logInfo m!"Audited {data.constants.size} declarations from {owner}"
