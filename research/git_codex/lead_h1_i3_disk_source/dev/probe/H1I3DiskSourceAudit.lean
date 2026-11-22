import H1I3DiskSource
import Lean

open Set Function Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff
open Poincare4D Poincare4D.Section10Skeleton Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.H1.Handle Poincare4D.H1.Handle.I3DiskSource
open DifferentialGeometry.Topology

example :
    Continuous (diskQuotient : unitInterval × unitInterval → ↥(Metric.closedBall (0 : ℂ) 1)) ∧
    Surjective diskQuotient ∧ IsQuotientMap diskQuotient :=
  ⟨diskQuotient.continuous, diskQuotient_surjective, diskQuotient_isQuotientMap⟩

example (z : unitInterval × unitInterval) :
    (diskQuotient z : ℂ) =
      ⟨2 * (z.2 : ℝ) - 1, (2 * (z.1 : ℝ) - 1) * Real.sqrt (1 - (2 * (z.2 : ℝ) - 1) ^ 2)⟩ :=
  diskQuotient_coe z

example :
    ∀ z z' : unitInterval × unitInterval,
      diskQuotient z = diskQuotient z' ↔
        z.2 = z'.2 ∧ (z.1 = z'.1 ∨ z.2 = 0 ∨ z.2 = 1) :=
  diskQuotient_eq_iff

example (t : unitInterval) :
    lowerSemicircle t = diskQuotient (0, t) ∧ upperSemicircle t = diskQuotient (1, t) :=
  ⟨rfl, rfl⟩

example :
    range lowerSemicircle = {w : ↥(Metric.closedBall (0 : ℂ) 1) | ‖(w : ℂ)‖ = 1 ∧ (w : ℂ).im ≤ 0} ∧
    range upperSemicircle = {w : ↥(Metric.closedBall (0 : ℂ) 1) | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ (w : ℂ).im} :=
  ⟨range_lowerSemicircle, range_upperSemicircle⟩

example {X : Type*} [TopologicalSpace X] {p q : X} {γ δ : Path p q} (Δ : γ.Homotopy δ) :
    ∃ D : C(↥(Metric.closedBall (0 : ℂ) 1), X),
      (∀ z, D (diskQuotient z) = Δ z) ∧
      (∀ t, D (lowerSemicircle t) = γ t) ∧
      (∀ t, D (upperSemicircle t) = δ t) ∧
      range D = range Δ :=
  ⟨diskDescend Δ, diskDescend_apply Δ, diskDescend_lower Δ, diskDescend_upper Δ, range_diskDescend Δ⟩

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
          ∃ D : ι → C(↥(Metric.closedBall (0 : ℂ) 1), W U),
            (∀ i t, δ i t ∈ sideSet U (s i)) ∧
            (∀ i w, D i w ∈ H1.band R m b) ∧
            (∀ i z, D i (diskQuotient z) = Δ i z) ∧
            (∀ i z, Δ i z = match s i with
              | .bottom => R.bottom_deformation (z.1, γ i z.2)
              | .top => R.top_deformation (z.1, γ i z.2)) ∧
            (∀ i t, D i (lowerSemicircle t) = γ i t) ∧
            (∀ i t, D i (upperSemicircle t) = δ i t) ∧
            (∀ i, range (D i) = range (Δ i)) :=
  @finite_original_side_disks_in_band

#print axioms Poincare4D.H1.Handle.I3DiskSource.diskQuotient_isQuotientMap
#print axioms Poincare4D.H1.Handle.I3DiskSource.diskQuotient_eq_iff
#print axioms Poincare4D.H1.Handle.I3DiskSource.diskDescend_apply
#print axioms Poincare4D.H1.Handle.I3DiskSource.finite_original_side_disks_in_band

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owner := `H1I3DiskSource
  let target := `Poincare4D.H1.Handle.I3DiskSource.finite_original_side_disks_in_band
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
