# Actual topological universe lowering

Contributor Codex; exclusive scope universe_topological_reduction.

## CP1 — finite chart cover

For any `H : Type v`, `M : Type u` with their original topologies and `[ChartedSpace H M] [CompactSpace M]`, prove `Small.{v} M`. Proof: each actual chart source injects into H, compactness gives a finite cover by those chart sources, and a finite union of small types is small. No Hausdorff or second-countability premise is needed. The original H-model space itself is a nonvacuous resident when compact; for the eventual E4 model use a high-universe ULift of the actual standard sphere.

## CP2 — genuine original-model transfer

Reuse Mathlib `Shrink.homeomorph`, `Homeomorph.chartedSpace`, and homeomorphism→homotopy equivalence. Produce actual `Shrink.{0} M : Type` with its original transferred topology, E4 charted structure, compact/Hausdorff properties and transferred sphere homotopy equivalence.

## CP3 — exact original theorem lifting

With `Sphere4 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`, explicitly accept a function proving `∀ {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E4 N], (N ≃ₕ Sphere4) → Nonempty (N ≃ₜ Sphere4)` and derive that exact statement for `{M : Type u}`. This function is an honest unsolved theorem parameter, never a new axiom. No CompactSpace input may survive the final original statement.

The existing canonical `Poincare4D.compactSpace_of_homotopyEquiv_sphere4` is explicitly universe-polymorphic (`M : Type u`), so it can discharge compactness before lowering. Reuse it without importing the large W machinery.

No Morse realization structure is duplicated. No original Poincare proof is claimed merely from this conditional universality transfer. Actual official435 compilation and all-owned standard-three axiom checks required.
