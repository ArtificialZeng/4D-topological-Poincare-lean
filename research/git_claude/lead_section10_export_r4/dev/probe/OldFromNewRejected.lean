import S10R4ExportTarget
/-! EXPECTED FAILURE (archived). The revised export cannot be fed to the OLD consumer
field `BlueprintR3.Bexport`: the types differ and no coercion exists. -/
noncomputable section
open Poincare4D Poincare4D.Section10Skeleton Poincare4D.Section10SkeletonR3 Poincare4D.S10R4
open TopologicalSpace OriginalCountableMorseDecomposition
open scoped Manifold ContDiff
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {E : Section10SkeletonR2.ImprovedEndsR2 R}

example (B : BlueprintR4 E) : BlueprintR3 E where
  raw := B.raw
  Bexport := B.Bexport4
  Xexport := B.Xexport4
  selectedIndex := B.selectedIndex
  selected_strict := B.selected_strict
  index_eq := B.index_eq
