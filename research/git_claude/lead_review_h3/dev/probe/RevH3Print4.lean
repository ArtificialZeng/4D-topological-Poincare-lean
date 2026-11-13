import H3Target
open Poincare4D
open Section10Skeleton
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
  {R : OriginalCountableMorseDecomposition.OriginalRealization U}
  {E : Section10SkeletonR2.ImprovedEndsR2 R} (Bc : H2R5.BlueprintCore E)
#check Bc.raw
#print RelTriad
