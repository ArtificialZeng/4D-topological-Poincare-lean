import H3SanityR2
open Poincare4D Section10Skeleton OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] {U : TopologicalSpace.Opens P} (C : H2R5.CanonicalPresentationR5 U)
#check C.triad.regular.height
#check @H2R5.CanonicalPresentationR5.twoCenter
#check @H2R5.CanonicalPresentationR5.threeCenter
#check (C.final : C.spaces.X → W U)
