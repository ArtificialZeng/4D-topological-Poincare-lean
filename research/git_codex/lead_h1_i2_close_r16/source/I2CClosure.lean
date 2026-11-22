import H1ArcI2Unconditional

open TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.H1I2.R16

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The accepted arc-site proof rechecked at the R16 entry point. -/
theorem arcSiteLeaf_holds : ArcSiteLeaf U :=
  H1I2.arcSiteLeaf_holds

/-- The accepted weak I2 geometry rechecked on the same supplied realization. -/
theorem i2GeometryW_holds (R : OriginalRealization U) : i2GeometryW R :=
  H1I2.i2GeometryW_holds R

end Poincare4D.H1.Handle.H1I2.R16
