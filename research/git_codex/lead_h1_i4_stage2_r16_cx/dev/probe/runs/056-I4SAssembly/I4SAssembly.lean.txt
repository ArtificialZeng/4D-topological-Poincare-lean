import I4SBandRelPi1
import I4SStage2Reduction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Assembly with the remaining fixed-band generator step explicit. -/
theorem i4GeometryWR22_of_stage1_and_controlled_generator_step (R : OriginalRealization U)
    (hStep : I4Stage2ControlledGeneratorStep R) :
    I4Stage1ArchFree R → i4GeometryWR22 R := fun hStage1 =>
  i4GeometryWR22_of_stage1_stage2_R23 R hStage1 (i4BandRelPi1Leaf_holds R)
    (i4Stage2ArchFreeR23_of_controlled_generator_step R hStep)

end Poincare4D.H1.Handle.I4S
