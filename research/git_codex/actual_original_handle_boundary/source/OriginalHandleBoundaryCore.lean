import SourceDiskClass
import OriginalCoreBoundaryDiagram
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalHandleBoundary
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Handle
open ProperMorseHandleCharts ProperMorseHandleAttachment ProperCobordism
open ActualSphereHomologyOutwardComparison ActualWhitneyMeetingEndpointSignComparison
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel 5) H} {g : X → ℝ} {c : ℝ}

/-- SAME original chart/core/attaching sphere and actual triple boundary,
with the actual source class supplied internally from its canonical sphere boundary. -/
theorem actual_original_core_boundary (D : MorseChart 5 3 (by decide) c I g) (A : Set X) :
    actualTripleBoundary D A (actualCoreClass D coreFundamentalClass)=
      integralAbsoluteToRelative 2 (Subtype.val ⁻¹' A : Set (coreLower D))
        (integralSingularHomologyMap 2 (actualAttaching D) integralCanonicalSphereClass) := by
  rw [actualCore_boundary_naturality,coreFundamentalClass_boundary,coreBoundaryClass]
  have h := integralSingularHomologyMap_comp 2
    (⟨coreBoundarySphere,coreBoundarySphere.continuous⟩ : C(CoreSphere,coreBoundary)) (corePairBoundary D)
  rw [corePairBoundary_sphere] at h
  have hv := LinearMap.congr_fun h integralCanonicalSphereClass
  exact congrArg (integralAbsoluteToRelative 2 (Subtype.val ⁻¹' A : Set (coreLower D))) hv.symm

/-- Full original capped-W input, no successful source generator or boundary
identity input. ONE source class precedes ALL original charts and sublevel triples. -/
theorem originalHandleBoundaryTarget_holds : originalHandleBoundaryTarget := by
  refine ⟨coreFundamentalClass,coreFundamentalClass_primitive,coreFundamentalClass_boundary,?_⟩
  intro P _ _ _ _ U g _hg c D A _hA
  exact actual_original_core_boundary D A

end Poincare4D.ActualOriginalHandleBoundary
