import NativeAttachingGapFlowCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeAttachingGapFlow

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open RegularLevelSmoothTransport FramedSphereTransport
open ActualOriginalHandleBoundary ActualOriginalSphereIdentification
open ActualSphereHomologyOutwardComparison
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The exact frozen target, discharged by the actual SAME-flow construction. -/
theorem actual_native_attaching_gap_flow : nativeAttachingGapFlowTarget := by
  intro P _ _ _ _ U g hg a b R c₃ D₃ h₃ B t ht L hLo hLt
  exact nativeAttachingGapFlowProperty_holds D₃ h₃ B t ht L hLo hLt

/-- Fully expanded literal consumer: every parameter, physical trajectory,
angular source, both ends, endpoints and actual homology equality remain visible. -/
theorem actual_native_attaching_gap_flow_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (a b : ℝ) (R : RegularBand U g a b) (c₃ : ℝ)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R)
    (t : ℝ) (ht : t ∈ Icc a b) (L : ℝ)
    (_hLold : c₃-handleHeight D₃≤L) (_hLt : t≤L),
    let oldLevel := c₃-handleHeight D₃
    let Y := ({x : CappedCylinder (U:Set P) | g x≤L}:Set _)
    let _ := bandLevelChartedSpace R hg oldLevel h₃
    let _ := bandLevelChartedSpace R hg t ht
    ∃ hgap : ∀s : unitInterval,gapLevel oldLevel t s ∈ Icc a b,
      ∃ oldInY nativeInY : C(CoreSphere,Y),
        (∀z,(oldInY z).val=(actualAttaching D₃ z).val) ∧
        (∀z,(oldInY z).val=
          (attachingSphereAt D₃ (cellBoundary3Sphere.symm z)).val) ∧
        (∀z,(nativeInY z).val=(originalAttachingFamily D₃ h₃ B t ht z).val) ∧
        (∀z,g (oldInY z).val=oldLevel) ∧
        (∀z,g (nativeInY z).val=t) ∧
        ∃ H : oldInY.Homotopy nativeInY,
          (∀z,H (0,z)=oldInY z) ∧
          (∀z,H (1,z)=nativeInY z) ∧
          (∀s z,(H (s,z)).val=
            B.dynamics.flow (actualAttaching D₃ z).val (gapTime oldLevel t s)) ∧
          (∀s z,
            let _ := bandLevelChartedSpace R hg (gapLevel oldLevel t s) (hgap s)
            (H (s,z)).val=
              (B.maps oldLevel h₃ (gapLevel oldLevel t s) (hgap s)
                (attachingSphereAt D₃ (cellBoundary3Sphere.symm z))).val) ∧
          (∀s z,g (H (s,z)).val=gapLevel oldLevel t s) ∧
          (∀s z,
            ((H (s,z)).val ∈ range (bottom (U:Set P)) ↔
              (actualAttaching D₃ z).val ∈ range (bottom (U:Set P))) ∧
            ((H (s,z)).val ∈ range (top (U:Set P)) ↔
              (actualAttaching D₃ z).val ∈ range (top (U:Set P)))) ∧
          integralSingularHomologyMap 2 oldInY integralCanonicalSphereClass=
            integralSingularHomologyMap 2 nativeInY integralCanonicalSphereClass := by
  exact actual_native_attaching_gap_flow

#print axioms actual_native_attaching_gap_flow
#print axioms actual_native_attaching_gap_flow_literal
end Poincare4D.ActualNativeAttachingGapFlow
