import OriginalThreeCoreBoundaryRadialMain
import OriginalSphereIdentificationTarget
import ActualSmoothLevelTransport
import NativeSmoothRegularFlow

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

/-- The time of the SAME decreasing-level native flow. No order of the two
levels is required, so this also includes reverse transport and the zero gap. -/
def gapTime (oldLevel t : ℝ) (s : unitInterval) : ℝ :=
  (s:ℝ)*(oldLevel-t)

/-- The exact level along that flow, with the unchanged angular source z. -/
def gapLevel (oldLevel t : ℝ) (s : unitInterval) : ℝ :=
  (1-(s:ℝ))*oldLevel+(s:ℝ)*t

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b c₃ : ℝ}
  {R : RegularBand U g a b}

/-- Actual old/native maps and the full SAME-B trajectory in a literal upper
sublevel. Both endpoint maps, every intermediate angle, physical flow time,
actual g-value, BOTH physical end memberships, and the canonical H2 class are
outputs. No successful homotopy, coefficient, count or group hypothesis enters. -/
def nativeAttachingGapFlowProperty
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R)
    (t : ℝ) (ht : t ∈ Icc a b) (L : ℝ) : Prop :=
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
          integralSingularHomologyMap 2 nativeInY integralCanonicalSphereClass

/-- Frozen-before-supplier generic native-gap contract. Its RegularBand and B
are exactly the genuine existing native-count inputs; it does not manufacture
a regular band crossing a critical value or assert a global original gap. -/
def nativeAttachingGapFlowTarget : Prop :=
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
    nativeAttachingGapFlowProperty D₃ h₃ B t ht L

#print axioms nativeAttachingGapFlowTarget

end Poincare4D.ActualNativeAttachingGapFlow
