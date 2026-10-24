import CornerNativeMain

/-! Compatibility of TWO ACTUAL original-disk chart producers.
All source/form/native-incidence fields are retained. This is positive-sign
local chart compatibility, not a global immersed source atlas. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3CornerChartTransition
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualC3CornerRadiusHomeomorph
open ActualC3CornerFormula (cornerRadii)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage

/-- Exactly the data returned by sourceChartTarget_holds, after its existential binders. -/
def NewChartData (T : LevelTree) (w : Vertex T 2)
    (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)) : Prop :=
  Continuous f ∧
  (∀ z, f (originalDiskGluing T w z) = truncC3Map T w z) ∧
  ψ.source = radiusTarget ∧
  ((7/64 : ℝ), (7/64 : ℝ)) ∈ ψ.source ∧
  (∀ y ∈ ψ.source, (ψ y : ℂ) =
    originalSourceCollar (T.kinkCount 2 w) false (radiusInverse y)) ∧
  (∀ y ∈ ψ.source, ∃ (h0 : (radiusInverse y).1 ∈ I)
    (h1 : ((⟨(radiusInverse y).1, h0⟩ : I) : ℝ) ≤ t₁),
    f (ψ y) = truncC3Map T w (Sum.inr ⟨(⟨(radiusInverse y).1,h0⟩,
      radialSource (T.kinkCount 2 w) false (radiusInverse y).2),h1⟩))

/-- Exactly the data returned by originalDiskNativeTarget_holds, retaining
the positive determinant, native germ/transversality and original incidence. -/
def OldChartData (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)) : Prop :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  Continuous f ∧ (∀ z, f (originalDiskGluing T w z) = truncC3Map T w z) ∧
  (1/8,7/36)∈ψ.source ∧ ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w) ∧
  (∀ x∈ψ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
    (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) negative x) ∧
  0 < sourcePlaneDet
    (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (1,0))
    (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (0,1)) ∧
  (diskChartedC3 T w f ψ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative) ∧
  MDifferentiableAt 𝓘(ℝ,E2) JFour (diskChartedC3 T w f ψ) nativeCrossing ∧
  NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
    (originalTorusPatch c (crossingAngles negative).1 (-(crossingAngles negative).2))
    (diskChartedC3 T w f ψ) 0 nativeCrossing ∧
  OriginalSingleTorusIncidence c (crossingAngles negative).1 (-(crossingAngles negative).2) f
    (originalDiskGluing T w (originalHit T w))

def reverseOverlap {T : LevelTree} {w : Vertex T 2}
    (ψnew ψold : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)) : Set (ℝ × ℝ) :=
  ψnew.source ∩ ψnew ⁻¹' ψold.target

def ChartTransitionData {T : LevelTree} {w : Vertex T 2}
    (ψnew ψold : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)) : Prop :=
  (∀ x∈ψold.source,
    x∈radiusSource ∧ 1/8<x.2 ∧ cornerRadii x∈ψnew.source ∧
    ψnew (cornerRadii x)=ψold x ∧ ψnew.symm (ψold x)=cornerRadii x) ∧
  ContDiffOn ℝ ∞ (ψnew.symm ∘ ψold) ψold.source ∧
  (∀ y∈reverseOverlap ψnew ψold,
    ψold.symm (ψnew y)=radiusInverse y ∧ min y.1 y.2=y.1 ∧
    2-8*y.1≠0 ∧ y.1<y.2) ∧
  ContDiffOn ℝ ∞ (ψold.symm ∘ ψnew) (reverseOverlap ψnew ψold)

def chartTransitionTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2=false →
    ∃ (fnew : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
      (ψnew : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
      (fold : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
      (ψold : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)),
      NewChartData T w fnew ψnew ∧ OldChartData T hT w fold ψold ∧
      fnew=fold ∧ ChartTransitionData ψnew ψold

theorem chartTransitionRawConsumer (h : chartTransitionTarget) : chartTransitionTarget := h

end Poincare4D.ActualC3CornerChartTransition
