import OriginalC3AssemblyMain
import ActualIntersectionSignEuclidean
import C3LocalChartTarget
import CompactLocalTarget

/-! The original compact extended C3 and its original local source chart must
refer to ONE specified map. The compact Sum itself is not declared a manifold.
Freedman1982 pp385,388: retained transverse intersection before generic cap work. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualPhaseLiftCompression ActualThirdCoreTrack
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)

/-- Literal ordered native derivative columns. This is a pointwise coordinate
coefficient, not a supplied global ambient/surface orientation or framing. -/
def nativeIntersectionMatrix
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : CellBoundary 3 → X) (g : E2 → X) (p : CellBoundary 3) (x : E2) :
    ActualIntersectionSign.AmbientMatrix :=
  ActualIntersectionSign.jointMatrix
    (ActualIntersectionSign.sheetDerivativeMatrix
      (ActualIntersectionSign.coordinateDerivative (mfderiv 𝓘(ℝ,E2) JFour S p)))
    (ActualIntersectionSign.sheetDerivativeMatrix
      (ActualIntersectionSign.coordinateDerivative (mfderiv 𝓘(ℝ,E2) JFour g x)))

def nativeIntersectionCoefficient
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : CellBoundary 3 → X) (g : E2 → X) (p : CellBoundary 3) (x : E2) : ℤ :=
  ((SignType.sign (nativeIntersectionMatrix S g p x).det : SignType) : ℤ)

/-- SAME original-data consumer, retaining the entire previous ledger and
computing a unit from its actual native derivative determinant. Matching the
prescribed outward/source/ambient orientations is a separate remaining task. -/
def originalC3NativeUnitTarget : Prop :=

  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let u := (crossingAngles negative).1
    let β := -(crossingAngles negative).2
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    ∀ (δ ρ : ℝ), 0<δ → δ<Real.pi/4 → 0<ρ →
    ∃ χ : OpenPartialHomeomorph (ℝ × ℝ) (TruncatedC3Source T w t₁),
      (1/8,7/36)∈χ.source ∧ χ (1/8,7/36)=originalHit T w ∧
      (∀ x∈χ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
        ∃ (h0 : x.1∈I) (h1 : ((⟨x.1,h0⟩:I):ℝ)≤t₁),
          χ x=Sum.inr ⟨(⟨x.1,h0⟩,radialSource (T.kinkCount 2 w) negative x.2),h1⟩) ∧
      (chartedC3 T w χ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative) ∧
      MDifferentiableAt 𝓘(ℝ,E2) JFour (chartedC3 T w χ) nativeCrossing ∧
      OriginalSingleTorusIncidence c u β (truncC3Map T w) (originalHit T w) ∧
      ∃ (d : ℂ→ieSet T (T.children 1 w).1) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧
        0<a ∧ a<b ∧ b<1/2 ∧ ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞ (twoLiftCompressionMap c d ε β θ ell) ∧
        (∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour (twoLiftCompressionMap c d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (let S := twoLiftCompressionMap c d ε β θ ell
         (∀ q,q∈lowerCore ε → SignedPair S q) ∧
         ∃ p : CellBoundary 3,p∉lowerCore ε ∪ upperCore ε ∧ S p=truncC3Map T w (originalHit T w) ∧
           NativeNormalTransverse S (originalRadialDisk c u β) p ∧
           NativeSheetTransverse 𝓘(ℝ,E2) 𝓘(ℝ,E2) S (chartedC3 T w χ) p nativeCrossing ∧
           (nativeIntersectionMatrix S (chartedC3 T w χ) p nativeCrossing).det ≠ 0 ∧
           (nativeIntersectionCoefficient S (chartedC3 T w χ) p nativeCrossing = 1 ∨
            nativeIntersectionCoefficient S (chartedC3 T w χ) p nativeCrossing = -1) ∧
           ∀ (q : CellBoundary 3) (y : TruncatedC3Source T w t₁),
             (S q=truncC3Map T w y ∧ q∉lowerCore ε ∪ upperCore ε ↔
               q=p ∧ y=originalHit T w))

end Poincare4D.ActualOriginalC3TransverseAssembly
#print Poincare4D.ActualOriginalC3TransverseAssembly.originalC3NativeUnitTarget
