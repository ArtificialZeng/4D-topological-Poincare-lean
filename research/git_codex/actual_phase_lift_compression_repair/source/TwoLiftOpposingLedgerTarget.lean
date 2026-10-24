import TwoLiftNormalTransverseTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Freedman Lemma4.2 assumes the original opposing surface meets the original
marked torus once. Preserve BOTH original parameters, even for immersed maps.
This does not assert transversality, which is a separate premise in that lemma. -/
def OriginalSingleTorusIncidence {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (u β : Circle) (f : Y→X) (y0 : Y) : Prop :=
  f y0=c.toPartialEquiv ((u:ℂ),-(β:ℂ)) ∧
  ∀ (z : ℂ × ℂ), ‖z.1‖=1 → ‖z.2‖=1 → ∀ y,
    c.toPartialEquiv z=f y → z=((u:ℂ),-(β:ℂ)) ∧ y=y0

/-- From the actual opposing map and its ORIGINAL unique torus incidence,
internally choose the collar and ONE native sphere. Its entire non-cap incidence
is the unique retained pair; all other incidences are on the SAME signed caps.
No already-successful collar avoidance or sheet-straightening input is assumed.
The native transverse statement here concerns the literal original radial disk,
not yet f; global general position, group labels and Whitney loops stay open. -/
def twoLiftOpposingLedgerTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (u β : Circle) (δ ρ : ℝ),
      0<δ → δ<Real.pi/4 → 0<ρ →
      ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
        (f : Y→ieSet T v) (y0 : Y), Continuous f →
        OriginalSingleTorusIncidence (ieMarkedChart T v hT j) u β f y0 →
      ∃ (d : ℂ→ieSet T v) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧
        0<a ∧ a<b ∧ b<1/2 ∧ ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (let S:=twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
         (∀ q,q∈lowerCore ε → SignedPair S q) ∧
         ∃ p : CellBoundary 3,p∉lowerCore ε ∪ upperCore ε ∧ S p=f y0 ∧
           NativeNormalTransverse S (originalRadialDisk (ieMarkedChart T v hT j) u β) p ∧
           ∀ (q : CellBoundary 3) (y : Y),
             (S q=f y ∧ q∉lowerCore ε ∪ upperCore ε ↔ q=p ∧ y=y0))

theorem twoLiftOpposingLedgerExactRaw (h : twoLiftOpposingLedgerTarget) :
    twoLiftOpposingLedgerTarget := h
end Poincare4D.ActualPhaseLiftCompression
