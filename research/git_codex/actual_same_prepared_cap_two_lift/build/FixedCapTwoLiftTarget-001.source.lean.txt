import OriginalCollaredCapMain
import TwoLiftMarkings
import TwoLiftOpposingLedgerMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSamePreparedCapTwoLift
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord RelativeReplacement)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualPhaseLiftCompression ActualIncomingNativeCutNextSpec
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualTruncatedThirdCoreIncidence (truncC3Map betaPt)

/-- The literal full original sphere/profile/marking conclusion, for a FIXED d.
This names only the output proposition; all geometric maps are original. -/
def FixedSphereData (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (β : Circle) (d : ℂ→ieSet T v)
    (ε₀ δ ρ ε a b : ℝ) (θ ell : ℝ→ℝ) : Prop :=
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧ ε<ε₀ ∧
  ContMDiff IPlane JFour ∞ d ∧
  (∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z)) ∧
  (∀ z:ℂ,|‖z‖-1|<ε → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
  0<a ∧ a<b ∧ b<1/2 ∧
  ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ ell ∧ (∀ h,0<ell h) ∧
  (∀ h,h≤-b → θ h=δ) ∧ (∀ h,b≤h → θ h=2*Real.pi-δ) ∧
  (∀ h,|h|<b → 0<deriv θ h) ∧
  θ (-a)<2*δ ∧ 2*Real.pi-2*δ<θ a ∧
  (∀ h,b≤|h| → ell h=2/Real.sqrt 3) ∧
  (∀ h,|h|≤a → ell h=(Real.sqrt (1-h^2))⁻¹) ∧
  (∀ p:CellBoundary 3,|CompressionSphere.sh p|≤b →
    |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4) ∧
  ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin 2))) JFour ∞
    (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
  (∀ p:CellBoundary 3,Injective (mfderiv (𝓘(ℝ,EuclideanSpace ℝ (Fin 2))) JFour
    (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
  (∀ p:CellBoundary 3,CompressionSphere.sh p≤-b →
    twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
      jointCap (ieMarkedChart T v hT j) d ε β (δ,CompressionSphere.capCoord p)) ∧
  (∀ p:CellBoundary 3,b≤CompressionSphere.sh p →
    twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
      jointCap (ieMarkedChart T v hT j) d ε β (-δ,CompressionSphere.capCoord p)) ∧
  (∀ p:CellBoundary 3,|CompressionSphere.sh p|≤a →
    twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
      (ieMarkedChart T v hT j).toPartialEquiv
        ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh p))))

/-- Original full two-lift sphere with a supplied actual cap and collar; no fresh cap is selected. -/
def fixedCapTwoLiftTarget : Prop :=
  ∀ (T:LevelTree) (hT:CoreCassonTarget.NoTerminalVertices T) (v:Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j:Fin (T.kinkCount 1 v)) (β:Circle) (d:ℂ→ieSet T v) (ε₀:ℝ),
      0<ε₀ → ε₀<TorusNeighborhood.collarWidth/2 →
      ContMDiff IPlane JFour ∞ d →
      (∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z)) →
      (∀ z:ℂ,|‖z‖-1|<ε₀ → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) →
      ∀ (δ ρ:ℝ), 0<δ → δ<Real.pi → 0<ρ →
        ∃ (ε a b:ℝ) (θ ell:ℝ→ℝ),
          0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧ ε<ε₀ ∧
          ContMDiff IPlane JFour ∞ d ∧
          (∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z)) ∧
          (∀ z:ℂ,|‖z‖-1|<ε → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
          0<a ∧ a<b ∧ b<1/2 ∧
          ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ ell ∧ (∀ h,0<ell h) ∧
          (∀ h,h≤-b → θ h=δ) ∧ (∀ h,b≤h → θ h=2*Real.pi-δ) ∧
          (∀ h,|h|<b → 0<deriv θ h) ∧
          θ (-a)<2*δ ∧ 2*Real.pi-2*δ<θ a ∧
          (∀ h,b≤|h| → ell h=2/Real.sqrt 3) ∧
          (∀ h,|h|≤a → ell h=(Real.sqrt (1-h^2))⁻¹) ∧
          (∀ p:CellBoundary 3,|CompressionSphere.sh p|≤b →
            |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4) ∧
          ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin 2))) JFour ∞
            (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
          (∀ p:CellBoundary 3,Injective (mfderiv (𝓘(ℝ,EuclideanSpace ℝ (Fin 2))) JFour
            (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
          (∀ p:CellBoundary 3,CompressionSphere.sh p≤-b →
            twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
              jointCap (ieMarkedChart T v hT j) d ε β (δ,CompressionSphere.capCoord p)) ∧
          (∀ p:CellBoundary 3,b≤CompressionSphere.sh p →
            twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
              jointCap (ieMarkedChart T v hT j) d ε β (-δ,CompressionSphere.capCoord p)) ∧
          (∀ p:CellBoundary 3,|CompressionSphere.sh p|≤a →
            twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
              (ieMarkedChart T v hT j).toPartialEquiv
                ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh p))))

/-- The entire original opposing-ledger conclusion, plus the full sphere data
on the same fixed d and the same epsilon/profile witnesses. -/
def FixedOpposingLedgerData (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (u β : Circle) (d : ℂ→ieSet T v)
    (ε₀ δ ρ ε a b : ℝ) (θ ell : ℝ→ℝ)
    (Y : Type) [TopologicalSpace Y] (f : Y→ieSet T v) (y0 : Y) : Prop :=
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  FixedSphereData T hT v j β d ε₀ δ ρ ε a b θ ell ∧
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

/-- Actual fixed-cap ledger, without supplied collar avoidance or successful sphere. -/
def fixedCapOpposingLedgerTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (u β : Circle) (d : ℂ→ieSet T v) (ε₀ : ℝ),
      0<ε₀ → ε₀<TorusNeighborhood.collarWidth/2 → ContMDiff IPlane JFour ∞ d →
      (∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z)) →
      (∀ z:ℂ,|‖z‖-1|<ε₀ → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) →
      ∀ (δ ρ : ℝ), 0<δ → δ<Real.pi/4 → 0<ρ →
      ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
        (f : Y→ieSet T v) (y0 : Y), Continuous f →
        OriginalSingleTorusIncidence (ieMarkedChart T v hT j) u β f y0 →
      ∃ (ε a b : ℝ) (θ ell : ℝ→ℝ),
        FixedOpposingLedgerData T hT v j u β d ε₀ δ ρ ε a b θ ell Y f y0

end Poincare4D.ActualSamePreparedCapTwoLift
#print axioms Poincare4D.ActualSamePreparedCapTwoLift.fixedCapTwoLiftTarget
#print axioms Poincare4D.ActualSamePreparedCapTwoLift.fixedCapOpposingLedgerTarget
