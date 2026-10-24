import SamePreparedTwoLiftMain
import CapEnumerationMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameSphereFiniteEnumeration
open ActualSamePreparedCapTwoLift ActualCompressionWholeImage DifferentialGeometry.Topology
open Set Metric Function Filter Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (truncC3Map betaPt)
open ActualPhaseLiftCompression ActualCompressionCapPairing ActualCompressionWholeImage
/-- All previous original-tree prepared-cap and sphere data, with the complete
preimage of the SAME original opposing C3 enumerated on the SAME sphere.
The retained point is taken from its same noncap incidence ledger. The full
finite compact smooth plane-image cover of C3 remains an explicit input. -/
def sameSphereFiniteEnumerationTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let β := betaPt (T.sign 1 v j)
    let u := (ActualThirdCoreTrack.crossingAngles (T.sign 1 v j)).1
    let y0 : ActualTruncatedThirdCoreIncidence.TruncatedC3Source T w ActualTruncatedThirdCoreIncidence.t₁ :=
      Sum.inr ⟨(⟨1/8,by norm_num,by norm_num⟩,
        ActualThirdCoreTrack.crossingSource (T.kinkCount 2 w) (T.sign 1 v j)),
        (ActualTruncatedThirdCoreIncidence.t₁_gt).le⟩
    ∀ (δ ρ : ℝ), 0<δ → δ<Real.pi/4 → 0<ρ →
    ∀ (κ : Type) [Fintype κ] (e : κ → ℂ → ieSet T v) (K : κ → Set ℂ),
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) → (∀ i, IsCompact (K i)) →
      range (truncC3Map T w) ⊆ ⋃ i, e i '' K i →
      ∃ (d0 d : ℂ → ieSet T v) (ε : ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧
        ContMDiff IPlane JFour ∞ d0 ∧
        (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d0 z)) ∧
        ContMDiff IPlane JFour ∞ d ∧
        (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d z)) ∧
        (∀ z:ℂ, JFour.IsInteriorPoint (d z)) ∧
        (∀ z:ℂ, |‖z‖-1|<ε →
          d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
          d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
        RelativeReplacement d0 d (ball (0:ℂ) (1-ε)) ∧
        NativeSelfTransverse d (closedBall (0:ℂ) 1) ∧
        selfTriples d (closedBall (0:ℂ) 1)=∅ ∧
        (selfPairs d (closedBall (0:ℂ) 1)).Finite ∧
        ActualPairInvolution d (closedBall (0:ℂ) 1) ∧
        (doublePointImages d (closedBall (0:ℂ) 1)).Finite ∧
        InjOn d (compactSourceCollar (ε/2)) ∧
        (∀ z:Circle, fVal T v (d (z:ℂ))=
          TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
        (∀ z:ℂ, |‖z‖-1|<ε → ∀ y, d z≠truncC3Map T w y) ∧
        ∃ a : ℝ, 0<a ∧ a<ε ∧ a<1 ∧
          ∃ preparedCap : ℂ → ieSet T v,
            ContMDiff IPlane JFour ∞ preparedCap ∧
            (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour preparedCap z)) ∧
            (∀ z:ℂ, JFour.IsInteriorPoint (preparedCap z)) ∧
            NativeSelfTransverse preparedCap (closedBall (0:ℂ) 1) ∧
            selfTriples preparedCap (closedBall (0:ℂ) 1)=∅ ∧
            (selfPairs preparedCap (closedBall (0:ℂ) 1)).Finite ∧
            ActualPairInvolution preparedCap (closedBall (0:ℂ) 1) ∧
            (doublePointImages preparedCap (closedBall (0:ℂ) 1)).Finite ∧
            RelativeReplacement d preparedCap (ball (0:ℂ) (1-a/2)) ∧
            RelativeReplacement d0 preparedCap (ball (0:ℂ) (1-a/2)) ∧
            (∀ z:ℂ, |‖z‖-1|<a/2 → preparedCap z=d z) ∧
            (∀ z:ℂ, |‖z‖-1|<a/2 →
              preparedCap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
            InjOn preparedCap (compactSourceCollar (a/4)) ∧
            (∀ z:Circle, fVal T v (preparedCap (z:ℂ))=
              TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
            (∀ z:ℂ, |‖z‖-1|<a/2 → ∀ y, preparedCap z≠truncC3Map T w y) ∧
            (∀ z:ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y, preparedCap z≠truncC3Map T w y) ∧
            {z:ℂ | z∈closedBall (0:ℂ) 1 ∧ preparedCap z∈range (truncC3Map T w)}.Finite ∧
            ∃ (εL aL bL : ℝ) (θ ell : ℝ→ℝ),
              FixedOpposingLedgerData T hT v j u β preparedCap (a/2) δ ρ
                εL aL bL θ ell _ (truncC3Map T w) y0 ∧
              (let S := twoLiftCompressionMap (ieMarkedChart T v hT j) preparedCap εL β θ ell
               ∃ p0 : CellBoundary 3,
                 p0 ∉ lowerCore εL ∪ upperCore εL ∧ S p0 = truncC3Map T w y0 ∧
                 NativeNormalTransverse S (originalRadialDisk (ieMarkedChart T v hT j) u β) p0 ∧
                 (∀ q y, (S q = truncC3Map T w y ∧ q ∉ lowerCore εL ∪ upperCore εL ↔
                   q = p0 ∧ y = y0)) ∧
                 ∃ (n : ℕ) (enum : Fin n ⊕ Fin n → CellBoundary 3),
                   Injective enum ∧ (∀ i, enum (Sum.inl i) ∈ lowerCore εL) ∧
                   (∀ i, enum (Sum.inr i) = capReflect (enum (Sum.inl i))) ∧
                   (∀ i, S (enum (Sum.inr i)) = S (enum (Sum.inl i))) ∧
                   p0 ∉ range enum ∧ S ⁻¹' range (truncC3Map T w) = insert p0 (range enum))

end Poincare4D.ActualSameSphereFiniteEnumeration
#print axioms Poincare4D.ActualSameSphereFiniteEnumeration.sameSphereFiniteEnumerationTarget
