import SamePreparedTwoLiftCore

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

theorem fixedCapTwoLift_raw :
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
                ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh p)))) := fixedCapTwoLiftTarget_holds

theorem fixedCapOpposingLedger_raw :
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
        FixedOpposingLedgerData T hT v j u β d ε₀ δ ρ ε a b θ ell Y f y0 := fixedCapOpposingLedgerTarget_holds

theorem samePreparedCapTwoLift_raw :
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
                εL aL bL θ ell _ (truncC3Map T w) y0 := samePreparedCapTwoLiftTarget_holds

end Poincare4D.ActualSamePreparedCapTwoLift
#print axioms Poincare4D.ActualSamePreparedCapTwoLift.fixedCapTwoLiftTarget_holds
#print axioms Poincare4D.ActualSamePreparedCapTwoLift.fixedCapOpposingLedgerTarget_holds
#print axioms Poincare4D.ActualSamePreparedCapTwoLift.samePreparedCapTwoLiftTarget_holds
#print axioms Poincare4D.ActualSamePreparedCapTwoLift.samePreparedCapTwoLift_raw
