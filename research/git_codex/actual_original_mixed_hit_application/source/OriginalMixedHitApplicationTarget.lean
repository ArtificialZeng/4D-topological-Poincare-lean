import OriginalProtectedFieldConsumer
import SameGMixedHitTarget
import MixedSourceGeometry
import SupportedOpenUnionCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalMixedHitApplication
open ActualOriginalCanonicalBoundaryJet ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualOriginalMarkedBoundarySolidTorus ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryPlacement
open ActualOriginalBoundaryPlacementAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalSameCapBoundaryFrame
open ActualOriginalSupportedWholeImageSDR ActualSupportedTwoStageSDR
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility ActualRealizedPlumbingCut ActualPlumbingCutPresentation
open ActualOriginalSupportedOverlap ActualSupportedCrossOverlapScaling ActualSupportedInnerEndpointCollars
open ActualOriginalFiniteSupportedKIsotopy ActualSupportedEndpointMatchingWindows
open ActualFootProductIsotopy ActualOriginalSupportedEndpointCollars
open ActualOriginalInteriorSelfPlumbing
open ActualOriginalClosedMixedPairs
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour ICoord)


open ManifoldRelativeImmersion (RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)

open ActualNativeCellCollapse
open ActualNativeNormalLinearization
open ActualCanonicalPatchRebuild
open ActualCanonicalResidualTubes
open ActualOriginalSourceGraph
open ActualOriginalPatchGluing
open ActualOriginalOpenNeighborhood
open ActualOriginalTubeWindows
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)


open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

open ActualOriginalBoundarySelfCleaning
open ActualOriginalFiniteSelfPlumbing
open ActualOriginalOpposingCleanRadius
open ActualOriginalCutOpposingSelfPlumbing
open ActualOriginalCutMixedSource
open ActualOriginalJointPlumbing
open ActualOriginalJointWholeSource
open ActualOriginalJointResidual
open ActualOriginalResidualBoundary
open ActualOriginalResidualNormalTubes
open ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition
open ActualOriginalPlumbingNormalLoop
open ActualOriginalFootProduct ActualOriginalFootCell ActualOriginalAttachingCollar ActualOriginalFiniteCollars ActualOriginalOpenWindows

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualOriginalSameCapCanonicalRealization
open ActualOriginalAnnularMarkedCollar ActualSameGProtectedAmbientCollar
open ActualOriginalProtectedAmbientCollar ActualProtectedMarkedWholeCut
open ActualOriginalProtectedMarkedWholeCut ActualProtectedRoundMarkedWholeCut ActualSameGMarkedRadialGauge

open ActualSameGProtectedNormalField ActualSameGProtectedAmbientCollar
open ActualSameGGlobalPushOff ActualRoundMarkerPullback ActualOriginalProtectedRoundMarkedWholeCut

open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

open ActualOriginalProtectedFieldEuler ActualSameGMixedHitContinuation

def protectedSource (a : ℝ) : Set ℂ :=
  closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1-a)

/-- ANALYTIC SUPPLIER GOALS, not extra original inputs. Must actually prove
all of these from 0<a<1 and the retained literal definitions. -/
def originalProtectedSourceFactsTarget : Prop :=
  ∀ (a : ℝ), 0<a → a<1 →
    IsCompact (protectedSource a) ∧ (protectedSource a).Nonempty ∧
    {z : ℂ | |‖z‖-1|<a/2} ⊆ protectedSource a ∧
    compactSourceCollar (a/4) ⊆ protectedSource a ∧
    ∀ δ : ℝ, 0<δ → δ<a/2 → markedBoundaryAnnulus δ ⊆ protectedSource a

/-- Root's ENTIRE literal consequence at the actual nonempty K, ALL caller bounds. -/
def protectedMixedHitFamilyProperty (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P)
    (Q : FiniteMixedPlumbingFamily cap g disk C)
    (aOriginal : ℝ) (U : Set X) : Prop :=
  ∀ caller : ℝ, 0<caller →
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ (interior sourceDisk ∩ G.Omega) \ (protectedSource aOriginal) ∧
      (∀ p : MixedPairs cap g sourceDisk C, χ =ᶠ[𝓝 p.val.1] fun _ => 1) ∧
      ∃ V : Set ℂ, IsOpen V ∧ (protectedSource aOriginal) ⊆ V ∧ EqOn χ (fun _ => 0) V ∧
      ∃ ε : ℝ, ∃ hε : 0 < ε, ε < min caller G.rho ∧
      ContMDiffOn (IPlane.prod IPlane) JFour ∞
        (fun p : ℂ × ℂ => maskedParallel G χ p.2 p.1)
        (univ ×ˢ ball (0 : ℂ) ε) ∧
      ∃ e : ∀ v : ball (0 : ℂ) ε,
        MixedPairs cap g sourceDisk C ≃
          MixedPairs (maskedParallel G χ v.val) g sourceDisk C,
        (let v0 : ball (0 : ℂ) ε := ⟨0, mem_ball_self hε⟩
         ∀ p, (e v0 p).val = p.val) ∧
        Continuous (fun p : ball (0 : ℂ) ε × MixedPairs cap g sourceDisk C =>
          (e p.1 p.2).val) ∧
        (∀ (v : ball (0 : ℂ) ε) (p : MixedPairs cap g sourceDisk C),
          χ (e v p).val.1 = 1 ∧
          (e v p).val.1 ∈ interior sourceDisk ∧
          (e v p).val.2 ∈ interior C ∧
          dist (e v p).val.1 p.val.1 < (Q.localData p).plumbing.radius / 2 ∧
          dist (e v p).val.2 p.val.2 < (Q.localData p).plumbing.radius / 2 ∧
          maskedParallel G χ v.val (e v p).val.1 ∈ (Q.localData p).neighborhood) ∧
        (∀ (v w : ball (0 : ℂ) ε) (p q : MixedPairs cap g sourceDisk C),
          maskedParallel G χ v.val (e v p).val.1 =
            maskedParallel G χ w.val (e w q).val.1 → p = q ∧ v = w) ∧
        (∀ v : ball (0 : ℂ) ε,
          ContMDiff IPlane JFour ∞ (maskedParallel G χ v.val) ∧
          (∀ z ∈ sourceDisk, Injective
            (mfderiv IPlane JFour (maskedParallel G χ v.val) z)) ∧
          PlaneMixedSurjectiveOn (maskedParallel G χ v.val) g (sourceDisk ×ˢ C) ∧
          maskedParallel G χ v.val '' sourceDisk ⊆ U ∧
          (∀ z ∈ V, maskedParallel G χ v.val =ᶠ[𝓝 z] cap) ∧
          ∃ H : C(unitInterval × ℂ, X),
            (∀ z, H (0,z) = cap z ∧ H (1,z) = maskedParallel G χ v.val z) ∧
            (∀ t z, H (t,z) = maskedParallel G χ ((t : ℝ) • v.val) z) ∧
            ∀ t z, z ∈ V → H (t,z) = cap z)

def NormalizedRealizedWithProtectedMixedHits (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (U : Set X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a aOriginal : ℝ)
    (Q : FiniteMixedPlumbingFamily cap g disk C) : Prop :=
  ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
      ∃ Z : GlobalNormalization G ε N, ∃ G' : CompatiblePlumbingData cap disk P,
      G'.H = finalMap Z ∧ G'.jets.free.H = finalMap Z ∧
      G'.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.jets.free.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.rho = min G.rho (ε/2) ∧ G'.jets.free.rho = min G.rho (ε/2) ∧
      G'.delta = min G.delta (ε/2) ∧ G'.jets.rooms = G.jets.rooms ∧
      (∀ i, (G'.jets.left i).change = canonicalChange
        (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ i, (G'.jets.right i).change = canonicalChange
        (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ i, plumbingTransition (G'.jets.left i).change (G'.jets.right i).change =
        KinkyPlumbing.signedSwap (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ z ∈ frontier disk, ∀ w : ℂ, G'.H (z,w) = G.H (z,w)) ∧
      (∀ rmax > 0, ∃ (a r : ℝ) (ha : CutRadius G' a),
        0 < r ∧ r < min rmax G'.rho ∧ ∃ Rc : RealizedCut G' a r ha, Set.range Rc.realization ⊆ U) ∧
      (∀ M : MarkedBoundaryFrame cap c β, ∃ D : NormalizedMarkedComparison cap P G' c β M,
        ∀ (u : Circle) (w : ℂ), D.transition u w =
          (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) (0,w)).2) ∧
      (∀ (S : MarkedBoundarySolidTorus cap c β a)
        (R : MarkedBoundaryRefinement cap g C c β a S),
        ∃ Dov : SameGMarkedOverlap cap g C P G' c β a S R U,
          Nonempty (ActualSameGAnnularJetRoom.SameGAnnularJetRoom cap g C P G' c β a S R U Dov) ∧
          (∃ B : ProtectedAmbientCollar Dov,
            letI : Fintype P.representatives := P.representatives_finite.fintype
            let n := Fintype.card P.representatives
            let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
            let sign : Fin n → Bool := fun k =>
              decide (normalDet (G.jets.left (κ.symm k)).change < 0)
            (∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
                0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  Nonempty (ProtectedMarkedWholeCutData Dov B n κ sign aCut rCut haCut Rc)) ∧
            ∃ W : SameGMarkedRadialGauge Dov,(∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
                0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  Nonempty (ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc)) ∧
            (∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut) (hrCut : 0 < rCut),
                rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  ∃ Q : ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc,
                    ∀ (M : MarkedBoundaryFrame cap c β)
                      (D : NormalizedMarkedComparison cap P G' c β M),
                      Nonempty (RoundMarkerPullbackData Q hrCut D)))) ∧
      (letI : Fintype P.representatives := P.representatives_finite.fintype
       let n := Fintype.card P.representatives
       let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
       let sign : Fin n → Bool := fun k =>
         decide (normalDet (G.jets.left (κ.symm k)).change < 0)
       ∀ rmax : ℝ, 0 < rmax →
         ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
           0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
           ∃ Rc : RealizedCut G' aCut rCut haCut,
             Set.range Rc.realization ⊆ U ∧
             Nonempty (UnitWholeOuterMarkData cap P G' aCut rCut haCut n κ sign Rc)) ∧
      (∃ E : SameGGlobalPushOffData G',
        (∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U) ∧
        ∀ (S : MarkedBoundarySolidTorus cap c β a)
          (R : MarkedBoundaryRefinement cap g C c β a S)
          (Dov : SameGMarkedOverlap cap g C P G' c β a S R U)
          (B : ProtectedAmbientCollar Dov) (M : MarkedBoundaryFrame cap c β)
          (D : NormalizedMarkedComparison cap P G' c β M),
          ∃ L : SameGProtectedNormalFieldData Dov B M D E,
            ∀ u ∈ disk, G'.H (u,L.h u) ∈ U) ∧
      protectedMixedHitFamilyProperty cap g C P G' Q aOriginal U

def OriginalMixedHitReady (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) : Prop :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  ∃ (d0 cap : ℂ → ieSet T v) (a : ℝ),
    0 < a ∧ a < TorusNeighborhood.collarWidth/2 ∧ a < 1 ∧
    ContMDiff IPlane JFour ∞ d0 ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d0 z)) ∧
    ContMDiff IPlane JFour ∞ cap ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour cap z)) ∧
    (∀ z:ℂ, JFour.IsInteriorPoint (cap z)) ∧
    NativeSelfTransverse cap (closedBall (0:ℂ) 1) ∧
    selfTriples cap (closedBall (0:ℂ) 1)=∅ ∧
    (selfPairs cap (closedBall (0:ℂ) 1)).Finite ∧
    ActualPairInvolution cap (closedBall (0:ℂ) 1) ∧
    (doublePointImages cap (closedBall (0:ℂ) 1)).Finite ∧
    RelativeReplacement d0 cap (ball (0:ℂ) (1-a/2)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 →
      d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
      cap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
    InjOn cap (compactSourceCollar (a/4)) ∧
    (∀ z:Circle, fVal T v (cap (z:ℂ)) =
      TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    (∀ z:ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    Disjoint (cap '' closedBall (0:ℂ) 1)
      (g '' sphere (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))) ∧
    {z:ℂ | z∈closedBall (0:ℂ) 1 ∧ cap z∈g '' (OriginalExpandedDisk T w : Set ℂ)}.Finite ∧
    {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧ p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧
      cap p.1 = g p.2}.Finite ∧
    PlaneMixedSurjectiveOn cap g (closedBall (0:ℂ) 1 ×ˢ (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ), ∀ h : g y=cap x,
      IsCompl (mfderiv IPlane JFour cap x).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
    ActualFixedSheetTransverseStep.NativeMixedSurjectiveOn cap
      (g ∘ (fun p : DifferentialGeometry.Topology.CellBoundary 3 =>
        ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) • CompressionSphere.sxy p))
      (closedBall (0:ℂ) 1 ×ˢ univ) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ x'∈closedBall (0:ℂ) 1,
      ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
        x≠x' → cap x=cap x' → cap x=g y → False)
 ∧
    Disjoint (cap '' closedBall (0:ℂ) 1) (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ y'∈(OriginalExpandedDisk T w : Set ℂ), y≠y' → g y=g y' → cap x=g y → False)
 ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ _h : cap x=g y, Nonempty (IsolatedMixedPlumbing cap g (closedBall (0:ℂ) 1)
        (OriginalExpandedDisk T w : Set ℂ) x y (cap x))) ∧
    Injective (fun z : {z : ℂ × ℂ // z.1∈closedBall (0:ℂ) 1 ∧
      z.2∈(OriginalExpandedDisk T w : Set ℂ) ∧ cap z.1=g z.2} => cap z.val.1)
 ∧
    ∃ Q : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1)
      (OriginalExpandedDisk T w : Set ℂ),
      (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧
      BoundarySelfClean cap ∧ FullSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧
      Nonempty (FiniteSelfPlumbingFamily cap g (closedBall (0:ℂ) 1)
        (OriginalExpandedDisk T w : Set ℂ) Q) ∧
      ∃ r : ℝ, FiniteKinkPorts.outerRadius (T.kinkCount 2 w)<r ∧
        r<(1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ∧
        (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
          ‖p.val.2‖<r) ∧ CutBoundaryClean g r (OriginalExpandedDisk T w : Set ℂ) ∧
        Nonempty (FiniteSelfAvoidingAtlas g (closedBall (0:ℂ) r)
          ((cap '' closedBall (0:ℂ) 1)∪
            ⋃ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
              mixedCell (Q.localData p))) ∧
        ∃ Qc : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
          (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            Nonempty (ClosedMixedPairRecognition (Qc.localData p))) ∧
          (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            closedBall p.val.2 (Qc.localData p).plumbing.radius⊆interior (closedBall (0:ℂ) r)) ∧
          {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧
            p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧ cap p.1=g p.2}=
          {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧
            p.2∈closedBall (0:ℂ) r ∧ cap p.1=g p.2} ∧
          ∃ J : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            ∃ Jc : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
              Jc.mixed=J.mixed ∧ Jc.opposingSelf=J.opposingSelf ∧
              (∀ q, Disjoint (Jc.capSelf.localData q).localData.neighborhood
                (g '' closedBall (0:ℂ) r)) ∧ WholeSourceRecognition Jc ∧ ResidualEmbedded Jc ∧ ResidualSourceBoundary Jc ∧ ResidualModelBoundary Jc ∧
              ∃ D : ResidualTubePair cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) Jc, AllAnnularOverlaps D ∧ AllOriginalNormalTransitions D ∧ AllOriginalFootLoops D ∧ AllOriginalFootProducts D ∧ AllOriginalFootCells D ∧ AllOriginalAttachingCollars D ∧
              ∃ B : ∀ i,BranchPacket D i,∃ H : SeparatedOriginalCollars D B,∃ _W : FiniteAttachingWindows D B H,∃ L : WindowLocalizedResidualTubes D B H,∃ N : PhysicalOpenNeighborhood D B H L,∃ G : MarkedPatchGluing D B H L N,∃ R : SourceImageRealization D B H L N G,∃ K : OriginalCanonicalTubePair D B H L N G R,∃ _P : CanonicalPatchRebuild D B H L N G R K,AllOriginalNativeLinearizations D B ∧ Nonempty (AllOriginalCrossCollapses D B H L) ∧ AllOriginalKFootIsotopies D B ∧
                ∃ Qiso : ∀ i, OriginalKFootBranch (branchBundle D i (B i)),
                  ∃ A : SupportedKTubePair D B H Qiso,
                    AllOriginalSupportedEndpointCollars D B H Qiso
                      A.aggregate A.capRoom A.opposingRoom ∧
                    ∃ E : ∀ i, OriginalSupportedEndpointCollar D B H Qiso
                        A.aggregate A.capRoom A.opposingRoom i,
                      ∃ M : SupportedEndpointMatchingWindows D B H Qiso
                          A.aggregate A.capRoom A.opposingRoom E (fun i => (E i).eps) (fun i => (E i).eta),
                        Nonempty (SupportedOverlapLocalization D B H Qiso A.aggregate A.capRoom
                          A.opposingRoom E (fun i => (E i).eps) (fun i => (E i).eta) M) ∧
                        ∃ Cx : AllOriginalCrossCollapses D B H L,
                          ∃ Cs : SupportedCrossOverlapScaling D B H L Cx Qiso A.aggregate
                              A.capRoom A.opposingRoom E,
                            Nonempty (SupportedInnerEndpointCollars D B H Qiso A.aggregate
                              A.capRoom A.opposingRoom E (crossEpsBound D B H L Cx)
                              (crossEtaBound D B H L Cx) Cs.matching Cs.localization) ∧
                            Nonempty (SupportedTwoStageSDR 1 r D B H L Cx Qiso A.aggregate
                              A.capRoom A.opposingRoom E Cs) ∧
                            ∃ sdr : SupportedTwoStageSDR 1 r D B H L Cx Qiso A.aggregate
                                A.capRoom A.opposingRoom E Cs,
                              ∃ Pcap : IsolatedDoublePointPacket cap (closedBall (0:ℂ) 1),
                                ∃ Gcap : CompatiblePlumbingData cap (closedBall (0:ℂ) 1) Pcap,
                                  (∀ rmax : ℝ, 0 < rmax →
                                    ∃ (aCut rCut : ℝ) (haCut : CutRadius Gcap aCut),
                                      0 < rCut ∧ rCut < min rmax Gcap.rho ∧
                                      ∃ Rc : RealizedCut Gcap aCut rCut haCut,
                                        Set.range Rc.realization ⊆
                                          ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                            sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho) ∧
                                  NormalizedRealizedWithProtectedMixedHits cap g (closedBall (0:ℂ) r) Pcap Gcap
                                    (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                    sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho) (ieMarkedChart T v hT j) (β:ℂ) (a/2) a Qc ∧
                                  Nonempty (MarkedBoundaryFrame cap (ieMarkedChart T v hT j) (β:ℂ)) ∧
                                  Nonempty (MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2)) ∧
                                  (∀ S : MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2),
                                    Nonempty (MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S)) ∧
                                  ∀ (S : MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2))
                                    (R : MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S),
                                    Nonempty (PlacedMarkedBoundary cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S R
                                      (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                        sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho))
/-- Original witness supplies smooth g; same old cap/data are strengthened. -/
def originalMixedHitFromWitnessTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ F g : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g →
      OriginalProtectedFieldEulerReady T hT w g → OriginalMixedHitReady T hT w g

/-- ORIGINAL-ONLY: no continuation, cap-family, K/clearance or new Ready success input. -/
def originalMixedHitPairTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
      selfTriples g (OriginalExpandedDisk T w : Set ℂ)=∅ ∧
      (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
      (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      OriginalMixedHitReady T hT w g

def originalMixedHitForgetTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1),
    OriginalMixedHitReady T hT w g → OriginalProtectedFieldEulerReady T hT w g

def originalMixedHitPairForgetTarget : Prop :=
  originalMixedHitPairTarget → originalProtectedFieldEulerPairTarget

/-- COMPLETE recursive literal; no Ready, normalization, witness or new-family wrapper. -/
def originalMixedHitPairLiteralTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      (letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let z0 := (originalDiskGluing T w (originalHit T w) : ℂ)
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    let neg := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let E := c.toPartialEquiv '' unitTorus
    Continuous F ∧
    (∀ y, F (originalDiskGluing T w y) = truncC3Map T w y) ∧
    range F = range (truncC3Map T w) ∧
    ContMDiff IPlane JFour ∞ g ∧
    (∀ z ∈ (OriginalExpandedDisk T w : Set ℂ), Injective (mfderiv IPlane JFour g z)) ∧
    (∀ z, JFour.IsInteriorPoint (g z)) ∧ Continuous g ∧
    ∃ r : ℝ, 0<r ∧ closedBall z0 r ⊆ ball 0 R ∧
      (g =ᶠ[𝓝 z0] F) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ ball 0 (3*R) ∧
        (∀ z, z∉C → g =ᶠ[𝓝 z] F) ∧
        ∃ H : ContinuousMap (unitInterval × ℂ) (ieSet T (T.children 1 w).1),
          (∀ z, H (0,z)=F z ∧ H (1,z)=g z) ∧
          (∀ t z, z∈closedBall z0 r → H (t,z)=F z) ∧
          (∀ t z, z∉ball 0 (3*R) → H (t,z)=F z) ∧
          (∀ t z, z∈(OriginalExpandedDisk T w : Set ℂ) → (H (t,z)∈E ↔ z=z0)) ∧
          (∀ t, OriginalSingleTorusIncidence c (crossingAngles neg).1
            (-(crossingAngles neg).2)
            (fun y : OriginalExpandedDisk T w => H (t,(y:ℂ)))
            (originalDiskGluing T w (originalHit T w))) ∧
          OriginalSingleTorusIncidence c (crossingAngles neg).1
            (-(crossingAngles neg).2)
            (fun y : OriginalExpandedDisk T w => g (y:ℂ))
            (originalDiskGluing T w (originalHit T w)) ∧
          ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
            (1/8,7/36)∈ψ.source ∧
            ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w) ∧
            (∀ x∈ψ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
              (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) neg x) ∧
            0 < sourcePlaneDet
              (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (1,0))
              (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (0,1)) ∧
            (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ
              =ᶠ[𝓝 nativeCrossing] nativeTrack c neg) ∧
            MDifferentiableAt 𝓘(ℝ,E2) JFour
              (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ) nativeCrossing ∧
            NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
              (originalTorusPatch c (crossingAngles neg).1 (-(crossingAngles neg).2))
              (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ) 0 nativeCrossing) ∧
      NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
      selfTriples g (OriginalExpandedDisk T w : Set ℂ)=∅ ∧
      (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
      (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      (letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  ∃ (d0 cap : ℂ → ieSet T v) (a : ℝ),
    0 < a ∧ a < TorusNeighborhood.collarWidth/2 ∧ a < 1 ∧
    ContMDiff IPlane JFour ∞ d0 ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d0 z)) ∧
    ContMDiff IPlane JFour ∞ cap ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour cap z)) ∧
    (∀ z:ℂ, JFour.IsInteriorPoint (cap z)) ∧
    NativeSelfTransverse cap (closedBall (0:ℂ) 1) ∧
    selfTriples cap (closedBall (0:ℂ) 1)=∅ ∧
    (selfPairs cap (closedBall (0:ℂ) 1)).Finite ∧
    ActualPairInvolution cap (closedBall (0:ℂ) 1) ∧
    (doublePointImages cap (closedBall (0:ℂ) 1)).Finite ∧
    RelativeReplacement d0 cap (ball (0:ℂ) (1-a/2)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 →
      d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
      cap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
    InjOn cap (compactSourceCollar (a/4)) ∧
    (∀ z:Circle, fVal T v (cap (z:ℂ)) =
      TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    (∀ z:ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    Disjoint (cap '' closedBall (0:ℂ) 1)
      (g '' sphere (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))) ∧
    {z:ℂ | z∈closedBall (0:ℂ) 1 ∧ cap z∈g '' (OriginalExpandedDisk T w : Set ℂ)}.Finite ∧
    {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧ p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧
      cap p.1 = g p.2}.Finite ∧
    PlaneMixedSurjectiveOn cap g (closedBall (0:ℂ) 1 ×ˢ (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ), ∀ h : g y=cap x,
      IsCompl (mfderiv IPlane JFour cap x).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
    ActualFixedSheetTransverseStep.NativeMixedSurjectiveOn cap
      (g ∘ (fun p : DifferentialGeometry.Topology.CellBoundary 3 =>
        ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) • CompressionSphere.sxy p))
      (closedBall (0:ℂ) 1 ×ˢ univ) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ x'∈closedBall (0:ℂ) 1,
      ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
        x≠x' → cap x=cap x' → cap x=g y → False)
 ∧
    Disjoint (cap '' closedBall (0:ℂ) 1) (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ y'∈(OriginalExpandedDisk T w : Set ℂ), y≠y' → g y=g y' → cap x=g y → False)
 ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ _h : cap x=g y, Nonempty (IsolatedMixedPlumbing cap g (closedBall (0:ℂ) 1)
        (OriginalExpandedDisk T w : Set ℂ) x y (cap x))) ∧
    Injective (fun z : {z : ℂ × ℂ // z.1∈closedBall (0:ℂ) 1 ∧
      z.2∈(OriginalExpandedDisk T w : Set ℂ) ∧ cap z.1=g z.2} => cap z.val.1)
 ∧
    ∃ Q : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1)
      (OriginalExpandedDisk T w : Set ℂ),
      (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧
      BoundarySelfClean cap ∧ FullSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧
      Nonempty (FiniteSelfPlumbingFamily cap g (closedBall (0:ℂ) 1)
        (OriginalExpandedDisk T w : Set ℂ) Q) ∧
      ∃ r : ℝ, FiniteKinkPorts.outerRadius (T.kinkCount 2 w)<r ∧
        r<(1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ∧
        (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
          ‖p.val.2‖<r) ∧ CutBoundaryClean g r (OriginalExpandedDisk T w : Set ℂ) ∧
        Nonempty (FiniteSelfAvoidingAtlas g (closedBall (0:ℂ) r)
          ((cap '' closedBall (0:ℂ) 1)∪
            ⋃ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
              mixedCell (Q.localData p))) ∧
        ∃ Qc : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
          (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            Nonempty (ClosedMixedPairRecognition (Qc.localData p))) ∧
          (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            closedBall p.val.2 (Qc.localData p).plumbing.radius⊆interior (closedBall (0:ℂ) r)) ∧
          {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧
            p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧ cap p.1=g p.2}=
          {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧
            p.2∈closedBall (0:ℂ) r ∧ cap p.1=g p.2} ∧
          ∃ J : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            ∃ Jc : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
              Jc.mixed=J.mixed ∧ Jc.opposingSelf=J.opposingSelf ∧
              (∀ q, Disjoint (Jc.capSelf.localData q).localData.neighborhood
                (g '' closedBall (0:ℂ) r)) ∧ WholeSourceRecognition Jc ∧ ResidualEmbedded Jc ∧ ResidualSourceBoundary Jc ∧ ResidualModelBoundary Jc ∧
              ∃ D : ResidualTubePair cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) Jc, AllAnnularOverlaps D ∧ AllOriginalNormalTransitions D ∧ AllOriginalFootLoops D ∧ AllOriginalFootProducts D ∧ AllOriginalFootCells D ∧ AllOriginalAttachingCollars D ∧
              ∃ B : ∀ i,BranchPacket D i,∃ H : SeparatedOriginalCollars D B,∃ _W : FiniteAttachingWindows D B H,∃ L : WindowLocalizedResidualTubes D B H,∃ N : PhysicalOpenNeighborhood D B H L,∃ G : MarkedPatchGluing D B H L N,∃ R : SourceImageRealization D B H L N G,∃ K : OriginalCanonicalTubePair D B H L N G R,∃ _P : CanonicalPatchRebuild D B H L N G R K,AllOriginalNativeLinearizations D B ∧ Nonempty (AllOriginalCrossCollapses D B H L) ∧ AllOriginalKFootIsotopies D B ∧
                ∃ Qiso : ∀ i, OriginalKFootBranch (branchBundle D i (B i)),
                  ∃ A : SupportedKTubePair D B H Qiso,
                    AllOriginalSupportedEndpointCollars D B H Qiso
                      A.aggregate A.capRoom A.opposingRoom ∧
                    ∃ E : ∀ i, OriginalSupportedEndpointCollar D B H Qiso
                        A.aggregate A.capRoom A.opposingRoom i,
                      ∃ M : SupportedEndpointMatchingWindows D B H Qiso
                          A.aggregate A.capRoom A.opposingRoom E (fun i => (E i).eps) (fun i => (E i).eta),
                        Nonempty (SupportedOverlapLocalization D B H Qiso A.aggregate A.capRoom
                          A.opposingRoom E (fun i => (E i).eps) (fun i => (E i).eta) M) ∧
                        ∃ Cx : AllOriginalCrossCollapses D B H L,
                          ∃ Cs : SupportedCrossOverlapScaling D B H L Cx Qiso A.aggregate
                              A.capRoom A.opposingRoom E,
                            Nonempty (SupportedInnerEndpointCollars D B H Qiso A.aggregate
                              A.capRoom A.opposingRoom E (crossEpsBound D B H L Cx)
                              (crossEtaBound D B H L Cx) Cs.matching Cs.localization) ∧
                            Nonempty (SupportedTwoStageSDR 1 r D B H L Cx Qiso A.aggregate
                              A.capRoom A.opposingRoom E Cs) ∧
                            ∃ sdr : SupportedTwoStageSDR 1 r D B H L Cx Qiso A.aggregate
                                A.capRoom A.opposingRoom E Cs,
                              ∃ Pcap : IsolatedDoublePointPacket cap (closedBall (0:ℂ) 1),
                                ∃ Gcap : CompatiblePlumbingData cap (closedBall (0:ℂ) 1) Pcap,
                                  (∀ rmax : ℝ, 0 < rmax →
                                    ∃ (aCut rCut : ℝ) (haCut : CutRadius Gcap aCut),
                                      0 < rCut ∧ rCut < min rmax Gcap.rho ∧
                                      ∃ Rc : RealizedCut Gcap aCut rCut haCut,
                                        Set.range Rc.realization ⊆
                                          ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                            sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho) ∧
                                  (let aOriginal := a
                                   let C : Set ℂ := closedBall (0:ℂ) r
                                   let P := Pcap
                                   let G := Gcap
                                   let U : Set _ := (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                    sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho)
                                   let c := ieMarkedChart T v hT j
                                   let β : ℂ := (β:ℂ)
                                   let Qmix : FiniteMixedPlumbingFamily cap g disk C := Qc
                                   let a := a/2
                                   ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
      ∃ Z : GlobalNormalization G ε N, ∃ G' : CompatiblePlumbingData cap disk P,
      G'.H = finalMap Z ∧ G'.jets.free.H = finalMap Z ∧
      G'.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.jets.free.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.rho = min G.rho (ε/2) ∧ G'.jets.free.rho = min G.rho (ε/2) ∧
      G'.delta = min G.delta (ε/2) ∧ G'.jets.rooms = G.jets.rooms ∧
      (∀ i, (G'.jets.left i).change = canonicalChange
        (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ i, (G'.jets.right i).change = canonicalChange
        (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ i, plumbingTransition (G'.jets.left i).change (G'.jets.right i).change =
        KinkyPlumbing.signedSwap (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ z ∈ frontier disk, ∀ w : ℂ, G'.H (z,w) = G.H (z,w)) ∧
      (∀ rmax > 0, ∃ (a r : ℝ) (ha : CutRadius G' a),
        0 < r ∧ r < min rmax G'.rho ∧ ∃ Rc : RealizedCut G' a r ha, Set.range Rc.realization ⊆ U) ∧
      (∀ M : MarkedBoundaryFrame cap c β, ∃ D : NormalizedMarkedComparison cap P G' c β M,
        ∀ (u : Circle) (w : ℂ), D.transition u w =
          (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) (0,w)).2) ∧
      (∀ (S : MarkedBoundarySolidTorus cap c β a)
        (R : MarkedBoundaryRefinement cap g C c β a S),
        ∃ Dov : SameGMarkedOverlap cap g C P G' c β a S R U,
          Nonempty (ActualSameGAnnularJetRoom.SameGAnnularJetRoom cap g C P G' c β a S R U Dov) ∧
          (∃ B : ProtectedAmbientCollar Dov,
            letI : Fintype P.representatives := P.representatives_finite.fintype
            let n := Fintype.card P.representatives
            let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
            let sign : Fin n → Bool := fun k =>
              decide (normalDet (G.jets.left (κ.symm k)).change < 0)
            (∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
                0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  Nonempty (ProtectedMarkedWholeCutData Dov B n κ sign aCut rCut haCut Rc)) ∧
            ∃ W : SameGMarkedRadialGauge Dov,(∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
                0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  Nonempty (ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc)) ∧
            (∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut) (hrCut : 0 < rCut),
                rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  ∃ Q : ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc,
                    ∀ (M : MarkedBoundaryFrame cap c β)
                      (D : NormalizedMarkedComparison cap P G' c β M),
                      Nonempty (RoundMarkerPullbackData Q hrCut D)))) ∧
      (letI : Fintype P.representatives := P.representatives_finite.fintype
       let n := Fintype.card P.representatives
       let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
       let sign : Fin n → Bool := fun k =>
         decide (normalDet (G.jets.left (κ.symm k)).change < 0)
       ∀ rmax : ℝ, 0 < rmax →
         ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
           0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
           ∃ Rc : RealizedCut G' aCut rCut haCut,
             Set.range Rc.realization ⊆ U ∧
             Nonempty (UnitWholeOuterMarkData cap P G' aCut rCut haCut n κ sign Rc)) ∧
      (∃ E : SameGGlobalPushOffData G',
        (∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U) ∧
        ∀ (S : MarkedBoundarySolidTorus cap c β a)
          (R : MarkedBoundaryRefinement cap g C c β a S)
          (Dov : SameGMarkedOverlap cap g C P G' c β a S R U)
          (B : ProtectedAmbientCollar Dov) (M : MarkedBoundaryFrame cap c β)
          (D : NormalizedMarkedComparison cap P G' c β M),
          ∃ L : SameGProtectedNormalFieldData Dov B M D E,
            ∀ u ∈ disk, G'.H (u,L.h u) ∈ U) ∧
                                   (∀ caller : ℝ, 0<caller →
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ (interior sourceDisk ∩ G'.Omega) \ (protectedSource aOriginal) ∧
      (∀ p : MixedPairs cap g sourceDisk C, χ =ᶠ[𝓝 p.val.1] fun _ => 1) ∧
      ∃ V : Set ℂ, IsOpen V ∧ (protectedSource aOriginal) ⊆ V ∧ EqOn χ (fun _ => 0) V ∧
      ∃ ε : ℝ, ∃ hε : 0 < ε, ε < min caller G'.rho ∧
      ContMDiffOn (IPlane.prod IPlane) JFour ∞
        (fun p : ℂ × ℂ => maskedParallel G' χ p.2 p.1)
        (univ ×ˢ ball (0 : ℂ) ε) ∧
      ∃ e : ∀ v : ball (0 : ℂ) ε,
        MixedPairs cap g sourceDisk C ≃
          MixedPairs (maskedParallel G' χ v.val) g sourceDisk C,
        (let v0 : ball (0 : ℂ) ε := ⟨0, mem_ball_self hε⟩
         ∀ p, (e v0 p).val = p.val) ∧
        Continuous (fun p : ball (0 : ℂ) ε × MixedPairs cap g sourceDisk C =>
          (e p.1 p.2).val) ∧
        (∀ (v : ball (0 : ℂ) ε) (p : MixedPairs cap g sourceDisk C),
          χ (e v p).val.1 = 1 ∧
          (e v p).val.1 ∈ interior sourceDisk ∧
          (e v p).val.2 ∈ interior C ∧
          dist (e v p).val.1 p.val.1 < (Qmix.localData p).plumbing.radius / 2 ∧
          dist (e v p).val.2 p.val.2 < (Qmix.localData p).plumbing.radius / 2 ∧
          maskedParallel G' χ v.val (e v p).val.1 ∈ (Qmix.localData p).neighborhood) ∧
        (∀ (v w : ball (0 : ℂ) ε) (p q : MixedPairs cap g sourceDisk C),
          maskedParallel G' χ v.val (e v p).val.1 =
            maskedParallel G' χ w.val (e w q).val.1 → p = q ∧ v = w) ∧
        (∀ v : ball (0 : ℂ) ε,
          ContMDiff IPlane JFour ∞ (maskedParallel G' χ v.val) ∧
          (∀ z ∈ sourceDisk, Injective
            (mfderiv IPlane JFour (maskedParallel G' χ v.val) z)) ∧
          PlaneMixedSurjectiveOn (maskedParallel G' χ v.val) g (sourceDisk ×ˢ C) ∧
          maskedParallel G' χ v.val '' sourceDisk ⊆ U ∧
          (∀ z ∈ V, maskedParallel G' χ v.val =ᶠ[𝓝 z] cap) ∧
          ∃ H : C(unitInterval × ℂ, ieSet T (T.children 1 w).1),
            (∀ z, H (0,z) = cap z ∧ H (1,z) = maskedParallel G' χ v.val z) ∧
            (∀ t z, H (t,z) = maskedParallel G' χ ((t : ℝ) • v.val) z) ∧
            ∀ t z, z ∈ V → H (t,z) = cap z))) ∧
                                  Nonempty (MarkedBoundaryFrame cap (ieMarkedChart T v hT j) (β:ℂ)) ∧
                                  Nonempty (MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2)) ∧
                                  (∀ S : MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2),
                                    Nonempty (MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S)) ∧
                                  ∀ (S : MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2))
                                    (R : MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S),
                                    Nonempty (PlacedMarkedBoundary cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S R
                                      (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                        sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho)))

end Poincare4D.ActualOriginalMixedHitApplication
