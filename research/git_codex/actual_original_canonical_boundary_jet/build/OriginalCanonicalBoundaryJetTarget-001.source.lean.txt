import CanonicalBoundaryJetTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalCanonicalBoundaryJet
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

open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

/-- The SAME retained normalization witnesses and actual comparison, now with
the actual OLD-map derivative formula at EVERY original boundary point. No G' rechoice is licensed by the from-ready proof. -/
def NormalizedRealizedWithBoundaryJet (cap : ℂ → X)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (U : Set X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) : Prop :=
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
      ∀ M : MarkedBoundaryFrame cap c β, ∃ D : NormalizedMarkedComparison cap P G' c β M,
        ∀ (u : Circle) (w : ℂ), D.transition u w =
          (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) (0,w)).2

/-- ENTIRE same-original ledger, with actual finite supported K coordinate/physical
rooms and exact all-parameter endpoint collars appended. Old maps/frames retained
as data; the new parametrizations carry their own transported derivative. -/
def OriginalCanonicalBoundaryJetReady (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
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
                                  NormalizedRealizedWithBoundaryJet cap Pcap Gcap
                                    (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                    sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho) (ieMarkedChart T v hT j) (β:ℂ) ∧
                                  Nonempty (MarkedBoundaryFrame cap (ieMarkedChart T v hT j) (β:ℂ))

/-- Only original tree inputs; preserve the actual selected cap and normalization. -/
def originalCanonicalBoundaryJetFromReadyTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ g : ℂ → ieSet T (T.children 1 w).1,
      OriginalSameCapMarkedComparisonReady T hT w g → OriginalCanonicalBoundaryJetReady T hT w g

def originalCanonicalBoundaryJetPairTarget : Prop :=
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
      OriginalCanonicalBoundaryJetReady T hT w g

def originalCanonicalBoundaryJetForgetTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1), OriginalCanonicalBoundaryJetReady T hT w g →
      OriginalSameCapMarkedComparisonReady T hT w g

def originalCanonicalBoundaryJetPairForgetTarget : Prop :=
  originalCanonicalBoundaryJetPairTarget → originalSameCapMarkedComparisonPairTarget

end Poincare4D.ActualOriginalCanonicalBoundaryJet
#print axioms Poincare4D.ActualOriginalCanonicalBoundaryJet.originalCanonicalBoundaryJetPairTarget
