import OriginalRepairedFamily
import OriginalProtectedFieldConsumer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalRepairedCapApplication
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


open ActualOriginalProtectedFieldEuler
open ActualUnitCapSelfPairPreservation ActualRepairedCapNativeLedger
open ActualUnitCapTorusAngularExtension ActualWhitneyBoundaryFraming
open ActualIntegerFramingObstruction
/-- Exact full old Ready body, with its actual witnesses made explicit.
The fold theorem below is rfl; no old field or callback is dropped. -/
def OriginalProtectedOldBody (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g d0 cap : ℂ → ieSet T (T.children 1 w).1) (a : ℝ) : Prop :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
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
                                NormalizedRealizedWithProtectedFieldEuler cap g (closedBall (0:ℂ) r) Pcap Gcap
                                  (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                  sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho) (ieMarkedChart T v hT j) (β:ℂ) (a/2) ∧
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



theorem original_old_ready_iff_witnesses (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) :
    OriginalProtectedFieldEulerReady T hT w g ↔
      ∃ (d0 cap : ℂ → ieSet T (T.children 1 w).1) (a : ℝ),
        OriginalProtectedOldBody T hT w g d0 cap a := Iff.rfl

def originalRepairedWitnessApplicationTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (caller : ℝ), 0 < caller →
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let c := ieMarkedChart T v hT j
    let beta := (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j) : ℂ)
    let C : Set ℂ := OriginalExpandedDisk T w
    ∃ F g : ℂ → ieSet T v,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g C ∧
      selfTriples g C = ∅ ∧
      (selfPairs g C).Finite ∧
      ActualPairInvolution g C ∧
      (doublePointImages g C).Finite ∧
      ∃ (d0 cap : ℂ → ieSet T v) (aOld : ℝ)
        (hOld : OriginalProtectedOldBody T hT w g d0 cap aOld),
        let hc : ContMDiff IPlane JFour ∞ cap := hOld.2.2.2.2.2.1
        let theta0 : Circle := 1
        let a : ℝ := aOld / 2
        let U : Set (ieSet T v) := JFour.interior (ieSet T v) \ (g '' C)
        IsOpen U ∧
        (∀ x ∈ U, JFour.IsInteriorPoint x) ∧
        Disjoint U (g '' C) ∧
        cap (theta0 : ℂ) ∈ U ∧
        NativeCapLedger cap g C ∧
        (∀ x ∈ disk, ∀ y ∈ C, cap x = g y →
          x ∈ interior disk ∧ y ∈ interior C) ∧
        ∃ (M : MarkedBoundaryFrame cap c beta)
          (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
          (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller),
          (∀ m : ℤ, RepairedNativeLedger R m) ∧
          (∀ (m : ℤ) (z : ℂ), z ∈ disk →
            JFour.IsInteriorPoint ((R.repaired.F.L m).capNew z)) ∧
          let FF := R.repaired.F
          let m : ℤ := FF.common.s * Dold.winding.value
          ∃ A : UnitCapTorusAngularData (FF.L m) (FF.Sec m),
            (FF.Match m).integer.winding.value = 0 ∧
            HasNonzeroExtension A.sigmaAngular


end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.original_old_ready_iff_witnesses
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.originalRepairedWitnessApplicationTarget
