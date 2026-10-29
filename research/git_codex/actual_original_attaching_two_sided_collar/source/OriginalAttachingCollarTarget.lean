import AttachingCollarTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalAttachingCollar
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
open ActualOriginalFootProduct ActualOriginalFootCell

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Every selected old A/D/E/loop/K is preserved, and supplied with actual
physical cell/frontier and entire old-tube annular attachment. -/
def ActualCollarReady {f g : ℂ → X} {A B : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedMixedPlumbing f g A B x y q)
    {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
    {center : ℂ} {right : Bool}
    (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right) : Prop :=
  ∀ D : AnnularNormalTransition center A,NativeNormalComparison A D →
    ∀ E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right,
      FootLoopCertificate A D E → ∀ K : FootProductReparam E,
        ∀ Q : FootCellAttachment P E K,∀ O : FootResidualOverlap A E K,
          Nonempty (TwoSidedAttachingCollar P A E K Q O)

def AllOriginalAttachingCollars {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
    (D : ResidualTubePair cap g S C J) : Prop :=
  (∀ p, (∀ A : AnnularOverlap D.capFamily D.capTube
      (J.mixed.localData p).plumbing.normalForm.chart (J.mixed.localData p).neighborhood
      p.val.1 (J.mixed.localData p).plumbing.radius (J.mixed.localData p).plumbing.normalForm.radius false, ActualCollarReady (J.mixed.localData p) A) ∧
    (∀ A : AnnularOverlap D.opposingFamily D.opposingTube
      (J.mixed.localData p).plumbing.normalForm.chart (J.mixed.localData p).neighborhood
      p.val.2 (J.mixed.localData p).plumbing.radius (J.mixed.localData p).plumbing.normalForm.radius true, ActualCollarReady (J.mixed.localData p) A)) ∧
  (∀ q, (∀ A : AnnularOverlap D.capFamily D.capTube
      (J.capSelf.localData q).localData.plumbing.normalForm.chart (J.capSelf.localData q).localData.neighborhood
      (J.capSelf.leftPoint q) (J.capSelf.localData q).localData.plumbing.radius
      (J.capSelf.localData q).localData.plumbing.normalForm.radius false, ActualCollarReady ((J.capSelf.localData q).localData) A) ∧
    (∀ A : AnnularOverlap D.capFamily D.capTube
      (J.capSelf.localData q).localData.plumbing.normalForm.chart (J.capSelf.localData q).localData.neighborhood
      (J.capSelf.rightPoint q) (J.capSelf.localData q).localData.plumbing.radius
      (J.capSelf.localData q).localData.plumbing.normalForm.radius true, ActualCollarReady ((J.capSelf.localData q).localData) A)) ∧
  (∀ q, (∀ A : AnnularOverlap D.opposingFamily D.opposingTube
      (J.opposingSelf.localData q).localData.plumbing.normalForm.chart (J.opposingSelf.localData q).localData.neighborhood
      (J.opposingSelf.leftPoint q) (J.opposingSelf.localData q).localData.plumbing.radius
      (J.opposingSelf.localData q).localData.plumbing.normalForm.radius false, ActualCollarReady ((J.opposingSelf.localData q).localData) A) ∧
    (∀ A : AnnularOverlap D.opposingFamily D.opposingTube
      (J.opposingSelf.localData q).localData.plumbing.normalForm.chart (J.opposingSelf.localData q).localData.neighborhood
      (J.opposingSelf.rightPoint q) (J.opposingSelf.localData q).localData.plumbing.radius
      (J.opposingSelf.localData q).localData.plumbing.normalForm.radius true, ActualCollarReady ((J.opposingSelf.localData q).localData) A))

/-- SAME actual full cap/d0/a/mixed Q and cap-self-family fields, with an
additional actual clean source cut. No old source K or map is redefined. -/
def OriginalAttachingCollarCapReady (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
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
              ∃ D : ResidualTubePair cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) Jc, AllAnnularOverlaps D ∧ AllOriginalNormalTransitions D ∧ AllOriginalFootLoops D ∧ AllOriginalFootProducts D ∧ AllOriginalFootCells D ∧ AllOriginalAttachingCollars D

/-- Every generic joint input is supplied from the actual original full
packet. Keep SAME maps/r/all old ledger; new joint chart/radius choices explicit. -/
def originalAttachingCollarFromReadyTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ g : ℂ → ieSet T (T.children 1 w).1,
      ActualOriginalFootCell.OriginalFootCellCapReady T hT w g →
      OriginalAttachingCollarCapReady T hT w g

/-- End-to-end: only ORIGINAL tree inputs. The cap is prepared against the SAME
opposing g carrying the ENTIRE original homotopy and native-chart witness. -/
def originalAttachingCollarPairTarget : Prop :=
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
      OriginalAttachingCollarCapReady T hT w g

end Poincare4D.ActualOriginalAttachingCollar
#print axioms Poincare4D.ActualOriginalAttachingCollar.originalAttachingCollarPairTarget
