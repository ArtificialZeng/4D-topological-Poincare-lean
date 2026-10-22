import CanonicalMarkedConsumer
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualCanonicalMarkedFiniteComparison
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient ActualRealizedPlumbingCut
open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion
open ActualWholeFiniteCutComparison ActualOriginalOuterMark
open ActualCanonicalPlumbingRealization ActualOriginalLensRoundRooms
open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualDoublePointPlumbing ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy

/-- No remaining room-construction premise: all original geometric inputs are retained. -/
def canonicalMarkedFiniteClosedTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (P : IsolatedDoublePointPacket d complexLens)
    (G : CompatiblePlumbingData d complexLens P)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (n : ℕ) (κ : P.representatives ≃ Fin n)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e),
    ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
    ∃ Z : GlobalNormalization G ε N, ∃ G' : CompatiblePlumbingData d complexLens P,
      G'.H=finalMap Z ∧ G'.jets.free.H=finalMap Z ∧
      G'.Omega=G.Omega∩G.jets.free.Omega ∧
      G'.rho=min G.rho (ε/2) ∧ G'.delta=min G.delta (ε/2) ∧
      G'.jets.rooms=G.jets.rooms ∧
      (∀ z∈frontier complexLens, ∀ w : ℂ, G'.H (z,w)=G.H (z,w)) ∧
      ∀ rmax : ℝ, 0<rmax →
      let sign := fun j : Fin n => decide (normalDet (G.jets.left (κ.symm j)).change<0)
      ∃ (a : ℝ) (ha : CutRadius G' a) (r : ℝ),
        0<r ∧ r<min rmax G'.rho ∧ r/2<a ∧
        ∃ (χ : ℂ ≃ₜ ℂ)
          (hB : χ '' closedBall (0:ℂ) (r/2)=closedBall 0 GlobalSelfPlumbing.normalRadius),
          χ 0=0 ∧
          (∀ w, ‖w‖≤r/2 → χ w=(GlobalSelfPlumbing.normalRadius/(r/2)) • star w) ∧
        ∃ (O : Outside G' a r ≃ₜ FiniteKinkPorts.Outside n)
          (L : LocalPieces G' a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign)
          (R : RealizedCut G' a r ha)
          (C : WholeFiniteCutComparison G' a r ha n sign L O R),
          IsClosedEmbedding (realizedMap R C.equiv) ∧
          (∀ p : CompactParameters complexLens r,
            realizedMap R C.equiv (C.equiv (R.cut.symm (Quotient.mk _ p)))=G'.H p.val) ∧
          (∀ (θ : Circle) (w : closedBall (0:ℂ) (r/2)),
            realizedMap R C.equiv (FiniteKinkPlumbing.outerMark sign (standardOuter n χ hB θ w))=
              G.H (boundaryParameter e θ w).val)
end Poincare4D.ActualCanonicalMarkedFiniteComparison
