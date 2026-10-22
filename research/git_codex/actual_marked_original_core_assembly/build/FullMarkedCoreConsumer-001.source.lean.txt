import FullMarkedCore
import CanonicalMarked
import ActualOriginalLensRooms
import RegularLevelOrientationOriginal
import PlumbingPastingOriginalConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualFullLevelMarkedCore
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient ActualRealizedPlumbingCut
open ActualPlumbingCollisionClassification
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualWhitneyCircle ActualCollarImmersionBridge ActualFiniteTripleExclusion
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ActualWholeWhitneyBoundarySection CollarFillingInsertion SameRichCollarGenericDisk
open ActualWholeFiniteCutComparison ActualOriginalOuterMark
open ActualCanonicalPlumbingRealization ActualOriginalLensRoundRooms
open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualDoublePointPlumbing ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy
open ActualCanonicalMarkedFiniteComparison
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth CountableMorseSupplier OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology.Morse ActualRegularLevelOrientation
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem fullLevelMarkedCore_expanded :
  ∀ (P₀ : Type) [TopologicalSpace P₀] [T2Space P₀] [ChartedSpace Euclidean4 P₀]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P₀]
    (U : Opens P₀) (R : OriginalRealization U) (c : ℝ)
    (hr : RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) c),
    let hrI := fun (w : FullLevel U R.function c) (_ : nativeModel.IsInteriorPoint w.val) =>
      hr.1 w.val w.property
    let hrB := original_bottom_regular U R.function R.bottom_function R.top_function
      R.bottom_baseline c hr
    let hrT := original_top_regular U R.function R.bottom_function R.top_function
      R.top_baseline c hr
    let _ := actualFullLevelSmoothChartedSpace U R.function R.data.smooth c hrI hrB hrT
    let _ := actualFullLevel_isManifold U R.function R.data.smooth c hrI hrB hrT
    ∀ (r s : ℝ) (O : Opens (FullLevel U R.function c))
      (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
      (Q : Opens (FullLevel U R.function c))
      (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
      (a : NormalBall r) (b : NormalBall s)
      (A : TubeArcData O T Q S a b)
      (D : C(ClosedDisk,FullLevel U R.function c)),
      (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) →
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      RichBoundaryGeometry W ∧ ∃ e : Lens ≃ₜ ClosedDisk,
      BoundaryComparison e ∧ ∃ F : C(Lens,FullLevel U R.function c),
      (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
      (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
      ∃ N : Set WholeWhitneyCollar.Plane, IsOpen N ∧ frontier lens⊆N ∧ N⊆W.collar.neighborhood ∧
      (∀ z : Lens, z.val∈N → F z=W.collar.map z.val) ∧
      ∃ B : ProtectedGenericDisk W.collar F N,
      ∃ G : CompatiblePlumbingData B.beta complexLens B.points,
      ∃ (n : ℕ) (κ : B.points.representatives ≃ Fin n),
    ∃ ε > 0, ∃ N : ∀ k : BranchLabel B.points,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
    ∃ Z : GlobalNormalization G ε N, ∃ G' : CompatiblePlumbingData B.beta complexLens B.points,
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
          Set.range (fun z : FiniteKinkCore.SourceDisk n => realizedMap R C.equiv (FiniteKinkCore.coreDisk sign z))=B.beta '' complexLens ∧
          (∀ p : CompactParameters complexLens r,
            realizedMap R C.equiv (C.equiv (R.cut.symm (Quotient.mk _ p)))=G'.H p.val) ∧
          (∀ (θ : Circle) (w : closedBall (0:ℂ) (r/2)),
            realizedMap R C.equiv (FiniteKinkPlumbing.outerMark sign (standardOuter n χ hB θ w))=
              G.H (boundaryParameter e θ w).val)
 := by
  exact fullLevelMarkedCoreTarget_holds

#print axioms fullLevelMarkedCore_expanded
end Poincare4D.ActualFullLevelMarkedCore
