import NativeWhitneySpliceTerminalTubeTarget
import NativeWhitneyAddedMixedCellFamilyTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTerminalTubeProtected
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame)
open ActualNativeWhitneyTwistSphereReadRetained (correctedAddedHitGeometry)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs sphereDoubleImages)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySmoothSpliceTransport (correctedSpliceDisk correctedSpliceLift)
open ActualNativeWhitneySpliceTerminalTube (CorrectedContinuousFrameTube terminalMarkedTubeProperty)

section Selected

variable {X ι : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
  {E : ι ≃ expandedSphereHits S g R} {i j : ι}
  {D : ProtectedOriginalSignedBoundaryData S g R E i j}
  {C : CorrectedOriginalWhitneyData D}
  {w : ∀ z : complexLens, DiskNormalQuotient (correctedSpliceDisk C) z}
  {F : WhitneyContinuousNormalFrame C.coordinates w}

/-- The supplied physical tube is restricted with the same actual coordinate
maps and room. The smaller closed product lies in the old open product. -/
def correctedFrameTubeRestriction (P P' : CorrectedContinuousFrameTube C w F) (K : Set X) : Prop :=
  P'.T = P.T ∧ P'.H = P.H ∧ P'.U = P.U ∧ P'.V = P.V ∧
  closure P'.W ⊆ P.W ∧ P'.radius < P.radius ∧
  Disjoint ((P'.T.map ∘ P'.H) '' (closure P'.W ×ˢ closedBall (0 : ℂ) P'.radius)) K

def terminalTubeFirstRead
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)))
    (P : CorrectedContinuousFrameTube C w F) : Prop :=
  ∀ p : Frontier,
    (⟨frontierBase p,Submodule.Quotient.mk
      (mfderiv IPlane JFour (fun a : ℂ => P.T.map (P.H (↑(frontierBase p),a))) 0 (1 : ℂ))⟩ :
      NormalTotal (correctedSpliceDisk C) complexLens) =
    ⟨frontierBase p,Submodule.Quotient.mk (correctedSpliceLift C v 1 p)⟩

end Selected

def nativeWhitneyCorrectedFrameTubeAvoidCompactTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D)
    (w : ∀ z : complexLens, DiskNormalQuotient (correctedSpliceDisk C) z)
    (F : WhitneyContinuousNormalFrame C.coordinates w)
    (P : CorrectedContinuousFrameTube C w F) (K : Set X),
    IsCompact K → Disjoint K (correctedSpliceDisk C '' frontier complexLens) →
    ∃ P' : CorrectedContinuousFrameTube C w F, correctedFrameTubeRestriction P P' K

def nativeWhitneyTerminalTubeProtectedTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p))),
    terminalMarkedTubeProperty C v →
    ContMDiff SphereModel JFour ∞ S → (∀ s, Injective (mfderiv SphereModel JFour S s)) →
    Continuous g → (spherePairs S).Finite → correctedAddedHitGeometry C →
    let d := correctedSpliceDisk C
    let center := fun q : addedSource C.m => d (lowerTwistFitSource C.δ q.val)
    let protectedSet := d '' frontier complexLens ∪
      (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)
    ∃ (w : ∀ z : complexLens, DiskNormalQuotient d z)
      (F : WhitneyContinuousNormalFrame C.coordinates w)
      (P : CorrectedContinuousFrameTube C w F)
      (s : addedSource C.m → CellBoundary 3)
      (h : ∀ q : addedSource C.m, S (s q) = center q)
      (rooms : addedSource C.m → Set X)
      (cells : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (rooms q))
      (P' : CorrectedContinuousFrameTube C w F),
      Continuous (fun z : complexLens => (⟨z,w z⟩ : NormalTotal d complexLens)) ∧
      (∀ z, w z ≠ 0) ∧
      (∀ p : Frontier, (⟨frontierBase p,w (frontierBase p)⟩ : NormalTotal d complexLens) =
        ⟨frontierBase p,Submodule.Quotient.mk (correctedSpliceLift C v 1 p)⟩) ∧
      terminalTubeFirstRead v P ∧
      (addedSource C.m).Finite ∧ Injective center ∧
      (∀ q, IsOpen (rooms q) ∧ center q ∈ rooms q ∧ Disjoint (rooms q) protectedSet) ∧
      Pairwise (fun q q' => Disjoint (rooms q) (rooms q')) ∧
      Pairwise (fun q q' => Disjoint (mixedCell (cells q).plumbing) (mixedCell (cells q').plumbing)) ∧
      IsCompact (⋃ q, mixedCell (cells q).plumbing) ∧
      Disjoint (⋃ q, mixedCell (cells q).plumbing) protectedSet ∧
      correctedFrameTubeRestriction P P' (⋃ q, mixedCell (cells q).plumbing) ∧
      terminalTubeFirstRead v P'

end Poincare4D.ActualNativeWhitneyTerminalTubeProtected
#print axioms Poincare4D.ActualNativeWhitneyTerminalTubeProtected.nativeWhitneyCorrectedFrameTubeAvoidCompactTarget
#print axioms Poincare4D.ActualNativeWhitneyTerminalTubeProtected.nativeWhitneyTerminalTubeProtectedTarget
