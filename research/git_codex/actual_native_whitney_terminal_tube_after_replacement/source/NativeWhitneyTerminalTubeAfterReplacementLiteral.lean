import NativeWhitneyTerminalTubeAfterReplacementTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTerminalTubeAfterReplacement
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySmoothSpliceTransport (correctedSpliceDisk correctedSpliceLift)
open ActualNativeWhitneySpliceTerminalTube (CorrectedContinuousFrameTube terminalMarkedTubeProperty)
open ActualNativeWhitneyTerminalTubeProtected (correctedFrameTubeRestriction terminalTubeFirstRead)

theorem nativeWhitneyTerminalTubeAfterReplacementTarget_exact :
    nativeWhitneyTerminalTubeAfterReplacementTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)))
    (w : ∀ z : complexLens, DiskNormalQuotient (correctedSpliceDisk C) z)
    (F : WhitneyContinuousNormalFrame C.coordinates w)
    (P : CorrectedContinuousFrameTube C w F) (β : ℂ → X) (O : Set ℂ) (Q : Set X),
    terminalTubeFirstRead v P →
    IsCompact Q → Disjoint Q (correctedSpliceDisk C '' frontier complexLens) →
    IsCompact (closure O) → closure O ⊆ interior complexLens →
    ContMDiff IPlane JFour ∞ β → EqOn β (correctedSpliceDisk C) (closure O)ᶜ →
    (∀ z ∈ frontier complexLens, ∀ y ∈ complexLens, β z = β y → z = y) →
    terminalTubeAfterReplacementProperty v P β O Q) := Iff.rfl

theorem nativeWhitneyTerminalTubeAfterReplacementFromTubeTarget_exact :
    nativeWhitneyTerminalTubeAfterReplacementFromTubeTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)))
    (β : ℂ → X) (O : Set ℂ) (Q : Set X),
    terminalMarkedTubeProperty C v →
    IsCompact Q → Disjoint Q (correctedSpliceDisk C '' frontier complexLens) →
    IsCompact (closure O) → closure O ⊆ interior complexLens →
    ContMDiff IPlane JFour ∞ β → EqOn β (correctedSpliceDisk C) (closure O)ᶜ →
    (∀ z ∈ frontier complexLens, ∀ y ∈ complexLens, β z = β y → z = y) →
    let d := correctedSpliceDisk C
    ∃ (w : ∀ z : complexLens, DiskNormalQuotient d z)
      (F : WhitneyContinuousNormalFrame C.coordinates w) (P : CorrectedContinuousFrameTube C w F),
      Continuous (fun z : complexLens => (⟨z,w z⟩ : NormalTotal d complexLens)) ∧
      (∀ z, w z ≠ 0) ∧
      (∀ p : Frontier, (⟨frontierBase p,w (frontierBase p)⟩ : NormalTotal d complexLens) =
        ⟨frontierBase p,Submodule.Quotient.mk (correctedSpliceLift C v 1 p)⟩) ∧
      terminalTubeFirstRead v P ∧ terminalTubeAfterReplacementProperty v P β O Q) := Iff.rfl

end Poincare4D.ActualNativeWhitneyTerminalTubeAfterReplacement
#print axioms Poincare4D.ActualNativeWhitneyTerminalTubeAfterReplacement.nativeWhitneyTerminalTubeAfterReplacementTarget_exact
#print axioms Poincare4D.ActualNativeWhitneyTerminalTubeAfterReplacement.nativeWhitneyTerminalTubeAfterReplacementFromTubeTarget_exact
