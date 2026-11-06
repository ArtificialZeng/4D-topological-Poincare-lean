import NativeWhitneyLowerMiddleSmoothGermTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyLowerMiddleSmoothGerm
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneySignedEdgePaste (signedEdgePasteStart)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneySmoothBoundarySplice (signedSpliceSource signedSpliceNative originalSpliceMiddle)

theorem nativeWhitneyLowerMiddleSmoothGerm_exact :
    nativeWhitneyLowerMiddleSmoothGermTarget ↔
  (∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (S : CellBoundary 3 → X) (Γ : ℝ → CellBoundary 3)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U : Set X) (ρ l u : ℝ),
    let γ := e ∘ Γ
    nativeMiddleArcChartProperty Φ W U (range S) ρ l u (S ∘ e.symm) γ (S ∘ Γ) →
    (∀ t ∈ Ioo l u, β (signedSpliceSource false t) = S (Γ t)) →
    let v : ℝ → VFour := fun t =>
      mfderiv TubeModel JFour Φ (γ t,0) (Complex.I * fderiv ℝ γ t (1 : ℝ),0)
    ∀ t ∈ Ioo l u,
      (fun s => β (signedSpliceSource false s)) =ᶠ[𝓝 t] (fun s => Φ (γ s,0)) ∧
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative β false v) t) := Iff.rfl

theorem nativeWhitneyProtectedLowerMiddleSmoothGerm_exact :
    nativeWhitneyProtectedLowerMiddleSmoothGermTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j),
    let a := signedEdgePasteStart D.η
    Icc a (1-a) ⊆ Ioo D.l D.u ∧
    (∀ t ∈ Ioo D.l D.u,
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative D.β false (originalSpliceMiddle D false)) t) ∧
    ∀ t ∈ Icc a (1-a),
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative D.β false (originalSpliceMiddle D false)) t) := Iff.rfl

end Poincare4D.ActualNativeWhitneyLowerMiddleSmoothGerm
#print axioms Poincare4D.ActualNativeWhitneyLowerMiddleSmoothGerm.nativeWhitneyLowerMiddleSmoothGerm_exact
#print axioms Poincare4D.ActualNativeWhitneyLowerMiddleSmoothGerm.nativeWhitneyProtectedLowerMiddleSmoothGerm_exact
