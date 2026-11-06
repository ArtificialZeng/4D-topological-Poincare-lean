import NativeWhitneyOriginalPairCollarTarget
import NativeWhitneyNullCircleImmersionTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)

namespace Poincare4D.ActualNativeWhitneyOriginalPairImmersion
open WhitneyBoundaryCircle
open WholeWhitneyCollar (Plane Lens lens diam upper planeModel BoundaryComparison
  sourceCornerHomeoZero sourceCornerHomeoOne)
open ActualWhitneyCircle (ClosedDisk)
open ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualNativeWhitneyCollarPaste (nativeCornerPatch)

/-- A relative native interior immersion on the full original lens, for one genuine retained
matched pair. It preserves the same circle, arcs and both original chart-defined corner germs. -/
def nativeWhitneyOriginalPairImmersionTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι),
    0 < R →
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) →
    (∀ z, JFour.IsInteriorPoint (S z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (spherePairs S).Finite → (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    matchedCircleWithBothThickeningsForPairProperty S g R E i j →
    ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (e : C(loopCircle,X))
      (c₀ c₁ : PartialDiffeomorph JFour 𝓘(ℝ,E2 × E2) X (E2 × E2) ∞)
      (η : ℝ) (H : Plane → X) (V : Set Plane),
      Γ 0 = (E i).val.1 ∧ Γ 1 = (E j).val.1 ∧
      Δ 0 = (E i).val.2.val ∧ Δ 1 = (E j).val.2.val ∧
      IsClosedEmbedding e ∧ e.Nullhomotopic ∧
      (∀ t : unitInterval, e (firstHalf t) = S (Γ t) ∧ e (secondHalf t) = g (Δ t)) ∧
      0 < η ∧ η ≤ 1/8 ∧
      IsOpen V ∧ frontier lens ⊆ V ∧ IsCompact (closure V) ∧
      ContMDiffOn planeModel JFour ∞ H V ∧
      (∀ z ∈ V, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z)) ∧
      IsClosedEmbedding (fun z : closure V => H z.val) ∧ IsEmbedding (fun z : V => H z.val) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (diam t) = S (Γ t) ∧ H (upper t) = g (Δ t)) ∧
      let H₀ : Plane → X := fun p => c₀.symm ((c₀ (g (Δ p.2))).1,(c₀ (S (Γ p.1))).2)
      let H₁ : Plane → X := fun p => c₁.symm
        ((c₁ (g (Δ (1-p.2)))).1,(c₁ (S (Γ (1-p.1)))).2)
      EqOn H (H₀ ∘ sourceCornerHomeoZero.symm) (nativeCornerPatch false η) ∧
      EqOn H (H₁ ∘ sourceCornerHomeoOne.symm) (nativeCornerPatch true η) ∧
      ∃ (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,X)) (F F' : C(Lens,X)),
        BoundaryComparison χ ∧
        (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
          e (retainedWhitneyCircleRead z)) ∧
        (∀ z : Lens, F z = D (χ z)) ∧ (∀ z : Lens, JFour.IsInteriorPoint (F' z)) ∧
        (∀ z : Lens, z.val ∈ frontier lens → F' z = F z) ∧
        ∃ (d : Plane → X) (W : Set Plane),
          ContMDiff planeModel JFour ∞ d ∧ (∀ z, JFour.IsInteriorPoint (d z)) ∧
          (∀ z ∈ lens, Injective (mfderiv planeModel JFour d z)) ∧
          IsOpen W ∧ frontier lens ⊆ W ∧ W ⊆ V ∧ EqOn d H W ∧
          IsEmbedding (fun z : W => d z.val) ∧
          (∀ t : unitInterval, d (diam t) = e (firstHalf t) ∧ d (upper t) = e (secondHalf t)) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, d (diam t) = S (Γ t) ∧ d (upper t) = g (Δ t)) ∧
          ∃ K : C(unitInterval × Lens,X),
            (∀ z : Lens, K (0,z) = F' z ∧ K (1,z) = d z.val) ∧
            (∀ p, JFour.IsInteriorPoint (K p)) ∧
            ∀ t (z : Lens), z.val ∈ frontier lens → K (t,z) = F z

end Poincare4D.ActualNativeWhitneyOriginalPairImmersion

#print axioms Poincare4D.ActualNativeWhitneyOriginalPairImmersion.nativeWhitneyOriginalPairImmersionTarget
