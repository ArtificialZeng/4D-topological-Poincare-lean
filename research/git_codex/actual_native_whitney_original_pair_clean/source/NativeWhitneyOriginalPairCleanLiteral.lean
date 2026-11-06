import NativeWhitneyOriginalPairCleanTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)

namespace Poincare4D.ActualNativeWhitneyOriginalPairClean
open WhitneyBoundaryCircle
open WholeWhitneyCollar (Plane Lens lens diam upper planeModel BoundaryComparison
  sourceCornerHomeoZero sourceCornerHomeoOne)
open ActualWhitneyCircle (ClosedDisk)
open ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualImmersionSelfPairs
open ActualFiniteTripleExclusion (selfTriples)
open ActualCollarImmersionBridge (planeCoordinates)
open OriginalRawGenericWhitneyFilling (IsolatedDoublePointPacket)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualNativeWhitneyCollarPaste (nativeCornerPatch)

theorem nativeWhitneyOriginalPairCleanTarget_literal :
    nativeWhitneyOriginalPairCleanTarget ↔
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
              let T : Set ℂ := planeCoordinates ⁻¹' lens
              ∃ (K : Set Plane) (γ : ℂ → X),
                IsCompact K ∧ frontier lens ⊆ interior K ∧ K ⊆ W ∧
                (∀ z ∈ K, γ (planeCoordinates.symm z) = d z ∧ γ (planeCoordinates.symm z) = H z) ∧
                IsClosedEmbedding (fun z : K => γ (planeCoordinates.symm z.val)) ∧
                ContMDiff IPlane JFour ∞ γ ∧ (∀ z, JFour.IsInteriorPoint (γ z)) ∧
                (∀ z ∈ T, Injective (mfderiv IPlane JFour γ z)) ∧ NativeSelfTransverse γ T ∧
                selfTriples γ T = ∅ ∧
                (∀ z ∈ planeCoordinates ⁻¹' frontier lens, ∀ y ∈ T, γ z = γ y → z = y) ∧
                (selfPairs γ T).Finite ∧ ActualPairInvolution γ T ∧ (doublePointImages γ T).Finite ∧
                (selfPairs γ T ⊆
                  (planeCoordinates ⁻¹' interior lens) ×ˢ (planeCoordinates ⁻¹' interior lens)) ∧
                (∀ t : unitInterval, γ (planeCoordinates.symm (diam t)) = e (firstHalf t) ∧
                  γ (planeCoordinates.symm (upper t)) = e (secondHalf t)) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, γ (planeCoordinates.symm (diam t)) = S (Γ t) ∧
                  γ (planeCoordinates.symm (upper t)) = g (Δ t)) ∧
                (∃ P : IsolatedDoublePointPacket γ T, ∀ k : P.representatives,
                  k.val.val.1 ∈ interior T ∧ k.val.val.2 ∈ interior T) ∧
                ∃ J : C(unitInterval × Lens,X),
                  (∀ z : Lens, J (0,z) = F' z ∧ J (1,z) = γ (planeCoordinates.symm z.val)) ∧
                  (∀ p, JFour.IsInteriorPoint (J p)) ∧
                  ∀ t (z : Lens), z.val ∈ frontier lens → J (t,z) = F' z
    := Iff.rfl

end Poincare4D.ActualNativeWhitneyOriginalPairClean

#print axioms Poincare4D.ActualNativeWhitneyOriginalPairClean.nativeWhitneyOriginalPairCleanTarget_literal
