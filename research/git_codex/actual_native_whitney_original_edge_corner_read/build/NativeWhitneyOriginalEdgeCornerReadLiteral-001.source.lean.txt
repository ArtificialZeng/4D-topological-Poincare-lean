import NativeWhitneyOriginalEdgeCornerReadTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyOriginalEdgeCornerRead
open ManifoldRelativeImmersion (JFour)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords nativeStripInwardField)
open ActualNativeWhitneyLensSeamCoordinates (seamTime seamScale seamToStrip seamCornerHomeo seamEdgeChart)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)

theorem nativeWhitneyOriginalEdgeCornerReadTarget_literal :
    nativeWhitneyOriginalEdgeCornerReadTarget ↔
      ∀ (X : Type) [TopologicalSpace X] [T2Space X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
        (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
        (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
        (rev diskSide : Bool) (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) (ε : ℝ),
        0 < ε → ε ≤ 1/8 →
        let interval := ball (0 : ℝ) ε
        let time := seamTime rev
        let α : ℝ → E2 := fun t => (c (S (Γ (time t)))).2
        let β : ℝ → E2 := fun t => (c (g (Δ (time t)))).1
        let H : ℝ × ℝ → X := fun p => c.symm (β p.2, α p.1)
        (∀ x ∈ c.source, (x ∈ range S ↔ (c x).1 = 0) ∧
          (x ∈ g '' closedBall (0 : ℂ) R ↔ (c x).2 = 0)) →
        (∀ t ∈ interval, H (t,0) = S (Γ (time t)) ∧ H (0,t) = g (Δ (time t))) →
        ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ H (interval ×ˢ interval) →
        (∀ p ∈ interval ×ˢ interval, H p ∈ c.source ∧ c (H p) = (β p.2,α p.1)) →
        fderiv ℝ α 0 (1 : ℝ) ≠ 0 → fderiv ℝ β 0 (1 : ℝ) ≠ 0 →
        ∀ (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (W : Set ℂ)
          (U : Set X) (ρ l u a b : ℝ) (d : ℂ → X) (γ : ℝ → ℂ),
        nativeMiddleArcChartProperty Φ W U
          (if diskSide then g '' closedBall (0 : ℂ) R else range S) ρ l u d γ
          (if diskSide then g ∘ Δ else S ∘ Γ) →
        l < a → a ≤ b → b < u →
        (∀ t ∈ Icc a b, seamTime rev t ∈ Ioo (0 : ℝ) ε) →
        ∃ c₀ c₁ r : ℝ, c₀ < a ∧ b < c₁ ∧ 0 < r ∧ Ioo c₀ c₁ ⊆ Ioo l u ∧
          let band : Set (ℝ × ℝ) := Ioo c₀ c₁ ×ˢ Ioo (-r) r
          let Q : ℝ × ℝ → ℝ × ℝ := nativeStripCoords diskSide ∘ seamToStrip rev
          let C : ℝ × ℝ → ℂ × ℂ := Φ.symm ∘ H ∘ Q
          let N : ℝ → ℂ := fun t =>
            (seamScale rev t)⁻¹ • nativeStripInwardField Φ H diskSide (seamTime rev t)
          ContDiffOn ℝ ∞ C band ∧ ContDiffOn ℝ ∞ N (Ioo c₀ c₁) ∧
          (∀ p ∈ band, Q p ∈ interval ×ˢ interval ∧
            (seamCornerHomeo rev).symm (seamEdgeChart diskSide p) = Q p ∧
            H (Q p) ∈ c.source ∧ H (Q p) ∈ Φ.target ∧ C p ∈ Φ.source ∧
            Φ (C p) = H (Q p) ∧ JFour.IsInteriorPoint (H (Q p))) ∧
          (∀ t ∈ Ioo c₀ c₁, seamTime rev t ∈ Ioo (0 : ℝ) ε ∧ 0 < seamScale rev t ∧
            C (t,0) = (γ t,0) ∧ (fderiv ℝ C (t,0) (0,1)).2 = N t ∧ N t ≠ 0)
    := Iff.rfl

end Poincare4D.ActualNativeWhitneyOriginalEdgeCornerRead

#print axioms Poincare4D.ActualNativeWhitneyOriginalEdgeCornerRead.nativeWhitneyOriginalEdgeCornerReadTarget_literal
