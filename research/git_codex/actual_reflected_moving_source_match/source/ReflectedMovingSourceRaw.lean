import ReflectedMovingSourceMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualReflectedMovingSourceMatch
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge

/-- Full literal consumer of the frozen target. -/
theorem actual_reflected_moving_source_match :
  ∀ (X M : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [TopologicalSpace M]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (cM : OpenPartialHomeomorph M ℂ) (R : ℂ ≃L[ℝ] ℂ)
    (f : M → X) (δ : ℂ → X) (Fm : FourSpace → FourSpace)
    (JM : Set ℝ) (UM : Set ℂ) (Om : Set FourSpace),
    (∀ t : ℝ, R (t : ℂ) = (t : ℂ)) →
    IsOpen JM → Icc (-1:ℝ) 1 ⊆ JM →
    (∀ t ∈ JM, (t : ℂ) ∈ cM.target) →
    (∀ t ∈ JM, f (cM.symm (t : ℂ)) = δ (t : ℂ)) →
    IsOpen UM → Complex.ofReal '' Icc (-1:ℝ) 1 ⊆ UM →
    UM ⊆ cM.target → MapsTo (f ∘ cM.symm) UM Φ.target →
    IsOpen Om → movingZero ⊆ Om →
    (∀ p ∈ Om, p.2.im = 0 → Fm p =
      movingBoundaryMap (Φ.symm ∘ δ) (Φ.symm ∘ f ∘ cM.symm ∘ R) p) →
    ∃ b' : OpenPartialHomeomorph M ℂ,
      b' = cM.trans R.symm.toHomeomorph.toOpenPartialHomeomorph ∧
      (∀ z : ℂ, b'.symm z = cM.symm (R z)) ∧
      b'.source = cM.source ∧ b'.target = R ⁻¹' cM.target ∧
      (∀ t ∈ JM, (t : ℂ) ∈ b'.target ∧ f (b'.symm (t : ℂ)) = δ (t : ℂ)) ∧
      IsOpen (R ⁻¹' UM) ∧
      Complex.ofReal '' Icc (-1:ℝ) 1 ⊆ R ⁻¹' UM ∧
      R ⁻¹' UM ⊆ b'.target ∧ MapsTo (f ∘ b'.symm) (R ⁻¹' UM) Φ.target ∧
    ∃ V : Set FourSpace, IsOpen V ∧ movingZero ⊆ V ∧ V ⊆ Om ∧
      (∀ p ∈ V, p.1.re ∈ JM ∧
        (⟨p.1.re,p.2.re⟩ : ℂ) ∈ R ⁻¹' UM ∧
        (⟨p.1.re,p.2.re⟩ : ℂ) ∈ b'.target ∧
        f (b'.symm (⟨p.1.re,p.2.re⟩ : ℂ)) ∈ Φ.target) ∧
      (∀ t u : ℝ, ((t : ℂ),(u : ℂ)) ∈ V →
        Φ (Fm ((t : ℂ),(u : ℂ))) =
          f (b'.symm ((t : ℂ) + (u : ℂ) * Complex.I))) :=
  reflectedMovingSourceMatchTarget_holds

end Poincare4D.ActualReflectedMovingSourceMatch

#print axioms Poincare4D.ActualReflectedMovingSourceMatch.actual_reflected_moving_source_match
