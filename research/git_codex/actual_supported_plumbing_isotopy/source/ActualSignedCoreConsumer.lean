import RawSupportedConsumers
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy
open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling
open ActualDoublePointPlumbing

theorem reflection_signed (C : TriangularChange) (w : ℂ) :
    reflection C w =
      if 0 < LinearMap.det C.B.toLinearEquiv.toLinearMap then w else star w := by
  unfold reflection normalDet
  split_ifs <;> rfl

/-- SAME G and SAME supported normalizations, with the actual determinant exposed. -/
theorem actualGSignedCoreConsumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P),
  ∃ ε > 0, ∀ i : P.representatives,
    ∃ NL : SourceNormalization (G.jets.left i).change
      (Metric.ball (0:ℂ) G.delta ×ˢ Metric.ball (0:ℂ) G.rho) ε,
    ∃ NR : SourceNormalization (G.jets.right i).change
      (Metric.ball (0:ℂ) G.delta ×ˢ Metric.ball (0:ℂ) G.rho) ε,
    ∀ p ∈ closedPolydisk ε,
      G.H (i.val.val.1 + (NL.Psi 1 p).1,(NL.Psi 1 p).2) =
        H0 (P.normal_form i) (p.1,
          if 0 < LinearMap.det (G.jets.left i).change.B.toLinearEquiv.toLinearMap
            then p.2 else star p.2) ∧
      G.H (i.val.val.2 + (NR.Psi 1 p).1,(NR.Psi 1 p).2) =
        H1 (P.normal_form i) (p.1,
          if 0 < LinearMap.det (G.jets.right i).change.B.toLinearEquiv.toLinearMap
            then p.2 else star p.2) := by
  intro X _ _ _ _ d S P G
  obtain ⟨ε,hε,h⟩ := rawActualGSupportedConsumer X d S P G
  refine ⟨ε,hε,?_⟩
  intro i
  obtain ⟨NL,NR,_,_,hl,hr⟩ := h i
  refine ⟨NL,NR,?_⟩
  intro p hp
  constructor
  · simpa only [reflection_signed] using hl p hp
  · simpa only [reflection_signed] using hr p hp
end Poincare4D.ActualSupportedPlumbingIsotopy
