import CanonicalSphereNormal

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.CanonicalSphereArcNormal
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

/-- Fully expanded original raw consumer, including the exact ambient cross
formula and the original closed-interval-only regularity assumption. -/
theorem expanded_canonical_sphere_arc_normal :
  ∀ (γ : ℝ → CellBoundary 3),
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ →
    (∀ t ∈ Icc (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) →
    ∃ ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γ t),
      Continuous (fun t : ℝ => (⟨γ t,ν t⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3))) ∧
      (∀ t, mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3)
        (γ t) (ν t) = WithLp.toLp 2
          (crossProduct (WithLp.ofLp (γ t).val)
            (WithLp.ofLp (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) (fun q => (γ q).val) t 1)))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1,ν t] :=
  canonicalSphereArcNormalTarget_holds

end Poincare4D.CanonicalSphereArcNormal
#print axioms Poincare4D.CanonicalSphereArcNormal.expanded_canonical_sphere_arc_normal
