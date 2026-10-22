import ActualLowerWhitneyClass
import CanonicalSphereNormalTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLowerWhitneyRepresentative
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

/-- Same literal standard cross convention, without a second orientation
or normalization being inserted by this original-tube consumer. -/
theorem canonical_sphere_cross_eq (x v : E3) :
    canonicalSphereCross x v = WithLp.toLp 2
      (crossProduct (WithLp.ofLp x) (WithLp.ofLp v)) := rfl

theorem canonical_source_normal_of_ambient_formula
    (γ : ℝ → CellBoundary 3) (ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γ t))
    (h : ∀ t, mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3)
      (γ t) (ν t) = CanonicalSphereArcNormal.canonicalAmbientNormal γ t) :
    CanonicalSourceNormal γ ν := h

/-- The generic producer's ACTUAL independent pair implies the exact
noncollinearity consumed by the old-sphere quotient proof. -/
theorem not_mem_span_of_pair_independent (v w : E2)
    (h : LinearIndependent ℝ ![v,w]) : w ∉ ℝ ∙ v := by
  have hh : w ≠ 0 ∧ ∀ c : ℝ, c • w ≠ v := by
    simpa only [Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val_zero] using
      (linearIndependent_fin2.mp h)
  intro hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  have hc0 : c ≠ 0 := by
    intro he
    apply hh.1
    rw [←hc,he,zero_smul]
  apply hh.2 c⁻¹
  rw [←hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]

end Poincare4D.ActualLowerWhitneyRepresentative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.not_mem_span_of_pair_independent
