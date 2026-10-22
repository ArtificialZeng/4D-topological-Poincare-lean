import OriginalSphereIdentificationTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalSphereIdentification
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts CanonicalSphereArcNormal
local instance : Fact (Module.finrank ℝ E3=2+1) := ⟨by simp⟩

/-- The actual equality-of-subsets source identification is smooth in both
canonical atlases; its underlying ambient point is literally unchanged. -/
def originalSphereSourceDiffeomorph :
    CellBoundary 3 ≃ₘ⟮𝓘(ℝ,E2),𝓘(ℝ,E2)⟯ CleanSphereArcs.SphereTwo where
  toEquiv := cellBoundary3Sphere.toEquiv
  contMDiff_toFun := by
    exact cellBoundary3_val_smooth.codRestrict_sphere
      (fun u => mem_sphere_zero_iff_norm.mpr u.property)
  contMDiff_invFun := by
    exact cellBoundary3_factor_smooth
      (fun u : CleanSphereArcs.SphereTwo => u.val)
      (contMDiff_coe_sphere (E:=E3) (n:=2) (m:=∞))
      (fun u => mem_sphere_zero_iff_norm.mp u.property)

@[simp] theorem originalSphereSourceDiffeomorph_val (u : CellBoundary 3) :
    (originalSphereSourceDiffeomorph u).val=u.val := rfl

/-- Full true tangent inclusion identity. This uses the smooth source map and
actual chain rule, not a pointwise declaration of native E2 coordinates. -/
theorem original_source_tangent_inclusion (u : CellBoundary 3) (v : E2) :
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3)
      (Subtype.val : CleanSphereArcs.SphereTwo → E3) (originalSphereSourceDiffeomorph u)
      (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) originalSphereSourceDiffeomorph u v) =
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) u v := by
  have h := mfderiv_comp u
    ((contMDiff_coe_sphere (E:=E3) (n:=2) (m:=∞)).mdifferentiable (by simp)).mdifferentiableAt
    (originalSphereSourceDiffeomorph.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
  exact (congrArg (fun F => F v) h).symm

/-- The same radial-cross vector, now in the metric-sphere tangent fiber.
There is no source reflection or unspecified orientation factor. -/
theorem original_source_canonical_normal (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (t : ℝ) :
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3)
      (Subtype.val : CleanSphereArcs.SphereTwo → E3) (originalSphereSourceDiffeomorph (γ t))
      (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) originalSphereSourceDiffeomorph (γ t)
        (canonicalNativeNormal γ t)) = canonicalAmbientNormal γ t := by
  exact (original_source_tangent_inclusion (γ t) (canonicalNativeNormal γ t)).trans
    (canonicalNativeNormal_inclusion γ hγ t)

end Poincare4D.ActualOriginalSphereIdentification
