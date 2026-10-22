import CompressionProfiles
import CellSphereTangent

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedCompressionSource
open Set Function
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane ICoord)

/-- Literal first-complex/last-real coordinates on the SAME ambient E3. -/
def ambientCoordinates : E3 ≃ₗ[ℝ] ℂ × ℝ where
  toFun x := (⟨x 0,x 1⟩,x 2)
  invFun z := WithLp.toLp 2 ![z.1.re,z.1.im,z.2]
  left_inv x := by ext i;fin_cases i <;> rfl
  right_inv z := by rcases z with ⟨z,t⟩;rcases z with ⟨x,y⟩;rfl
  map_add' x y := by ext <;> rfl
  map_smul' t x := by
    apply Prod.ext
    · apply Complex.ext <;> simp
    · rfl

def ambientCoordinatesCL : E3 ≃L[ℝ] ℂ × ℝ := ambientCoordinates.toContinuousLinearEquiv

def sphereCoordinates (p:CellBoundary 3) : ℂ × ℝ :=
  (CompressionSphere.sxy p,CompressionSphere.sh p)

theorem sphereCoordinates_eq : sphereCoordinates = ambientCoordinatesCL ∘ (Subtype.val:CellBoundary 3→E3) := rfl

theorem sphereCoordinates_smooth :
    ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,ℂ × ℝ) ∞ sphereCoordinates := by
  rw [sphereCoordinates_eq]
  exact ambientCoordinatesCL.contDiff.contMDiff.comp cellBoundary3_val_smooth

theorem sphereCoordinates_rank (p:CellBoundary 3) :
    Injective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,ℂ × ℝ) sphereCoordinates p) := by
  have heSmooth:ContMDiff 𝓘(ℝ,E3) 𝓘(ℝ,ℂ × ℝ) ∞ ambientCoordinatesCL :=
    ambientCoordinatesCL.contDiff.contMDiff
  rw [sphereCoordinates_eq,mfderiv_comp p
    (heSmooth.mdifferentiableAt (by simp))
    (cellBoundary3_val_smooth.mdifferentiableAt (by simp))]
  have he:mfderiv 𝓘(ℝ,E3) 𝓘(ℝ,ℂ × ℝ) ambientCoordinatesCL p.val=ambientCoordinatesCL.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact ambientCoordinatesCL.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [he]
  exact ambientCoordinatesCL.injective.comp (CanonicalSphereArcNormal.cell_sphere_inclusion_injective p)
end Poincare4D.ActualRoundedCompressionSource
