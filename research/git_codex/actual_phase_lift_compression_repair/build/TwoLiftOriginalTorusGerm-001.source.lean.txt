import TwoLiftOpposingTransverseTarget
import TwoLiftNativeRadialGerms

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

theorem originalTorusPatch_zero
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (u β : Circle) :
    originalTorusPatch c u β 0=c.toPartialEquiv ((u:ℂ),-(β:ℂ)) := by
  simp [originalTorusPatch,phase]

theorem torus_coordinates_smooth (u β : Circle) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ=>((u:ℂ)*phase z.1,-((β:ℂ)*phase z.2))) := by
  exact (contDiff_const.mul (phase_smooth.comp contDiff_fst)).prodMk
    (contDiff_const.mul (phase_smooth.comp contDiff_snd)).neg

theorem originalTorusPatch_mdifferentiable
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (u β : Circle)
    (hz : ((u:ℂ),-(β:ℂ))∈c.source) :
    MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) JFour (originalTorusPatch c u β) 0 := by
  have h0 : ((u:ℂ)*phase (0:ℝ × ℝ).1,-((β:ℂ)*phase (0:ℝ × ℝ).2))∈c.source := by
    simpa [phase] using hz
  exact (c.mdifferentiableAt (by simp) h0).comp
    (f := fun z : ℝ × ℝ=>((u:ℂ)*phase z.1,-((β:ℂ)*phase z.2))) 0
    ((torus_coordinates_smooth u β).contMDiff.mdifferentiableAt (by simp))

theorem torus_radial_readout_germ
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    {R : ℝ} (hR : 0<R) (hsrc : NativeImmersedCap.annulus R⊆c.source)
    (u β : Circle) :
    chartRadialSq c ∘ originalTorusPatch c u β =ᶠ[𝓝 0] (fun _=>(1,1)) := by
  apply Filter.Eventually.of_forall
  intro z
  have hz : ((u:ℂ)*phase z.1,-((β:ℂ)*phase z.2))∈c.source := by
    apply hsrc
    constructor <;> simpa only [norm_neg,norm_mul,Circle.norm_coe,phase_norm,one_mul,sub_self,abs_zero] using hR
  have hb : c.symm (c ((u:ℂ)*phase z.1,-((β:ℂ)*phase z.2)))=
      ((u:ℂ)*phase z.1,-((β:ℂ)*phase z.2)) := c.left_inv hz
  have hn : radialSq ((u:ℂ)*phase z.1,-((β:ℂ)*phase z.2))=(1,1) := by
    simp only [radialSq,norm_neg,norm_mul,Circle.norm_coe,phase_norm,one_mul,one_pow]
  exact (congrArg radialSq hb).trans hn

/-- Equality transport is solely between two names of the SAME point. -/
theorem same_point_tangent_transport (x y : X) (h : x=y) (v : TangentSpace JFour x) :
    ((h ▸ v) : TangentSpace JFour y)=(v : EuclideanSpace ℝ (Fin 4)) := by
  subst y
  rfl
end Poincare4D.ActualPhaseLiftCompression
