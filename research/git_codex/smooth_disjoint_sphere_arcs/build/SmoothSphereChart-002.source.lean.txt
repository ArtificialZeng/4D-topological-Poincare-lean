import SmoothSphereArcsTarget
import SphereFiniteAvoidance

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

def sphereChartInverse (p : SphereTwo) : Plane → SphereTwo :=
  (stereographic' 2 p).symm ∘ euclideanPlaneEquiv.symm

def sphereChartForward (p : SphereTwo) : SphereTwo → Plane :=
  euclideanPlaneEquiv ∘ stereographic' 2 p

theorem sphere_stereo_mem_atlas (p : SphereTwo) :
    stereographic' 2 p∈IsManifold.maximalAtlas (𝓡 2) ∞ SphereTwo := by
  apply IsManifold.subset_maximalAtlas
  exact ⟨p,rfl⟩

/-- Named smooth-chart bridge: actual stereographic inverse and the actual
linear plane coordinate map, with smoothness from the sphere atlas API. -/
theorem sphereChartInverse_smooth (p : SphereTwo) :
    ContMDiff 𝓘(ℝ,Plane) (𝓡 2) ∞ (sphereChartInverse p) := by
  intro z
  exact (contMDiffAt_symm_of_mem_maximalAtlas (sphere_stereo_mem_atlas p)
    (by simp)).comp z euclideanPlaneEquiv.symm.contDiff.contMDiff.contMDiffAt

theorem sphereChartForward_smooth_at (p : SphereTwo) (z : Plane) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,Plane) ∞ (sphereChartForward p) (sphereChartInverse p z) := by
  apply euclideanPlaneEquiv.contDiff.contMDiff.contMDiffAt.comp
  apply contMDiffAt_of_mem_maximalAtlas (sphere_stereo_mem_atlas p)
  exact (stereographic' 2 p).map_target (by simp)

theorem sphereChart_forward_inverse (p : SphereTwo) (z : Plane) :
    sphereChartForward p (sphereChartInverse p z)=z := by
  simp only [sphereChartForward,sphereChartInverse,comp_apply]
  rw [(stereographic' 2 p).right_inv (by simp),euclideanPlaneEquiv.apply_symm_apply]

theorem sphereChart_inverse_forward (p x : SphereTwo) (hx : x≠p) :
    sphereChartInverse p (sphereChartForward p x)=x := by
  simp only [sphereChartForward,sphereChartInverse,comp_apply,euclideanPlaneEquiv.symm_apply_apply]
  apply (stereographic' 2 p).left_inv
  simpa using hx

theorem sphereChartInverse_injective (p : SphereTwo) : Injective (sphereChartInverse p) := by
  exact (show LeftInverse (sphereChartForward p) (sphereChartInverse p) from
    sphereChart_forward_inverse p).injective

theorem sphereChartInverse_regular (p : SphereTwo) (z : Plane) :
    Injective (mfderiv 𝓘(ℝ,Plane) (𝓡 2) (sphereChartInverse p) z) := by
  have he : sphereChartForward p ∘ sphereChartInverse p=id :=
    funext (sphereChart_forward_inverse p)
  have hc := mfderiv_comp z
    ((sphereChartForward_smooth_at p z).mdifferentiableAt (by norm_num))
    ((sphereChartInverse_smooth p).contMDiffAt.mdifferentiableAt (by norm_num))
  rw [he,mfderiv_id] at hc
  intro a b hab
  have hh := congrArg (mfderiv (𝓡 2) 𝓘(ℝ,Plane) (sphereChartForward p)
    (sphereChartInverse p z)) hab
  simp only [←ContinuousLinearMap.comp_apply,←hc] at hh
  change a=b at hh
  exact hh

theorem planeDiffeomorph_regular (h : PlaneDiffeomorph) (z : Plane) :
    Injective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) h z) := by
  have he : h.symm ∘ h=id := funext h.symm_apply_apply
  have hc := mfderiv_comp z
    (h.symm.contMDiff.contMDiffAt.mdifferentiableAt (by norm_num))
    (h.contMDiff.contMDiffAt.mdifferentiableAt (by norm_num))
  rw [he,mfderiv_id] at hc
  intro a b hab
  have hh := congrArg (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) h.symm (h z)) hab
  simp only [←ContinuousLinearMap.comp_apply,←hc] at hh
  change a=b at hh
  exact hh

end Poincare4D.SmoothDisjointSphereArcs
