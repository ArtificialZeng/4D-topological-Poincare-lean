import I5XPeriodicDescent
import I5XCollarGermEquivalent

noncomputable section
set_option autoImplicit false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open I3AttachingCircle

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

private abbrev planeIso : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
private abbrev puncture : Opens (Disk 2) := ⟨({0} : Set (Disk 2))ᶜ,isClosed_singleton.isOpen_compl⟩

def circleVector (q : CollarCircle) : Disk 2 := planeIso (standardCircleParam q : ℂ)

theorem circleVector_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,Disk 2) ∞ circleVector :=
  planeIso.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp standardCircleParam.contMDiff)

theorem circleVector_read (q : CollarCircle) : circleVector q = (collarCircleToSphere q).val := rfl

private def normalizedComplex (z : puncture) : Circle :=
  ⟨planeIso.symm (collarDirection z.val),by
    change planeIso.symm (collarDirection z.val) ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, planeIso.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp (collarDirection_mem_sphere z.property)⟩

private theorem normalizedComplex_smooth :
    ContMDiff 𝓘(ℝ,Disk 2) (𝓡 1) ∞ normalizedComplex := by
  have hn : ContMDiff 𝓘(ℝ,Disk 2) 𝓘(ℝ,Disk 2) ∞
      (fun z : puncture => collarDirection z.val) := by
    intro z
    apply contMDiffAt_subtype_iff.mpr
    exact (collarDirection_smooth.contMDiffOn _ z.property).contMDiffAt
      (puncture.isOpen.mem_nhds z.property)
  have h := planeIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp hn
  exact h.codRestrict_sphere (fun z => (normalizedComplex z).property)

def circleRadialPhase (z : Disk 2) : CollarCircle := by
  classical
  exact if h : z ∈ puncture then standardCircleParam.symm (normalizedComplex ⟨z,h⟩) else 0

theorem circleRadialPhase_smooth :
    ContMDiffOn 𝓘(ℝ,Disk 2) 𝓘(ℝ) ∞ circleRadialPhase ({0} : Set (Disk 2))ᶜ := by
  have hs : ContMDiff 𝓘(ℝ,Disk 2) 𝓘(ℝ) ∞ (fun z : puncture => circleRadialPhase z.val) := by
    apply (standardCircleParam.symm.contMDiff.comp normalizedComplex_smooth).congr
    intro z
    simp only [circleRadialPhase,dite_eq_left z.property,comp_apply]
  intro z hz
  exact (contMDiffAt_subtype_iff.mp (hs ⟨z,hz⟩)).contMDiffWithinAt

theorem circleVector_radialPhase {z : Disk 2} (hz : z ≠ 0) :
    circleVector (circleRadialPhase z) = collarDirection z := by
  have hp : z ∈ puncture := hz
  rw [circleRadialPhase,dite_eq_left hp,circleVector,standardCircleParam.apply_symm_apply]
  exact planeIso.apply_symm_apply _

theorem circleRadialPhase_on_sphere (z : CollarSphere) :
    circleRadialPhase z.val = collarCircleToSphere.symm z := by
  have hn := mem_sphere_zero_iff_norm.mp z.property
  have hz : z.val ≠ 0 := by intro h; simp [h] at hn
  apply collarCircleToSphere.injective
  apply Subtype.ext
  rw [← circleVector_read,circleVector_radialPhase hz,collarSphereDirection]
where
  collarSphereDirection : collarDirection z.val = (collarCircleToSphere (collarCircleToSphere.symm z)).val := by
    rw [collarCircleToSphere.apply_symm_apply,collarDirection_eq_self z.property]

/-- If the angular coordinate kills a tangent vector of the unit sphere,
that vector vanishes. This follows by differentiating the radial
normalization, whose tangential derivative is the identity. -/
theorem circleRadialPhase_tangent_injective {z v : Disk 2}
    (hz : z ∈ sphere 0 1) (hv : fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v = 0)
    (h : mfderiv 𝓘(ℝ,Disk 2) 𝓘(ℝ) circleRadialPhase z v = 0) : v = 0 := by
  have hn := mem_sphere_zero_iff_norm.mp hz
  have hp : z ∈ puncture := by intro he; simp [mem_singleton_iff.mp he] at hn
  have hpa := (circleRadialPhase_smooth _ hp).contMDiffAt (puncture.isOpen.mem_nhds hp)
  have hcomp := mfderiv_comp z
    (circleVector_smooth.mdifferentiableAt (by simp) (x := circleRadialPhase z))
    (hpa.mdifferentiableAt (by simp))
  have he : (circleVector ∘ circleRadialPhase) =ᶠ[𝓝 z] collarDirection := by
    filter_upwards [puncture.isOpen.mem_nhds hp] with w hw
    exact circleVector_radialPhase hw
  rw [mfderiv_eq_fderiv,he.fderiv_eq] at hcomp
  have hv' := congrArg (fun T : Disk 2 →L[ℝ] Disk 2 => T v) hcomp
  change fderiv ℝ collarDirection z v =
    (mfderiv 𝓘(ℝ) 𝓘(ℝ,Disk 2) circleVector (circleRadialPhase z))
      (mfderiv 𝓘(ℝ,Disk 2) 𝓘(ℝ) circleRadialPhase z v) at hv'
  rw [h,map_zero,collarDirection_tangent_derivative hz hv] at hv'
  exact hv'

end Poincare4D.H1.Handle.I5X
