import CompressionCoordinateDifferentials

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualCompressionHemisphereRank
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts CanonicalSphereArcNormal
open ActualCompressionHemisphereRankSpec ManifoldRelativeImmersion

theorem original_cap_scalar_pos : 0 < (2 / Real.sqrt 3 : ℝ) :=
  div_pos two_pos (Real.sqrt_pos.mpr (by norm_num))

theorem original_cap_scalar_ne_zero : (2 / Real.sqrt 3 : ℝ)≠0 :=
  ne_of_gt original_cap_scalar_pos

/-- The actual sphere inclusion maps the source kernel vector to a radial-
orthogonal vector. Horizontal coordinates vanish by the exact cap chain rule;
nonzero ORIGINAL height then kills the third coordinate, including at either pole. -/
theorem original_capCoord_derivative_kernel
    (p : CellBoundary 3) (hp : CompressionSphere.sh p≠0) (u : E2)
    (hu : mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p u=0) : u=0 := by
  let D : E2 →L[ℝ] E3 :=
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) p
  let v := D u
  rw [original_capCoord_native_derivative] at hu
  have hcap : (2 / Real.sqrt 3 : ℝ) • horizontalProjection v=0 := hu
  have hxy : horizontalProjection v=0 :=
    (smul_eq_zero.mp hcap).resolve_left original_cap_scalar_ne_zero
  have h₀ : v 0=0 := by
    have h := congrArg Complex.re hxy
    simpa only [horizontalProjection_apply,Complex.zero_re] using h
  have h₁ : v 1=0 := by
    have h := congrArg Complex.im hxy
    simpa only [horizontalProjection_apply,Complex.zero_im] using h
  have hort : ⟪p.val,v⟫_ℝ=0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    rw [←cell_sphere_inclusion_range p]
    exact ⟨u,rfl⟩
  have h₂ : v 2=0 := by
    rw [real_inner_dot] at hort
    simp only [dotProduct,Fin.sum_univ_three] at hort
    change p.val 0*v 0+p.val 1*v 1+p.val 2*v 2=0 at hort
    simp only [h₀,h₁,mul_zero,zero_add] at hort
    exact (mul_eq_zero.mp hort).resolve_left hp
  have hv : v=0 := by
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  exact cell_sphere_inclusion_injective p (hv.trans (map_zero D).symm)

/-- Native rank two of the unchanged original cap coordinate on both open
hemispheres. No global injectivity, nonpolar restriction or equator claim. -/
theorem original_capCoord_derivative_injective
    (p : CellBoundary 3) (hp : CompressionSphere.sh p≠0) :
    Injective (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply original_capCoord_derivative_kernel p hp
  rw [map_sub,huv,sub_self]

theorem compressionHemisphereRankTarget_holds : compressionHemisphereRankTarget :=
  original_capCoord_derivative_injective

/-- Direct closed-cap-region consumer for any positive profile threshold.
This does not assert a constant germ at the exact threshold endpoints. -/
theorem original_closed_cap_region_derivative_injective
    (p : CellBoundary 3) (b : ℝ) (hb : 0<b) (hp : b≤|CompressionSphere.sh p|) :
    Injective (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p) := by
  apply original_capCoord_derivative_injective p
  intro hz
  rw [hz,abs_zero] at hp
  linarith

/-- The actual two poles are included: zero horizontal coordinate forces
nonzero original height by the original unit-sphere equation. -/
theorem original_pole_derivative_injective
    (p : CellBoundary 3) (hp : CompressionSphere.sxy p=0) :
    Injective (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p) := by
  apply original_capCoord_derivative_injective p
  intro hh
  have h₀ : CompressionSphere.sx p=0 := by
    simpa only [CompressionSphere.sxy,Complex.zero_re] using congrArg Complex.re hp
  have h₁ : CompressionSphere.sy p=0 := by
    simpa only [CompressionSphere.sxy,Complex.zero_im] using congrArg Complex.im hp
  have hs := CompressionSphere.sphere_eq p
  rw [h₀,h₁,hh] at hs
  norm_num at hs

end Poincare4D.ActualCompressionHemisphereRank
#print axioms Poincare4D.ActualCompressionHemisphereRank.compressionHemisphereRankTarget_holds
