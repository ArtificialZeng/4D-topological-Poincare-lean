import HTPFlow
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! Supporting chart results. T2a itself is not asserted in this module. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

section Euclidean
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An injective differential gives an explicit smooth local retraction in Euclidean charts.
The inverse is the ordinary IFT inverse of a linear projection composed with `f`. -/
theorem htp_exists_euclidean_retraction (f : E → F) (hf : ContDiff ℝ ∞ f)
    (a : E) (hi : Injective (fderiv ℝ f a)) :
    ∃ (r : F → E) (O : Set F), IsOpen O ∧ f a ∈ O ∧
      r (f a) = a ∧ ContDiffOn ℝ ∞ r O ∧ ∀ᶠ x in 𝓝 a, r (f x) = x := by
  obtain ⟨L, hL⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let g : E → E := fun x => L (f x)
  have hg : ContDiff ℝ ∞ g := L.contDiff.comp hf
  have hd : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) a := by
    have h := L.hasFDerivAt.comp a (hf.differentiable (by simp) a).hasFDerivAt
    have heq : L.comp (fderiv ℝ f a) = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
      ext v
      exact hL v
    exact heq ▸ h
  let e := hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  have hae : a ∈ e.source := hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  have heq : (e : E → E) = g := rfl
  let A := e.source ∩ {x | (fderiv ℝ g x).IsInvertible}
  have hA : IsOpen A := e.open_source.inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      (contDiff_infty_iff_fderiv.mp hg).2.continuous)
  have haA : a ∈ A := ⟨hae, ⟨ContinuousLinearEquiv.refl ℝ E, hd.fderiv.symm⟩⟩
  have hAe : A ⊆ e.source := inter_subset_left
  let O := L ⁻¹' (e '' A)
  have hO : IsOpen O := (e.isOpen_image_of_subset_source hA hAe).preimage L.continuous
  let r : F → E := fun y => e.symm (L y)
  refine ⟨r, O, hO, ⟨a, haA, rfl⟩, e.left_inv hae, ?_, e.eventually_left_inverse hae⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hy
  have hex : e.symm (L y) = x := by rw [← hxy]; exact e.left_inv hx.1
  obtain ⟨D, hD⟩ := hx.2
  have hyd : HasFDerivAt e (D : E →L[ℝ] E) (e.symm (L y)) := by
    rw [heq, hex, hD]
    exact (hg.differentiable (by simp) x).hasFDerivAt
  have hyc : ContDiffAt ℝ ∞ e (e.symm (L y)) := by
    rw [heq, hex]; exact hg.contDiffAt
  have hyt : L y ∈ e.target := hxy ▸ e.map_source hx.1
  exact ((e.contDiffAt_symm hyt hyd hyc).comp y L.contDiff.contDiffAt).contDiffWithinAt
end Euclidean

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The projection of a core is an immersion at any core-domain point on a physical end.
This proves the differential injectivity needed for the half-placement chart construction. -/
theorem htp_projected_core_immersion {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (x : Disk S.k) (hx : x ∈ coreDom S.placement S.k)
    (s : Side) (hs : S.core x ∈ sideSet U s) :
    Injective (mfderiv 𝓘(ℝ, Disk S.k) 𝓘(ℝ, Euclidean4) (haPi U ∘ S.core) x) := by
  have hc := mfderiv_comp x ((haPi_smooth (U := U)).mdifferentiableAt (by simp)
    (x := S.core x)) (S.smooth.mdifferentiableAt (by simp) (x := x))
  intro v z hvz
  apply S.immersion x hx
  apply sub_eq_zero.mp
  have hpi : mfderiv nativeModel 𝓘(ℝ, Euclidean4) (haPi U) (S.core x)
      (mfderiv 𝓘(ℝ, Disk S.k) nativeModel S.core x (v - z)) = 0 := by
    have h := DFunLike.congr_fun hc (v - z)
    simpa only [ContinuousLinearMap.comp_apply, map_sub, hvz, sub_self] using h.symm
  have hz := ha_tangent_eq_zero (S.core x)
    (mfderiv 𝓘(ℝ, Disk S.k) nativeModel S.core x (v - z)) hpi
    (ha_core_height_deriv_zero S.core S.smooth x s hs (v - z))
  simpa only [map_sub] using hz

end Poincare4D.H1.Handle
