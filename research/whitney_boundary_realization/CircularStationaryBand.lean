import NativeCornerJet

/-! The stationary band is patched at both actual corners in the same
normal branch as the moving band. The determinant and the two real endpoint
rotations are read from the true radial map; no overlap chart is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

private theorem fderiv_comp_radial_end {δ : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (e : ℝ) (he : e=-1 ∨ e=1) :
    fderiv ℝ (δ ∘ UpperArc.radial) (e : Plane)=
      (fderiv ℝ δ (e : Plane)).comp (UpperArc.derivative e) := by
  have hce : UpperArc.radial (e : Plane)=(e : Plane) := by
    rw [UpperArc.radial_real]
    rcases he with rfl|rfl <;> simp
  have hdδ : HasFDerivAt δ (fderiv ℝ δ (e : Plane)) (UpperArc.radial (e : Plane)) := by
    rw [hce]
    exact (hδ.differentiable (by simp) (e : Plane)).hasFDerivAt
  exact (hdδ.comp (e : Plane) (UpperArc.hasFDerivAt_radial e)).fderiv

private theorem radial_derivative_left_one : UpperArc.derivative (-1) (1 : Plane)=Complex.I := by
  apply Complex.ext <;> norm_num [UpperArc.derivative,UpperArc.velocity,UpperArc.circle]
private theorem radial_derivative_left_I : UpperArc.derivative (-1) Complex.I=(-1 : Plane) := by
  apply Complex.ext <;> norm_num [UpperArc.derivative,UpperArc.velocity,UpperArc.circle]
private theorem radial_derivative_right_one : UpperArc.derivative 1 (1 : Plane)=-Complex.I := by
  apply Complex.ext <;> norm_num [UpperArc.derivative,UpperArc.velocity,UpperArc.circle]
private theorem radial_derivative_right_I : UpperArc.derivative 1 Complex.I=(1 : Plane) := by
  apply Complex.ext <;> norm_num [UpperArc.derivative,UpperArc.velocity,UpperArc.circle]

theorem exists_circular_stationary_band {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S)
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hE : (E : Plane → Plane)=UpperArc.radial)
    (hEs : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈E.source)
    (hclean : ∀ t∈Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns (δ ∘ UpperArc.radial) S t))
    (hpm : 0 < volumeCovector (boundaryColumns δ χ (-1)) (fderiv ℝ S (-1 : Plane) Complex.I))
    (hpp : 0 < volumeCovector (boundaryColumns δ χ 1) (fderiv ℝ S (1 : Plane) Complex.I)) :
    ∃ F : FourSpace → FourSpace,ContDiff ℝ ∞ F ∧
      (∀ z : Plane,F (z,0)=δ (UpperArc.radial z)) ∧
      (∀ p : FourSpace,p.2.re=0 → F p=stationaryBoundaryMap δ S p) ∧
      (F=ᶠ[𝓝 (axis (-1))] nativeCornerMap δ χ S) ∧
      (F=ᶠ[𝓝 (axis 1)] nativeCornerMap δ χ S) ∧
      (∀ t∈Icc (-1 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (axis t)) := by
  let F₀ := stationaryBoundaryMap δ S
  let FC := nativeCornerMap δ χ S
  have hF₀ := contDiff_stationaryBoundaryMap hδ hS
  have hFC := contDiff_nativeCornerMap hδ hχ hS
  have h0d (t : ℝ) : fderiv ℝ F₀ (axis t)=
      (movingBoundaryDerivative (fderiv ℝ (δ ∘ UpperArc.radial) (t : Plane))
        (fderiv ℝ S (t : Plane))
        (fourthDirection (δ ∘ UpperArc.radial) S t)).comp swapBoundary := by
    change fderiv ℝ (stationaryBoundaryMap δ S) (boundaryAxis t)=_
    exact (hasFDerivAt_stationaryBoundaryMap hδ hS t).fderiv
  have hCd (e : ℝ) (he : e=-1 ∨ e=1) : fderiv ℝ FC (axis e)=
      cornerDerivative (fderiv ℝ (δ ∘ UpperArc.radial) (e : Plane))
        (fderiv ℝ χ (e : Plane)) (fderiv ℝ S (e : Plane)) := by
    have heI : e∈Icc (-1 : ℝ) 1 := by rcases he with rfl|rfl <;> norm_num
    have hh := (hasFDerivAt_nativeCornerMap hδ hχ hS E hE e (hEs e heI)).fderiv
    have hce : (UpperArc.circle e).re=e := by rcases he with rfl|rfl <;> simp
    change fderiv ℝ (nativeCornerMap δ χ S) (axis e)=_
    simpa only [hce] using hh
  have hreg (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : Function.Injective (fderiv ℝ F₀ (axis t)) := by
    rw [h0d]
    exact (movingBoundaryDerivative_injective _ _ (hclean t ht)).comp swapBoundary_injective
  have hnegm : volumeCovector
      ![fderiv ℝ (δ ∘ UpperArc.radial) (-1 : Plane) 1,
        fderiv ℝ (δ ∘ UpperArc.radial) (-1 : Plane) Complex.I,fderiv ℝ S (-1 : Plane) Complex.I]
      (fderiv ℝ χ (-1 : Plane) Complex.I)<0 := by
    have hA : fderiv ℝ (δ ∘ UpperArc.radial) (-1 : Plane)=
        (fderiv ℝ δ (-1 : Plane)).comp (UpperArc.derivative (-1)) := by
      simpa only [Complex.ofReal_neg,Complex.ofReal_one] using
        fderiv_comp_radial_end hδ (-1) (Or.inl rfl)
    have h1 : fderiv ℝ (δ ∘ UpperArc.radial) (-1 : Plane) 1=
        (1 : ℝ) • fderiv ℝ δ (-1 : Plane) Complex.I := by
      rw [hA,ContinuousLinearMap.comp_apply,radial_derivative_left_one];simp
    have hi : fderiv ℝ (δ ∘ UpperArc.radial) (-1 : Plane) Complex.I=
        (-(1 : ℝ)) • fderiv ℝ δ (-1 : Plane) 1 := by
      rw [hA,ContinuousLinearMap.comp_apply,radial_derivative_left_I];simp
    rw [rotated_corner_volume _ _ _ _ 1 (by norm_num) h1 hi]
    apply neg_lt_zero.mpr
    simpa [boundaryColumns] using hpm
  have hnegp : volumeCovector
      ![fderiv ℝ (δ ∘ UpperArc.radial) (1 : Plane) 1,
        fderiv ℝ (δ ∘ UpperArc.radial) (1 : Plane) Complex.I,fderiv ℝ S (1 : Plane) Complex.I]
      (fderiv ℝ χ (1 : Plane) Complex.I)<0 := by
    have hA : fderiv ℝ (δ ∘ UpperArc.radial) (1 : Plane)=
        (fderiv ℝ δ (1 : Plane)).comp (UpperArc.derivative 1) := by
      simpa only [Complex.ofReal_one] using fderiv_comp_radial_end hδ 1 (Or.inr rfl)
    have h1 : fderiv ℝ (δ ∘ UpperArc.radial) (1 : Plane) 1=
        (-1 : ℝ) • fderiv ℝ δ (1 : Plane) Complex.I := by
      rw [hA,ContinuousLinearMap.comp_apply,radial_derivative_right_one];simp
    have hi : fderiv ℝ (δ ∘ UpperArc.radial) (1 : Plane) Complex.I=
        (-(-1 : ℝ)) • fderiv ℝ δ (1 : Plane) 1 := by
      rw [hA,ContinuousLinearMap.comp_apply,radial_derivative_right_I];simp
    rw [rotated_corner_volume _ _ _ _ (-1) (by norm_num) h1 hi]
    apply neg_lt_zero.mpr
    simpa [boundaryColumns] using hpp
  have hmConvex (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) : Function.Injective
      ((1-s) • fderiv ℝ F₀ (axis (-1))+s • fderiv ℝ FC (axis (-1))) := by
    rw [h0d,hCd (-1) (Or.inl rfl)]
    apply convex_stationary_corner_derivatives_injective
      (fderiv ℝ (δ ∘ UpperArc.radial) ((-1 : ℝ) : Plane))
      (fderiv ℝ χ ((-1 : ℝ) : Plane)) (fderiv ℝ S ((-1 : ℝ) : Plane))
      (hclean (-1) (by norm_num)) _ s hs
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hnegm
  have hpConvex (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) : Function.Injective
      ((1-s) • fderiv ℝ F₀ (axis 1)+s • fderiv ℝ FC (axis 1)) := by
    rw [h0d,hCd 1 (Or.inr rfl)]
    apply convex_stationary_corner_derivatives_injective
      (fderiv ℝ (δ ∘ UpperArc.radial) ((1 : ℝ) : Plane))
      (fderiv ℝ χ ((1 : ℝ) : Plane)) (fderiv ℝ S ((1 : ℝ) : Plane))
      (hclean 1 (by norm_num)) _ s hs
    simpa only [Complex.ofReal_one] using hnegp
  have hcommon (p : FourSpace) (hp : p.2.re=0) : FC p=F₀ p :=
    nativeCornerMap_whole_stationary δ χ S p hp
  obtain ⟨F,hF,_,hfixed,hm,hp,hloc⟩ := exists_both_boundary_patches
    (Z:={p : FourSpace | p.2.re=0}) hF₀ hFC hFC
    (fun t => hcommon _ rfl) (fun t => hcommon _ rfl) hcommon hcommon hreg hmConvex hpConvex
  refine ⟨F,hF,?_,hfixed,hm,hp,hloc⟩
  intro z
  exact (hfixed (z,0) rfl).trans (stationaryBoundaryMap_zero δ S z)

end Poincare4D.WhitneyBoundaryRealization
