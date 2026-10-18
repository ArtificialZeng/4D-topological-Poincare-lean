import CircularCornerMap
import StationaryCornerGauge

/-! Two actual endpoint germs are incorporated in one complete boundary
band, relative to an entire prescribed parameter hyperplane. All convex
regularity hypotheses are pointwise actual derivative statements, later
supplied by the paired-intersection determinant calculation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem exists_both_boundary_patches
    {F₀ Fm Fp : FourSpace → FourSpace} {Z : Set FourSpace}
    (hF₀ : ContDiff ℝ ∞ F₀) (hFm : ContDiff ℝ ∞ Fm) (hFp : ContDiff ℝ ∞ Fp)
    (hmAxis : ∀ t : ℝ,Fm (axis t)=F₀ (axis t))
    (hpAxis : ∀ t : ℝ,Fp (axis t)=F₀ (axis t))
    (hmZ : ∀ p∈Z,Fm p=F₀ p) (hpZ : ∀ p∈Z,Fp p=F₀ p)
    (hreg : ∀ t∈Icc (-1 : ℝ) 1,Function.Injective (fderiv ℝ F₀ (axis t)))
    (hmConvex : ∀ s∈Icc (0 : ℝ) 1,Function.Injective
      ((1-s) • fderiv ℝ F₀ (axis (-1))+s • fderiv ℝ Fm (axis (-1))))
    (hpConvex : ∀ s∈Icc (0 : ℝ) 1,Function.Injective
      ((1-s) • fderiv ℝ F₀ (axis 1)+s • fderiv ℝ Fp (axis 1))) :
    ∃ F : FourSpace → FourSpace,ContDiff ℝ ∞ F ∧
      (∀ t : ℝ,F (axis t)=F₀ (axis t)) ∧
      (∀ p∈Z,F p=F₀ p) ∧
      (F=ᶠ[𝓝 (axis (-1))] Fm) ∧
      (F=ᶠ[𝓝 (axis 1)] Fp) ∧
      (∀ t∈Icc (-1 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (axis t)) := by
  obtain ⟨FL,hFL,hLaxis,hLcommon,hLgerm,hLfix,hLloc⟩ :=
    exists_convex_endpoint_patch hF₀ hFm hmAxis hreg (-1) hmConvex (1/4) (by norm_num)
  have hLZ : ∀ p∈Z,FL p=F₀ p := fun p hp => hLcommon p (hmZ p hp)
  have hnearR : FL=ᶠ[𝓝 (axis 1)] F₀ := by
    have hn : {p : FourSpace | (1/4 : ℝ) < |p.1.re-(-1)|}∈𝓝 (axis 1) :=
      (isOpen_lt continuous_const (continuous_abs.comp
        ((Complex.reCLM.continuous.comp continuous_fst).sub continuous_const))).mem_nhds (by norm_num [axis])
    filter_upwards [hn] with p hp
    exact hLfix p hp.le
  have hFpAxis : ∀ t : ℝ,Fp (axis t)=FL (axis t) :=
    fun t => (hpAxis t).trans (hLaxis t).symm
  have hregL (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : Function.Injective (fderiv ℝ FL (axis t)) :=
    injective_fderiv_of_localDiffeomorph (hLloc t ht)
  have hconvexR (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) : Function.Injective
      ((1-s) • fderiv ℝ FL (axis 1)+s • fderiv ℝ Fp (axis 1)) := by
    rw [hnearR.fderiv_eq]
    exact hpConvex s hs
  obtain ⟨F,hF,hRaxis,hRcommon,hRgerm,hRfix,hRloc⟩ :=
    exists_convex_endpoint_patch hFL hFp hFpAxis hregL 1 hconvexR (1/4) (by norm_num)
  refine ⟨F,hF,fun t => (hRaxis t).trans (hLaxis t),?_,?_,hRgerm,hRloc⟩
  · intro p hp
    exact (hRcommon p ((hpZ p hp).trans (hLZ p hp).symm)).trans (hLZ p hp)
  · have hn : {p : FourSpace | (1/4 : ℝ) < |p.1.re-1|}∈𝓝 (axis (-1)) :=
      (isOpen_lt continuous_const (continuous_abs.comp
        ((Complex.reCLM.continuous.comp continuous_fst).sub continuous_const))).mem_nhds (by norm_num [axis])
    filter_upwards [hn,hLgerm] with p hp hpg
    exact (hRfix p hp.le).trans hpg

end Poincare4D.WhitneyBoundaryRealization
