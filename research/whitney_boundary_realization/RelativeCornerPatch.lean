import CornerNormalGauge
import EndpointGermPatch

/-! Relative corner gluing uses a verified determinant-positive normal
branch. No convex combination of arbitrary chart maps is assumed invertible.
The cutoff preserves every whole parameter point on which the actual maps
agree, in particular the entire moving source sheet and disk zero section. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem exists_convex_endpoint_window {F₀ F₁ : FourSpace → FourSpace}
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁) (e : ℝ)
    (hconvex : ∀ c∈Icc (0 : ℝ) 1,Function.Injective
      ((1-c) • fderiv ℝ F₀ (axis e)+c • fderiv ℝ F₁ (axis e))) :
    ∃ ε : ℝ,0<ε ∧ ∀ c ∈ Icc (0 : ℝ) 1,∀ t : ℝ,|t-e|≤ε →
      Function.Injective ((1-c) • fderiv ℝ F₀ (axis t)+c • fderiv ℝ F₁ (axis t)) := by
  let A : ℝ × ℝ → FourSpace →L[ℝ] FourSpace := fun p =>
    (1-p.1) • fderiv ℝ F₀ (axis p.2)+p.1 • fderiv ℝ F₁ (axis p.2)
  have haxis : Continuous axis := Complex.continuous_ofReal.prodMk continuous_const
  have hd₀ : ContDiff ℝ ∞ (fderiv ℝ F₀) := hF₀.fderiv_right (by simp)
  have hd₁ : ContDiff ℝ ∞ (fderiv ℝ F₁) := hF₁.fderiv_right (by simp)
  have hA : Continuous A :=
    ((continuous_const.sub continuous_fst).smul
      ((hd₀.continuous.comp haxis).comp continuous_snd)).add
    (continuous_fst.smul ((hd₁.continuous.comp haxis).comp continuous_snd))
  let O : Set (ℝ × ℝ) := {p | Function.Injective (A p)}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage hA
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {e}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hKO : K⊆O := by
    rintro ⟨c,t⟩ ⟨hc,ht⟩
    have ht' : t=e := ht
    subst t
    change Function.Injective ((1-c) • fderiv ℝ F₀ (axis e)+c • fderiv ℝ F₁ (axis e))
    exact hconvex c hc
  obtain ⟨ε,hε,hsub⟩ := hK.exists_cthickening_subset_open hO hKO
  refine ⟨ε,hε,?_⟩
  intro c hc t ht
  change (c,t)∈O
  apply hsub
  apply mem_cthickening_of_dist_le (c,t) (c,e) ε K ⟨hc,rfl⟩
  simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg hε.le] using ht

theorem exists_convex_endpoint_patch {F₀ F₁ : FourSpace → FourSpace}
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁)
    (heq : ∀ t : ℝ,F₁ (axis t)=F₀ (axis t))
    (hreg : ∀ t ∈ Icc (-1 : ℝ) 1, Function.Injective (fderiv ℝ F₀ (axis t)))
    (e : ℝ)
    (hconvex : ∀ c∈Icc (0 : ℝ) 1,Function.Injective
      ((1-c) • fderiv ℝ F₀ (axis e)+c • fderiv ℝ F₁ (axis e)))
    (d : ℝ) (hd : 0<d) :
    ∃ F : FourSpace → FourSpace,ContDiff ℝ ∞ F ∧
      (∀ t : ℝ,F (axis t)=F₀ (axis t)) ∧
      (∀ p : FourSpace,F₁ p=F₀ p → F p=F₀ p) ∧
      (F=ᶠ[𝓝 (axis e)] F₁) ∧
      (∀ p : FourSpace,d≤|p.1.re-e| → F p=F₀ p) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (axis t)) := by
  obtain ⟨ε,hε,hwindow⟩ := exists_convex_endpoint_window hF₀ hF₁ e hconvex
  let r := min ε d/2
  have hr : 0<r := by dsimp [r]; positivity
  have hmin : 0≤min ε d := (lt_min hε hd).le
  have hrmin : r≤min ε d := by dsimp [r]; exact half_le_self hmin
  have hrε : r≤ε := hrmin.trans (min_le_left _ _)
  have hrd : r≤d := hrmin.trans (min_le_right _ _)
  let β : ContDiffBump e := ⟨r/2,r,by positivity,by linarith⟩
  let F := endpointBlend F₀ F₁ β
  have hF : ContDiff ℝ ∞ F := contDiff_endpointBlend hF₀ hF₁ β.contDiff
  refine ⟨F,hF,endpointBlend_axis F₀ F₁ β heq,?_,?_,?_,?_⟩
  · intro p hp
    simp only [F,endpointBlend,hp]
    module
  · have hn : {p : FourSpace | |p.1.re-e|<r/2}∈𝓝 (axis e) := by
      exact (isOpen_lt (continuous_abs.comp ((Complex.reCLM.continuous.comp continuous_fst).sub continuous_const))
        continuous_const).mem_nhds (by simpa [axis] using (half_pos hr))
    filter_upwards [hn] with p hp
    have hb : β p.1.re=1 := β.one_of_mem_closedBall (by simpa [β,mem_closedBall,Real.dist_eq] using hp.le)
    simp [F,endpointBlend,hb]
  · intro p hp
    have hb : β p.1.re=0 := β.zero_of_le_dist (by simpa [β,Real.dist_eq] using hrd.trans hp)
    simp [F,endpointBlend,hb]
  · intro t ht
    let L := (1-β t) • fderiv ℝ F₀ (axis t)+β t • fderiv ℝ F₁ (axis t)
    have hL : Function.Injective L := by
      by_cases hb : β t=0
      · simpa [L,hb] using hreg t ht
      · apply hwindow (β t) ⟨β.nonneg,β.le_one⟩ t
        have htr : |t-e|<r := by
          have hm := (β.support_eq ▸ hb : t∈Metric.ball e β.rOut)
          simpa [β,mem_ball,Real.dist_eq] using hm
        exact htr.le.trans hrε
    let A := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      F hF.contMDiff.contMDiffOn isOpen_univ (axis t) (mem_univ _) A
        (hasFDerivAt_endpointBlend_axis hF₀ hF₁ β.contDiff heq t).hasMFDerivAt

private theorem corner_agrees_on_real_normal (δ χ S : Plane → FourSpace)
    (p : FourSpace) (hp : p.2.im=0) : cornerMap δ χ S p=movingBoundaryMap δ χ p := by
  have hi : (⟨p.1.im,0⟩ : Plane)=(p.1.im : Plane) := rfl
  simp only [cornerMap,movingBoundaryMap,hp,hi,zero_smul,add_zero]
  module

/-- One actual stationary corner germ is incorporated into the whole moving
arc chart. The genuine common normal quotient is proved positive before the
cutoff is chosen, so both complete surface parametrizations remain intact. -/
theorem exists_actual_relative_corner_patch {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S)
    (hinj : InjOn (fun t : ℝ => δ (t : Plane)) (Icc (-1 : ℝ) 1))
    (hclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns δ χ t))
    (e : ℝ) (he : e∈Icc (-1 : ℝ) 1)
    (hp : 0<volumeCovector (boundaryColumns δ χ e) (fderiv ℝ S 0 Complex.I))
    (d : ℝ) (hd : 0<d) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
    ∃ ε : ℝ,0<ε ∧
      (∀ z : Plane,D (z,0)=δ z) ∧
      (∀ p : FourSpace,p.2.im=0 → D p=movingBoundaryMap δ χ p) ∧
      ((D : FourSpace → FourSpace)=ᶠ[𝓝 (boundaryAxis e)] cornerMap δ χ S) ∧
      (∀ p : FourSpace,d≤|p.1.re-e| → D p=movingBoundaryMap δ χ p) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source) := by
  let F₀ := movingBoundaryMap δ χ
  let F₁ := cornerMap δ χ S
  have hF₀ := contDiff_movingBoundaryMap hδ hχ
  have hF₁ := contDiff_cornerMap hδ hχ hS
  have heq (t : ℝ) : F₁ (axis t)=F₀ (axis t) := by
    exact (cornerMap_zero δ χ S (t : Plane)).trans (movingBoundaryMap_zero δ χ (t : Plane)).symm
  have hreg (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : Function.Injective (fderiv ℝ F₀ (axis t)) := by
    change Function.Injective (fderiv ℝ (movingBoundaryMap δ χ) (boundaryAxis t))
    rw [(hasFDerivAt_movingBoundaryMap hδ hχ t).fderiv]
    exact movingBoundaryDerivative_injective _ _ (hclean t ht)
  have hconvex (c : ℝ) (hc : c∈Icc (0 : ℝ) 1) :
      Function.Injective ((1-c) • fderiv ℝ F₀ (axis e)+c • fderiv ℝ F₁ (axis e)) := by
    change Function.Injective ((1-c) • fderiv ℝ (movingBoundaryMap δ χ) (boundaryAxis e)+
      c • fderiv ℝ (cornerMap δ χ S) (boundaryAxis e))
    rw [(hasFDerivAt_movingBoundaryMap hδ hχ e).fderiv,(hasFDerivAt_cornerMap hδ hχ hS e).fderiv]
    exact convex_corner_derivatives_injective _ _ _ (hclean e he) hp c hc
  obtain ⟨F,hF,haxis,hcommon,hgerm,hfix,hloc⟩ :=
    exists_convex_endpoint_patch hF₀ hF₁ heq hreg e hconvex d hd
  have hreal (p : FourSpace) (hp : p.2.im=0) : F p=F₀ p :=
    hcommon p (corner_agrees_on_real_normal δ χ S p hp)
  have hzero (z : Plane) : F (z,0)=δ z :=
    (hreal (z,0) rfl).trans (movingBoundaryMap_zero δ χ z)
  let K : Set FourSpace := axis '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hne : K.Nonempty := ⟨axis 0,0,by norm_num,rfl⟩
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact hloc t ht
  have hKi : InjOn F K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨u,hu,rfl⟩ hf
    have hh : δ (t : Plane)=δ (u : Plane) := (hzero _).symm.trans (hf.trans (hzero _))
    exact congrArg axis (hinj ht hu hh)
  obtain ⟨D,hKD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hlocal hK hne hKi
  obtain ⟨ε,hε,hεD⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,ε,hε,?_,?_,?_,?_,?_⟩
  · intro z;rw [hD];exact hzero z
  · intro p hp;rw [hD];exact hreal p hp
  · filter_upwards [hgerm] with p hp
    exact (congrFun hD p).trans hp
  · intro p hp;rw [hD];exact hfix p hp
  · intro t ht v w hvw
    apply hεD
    apply mem_cthickening_of_dist_le ((⟨t,v⟩ : Plane),w) (axis t) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,v⟩ : Plane)-(t : Plane)=(v : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [axis,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using hvw

end Poincare4D.WhitneyBoundaryRealization
