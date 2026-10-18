import RelativeCornerPatch
import WholeMatchedArc

/-! Both genuine stationary corner germs are incorporated in one actual
moving-arc chart by disjoint relative cutoffs. All complete moving-sheet
parameters and the disk zero section are retained. Positive normal quotient
data, obtained from the paired-corner gauge, guarantee invertible blended
derivatives; no gluing of arbitrary coordinate maps is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

private theorem corner_eq_on_real_normal (δ χ S : Plane → FourSpace)
    (p : FourSpace) (hp : p.2.im=0) : cornerMap δ χ S p=movingBoundaryMap δ χ p := by
  have hi : (⟨p.1.im,0⟩ : Plane)=(p.1.im : Plane) := rfl
  simp only [cornerMap,movingBoundaryMap,hp,hi,zero_smul,add_zero]
  module

/-- One actual open chart along the entire moving arc, with both actual
three-sheet corner germs and all whole moving parameters simultaneously. -/
theorem exists_both_corner_moving_chart {δ χ Sm Sp : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ)
    (hSm : ContDiff ℝ ∞ Sm) (hSp : ContDiff ℝ ∞ Sp)
    (hinj : InjOn (fun t : ℝ => δ (t : Plane)) (Icc (-1 : ℝ) 1))
    (hclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns δ χ t))
    (hpm : 0<volumeCovector (boundaryColumns δ χ (-1)) (fderiv ℝ Sm 0 Complex.I))
    (hpp : 0<volumeCovector (boundaryColumns δ χ 1) (fderiv ℝ Sp 0 Complex.I)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
    ∃ ε : ℝ,0<ε ∧
      (∀ z : Plane,D (z,0)=δ z) ∧
      (∀ p : FourSpace,p.2.im=0 → D p=movingBoundaryMap δ χ p) ∧
      ((D : FourSpace → FourSpace)=ᶠ[𝓝 (boundaryAxis (-1))] cornerMap δ χ Sm) ∧
      ((D : FourSpace → FourSpace)=ᶠ[𝓝 (boundaryAxis 1)] cornerMap δ χ Sp) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source) := by
  let F₀ := movingBoundaryMap δ χ
  have hF₀ := contDiff_movingBoundaryMap hδ hχ
  have hreg (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : Function.Injective (fderiv ℝ F₀ (axis t)) := by
    change Function.Injective (fderiv ℝ (movingBoundaryMap δ χ) (boundaryAxis t))
    rw [(hasFDerivAt_movingBoundaryMap hδ hχ t).fderiv]
    exact movingBoundaryDerivative_injective _ _ (hclean t ht)
  have heqm (t : ℝ) : cornerMap δ χ Sm (axis t)=F₀ (axis t) := by
    exact (cornerMap_zero δ χ Sm (t : Plane)).trans (movingBoundaryMap_zero δ χ (t : Plane)).symm
  have hcm (c : ℝ) (hc : c∈Icc (0 : ℝ) 1) : Function.Injective
      ((1-c) • fderiv ℝ F₀ (axis (-1))+c • fderiv ℝ (cornerMap δ χ Sm) (axis (-1))) := by
    change Function.Injective ((1-c) • fderiv ℝ (movingBoundaryMap δ χ) (boundaryAxis (-1))+
      c • fderiv ℝ (cornerMap δ χ Sm) (boundaryAxis (-1)))
    rw [(hasFDerivAt_movingBoundaryMap hδ hχ (-1)).fderiv,
      (hasFDerivAt_cornerMap hδ hχ hSm (-1)).fderiv]
    exact convex_corner_derivatives_injective _ _ _ (hclean (-1) (by norm_num)) hpm c hc
  obtain ⟨FL,hFL,hLaxis,hLcommon,hLgerm,hLfix,hLloc⟩ :=
    exists_convex_endpoint_patch hF₀ (contDiff_cornerMap hδ hχ hSm) heqm hreg
      (-1) hcm (1/4) (by norm_num)
  have hLreal (p : FourSpace) (hp : p.2.im=0) : FL p=F₀ p :=
    hLcommon p (corner_eq_on_real_normal δ χ Sm p hp)
  have hnearR : FL=ᶠ[𝓝 (axis 1)] F₀ := by
    have hn : {p : FourSpace | (1/4 : ℝ) < |p.1.re-(-1)|}∈𝓝 (axis 1) :=
      (isOpen_lt continuous_const (continuous_abs.comp
        ((Complex.reCLM.continuous.comp continuous_fst).sub continuous_const))).mem_nhds (by norm_num [axis])
    filter_upwards [hn] with p hp
    exact hLfix p hp.le
  have heqp (t : ℝ) : cornerMap δ χ Sp (axis t)=FL (axis t) :=
    ((cornerMap_zero δ χ Sp (t : Plane)).trans (movingBoundaryMap_zero δ χ (t : Plane)).symm).trans
      (hLaxis t).symm
  have hregL (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : Function.Injective (fderiv ℝ FL (axis t)) :=
    injective_fderiv_of_localDiffeomorph (hLloc t ht)
  have hcp (c : ℝ) (hc : c∈Icc (0 : ℝ) 1) : Function.Injective
      ((1-c) • fderiv ℝ FL (axis 1)+c • fderiv ℝ (cornerMap δ χ Sp) (axis 1)) := by
    rw [show fderiv ℝ FL (axis 1)=fderiv ℝ F₀ (axis 1) from hnearR.fderiv_eq]
    change Function.Injective ((1-c) • fderiv ℝ (movingBoundaryMap δ χ) (boundaryAxis 1)+
      c • fderiv ℝ (cornerMap δ χ Sp) (boundaryAxis 1))
    rw [(hasFDerivAt_movingBoundaryMap hδ hχ 1).fderiv,
      (hasFDerivAt_cornerMap hδ hχ hSp 1).fderiv]
    exact convex_corner_derivatives_injective _ _ _ (hclean 1 (by norm_num)) hpp c hc
  obtain ⟨F,hF,hRaxis,hRcommon,hRgerm,hRfix,hRloc⟩ :=
    exists_convex_endpoint_patch hFL (contDiff_cornerMap hδ hχ hSp) heqp hregL
      1 hcp (1/4) (by norm_num)
  have hreal (p : FourSpace) (hp : p.2.im=0) : F p=F₀ p := by
    have he : cornerMap δ χ Sp p=FL p := (corner_eq_on_real_normal δ χ Sp p hp).trans (hLreal p hp).symm
    exact (hRcommon p he).trans (hLreal p hp)
  have hzero (z : Plane) : F (z,0)=δ z :=
    (hreal (z,0) rfl).trans (movingBoundaryMap_zero δ χ z)
  have hleft : F=ᶠ[𝓝 (axis (-1))] cornerMap δ χ Sm := by
    have hn : {p : FourSpace | (1/4 : ℝ) < |p.1.re-1|}∈𝓝 (axis (-1)) :=
      (isOpen_lt continuous_const (continuous_abs.comp
        ((Complex.reCLM.continuous.comp continuous_fst).sub continuous_const))).mem_nhds (by norm_num [axis])
    filter_upwards [hn,hLgerm] with p hp hpg
    exact (hRfix p hp.le).trans hpg
  let K : Set FourSpace := axis '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hne : K.Nonempty := ⟨axis 0,0,by norm_num,rfl⟩
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact hRloc t ht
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
  · filter_upwards [hleft] with p hp;exact (congrFun hD p).trans hp
  · filter_upwards [hRgerm] with p hp;exact (congrFun hD p).trans hp
  · intro t ht v w hvw
    apply hεD
    apply mem_cthickening_of_dist_le ((⟨t,v⟩ : Plane),w) (axis t) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,v⟩ : Plane)-(t : Plane)=(v : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [axis,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using hvw

end Poincare4D.WhitneyBoundaryRealization
