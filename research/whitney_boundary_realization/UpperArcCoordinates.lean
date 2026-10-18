import PairedCornerMovingChart

/-! Actual rational coordinates around the complete upper semicircle.  The
map includes both endpoints and their open continuations; its transverse
coordinate is the genuine radial deficit, not a supplied collar. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization.UpperArc
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def circle (t : ℝ) : Plane := ⟨2*t/(1+t^2),(1-t^2)/(1+t^2)⟩
def velocity (t : ℝ) : Plane := ⟨2*(1-t^2)/(1+t^2)^2,-4*t/(1+t^2)^2⟩
def radial (z : Plane) : Plane := (1+z.im) • circle z.re

theorem denominator_pos (t : ℝ) : 0<1+t^2 := by positivity

@[simp] theorem circle_minus_one : circle (-1) = (-1 : Plane) := by
  apply Complex.ext <;> norm_num [circle]
@[simp] theorem circle_one : circle 1 = (1 : Plane) := by
  apply Complex.ext <;> norm_num [circle]
@[simp] theorem circle_zero : circle 0 = Complex.I := by
  apply Complex.ext <;> norm_num [circle]

@[simp] theorem circle_normSq (t : ℝ) : Complex.normSq (circle t)=1 := by
  dsimp [circle,Complex.normSq]
  field_simp
  ring

@[simp] theorem norm_circle (t : ℝ) : ‖circle t‖=1 := by
  have h := Complex.sq_norm (circle t)
  rw [circle_normSq] at h
  nlinarith [norm_nonneg (circle t)]

theorem circle_parameter (t : ℝ) : (circle t).re/(1+(circle t).im)=t := by
  have hn := ne_of_gt (denominator_pos t)
  dsimp [circle]
  field_simp
  ring

theorem circle_injective : Function.Injective circle := by
  intro s t h
  have hh := congrArg (fun z : Plane => z.re/(1+z.im)) h
  simpa only [circle_parameter] using hh

theorem circle_im_nonneg {t : ℝ} (ht : t∈Icc (-1 : ℝ) 1) : 0≤(circle t).im := by
  dsimp [circle]
  apply div_nonneg _ (denominator_pos t).le
  have hh : 0≤(1-t)*(1+t) := mul_nonneg (by linarith [ht.2]) (by linarith [ht.1])
  nlinarith

theorem contDiff_circle : ContDiff ℝ ∞ circle := by
  have hd : ContDiff ℝ ∞ (fun t : ℝ => 1+t^2) := contDiff_const.add (contDiff_id.pow 2)
  have hr : ContDiff ℝ ∞ (fun t : ℝ => 2*t/(1+t^2)) :=
    (contDiff_const.mul contDiff_id).div hd (fun t => ne_of_gt (denominator_pos t))
  have hi : ContDiff ℝ ∞ (fun t : ℝ => (1-t^2)/(1+t^2)) :=
    (contDiff_const.sub (contDiff_id.pow 2)).div hd (fun t => ne_of_gt (denominator_pos t))
  exact Complex.equivRealProdCLM.symm.contDiff.comp (hr.prodMk hi)

theorem hasDerivAt_circle (t : ℝ) : HasDerivAt circle (velocity t) t := by
  have hid := hasDerivAt_id t
  have hd : HasDerivAt (fun y : ℝ => 1+y^2) (2*t) t := by
    simpa using (hid.pow 2).const_add 1
  have hr : HasDerivAt (fun y : ℝ => 2*y/(1+y^2))
      ((2*(1+t^2)-(2*t)*(2*t))/(1+t^2)^2) t :=
    by simpa using! (hid.const_mul 2).div hd (ne_of_gt (denominator_pos t))
  have hi : HasDerivAt (fun y : ℝ => (1-y^2)/(1+y^2))
      (((-(2*t))*(1+t^2)-(1-t^2)*(2*t))/(1+t^2)^2) t := by
    simpa using! ((hid.pow 2).const_sub 1).div hd (ne_of_gt (denominator_pos t))
  have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp t (hr.prodMk hi)
  convert h.hasDerivAt using 1
  · rfl
  · simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply,one_smul]
    change velocity t=(⟨(2*(1+t^2)-(2*t)*(2*t))/(1+t^2)^2,
        ((-(2*t))*(1+t^2)-(1-t^2)*(2*t))/(1+t^2)^2⟩ : Plane)
    apply Complex.ext <;> dsimp [velocity] <;> ring

theorem contDiff_radial : ContDiff ℝ ∞ radial :=
  (contDiff_const.add Complex.imCLM.contDiff).smul (contDiff_circle.comp Complex.reCLM.contDiff)

@[simp] theorem radial_real (t : ℝ) : radial (t : Plane)=circle t := by
  simp [radial]

theorem norm_radial (z : Plane) : ‖radial z‖=|1+z.im| := by
  change ‖((1+z.im) : ℝ) • circle z.re‖=_
  rw [norm_smul,norm_circle,mul_one,Real.norm_eq_abs]

theorem radial_circle_iff {z : Plane} (hz : -1<z.im) :
    Complex.normSq (radial z)=1 ↔ z.im=0 := by
  have h := Complex.sq_norm (radial z)
  rw [norm_radial,abs_of_pos (by linarith : 0<1+z.im)] at h
  constructor
  · intro he;rw [he] at h;nlinarith
  · intro he;simp [radial,he]

def derivative (t : ℝ) : Plane →L[ℝ] Plane :=
  Complex.reCLM.smulRight (velocity t)+Complex.imCLM.smulRight (circle t)

theorem hasFDerivAt_radial (t : ℝ) :
    HasFDerivAt radial (derivative t) (t : Plane) := by
  have hc := (hasDerivAt_circle t).hasFDerivAt.comp (t : Plane) Complex.reCLM.hasFDerivAt
  have hi := (Complex.imCLM.hasFDerivAt (x := (t : Plane))).const_add 1
  convert hi.smul hc using 1
  · rfl
  · ext z
    simp [derivative]

theorem derivative_injective (t : ℝ) : Function.Injective (derivative t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [derivative,add_apply,ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,velocity,circle,Complex.zero_re,Complex.zero_im,
    smul_eq_mul] at hr hi
  have hn := ne_of_gt (denominator_pos t)
  field_simp at hr hi
  have hre : 2*(1+t^2)^2*z.re=0 := by
    linear_combination (1-t^2)*hr-2*t*hi
  have him : (1+t^2)^3*z.im=0 := by
    linear_combination 2*t*hr+(1-t^2)*hi
  exact Complex.ext ((mul_eq_zero.mp hre).resolve_left (by positivity))
    ((mul_eq_zero.mp him).resolve_left (by positivity))

/-- One actual open two-dimensional chart around the entire closed upper
semicircle. No source/target chart or neighborhood is an input. -/
theorem exists_chart :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞,
    ∃ ε : ℝ,0<ε ∧
      (D : Plane → Plane)=radial ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ u : ℝ,|u|≤ε → (⟨t,u⟩ : Plane)∈D.source) ∧
      (∀ z∈D.source,-1<z.im) ∧
      (∀ z∈D.source,Complex.normSq (D z)=1 ↔ z.im=0) := by
  let K : Set Plane := Complex.ofReal '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hne : K.Nonempty := ⟨0,0,by norm_num,rfl⟩
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ radial K := by
    rintro ⟨z,⟨t,ht,rfl⟩⟩
    let A := (LinearEquiv.ofInjectiveEndo (derivative t).toLinearMap (derivative_injective t)).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      radial contDiff_radial.contMDiff.contMDiffOn isOpen_univ (t : Plane) (mem_univ _) A
        (hasFDerivAt_radial t).hasMFDerivAt
  have hinj : InjOn radial K := by
    rintro z ⟨t,ht,rfl⟩ w ⟨u,hu,rfl⟩ he
    rw [radial_real,radial_real] at he
    exact congrArg Complex.ofReal (circle_injective he)
  obtain ⟨D₀,hKD₀,hD₀⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hlocal hK hne hinj
  let O : Set Plane := {z | -1<z.im}
  have hO : IsOpen O := isOpen_lt continuous_const Complex.continuous_im
  let D : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞ :=
    { toFun := D₀
      invFun := D₀.symm
      source := D₀.source∩O
      target := D₀.target∩D₀.symm ⁻¹' O
      map_source' := by
        intro z hz
        refine ⟨D₀.map_source hz.1,?_⟩
        change D₀.symm (D₀ z)∈O
        exact (D₀.left_inv hz.1).symm ▸ hz.2
      map_target' := fun z hz => ⟨D₀.map_target hz.1,hz.2⟩
      left_inv' := fun z hz => D₀.left_inv hz.1
      right_inv' := fun z hz => D₀.right_inv hz.1
      open_source := D₀.open_source.inter hO
      open_target := D₀.symm.contMDiffOn.continuousOn.isOpen_inter_preimage D₀.open_target hO
      contMDiffOn_toFun := D₀.contMDiffOn.mono inter_subset_left
      contMDiffOn_invFun := D₀.symm.contMDiffOn.mono inter_subset_left }
  have hKD : K⊆D.source := by
    rintro z ⟨t,ht,rfl⟩
    exact ⟨hKD₀ ⟨t,ht,rfl⟩,by simp [O]⟩
  obtain ⟨ε,hε,hεD⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,ε,hε,?_,?_,?_,?_⟩
  · exact hD₀
  · intro t ht u hu
    apply hεD
    apply mem_cthickening_of_dist_le (⟨t,u⟩ : Plane) (t : Plane) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,u⟩ : Plane)-(t : Plane)=(u : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [dist_eq_norm,hh,norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs] using hu
  · intro z hz;exact hz.2
  · intro z hz;change Complex.normSq (D₀ z)=1 ↔ z.im=0;rw [hD₀];exact radial_circle_iff hz.2

end Poincare4D.WhitneyBoundaryRealization.UpperArc
