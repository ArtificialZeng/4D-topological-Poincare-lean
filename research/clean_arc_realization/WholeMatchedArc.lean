import ExitEndpointPatch
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A whole-arc Euclidean ambient chart with both genuine endpoint sheets.
All normal frames, source reparametrizations, invertible endpoint windows and
the final chart are constructed. The shared exit curve is an actual local
parametrization identity; no desired whole-chart conclusion is an input.
The source-strip normalization of a completely arbitrary disk-boundary arc,
and the tangent-bundle trivialization for a non-Euclidean ambient manifold,
are separate remaining geometric obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CleanArcRealization
open Set Metric Topology Function Filter
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem injective_fderiv_of_localDiffeomorph {F : FourSpace → FourSpace} {p : FourSpace}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F p) :
    Function.Injective (fderiv ℝ F p) := by
  let C := h.mfderivToContinuousLinearEquiv (by simp)
  let A := NormedSpace.fromTangentSpace (𝕜 := ℝ) p
  let B := NormedSpace.fromTangentSpace (𝕜 := ℝ) (F p)
  have hc (x : FourSpace) : C (A.symm x)=B.symm (fderiv ℝ F p x) := by
    have hh := congrArg (fun L => L (A.symm x))
      (h.mfderivToContinuousLinearEquiv_coe (by simp))
    rw [mfderiv_eq_fderiv] at hh
    change C (A.symm x)=B.symm (fderiv ℝ F p (A (A.symm x))) at hh
    simpa only [A.apply_symm_apply] using hh
  intro x y hxy
  apply A.symm.injective
  apply C.injective
  rw [hc,hc,hxy]

theorem strip_real_axis (z : Plane) : strip (fun t : ℝ => (t : Plane)) z=z := by
  have hd (t : ℝ) : deriv (fun t : ℝ => (t : Plane)) t=1 :=
    (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).deriv
  simp [strip,hd]

/-- The actual two endpoint sheet germs are matched by the same whole-arc
chart. The initial sheet may be reparametrized by the constructed real
linear equivalence; the full exit curve parameter is retained. -/
theorem exists_whole_matched_arc {β f₀ f₁ : Plane → FourSpace}
    (hβ : ContDiff ℝ ∞ β) (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁)
    (hβinj : InjOn (fun t : ℝ => β (t : Plane)) (Icc (0 : ℝ) 1))
    (hβreg : ∀ t ∈ Icc (0 : ℝ) 1,Function.Injective (fderiv ℝ β (t : Plane)))
    (hstart : f₀ 0=β 0) (hf₀reg : Function.Injective (fderiv ℝ f₀ 0))
    (htrans : Disjoint (LinearMap.range (fderiv ℝ β 0).toLinearMap)
      (LinearMap.range (fderiv ℝ f₀ 0).toLinearMap))
    (hexit : fderiv ℝ f₁ 0 Complex.I∉LinearMap.range (fderiv ℝ β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u : Plane)=β (1+(u : Plane)*Complex.I)) :
    ∃ K : Plane ≃L[ℝ] Plane,∃ n : FourSpace,
      ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
      ∃ ε : ℝ,0<ε ∧
      (∀ z : Plane,D (z,0)=β z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,∀ u : ℝ,∀ w : Plane,
        max |u| ‖w‖≤ε → ((⟨t,u⟩ : Plane),w)∈D.source) ∧
      ((D : FourSpace → FourSpace)=ᶠ[𝓝 (axis 0)] startingMap β f₀ 0 K) ∧
      ((D : FourSpace → FourSpace)=ᶠ[𝓝 (axis 1)] exitMap β f₁ n) ∧
      ((fun w : Plane => D (0,w))=ᶠ[𝓝 0] (fun w => f₀ (K w))) ∧
      ((fun z : Plane => D (1+(z.re : Plane)*Complex.I,(z.im : Plane)))=ᶠ[𝓝 0] f₁) := by
  let α : ℝ → Plane := fun t => (t : Plane)
  have hα : ContDiff ℝ ∞ α := Complex.ofRealCLM.contDiff
  have hd (t : ℝ) : deriv α t=1 := (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).deriv
  obtain ⟨v,hv0,hv⟩ := exists_transverse_along_surface hβ hα
  let F₀ := thickening β α v
  have hF₀ : ContDiff ℝ ∞ F₀ := contDiff_thickening hβ hα v
  have hb₀ (z : Plane) : F₀ (z,0)=β z := by simp [F₀,thickening,α,strip_real_axis]
  have hr₀ : ∀ t ∈ Icc (0 : ℝ) 1,Function.Injective (fderiv ℝ F₀ (axis t)) := by
    intro t ht
    change Function.Injective (fderiv ℝ (thickening β α v) ((t : Plane),0))
    rw [(hasFDerivAt_thickening_axis hβ hα v t).fderiv]
    exact thickeningDerivative_injective (by rw [hd]; exact one_ne_zero) (hβreg t ht) (hv t)
  obtain ⟨q,hq,n,G,hGs,hGb,hGend,hGfix,hGloc⟩ := exists_exit_sheet_patch hF₀ hβ hf₁ hb₀ hr₀
    1 (by norm_num) hexit (1/4) (by norm_num)
  have hrG : ∀ t ∈ Icc (0 : ℝ) 1,Function.Injective (fderiv ℝ G (axis t)) :=
    fun t ht => injective_fderiv_of_localDiffeomorph (hGloc t ht)
  obtain ⟨K,F,hFs,hFb,hFstart,hFfix,hFloc⟩ := exists_starting_sheet_patch hGs hβ hf₀ hGb hrG
    0 (by norm_num) hstart hf₀reg htrans (1/4) (by norm_num)
  have hFend : F=ᶠ[𝓝 (axis 1)] exitMap β f₁ n := by
    have hn : {p : FourSpace | 1/4 < |p.1.re|}∈𝓝 (axis 1) :=
      (isOpen_lt continuous_const (continuous_abs.comp (Complex.reCLM.continuous.comp continuous_fst))).mem_nhds
        (by norm_num [axis])
    filter_upwards [hn,hGend] with p hp he
    rw [hFfix p (by simpa using hp.le)]
    exact he
  let L : ℝ → FourSpace := axis
  let A : Set FourSpace := L '' Icc (0 : ℝ) 1
  have hL : Continuous L := Complex.continuous_ofReal.prodMk continuous_const
  have hA : IsCompact A := isCompact_Icc.image hL
  have hne : A.Nonempty := ⟨(0,0),0,by norm_num,rfl⟩
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F A := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact hFloc t ht
  have hAi : InjOn F A := by
    rintro p ⟨t,ht,rfl⟩ q ⟨s,hs,rfl⟩ he
    have hh : β (t : Plane)=β (s : Plane) := by simpa only [L,axis,hFb] using he
    exact congrArg L (hβinj ht hs hh)
  obtain ⟨D,hAD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hloc hA hne hAi
  obtain ⟨ε,hε,hsub⟩ := hA.exists_cthickening_subset_open D.open_source hAD
  have hDb (z : Plane) : D (z,0)=β z := by rw [hD,hFb]
  have hDstart : (D : FourSpace → FourSpace)=ᶠ[𝓝 (axis 0)] startingMap β f₀ 0 K := by
    simpa only [hD] using hFstart
  have hDend : (D : FourSpace → FourSpace)=ᶠ[𝓝 (axis 1)] exitMap β f₁ n := by
    simpa only [hD] using hFend
  refine ⟨K,n,D,ε,hε,hDb,?_,hDstart,hDend,?_,?_⟩
  · intro t ht u w huw
    apply hsub
    apply mem_cthickening_of_dist_le ((⟨t,u⟩ : Plane),w) (L t) ε A ⟨t,ht,rfl⟩
    have hh : (⟨t,u⟩ : Plane)-(t : Plane)=(u : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [L,axis,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using huw
  · have ht : Tendsto (fun w : Plane => ((0 : Plane),w)) (𝓝 0) (𝓝 (axis 0)) := by
      simpa [axis] using (continuous_const.prodMk continuous_id).continuousAt.tendsto (x := (0 : Plane))
    filter_upwards [hDstart.comp_tendsto ht] with w hw
    dsimp only [Function.comp_apply] at hw
    rw [hw]
    exact startingMap_other β f₀ 0 K w
  · let C : Plane → FourSpace := fun z => (1+(z.re : Plane)*Complex.I,(z.im : Plane))
    have hC : Continuous C :=
      (continuous_const.add ((Complex.continuous_ofReal.comp Complex.continuous_re).mul continuous_const)).prodMk
        (Complex.continuous_ofReal.comp Complex.continuous_im)
    have ht : Tendsto C (𝓝 0) (𝓝 (axis 1)) := by simpa [C,axis] using hC.continuousAt.tendsto (x := 0)
    have hs := (Complex.continuous_re.continuousAt.tendsto (x := (0 : Plane))).eventually hshared
    filter_upwards [hDend.comp_tendsto ht,hs] with z hz hzshare
    dsimp only [Function.comp_apply] at hz
    rw [hz]
    have he := exitMap_other β f₁ 1 n z.re z.im hzshare
    calc
      exitMap β f₁ n (C z)=f₁ ((z.re : Plane)+(z.im : Plane)*Complex.I) := by
        simpa only [C,Complex.ofReal_one] using he
      _ = f₁ z := by
        congr 1
        apply Complex.ext <;> simp

end Poincare4D.CleanArcRealization
