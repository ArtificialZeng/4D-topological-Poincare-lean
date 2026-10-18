import ReferenceWhitneyIsotopy

/-! The actual reference Whitney family has a jointly smooth inverse. The
proof uses the inverse function theorem on (t,x) ↦ (t,H(t,x)); no isotopy or
inverse-regularity hypothesis is added to the reference theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.WhitneyIsotopyDiffeomorph
open Set Metric Topology
open scoped ContDiff Manifold

section Inverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

def derivativeEquiv (f : E → E) (hd : ∀ x, Function.Bijective (fderiv ℝ f x))
    (x : E) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap (hd x).1).toContinuousLinearEquiv

omit [CompleteSpace E] in
theorem hasDeriv (f : E → E) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ x, Function.Bijective (fderiv ℝ f x)) (x : E) :
    HasFDerivAt f (derivativeEquiv f hd x : E →L[ℝ] E) x :=
  ((hf.differentiable (by simp)) x).hasFDerivAt

def homeomorph (f : E → E) (hf : ContDiff ℝ ∞ f)
    (hb : Function.Bijective f) (hd : ∀ x, Function.Bijective (fderiv ℝ f x)) : E ≃ₜ E :=
  (Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hf.continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv
      (fun x => hf.contDiffAt.hasStrictFDerivAt' (hasDeriv f hf hd x) (by simp)))

theorem contDiff_inverse (f : E → E) (hf : ContDiff ℝ ∞ f)
    (hb : Function.Bijective f) (hd : ∀ x, Function.Bijective (fderiv ℝ f x)) :
    ContDiff ℝ ∞ (homeomorph f hf hb hd).symm :=
  (homeomorph f hf hb hd).contDiff_symm (hasDeriv f hf hd) hf

end Inverse

abbrev Space := Fin 4 → ℝ
def total (H : ℝ → Space → Space) (p : ℝ × Space) : ℝ × Space := (p.1, H p.1 p.2)

theorem contDiff_total (H : ℝ → Space → Space)
    (hH : ContDiff ℝ ∞ (fun p : ℝ × Space => H p.1 p.2)) :
    ContDiff ℝ ∞ (total H) := contDiff_fst.prodMk hH

theorem total_bijective (H : ℝ → Space → Space) (hb : ∀ t, Function.Bijective (H t)) :
    Function.Bijective (total H) := by
  constructor
  · rintro ⟨t,x⟩ ⟨u,y⟩ he
    have ht : t = u := congrArg Prod.fst he
    subst u
    exact Prod.ext rfl ((hb t).1 (congrArg Prod.snd he))
  · rintro ⟨t,y⟩
    obtain ⟨x,hx⟩ := (hb t).2 y
    exact ⟨(t,x), Prod.ext rfl hx⟩

theorem total_derivative_vertical (H : ℝ → Space → Space)
    (hH : ContDiff ℝ ∞ (fun p : ℝ × Space => H p.1 p.2))
    (p : ℝ × Space) (v : Space) :
    fderiv ℝ (total H) p (0,v) = (0, fderiv ℝ (H p.1) p.2 v) := by
  have he := (((contDiff_total H hH).differentiable (by simp) p).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  have hslice : (total H) ∘ (fun x : Space => (p.1,x)) =
      fun x : Space => (p.1,H p.1 x) := rfl
  rw [hslice] at he
  have hsliceDiff : ContDiff ℝ ∞ (H p.1) := hH.comp (contDiff_const.prodMk contDiff_id)
  have hd := (hsliceDiff.differentiable (by simp) p.2).hasFDerivAt
  have hs := ((hasFDerivAt_const p.1 p.2).prodMk hd).fderiv
  rw [hs] at he
  exact (congrArg (fun L : Space →L[ℝ] (ℝ × Space) => L v) he).symm

theorem total_derivative_bijective (H : ℝ → Space → Space)
    (hH : ContDiff ℝ ∞ (fun p : ℝ × Space => H p.1 p.2))
    (hd : ∀ t x, Function.Bijective (fderiv ℝ (H t) x)) (p : ℝ × Space) :
    Function.Bijective (fderiv ℝ (total H) p) := by
  have he : fderiv ℝ (total H) p =
      (ContinuousLinearMap.fst ℝ ℝ Space).prod
        (fderiv ℝ (fun q : ℝ × Space => H q.1 q.2) p) :=
    (hasFDerivAt_fst.prodMk ((hH.differentiable (by simp) p).hasFDerivAt)).fderiv
  have hi : Function.Injective (fderiv ℝ (total H) p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hv1 : v.1 = 0 := by rw [he] at hv; exact congrArg Prod.fst hv
    have hv' : fderiv ℝ (total H) p (0,v.2) = 0 := by
      simpa only [← hv1, Prod.mk.eta] using hv
    rw [total_derivative_vertical H hH] at hv'
    have hv2 : v.2 = 0 := (hd p.1 p.2).1 (by simpa using congrArg Prod.snd hv')
    exact Prod.ext hv1 hv2
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (total H) p).toLinearMap)).mp hi⟩

theorem exists_smooth_family (H : ℝ → Space → Space)
    (hH : ContDiff ℝ ∞ (fun p : ℝ × Space => H p.1 p.2))
    (hb : ∀ t, Function.Bijective (H t))
    (hd : ∀ t x, Function.Bijective (fderiv ℝ (H t) x)) :
    ∃ D : ℝ → Space ≃ₘ[ℝ] Space,
      (∀ t x, D t x = H t x) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Space => D p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Space => (D p.1).symm p.2) := by
  let T := homeomorph (total H) (contDiff_total H hH)
    (total_bijective H hb) (total_derivative_bijective H hH hd)
  have hTi : ContDiff ℝ ∞ T.symm := contDiff_inverse _ _ _ _
  let e (t : ℝ) := Equiv.ofBijective (H t) (hb t)
  have he (p : ℝ × Space) : (e p.1).symm p.2 = (T.symm p).2 := by
    have ht := T.apply_symm_apply p
    change total H (T.symm p) = p at ht
    have ht1 := congrArg Prod.fst ht
    change (T.symm p).1 = p.1 at ht1
    have ht2 : H p.1 (T.symm p).2 = p.2 := by
      have hh := congrArg Prod.snd ht
      change H (T.symm p).1 (T.symm p).2 = p.2 at hh
      rwa [ht1] at hh
    apply (e p.1).injective
    exact ((e p.1).apply_symm_apply p.2).trans ht2.symm
  have hei : ContDiff ℝ ∞ (fun p : ℝ × Space => (e p.1).symm p.2) := by
    have hfun : (fun p : ℝ × Space => (e p.1).symm p.2) = fun p => (T.symm p).2 := funext he
    rw [hfun]
    exact contDiff_snd.comp hTi
  let D (t : ℝ) : Space ≃ₘ[ℝ] Space :=
    { toEquiv := e t
      contMDiff_toFun := (hH.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hei.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  exact ⟨D, fun _ _ => rfl, hH, hei⟩

theorem intersection_in_domain {η : ℝ} (hη : 0 < η) {y : Space}
    (ha : y ∈ ReferenceWhitneyIsotopy.whitneyA 4 2)
    (hb : y ∈ ReferenceWhitneyIsotopy.whitneyB 4 2) :
    y ∈ ReferenceWhitneyIsotopy.whitneyDom 4 η := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hb.1]
    nlinarith [sq_nonneg η]
  · rw [ha.1]
    linarith
  · intro j hj
    have hz : ReferenceWhitneyIsotopy.coordN y j = 0 := by
      by_cases he : j = 2
      · exact hb.2 j hj (by omega)
      · exact ha.2 j (by omega)
    simpa [hz] using hη

theorem exists_whitney_diffeomorph {η : ℝ} (hη : 0 < η) :
    ∃ K : Set Space, IsCompact K ∧ K ⊆ ReferenceWhitneyIsotopy.whitneyDom 4 η ∧
      ∃ D : ℝ → Space ≃ₘ[ℝ] Space,
        ContDiff ℝ ∞ (fun p : ℝ × Space => D p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × Space => (D p.1).symm p.2) ∧
        (∀ t y, y ∉ K → D t y = y ∧ (D t).symm y = y) ∧
        (∀ t, t ≤ 0 → ∀ y, D t y = y) ∧
        (∀ t, 1 ≤ t → ∀ y, D t y = D 1 y) ∧
        ∀ y ∈ ReferenceWhitneyIsotopy.whitneyA 4 2,
          D 1 y ∉ ReferenceWhitneyIsotopy.whitneyB 4 2 := by
  obtain ⟨K,hK,hKs,H,hH,hb,hd,hfix,hzero,hone,havoid⟩ :=
    ReferenceWhitneyIsotopy.exists_whitney_isotopy 4 2 (by omega) (by omega) hη
  obtain ⟨D,hD,hDf,hDi⟩ := exists_smooth_family H hH hb hd
  refine ⟨K,hK,hKs,D,hDf,hDi,?_,?_,?_,?_⟩
  · intro t y hy
    have he : D t y = y := (hD t y).trans (hfix t y hy)
    exact ⟨he, by apply (D t).injective; simpa using he.symm⟩
  · intro t ht y
    rw [hD]
    exact hzero t ht y
  · intro t ht y
    simp only [hD]
    exact hone t ht y
  · intro y hy
    rw [hD]
    by_cases hs : y ∈ ReferenceWhitneyIsotopy.whitneyDom 4 η
    · exact havoid y hy hs
    · rw [hfix 1 y (fun hk => hs (hKs hk))]
      exact fun hb => hs (intersection_in_domain hη hy hb)

end Poincare4D.CoreReembedding.WhitneyIsotopyDiffeomorph
