import NativeWhitneySeamBlendLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff
namespace Poincare4D.ActualNativeWhitneySeamBlend

private theorem vertical_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {t s : ℝ} (hf : DifferentiableAt ℝ f (t,s)) :
    HasDerivAt (fun y : ℝ => f (t,y)) (fderiv ℝ f (t,s) (0,1)) s := by
  exact hf.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

private theorem horizontal_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {t : ℝ} (hf : DifferentiableAt ℝ f (t,0)) :
    HasDerivAt (fun x : ℝ => f (x,0)) (fderiv ℝ f (t,0) (1,0)) t := by
  exact hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0:ℝ)))

private theorem axis_rank (L : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ)) (γ' n : ℂ)
    (h1 : L (1,0) = (γ',0)) (h2 : (L (0,1)).2 = n)
    (hγ : γ' ≠ 0) (hn : n ≠ 0) : Injective L := by
  have hform (v : ℝ × ℝ) :
      L v = v.1 • (γ',0) + v.2 • L (0,1) := by
    have hv : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by
      apply Prod.ext <;> simp
    calc
      L v = L (v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ)) := congrArg L hv
      _ = _ := by rw [map_add, map_smul, map_smul, h1]
  intro v w he
  have hs : (v-w).2 • n = (0 : ℂ) := by
    have h := congrArg Prod.snd ((hform (v-w)).symm.trans ((map_sub L v w).trans (sub_eq_zero.mpr he)))
    change ((v-w).1 • (0:ℂ) + (v-w).2 • (L (0,1)).2) = 0 at h
    simpa only [smul_zero,zero_add,h2] using h
  have hvs : (v-w).2 = 0 := by
    by_contra hf
    exact smul_ne_zero hf hn hs
  have hf : (v-w).1 • γ' = (0 : ℂ) := by
    have h := congrArg Prod.fst ((hform (v-w)).symm.trans ((map_sub L v w).trans (sub_eq_zero.mpr he)))
    change (v-w).1 • γ' + (v-w).2 • (L (0,1)).1 = 0 at h
    simpa only [hvs,zero_smul,add_zero] using h
  have hvf : (v-w).1 = 0 := by
    by_contra hs
    exact smul_ne_zero hs hγ hf
  exact sub_eq_zero.mp (Prod.ext hvf hvs)

private def normalProbe (n : ℂ) : ℂ →L[ℝ] ℝ :=
  n.re • Complex.reCLM + n.im • Complex.imCLM

private theorem probe_pos {n : ℂ} (hn : n ≠ 0) : 0 < normalProbe n n := by
  change 0 < n.re * n.re + n.im * n.im
  by_contra h
  have hre : n.re = 0 := by nlinarith [sq_nonneg n.re, sq_nonneg n.im]
  have him : n.im = 0 := by nlinarith [sq_nonneg n.re, sq_nonneg n.im]
  exact hn (Complex.ext (by simpa only [Complex.zero_re] using hre)
    (by simpa only [Complex.zero_im] using him))

/-- A continuous nonzero normal jet along the axis gives a uniform sheet-free
band away from that axis by a strictly monotone real probe in each fiber. -/
private theorem uniform_normal_incidence
    {J K : Set ℝ} {r : ℝ} (hJ : IsOpen J) (hK : IsCompact K) (hKJ : K ⊆ J) (hr : 0 < r)
    {F : ℝ × ℝ → ℂ} {N : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (J ×ˢ Ioo (-r) r)) (hN : ContinuousOn N J)
    (hAxis : ∀ t ∈ J, F (t,0) = 0)
    (hJet : ∀ t ∈ J, fderiv ℝ F (t,0) (0,1) = N t ∧ N t ≠ 0) :
    ∃ (U : Set ℝ) (η : ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ J ∧
      0 < η ∧ η ≤ r ∧ ∀ p ∈ U ×ˢ Ioo (-η) η, F p = 0 ↔ p.2 = 0 := by
  let A : Set (ℝ × ℝ) := J ×ˢ Ioo (-r) r
  let D : ℝ × ℝ → ℂ := fun p => fderiv ℝ F p (0,1)
  let Q : ℝ × ℝ → ℝ := fun p => normalProbe (N p.1) (D p)
  have hA : IsOpen A := hJ.prod isOpen_Ioo
  have hD : ContinuousOn D A :=
    (hF.continuousOn_fderiv_of_isOpen hA (by simp)).clm_apply continuousOn_const
  have hNP : ContinuousOn (fun p : ℝ × ℝ => N p.1) A :=
    hN.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hQ : ContinuousOn Q A := by
    change ContinuousOn (fun p : ℝ × ℝ =>
      (N p.1).re * (D p).re + (N p.1).im * (D p).im) A
    exact ((Complex.continuous_re.comp_continuousOn hNP).mul
      (Complex.continuous_re.comp_continuousOn hD)).add
      ((Complex.continuous_im.comp_continuousOn hNP).mul
      (Complex.continuous_im.comp_continuousOn hD))
  let O := A ∩ Q ⁻¹' Ioi (0 : ℝ)
  have hO : IsOpen O := hQ.isOpen_inter_preimage hA isOpen_Ioi
  have hKO : K ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    subst s
    refine ⟨⟨hKJ ht,neg_lt_zero.mpr hr,hr⟩,?_⟩
    change 0 < normalProbe (N t) (fderiv ℝ F (t,0) (0,1))
    rw [(hJet t (hKJ ht)).1]
    exact probe_pos (hJet t (hKJ ht)).2
  obtain ⟨U,V,hU,hV,hKU,h0V,hUV⟩ :=
    generalized_tube_lemma hK (isCompact_singleton : IsCompact ({0} : Set ℝ)) hO hKO
  have h0 : (0:ℝ) ∈ V := h0V (mem_singleton 0)
  have hUJ : U ⊆ J := fun t ht => (hUV (show (t,0) ∈ U ×ˢ V from ⟨ht,h0⟩)).1.1
  obtain ⟨d,hd,hBall⟩ := Metric.isOpen_iff.mp hV 0 h0
  let η := min d r
  have hη : 0 < η := lt_min hd hr
  have hηr : η ≤ r := min_le_right _ _
  have hVband : Ioo (-η) η ⊆ V := by
    intro s hs
    apply hBall
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hs).trans_le (min_le_left _ _)
  refine ⟨U,η,hU,hKU,hUJ,hη,hηr,?_⟩
  intro p hp
  let f : ℝ → ℝ := fun s => normalProbe (N p.1) (F (p.1,s))
  have hroom (s : ℝ) (hs : s ∈ Ioo (-η) η) : (p.1,s) ∈ O :=
    hUV (show (p.1,s) ∈ U ×ˢ V from ⟨hp.1,hVband hs⟩)
  have hmono : StrictMonoOn f (Ioo (-η) η) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact (normalProbe (N p.1)).continuous.comp_continuousOn
        (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun s hs => (hroom s hs).1))
    · intro s hs
      have hz := hroom s (interior_subset hs)
      have hFd := (hF.contDiffAt (hA.mem_nhds hz.1)).differentiableAt (by simp)
      have hdiff : HasDerivAt f (Q (p.1,s)) s :=
        (normalProbe (N p.1)).hasFDerivAt.comp_hasDerivAt s (vertical_slice hFd)
      rw [hdiff.deriv]
      exact hz.2
  have hzero : (0:ℝ) ∈ Ioo (-η) η := ⟨neg_lt_zero.mpr hη,hη⟩
  constructor
  · intro h
    apply hmono.injOn hp.2 hzero
    change normalProbe (N p.1) (F (p.1,p.2)) = normalProbe (N p.1) (F (p.1,0))
    rw [h,hAxis _ (hUJ hp.1)]
  · intro he
    have hpair : p = (p.1,0) := Prod.ext rfl he
    exact (congrArg F hpair).trans (hAxis _ (hUJ hp.1))

theorem nativeWhitneySeamBlendTarget_holds : nativeWhitneySeamBlendTarget := by
  intro J K r γ N θ C M hJ hK hKJ hr hγ hN hReg hθ hC hM hAxis hJet
  let A : Set (ℝ × ℝ) := J ×ˢ Ioo (-r) r
  let B : ℝ × ℝ → ℂ × ℂ := fun p => (1-θ p.1) • C p + θ p.1 • M p
  let F : ℝ × ℝ → ℂ := fun p => (B p).2
  have hA : IsOpen A := hJ.prod isOpen_Ioo
  have hΘ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => θ p.1) A :=
    hθ.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have hB : ContDiffOn ℝ ∞ B A :=
    ((contDiffOn_const.sub hΘ).smul hC).add (hΘ.smul hM)
  have hF : ContDiffOn ℝ ∞ F A := contDiff_snd.contDiffOn.comp hB (mapsTo_univ _ _)
  have hAxisA (t : ℝ) (ht : t ∈ J) : (t,0) ∈ A := ⟨ht,neg_lt_zero.mpr hr,hr⟩
  have hRead (t : ℝ) (ht : t ∈ J) : B (t,0) = (γ t,0) := by
    change (1-θ t) • C (t,0) + θ t • M (t,0) = _
    rw [(hAxis t ht).1,(hAxis t ht).2,←add_smul,sub_add_cancel,one_smul]
  have hFirst (t : ℝ) (ht : t ∈ J) :
      fderiv ℝ B (t,0) (1,0) = (fderiv ℝ γ t 1,0) := by
    have hBd := (hB.contDiffAt (hA.mem_nhds (hAxisA t ht))).differentiableAt (by simp)
    have hgd := (hγ.contDiffAt (hJ.mem_nhds ht)).differentiableAt (by simp)
    have hLine : HasDerivAt (fun x : ℝ => (γ x, (0:ℂ))) (fderiv ℝ γ t 1,0) t :=
      hgd.hasDerivAt.prodMk (hasDerivAt_const t (0:ℂ))
    exact (horizontal_slice hBd).unique (hLine.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJ.mem_nhds ht) (fun s hs => hRead s hs)))
  have hSecond (t : ℝ) (ht : t ∈ J) : fderiv ℝ F (t,0) (0,1) = N t := by
    have hCd := (hC.contDiffAt (hA.mem_nhds (hAxisA t ht))).differentiableAt (by simp)
    have hMd := (hM.contDiffAt (hA.mem_nhds (hAxisA t ht))).differentiableAt (by simp)
    have hFd := (hF.contDiffAt (hA.mem_nhds (hAxisA t ht))).differentiableAt (by simp)
    have hc : HasDerivAt (fun s : ℝ => (C (t,s)).2) (N t) 0 := by
      rw [←(hJet t ht).1]
      exact (vertical_slice hCd).snd
    have hm : HasDerivAt (fun s : ℝ => (M (t,s)).2) (N t) 0 := by
      rw [←(hJet t ht).2]
      exact (vertical_slice hMd).snd
    have hD := (hc.const_smul (1 - θ t)).add (hm.const_smul (θ t))
    have hV : (1-θ t) • N t + θ t • N t = N t := by
      rw [←add_smul,sub_add_cancel,one_smul]
    rw [hV] at hD
    exact (vertical_slice hFd).unique hD
  have hSecondB (t : ℝ) (ht : t ∈ J) : (fderiv ℝ B (t,0) (0,1)).2 = N t := by
    have hBd := (hB.contDiffAt (hA.mem_nhds (hAxisA t ht))).differentiableAt (by simp)
    have hFd := (hF.contDiffAt (hA.mem_nhds (hAxisA t ht))).differentiableAt (by simp)
    have hReadD : HasDerivAt (fun s : ℝ => (B (t,s)).2)
        (fderiv ℝ B (t,0) (0,1)).2 0 := (vertical_slice hBd).snd
    exact (hReadD.unique (vertical_slice hFd)).trans (hSecond t ht)
  refine ⟨hB,?_,?_,?_,?_⟩
  · intro p hp
    change (1-θ p.1) • C p + θ p.1 • M p = C p
    rw [hp,sub_zero,one_smul,zero_smul,add_zero]
  · intro p hp
    change (1-θ p.1) • C p + θ p.1 • M p = M p
    rw [hp,sub_self,zero_smul,one_smul,zero_add]
  · intro t ht
    exact ⟨hRead t ht,hFirst t ht,hSecondB t ht,
      axis_rank _ _ _ (hFirst t ht) (hSecondB t ht) (hReg t ht).1 (hReg t ht).2⟩
  · exact uniform_normal_incidence hJ hK hKJ hr hF hN
      (fun t ht => congrArg Prod.snd (hRead t ht))
      (fun t ht => ⟨hSecond t ht,(hReg t ht).2⟩)

end Poincare4D.ActualNativeWhitneySeamBlend
#print axioms Poincare4D.ActualNativeWhitneySeamBlend.nativeWhitneySeamBlendTarget_holds
