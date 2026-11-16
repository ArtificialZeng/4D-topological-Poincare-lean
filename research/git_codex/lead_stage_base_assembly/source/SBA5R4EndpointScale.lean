import SBA5R4GraphStrict
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem cone_left_sigma_pos (P : ParentCollarR2 sign k N) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hl : 0 ≤ q.1.re) (hu : q.1.re < P.η₀) (hw : jWeightR false P.lam q = 0) :
    0 < (collarCoordR (sign k) P.lam (toCollar q)).2.1 := by
  obtain ⟨hreg,_⟩ := P.cone_formula false q ⟨hq.1,RevPC.parentPiece_im hq⟩ (parent_regular P hq)
    (by simpa [jSide,jTau] using hl) (by simpa [jSide,jTau] using hu)
  have hpos := (cone_boundary_radii P false q hq hz (by simpa [jSide,jTau] using hl)
    (by simpa [jSide,jTau] using hu)).1
  have hb := hreg.1
  simp only [jDisk,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_expI,mul_one,Real.norm_of_nonneg hpos.le] at hb
  by_contra hs
  have hr : collarRadius1 0 (collarCoordR (sign k) P.lam (toCollar q)).2.1 = normalRadius := by
    simp [collarRadius1,Real.sqrt_sq_eq_abs,abs_of_nonpos (le_of_not_gt hs)]
  have hg : (jPolarR2 (sign k) false P.lam P.η₀ q).1.re =
      normalRadius-jCut P.η₀ q.1.re*regDepth P.lam 0 q.2 := by
    simp [jPolarR2,hw,jLocalR2,jLocalR,collarCoordR,toCollar,hz,jTau] at hr ⊢
    exact hr
  rw [hg] at hb
  have hc : 0 ≤ jCut P.η₀ q.1.re := Real.smoothTransition.nonneg _
  have hd : 0 ≤ regDepth P.lam 0 q.2 := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hc hd]

theorem core_left_sigma_negative {δ t : ℝ} (hδ : 0 < δ) (ht : Real.pi/2 < t)
    (hupper : t-δ/2 < Real.pi) : (collarBase true 0 (t,-δ)).1 < 0 := by
  have hg := smoothGraph_zero_left (t-δ/2) hupper
  have hm : max (Real.pi-(t-δ/2)) (t-δ/2) < t+δ/2 := max_lt (by linarith) (by linarith)
  change (smoothGraph 0 (t+-δ/2)-t+-δ/2)/2 < 0
  have he : t+-δ/2 = t-δ/2 := by ring
  rw [he,hg]
  linarith

theorem negative_collar_scale_bound (P : ParentCollarR2 sign k N) (hsign : sign k = true) :
    P.η₀ ≤ gap/(2*(Real.pi+2*gap)) := by
  let δ := ExplicitFiniteGeneratorTubes.radius sign k
  let W := Real.pi+2*gap
  let c := gap/(2*W)
  have hδ : 0 < δ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  have hW : 0 < W := by dsimp [W,gap]; norm_num [normalRadius,portRadius]; linarith [Real.pi_pos]
  have hc : 0 < c := div_pos (by norm_num [gap,portRadius,normalRadius]) (by positivity)
  by_contra hn
  have he : c < P.η₀ := lt_of_not_ge hn
  let τ := (c+P.η₀)/2
  have hτc : c < τ := by dsimp [τ]; linarith
  have hτη : τ < P.η₀ := by dsimp [τ]; linarith
  have hτ : 0 < τ := hc.trans hτc
  have hτcap : τ < 1/32 := hτη.trans_le P.η₀_small
  let t := AffineMap.lineMap (leftParameter true) (rightParameter true) (2*τ)
  have ht : Real.pi/2 < t := by
    have hmul := (div_lt_iff₀ (show 0 < 2*W by positivity)).mp hτc

    dsimp [t,AffineMap.lineMap,leftParameter,rightParameter,W] at *
    nlinarith
  have htcap : t < Real.pi := by
    have hmul := mul_lt_mul_of_pos_left hτcap (show 0 < 2*W by positivity)
    dsimp [t,AffineMap.lineMap,leftParameter,rightParameter,W] at *
    norm_num [gap,normalRadius,portRadius] at *
    nlinarith [Real.pi_pos]
  let q : ℝ → Ambient := fun s => ((τ : ℂ),(-(s : ℂ)))
  let B := fun s : ℝ => (collarCoordR (sign k) P.lam (toCollar (q s))).2.1
  let d := fun s : ℝ => regDepth P.lam 0 (-(s : ℂ))
  have hlamzero : P.lam δ = 0 := P.lam_profile.2.1 δ (le_refl δ)
  have hdδ : d δ = 0 := by simp [d,regDepth,Complex.norm_real,abs_of_pos hδ,hlamzero]
  have hBδ : B δ < 0 := by
    have hnorm : ‖-(δ : ℂ)‖ = δ := by simp [Complex.norm_real,Real.norm_of_nonneg hδ.le]
    dsimp only [B,collarCoordR,toCollar,collarAngle,q]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,neg_zero]
    rw [hsign]
    change (collarBase true (d δ) (t,-δ)).1 < 0
    rw [hdδ]
    exact core_left_sigma_negative hδ ht (by linarith)
  have hdc : Continuous d := by have hl := P.lam_profile.1.continuous; unfold d regDepth; fun_prop
  have hBc : Continuous B := by
    have hl := P.lam_profile.1.continuous
    unfold B collarCoordR toCollar q collarAngle collarBase smoothGraph smoothMax regDepth
    simp only [hsign,↓reduceIte]
    fun_prop
  have hn : ∀ᶠ s : ℝ in 𝓝 δ, B s < 0 ∧ d s < 2*τ ∧ s < δ+P.ε := by
    filter_upwards [hBc.continuousAt.eventually (isOpen_Iio.mem_nhds hBδ),
      hdc.continuousAt.eventually (isOpen_Iio.mem_nhds (by change d δ < 2*τ; rw [hdδ]; positivity)),
      (isOpen_Iio.mem_nhds (show δ < δ+P.ε by linarith [P.ε_pos]))] with s hb hd hs
    exact ⟨hb,hd,hs⟩
  have hself : ∀ᶠ s : ℝ in 𝓝[>] δ, δ < s := self_mem_nhdsWithin
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] δ, δ < s ∧ B s < 0 ∧ d s < 2*τ ∧ s < δ+P.ε :=
    hself.and (hn.filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,hs,hbs,hds,hss⟩ := hnear.exists
  have hspos := hδ.trans hs
  have hnorm : ‖-(s : ℂ)‖ = s := by simp [Complex.norm_real,Real.norm_of_nonneg hspos.le]
  have hq : q s ∈ parentPiece δ P.ε := by
    refine ⟨⟨?_,?_,Or.inl ?_⟩,Or.inr ?_⟩ <;> simp only [q,Complex.ofReal_im,abs_zero,hnorm]
    · exact P.ε_pos
    · exact hss
    · exact le_refl 0
    · exact hs
  have hdpos : 0 < d s := by simpa [d,q] using parent_regular P hq
  have hw : jWeightR false P.lam (q s) = 0 := by
    simp only [jWeightR,show 0 < regDepth P.lam (-(q s).1.im) (q s).2 from by simpa [q] using hdpos,↓reduceIte]
    rw [Real.smoothTransition.one_of_one_le]
    · norm_num
    · rw [le_div_iff₀ (by simpa [q] using hdpos)]
      simp only [q,jSide,jTau,Bool.false_eq_true,↓reduceIte,Complex.ofReal_re,Complex.ofReal_im,neg_zero,sub_zero,one_mul,mul_one]
      exact hds.le
  exact (not_lt_of_ge (cone_left_sigma_pos P (q s) hq (by simp [q]) hτ.le hτη hw).le) hbs
end Poincare4D.SBA5.R4
