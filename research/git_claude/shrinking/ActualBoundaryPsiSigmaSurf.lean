import ActualBoundaryPsiSigmaBand

/-!
# E2.8c: `Σ'` on the whole floor surface, and its torus conjugate `Σ'_tor`

Same task (CL-ACTUAL-BOUNDARY-PSI). With `c = xor s true`:

* `sigmaPage` (receipt 67) is a homeomorphism of the plane preserving the floor page. Its inverse is explicit:
  undo the two hole twists, then the ring spiral.
* **`sigmaSurf`**: `sigmaPage` on the page part and `sigmaBand` (E2.8b) on the band part of the floor surface.
  The two agree on the two hole circles (`sigmaPage_holeI/III`).
  * It is continuous and injective, with image the whole floor surface.
  * So it is a homeomorphism `sigmaSurfHomeo` of the compact floor surface.
* **`sigmaTor = Θ ∘ Σ' ∘ Θ⁻¹ : torSurf ≃ₜ torSurf`**, with the exact values:
  * `sigmaTor_page`: `floorChart q ↦ floorChart (sigmaPage q)`;
  * `sigmaTor_band`: `bandChart c p ↦ bandChart c (sigmaBand p)`.

Not claimed: the ceiling correspondence, the isotopies, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open TorusCore (sI sIII Bpar bconj bandPt floorPage pagePart floorSurf thF' bandLev torSurf floorSurfHomeo
  surfChart floorChart bandChart)

variable (s : Bool)

/-! ### `sigmaPage` is a homeomorphism of the plane preserving the floor page -/

theorem norm_spiral (q : ℂ) : ‖Complex.exp (((ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q‖ = ‖q‖ :=
  norm_exp_mul _ q

/-- The inverse of `sigmaPage`: undo both hole twists, then the ring spiral. -/
def sigmaPageInv (q : ℂ) : ℂ :=
  let p := holeTwist (-1) (-Δtw s) (holeTwist 1 (-Δtw s) q)
  Complex.exp (((-ringAngle s ‖p‖ : ℝ) : ℂ) * Complex.I) * p

theorem holeTwist_comm' (a b : ℝ) (q : ℂ) :
    holeTwist (-1) a (holeTwist 1 b q) = holeTwist 1 b (holeTwist (-1) a q) :=
  (holeTwist_comm b a q).symm

theorem sigmaPageInv_sigmaPage (q : ℂ) : sigmaPageInv s (sigmaPage s q) = q := by
  unfold sigmaPageInv sigmaPage
  simp only
  rw [holeTwist_neg, holeTwist_neg, norm_spiral, ← mul_assoc, ← Complex.exp_add,
    show ((-ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I + ((ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
    Complex.exp_zero, one_mul]

theorem sigmaPage_sigmaPageInv (q : ℂ) : sigmaPage s (sigmaPageInv s q) = q := by
  unfold sigmaPageInv sigmaPage
  simp only
  set p := holeTwist (-1) (-Δtw s) (holeTwist 1 (-Δtw s) q) with hp
  have hn : ‖Complex.exp (((-ringAngle s ‖p‖ : ℝ) : ℂ) * Complex.I) * p‖ = ‖p‖ := norm_exp_mul _ p
  rw [hn, ← mul_assoc, ← Complex.exp_add,
    show ((ringAngle s ‖p‖ : ℝ) : ℂ) * Complex.I + ((-ringAngle s ‖p‖ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
    Complex.exp_zero, one_mul, hp, holeTwist_add, add_neg_cancel, holeTwist_zero, holeTwist_add,
    add_neg_cancel, holeTwist_zero]

theorem sigmaPage_bijective : Function.Bijective (sigmaPage s) :=
  ⟨Function.LeftInverse.injective (sigmaPageInv_sigmaPage s),
    Function.RightInverse.surjective (sigmaPage_sigmaPageInv s)⟩

theorem continuous_ringSpiral (sgn : ℝ) :
    Continuous (fun q : ℂ => Complex.exp (((sgn * ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q) := by
  unfold ringAngle; have := continuous_rotCut; fun_prop

theorem continuous_sigmaPage : Continuous (sigmaPage s) := by
  have h1 : Continuous (fun q : ℂ => holeTwist 1 (Δtw s) q) :=
    (continuous_holeTwist 1).comp (continuous_const.prodMk continuous_id)
  have h3 : Continuous (fun q : ℂ => holeTwist (-1) (Δtw s) q) :=
    (continuous_holeTwist (-1)).comp (continuous_const.prodMk continuous_id)
  have hsp : Continuous (fun q : ℂ => Complex.exp (((ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q) := by
    have := continuous_ringSpiral s 1; simpa using this
  have h := h1.comp (h3.comp hsp)
  exact h

/-- A hole twist preserves the floor page. -/
theorem holeTwist_mem_floorPage {c : ℂ} (hc : c = 1 ∨ c = -1) (ω : ℝ) {q : ℂ} (hq : q ∈ floorPage) :
    holeTwist c ω q ∈ floorPage := by
  by_cases hfar : 1 / 4 ≤ ‖q - c‖
  · rw [holeTwist_of_far c ω hfar]; exact hq
  · have hn := norm_holeTwist_sub c ω q
    rw [not_le] at hfar
    obtain ⟨h1, h2, h3⟩ := hq
    have key : ∀ x : ℂ, ‖x - c‖ < 1 / 4 → ‖x‖ ≤ 8 ∧ 1 / 32 ≤ ‖x - (if c = 1 then -1 else 1)‖ := by
      intro x hx
      rcases hc with rfl | rfl
      · refine ⟨?_, ?_⟩
        · have := norm_le_norm_add_norm_sub' x 1 |>.trans (by rw [norm_one]; linarith : ‖(1 : ℂ)‖ + ‖x - 1‖ ≤ 8)
          exact this
        · simp only [↓reduceIte]
          have := norm_sub_norm_le (2 : ℂ) (1 - x)
          rw [show (2 : ℂ) - (1 - x) = x - -1 by ring, show ‖(2 : ℂ)‖ = 2 by simp, norm_sub_rev] at this
          linarith
      · refine ⟨?_, ?_⟩
        · have := norm_le_norm_add_norm_sub' x (-1) |>.trans (by rw [norm_neg, norm_one]; linarith :
            ‖(-1 : ℂ)‖ + ‖x - -1‖ ≤ 8)
          exact this
        · rw [ite_eq_right (by norm_num)]
          have := norm_sub_norm_le (-2 : ℂ) (-1 - x)
          rw [show (-2 : ℂ) - (-1 - x) = x - 1 by ring, show ‖(-2 : ℂ)‖ = 2 by simp, norm_sub_rev] at this
          linarith
    have hk := key _ (by rw [hn]; exact hfar)
    rcases hc with rfl | rfl
    · refine ⟨hk.1, by rw [hn]; exact h2, ?_⟩
      have := hk.2; simp only [↓reduceIte, sub_neg_eq_add] at this; exact this
    · refine ⟨hk.1, ?_, by rw [← sub_neg_eq_add, hn, sub_neg_eq_add]; exact h3⟩
      have := hk.2; rw [ite_eq_right (by norm_num)] at this; exact this

/-- The ring spiral preserves the floor page. -/
theorem spiral_mem_floorPage (sgn : ℝ) {q : ℂ} (hq : q ∈ floorPage) :
    Complex.exp (((sgn * ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q ∈ floorPage := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hn : ‖Complex.exp (((sgn * ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q‖ = ‖q‖ := norm_exp_mul _ q
  by_cases hr : ‖q‖ ≤ 2
  · rw [ringAngle_of_le s hr, mul_zero]; simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    exact ⟨h1, h2, h3⟩
  · rw [not_le] at hr
    refine ⟨by rw [hn]; exact h1, ?_, ?_⟩
    · have := norm_sub_norm_le (Complex.exp (((sgn * ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q) 1
      rw [hn, norm_one] at this; linarith
    · have := norm_sub_norm_le (Complex.exp (((sgn * ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q) (-1)
      rw [hn, norm_neg, norm_one, sub_neg_eq_add] at this; linarith

theorem sigmaPage_mem {q : ℂ} (hq : q ∈ floorPage) : sigmaPage s q ∈ floorPage := by
  unfold sigmaPage
  have h := spiral_mem_floorPage s 1 hq
  simp only [one_mul] at h
  exact holeTwist_mem_floorPage (Or.inl rfl) _ (holeTwist_mem_floorPage (Or.inr rfl) _ h)

theorem sigmaPageInv_mem {q : ℂ} (hq : q ∈ floorPage) : sigmaPageInv s q ∈ floorPage := by
  unfold sigmaPageInv
  simp only
  have h := holeTwist_mem_floorPage (Or.inr rfl) (-Δtw s) (holeTwist_mem_floorPage (Or.inl rfl) (-Δtw s) hq)
  have := spiral_mem_floorPage s (-1) h
  simp only [neg_one_mul] at this
  exact this

/-! ### `Σ'` on the floor surface -/

/-- **`Σ'` on the floor surface**, in window coordinates: `sigmaPage` on the page part, `sigmaBand` on the band. -/
def sigmaSurf (x : ℝ × ℂ) : ℝ × ℂ :=
  if x.1 = thF' then (thF', sigmaPage s x.2)
  else bandPt (xor s true) (sigmaBand s (Function.invFunOn (bandPt (xor s true)) Bpar x))

theorem sigmaSurf_page {x : ℝ × ℂ} (hx : x ∈ pagePart) : sigmaSurf s x = (thF', sigmaPage s x.2) := by
  unfold sigmaSurf; rw [ite_eq_left (show x.1 = thF' from hx.1)]

theorem sigmaBand_sI (ζ : ℂ) : sigmaBand s (sI, ζ) = (sI, Complex.exp ((rotσ s sI : ℂ) * Complex.I) * ζ) := by
  unfold sigmaBand; rw [σF_sI]

theorem sigmaBand_sIII (ζ : ℂ) :
    sigmaBand s (sIII, ζ) = (sIII, Complex.exp ((rotσ s sIII : ℂ) * Complex.I) * ζ) := by
  unfold sigmaBand; rw [σF_sIII]

theorem sigmaSurf_band {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    sigmaSurf s (bandPt (xor s true) p) = bandPt (xor s true) (sigmaBand s p) := by
  have hinv : Function.invFunOn (bandPt (xor s true)) Bpar (bandPt (xor s true) p) = p :=
    (TorusCore.injOn_bandPt (xor s true)).leftInvOn_invFunOn hp
  unfold sigmaSurf
  split_ifs with h
  · rcases TorusCore.bandLev_eq_thF hp h with h1 | h1
    · have hpe : p = (sI, p.2) := Prod.ext h1 rfl
      rw [hpe, sigmaBand_sI, TorusCore.bandPt_sI, TorusCore.bandPt_sI]
      exact Prod.ext rfl (sigmaPage_holeI s hp.2.2)
    · have hpe : p = (sIII, p.2) := Prod.ext h1 rfl
      rw [hpe, sigmaBand_sIII, TorusCore.bandPt_sIII, TorusCore.bandPt_sIII]
      exact Prod.ext rfl (sigmaPage_holeIII s hp.2.2)
  · rw [hinv]

theorem continuousOn_sigmaSurf : ContinuousOn (sigmaSurf s) (floorSurf (xor s true)) := by
  have hP : ContinuousOn (sigmaSurf s) pagePart :=
    (continuous_const.prodMk ((continuous_sigmaPage s).comp continuous_snd)).continuousOn.congr
      (fun x hx => sigmaSurf_page s hx)
  have hbij : BijOn (bandPt (xor s true)) Bpar (bandPt (xor s true) '' Bpar) :=
    ⟨mapsTo_image _ _, TorusCore.injOn_bandPt _, surjOn_image _ _⟩
  have : CompactSpace Bpar := isCompact_iff_compactSpace.mp TorusCore.isCompact_Bpar
  let e : Bpar ≃ₜ (bandPt (xor s true) '' Bpar) :=
    ((TorusCore.continuousOn_bandPt _).mapsToRestrict (mapsTo_image _ _)).homeoOfEquivCompactToT2
      (f := hbij.equiv _)
  have hB : ContinuousOn (sigmaSurf s) (bandPt (xor s true) '' Bpar) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (bandPt (xor s true) '' Bpar).domRestrict (sigmaSurf s) =
        fun y => bandPt (xor s true) (sigmaBand s (e.symm y : ℝ × ℂ)) := by
      funext y
      have hy : (e (e.symm y) : ℝ × ℂ) = y := congrArg Subtype.val (e.apply_symm_apply y)
      show sigmaSurf s (y : ℝ × ℂ) = _
      rw [← hy]
      exact sigmaSurf_band s (e.symm y).2
    rw [hfun]
    exact (TorusCore.continuousOn_bandPt _).comp_continuous
      ((continuous_sigmaBand s).comp (continuous_subtype_val.comp e.symm.continuous))
      (fun y => sigmaBand_mem s (e.symm y).2)
  exact hP.union_of_isClosed hB TorusCore.isCompact_pagePart.isClosed (TorusCore.isCompact_bandPart _).isClosed

theorem σF_eq_end {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) (h : σF s σ = sI ∨ σF s σ = sIII) : σ = sI ∨ σ = sIII := by
  rcases h with h | h
  · left; exact (σF_strictMonoOn s).injOn ⟨h1, h2⟩ ⟨le_rfl, sI_le_sIII⟩ (h.trans (σF_sI s).symm)
  · right; exact (σF_strictMonoOn s).injOn ⟨h1, h2⟩ ⟨sI_le_sIII, le_rfl⟩ (h.trans (σF_sIII s).symm)

theorem band_end_mem_pagePart {p : ℝ × ℂ} (hp : p ∈ Bpar) (h : p.1 = sI ∨ p.1 = sIII) :
    bandPt (xor s true) p ∈ pagePart := by
  rcases h with h | h
  · have hpe : p = (sI, p.2) := Prod.ext h rfl
    rw [hpe, TorusCore.bandPt_sI]
    exact ⟨Set.mem_singleton _, TorusCore.holeI_mem_floorPage _ hp.2.2⟩
  · have hpe : p = (sIII, p.2) := Prod.ext h rfl
    rw [hpe, TorusCore.bandPt_sIII]
    exact ⟨Set.mem_singleton _, TorusCore.holeIII_mem_floorPage _ hp.2.2⟩

theorem injOn_sigmaSurf : InjOn (sigmaSurf s) (floorSurf (xor s true)) := by
  have hP : InjOn (sigmaSurf s) pagePart := by
    intro x hx y hy h
    rw [sigmaSurf_page s hx, sigmaSurf_page s hy] at h
    exact Prod.ext (hx.1.trans hy.1.symm) ((sigmaPage_bijective s).injective (congrArg Prod.snd h))
  have hB : InjOn (sigmaSurf s) (bandPt (xor s true) '' Bpar) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h
    rw [sigmaSurf_band s hp, sigmaSurf_band s hp'] at h
    rw [sigmaBand_injOn s hp hp' (TorusCore.injOn_bandPt _ (sigmaBand_mem s hp) (sigmaBand_mem s hp') h)]
  refine TorusCore.glue_injOn hP hB ?_
  rintro x hx _ ⟨p, hp, rfl⟩ h
  rw [sigmaSurf_page s hx, sigmaSurf_band s hp] at h
  have hlev : bandLev (sigmaBand s p) = thF' := (congrArg Prod.fst h).symm
  have hend := σF_eq_end s hp.1 hp.2.1 (TorusCore.bandLev_eq_thF (sigmaBand_mem s hp) hlev)
  have hyP := band_end_mem_pagePart s hp hend
  have := hP hx hyP (by rw [sigmaSurf_page s hx, h, ← sigmaSurf_band s hp, sigmaSurf_page s hyP])
  rw [this]; exact ⟨p, hp, rfl⟩

theorem image_sigmaSurf : sigmaSurf s '' floorSurf (xor s true) = floorSurf (xor s true) := by
  unfold TorusCore.floorSurf
  rw [image_union]
  congr 1
  · ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [sigmaSurf_page s hy]
      exact ⟨Set.mem_singleton _, sigmaPage_mem s hy.2⟩
    · intro hx
      refine ⟨(thF', sigmaPageInv s x.2), ⟨Set.mem_singleton _, sigmaPageInv_mem s hx.2⟩, ?_⟩
      rw [sigmaSurf_page s ⟨Set.mem_singleton _, sigmaPageInv_mem s hx.2⟩]
      exact Prod.ext hx.1.symm (sigmaPage_sigmaPageInv s x.2)
  · ext x; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [sigmaSurf_band s hp]
      exact ⟨_, sigmaBand_mem s hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨p', hp', hpe⟩ := sigmaBand_surjOn s hp
      exact ⟨bandPt (xor s true) p', ⟨p', hp', rfl⟩, by rw [sigmaSurf_band s hp', hpe]⟩

/-- **`Σ'` as a homeomorphism of the floor surface.** -/
def sigmaSurfHomeo : floorSurf (xor s true) ≃ₜ floorSurf (xor s true) := by
  have : CompactSpace (floorSurf (xor s true)) :=
    isCompact_iff_compactSpace.mp (TorusCore.isCompact_floorSurf _)
  have hmaps : MapsTo (sigmaSurf s) (floorSurf (xor s true)) (floorSurf (xor s true)) :=
    fun x hx => image_sigmaSurf s ▸ mem_image_of_mem _ hx
  have hbij : BijOn (sigmaSurf s) (floorSurf (xor s true)) (floorSurf (xor s true)) :=
    ⟨hmaps, injOn_sigmaSurf s, fun y hy => by rw [← image_sigmaSurf s] at hy; exact hy⟩
  exact ((continuousOn_sigmaSurf s).mapsToRestrict hmaps).homeoOfEquivCompactToT2 (f := hbij.equiv _)

theorem sigmaSurfHomeo_apply (x : floorSurf (xor s true)) : (sigmaSurfHomeo s x : ℝ × ℂ) = sigmaSurf s x := rfl

/-- **`Σ'_tor = Θ ∘ Σ' ∘ Θ⁻¹`.** -/
def sigmaTor : torSurf ≃ₜ torSurf :=
  (floorSurfHomeo (xor s true)).symm.trans ((sigmaSurfHomeo s).trans (floorSurfHomeo (xor s true)))

theorem sigmaTor_eq {x : floorSurf (xor s true)} :
    sigmaTor s (floorSurfHomeo (xor s true) x) = floorSurfHomeo (xor s true) (sigmaSurfHomeo s x) := by
  unfold sigmaTor
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

/-- `Σ'_tor` on the page part. -/
theorem sigmaTor_page {q : ℂ} (hq : q ∈ floorPage) (hm : floorChart q ∈ torSurf) :
    (sigmaTor s ⟨floorChart q, hm⟩ : TorusCore.Tor) = floorChart (sigmaPage s q) := by
  have hxP : ((thF', q) : ℝ × ℂ) ∈ pagePart := ⟨Set.mem_singleton _, hq⟩
  have hx : ((thF', q) : ℝ × ℂ) ∈ floorSurf (xor s true) := Or.inl hxP
  have he : floorSurfHomeo (xor s true) ⟨_, hx⟩ = ⟨floorChart q, hm⟩ :=
    Subtype.ext (TorusCore.surfChart_page hxP _)
  rw [← he, sigmaTor_eq, TorusCore.floorSurfHomeo_apply, sigmaSurfHomeo_apply]
  show surfChart (xor s true) (sigmaSurf s (thF', q)) = _
  rw [sigmaSurf_page s hxP]
  exact TorusCore.surfChart_page ⟨Set.mem_singleton _, sigmaPage_mem s hq⟩ _

/-- `Σ'_tor` on the band part. -/
theorem sigmaTor_band {p : ℝ × ℂ} (hp : p ∈ Bpar) (hm : bandChart (xor s true) p ∈ torSurf) :
    (sigmaTor s ⟨bandChart (xor s true) p, hm⟩ : TorusCore.Tor) = bandChart (xor s true) (sigmaBand s p) := by
  have hx : bandPt (xor s true) p ∈ floorSurf (xor s true) := Or.inr ⟨p, hp, rfl⟩
  have he : floorSurfHomeo (xor s true) ⟨_, hx⟩ = ⟨bandChart (xor s true) p, hm⟩ :=
    Subtype.ext (TorusCore.surfChart_band _ hp)
  rw [← he, sigmaTor_eq, TorusCore.floorSurfHomeo_apply, sigmaSurfHomeo_apply]
  show surfChart (xor s true) (sigmaSurf s (bandPt (xor s true) p)) = _
  rw [sigmaSurf_band s hp]
  exact TorusCore.surfChart_band _ (sigmaBand_mem s hp)

end Poincare4D.ActualBoundaryPsi
