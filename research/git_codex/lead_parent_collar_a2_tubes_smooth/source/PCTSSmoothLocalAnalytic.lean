import PCTSSmoothRadial

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient normalRadius)

noncomputable def fromCollar (p : (ℝ × ℂ) × ℝ) : Ambient := (⟨p.1.1,-p.2⟩,p.1.2)

theorem fromCollar_toCollar (q : Ambient) : fromCollar (toCollar q) = q := by
  apply Prod.ext
  · apply Complex.ext <;> simp [fromCollar,toCollar]
  · rfl

theorem contDiff_fromCollar : ContDiff ℝ ∞ fromCollar := by
  unfold fromCollar
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact (cda_complexMk contDiffAt_fst.fst contDiffAt_snd.neg).prodMk contDiffAt_fst.snd

/-- The accepted corrected corner inverse gives an invertible derivative after
converting the actual complex source coordinates. -/
theorem localCorner_invertible (negative : Bool) (lam : ℝ → ℝ) {δ κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ (1/4) κ) (q : Ambient)
    (hn : q.1.im < 0) (hζ : ‖q.2‖ < 1/16) :
    (fderiv ℝ (fun q => collarCoordR negative lam (toCollar q)) q).IsInvertible := by
  let A := fun q => collarCoordR negative lam (toCollar q)
  have hR : toCollar q ∈ regRegion δ (1/16) :=
    ⟨(Complex.abs_im_le_norm _).trans_lt hζ,Or.inl (neg_pos.mpr hn)⟩
  have hreg : 0 < regDepth lam (-q.1.im) q.2 := by
    unfold regDepth
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (lam ‖q.2‖)]
  have hA : ContDiffAt ℝ ∞ A q :=
    (cda_collarCoordR negative hδ hp hreg).comp q contDiff_toCollar.contDiffAt
  obtain ⟨_,hopen,Q,hQ,hQl⟩ := pcollCornerSmoothTarget_holds negative lam δ (1/4) κ hδ hp
    (by norm_num) (by norm_num)
  have hQa : ContDiffAt ℝ ∞ Q (A q) := hQ.contDiffAt (hopen.mem_nhds ⟨toCollar q,hR,rfl⟩)
  apply invertible_of_local_left
    (by simp [Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex])
    hA (contDiff_fromCollar.contDiffAt.comp (A q) hQa)
  have hN : ∀ᶠ x : Ambient in 𝓝 q, x.1.im < 0 ∧ ‖x.2‖ < 1/16 :=
    ((isOpen_lt contDiff_im_fst.continuous continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds ⟨hn,hζ⟩
  filter_upwards [hN] with x hx
  change fromCollar (Q (collarCoordR negative lam (toCollar x))) = x
  rw [hQl (toCollar x) ⟨(Complex.abs_im_le_norm _).trans_lt hx.2,Or.inl (neg_pos.mpr hx.1)⟩]
  exact fromCollar_toCollar x

/-- The exact corrected local realization has invertible derivative at negative depth,
provided the true depth is smaller than normalRadius and the transverse point is in the slab. -/
theorem corrected_local_invertible (negative : Bool) (lam : ℝ → ℝ) {δ κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ (1/4) κ) (q : Ambient)
    (hn : q.1.im < 0) (hζ : ‖q.2‖ < 1/16) (hD : -q.1.im < normalRadius) :
    (fderiv ℝ (fun q => collarRealR negative lam (toCollar q)) q).IsInvertible := by
  let A := fun q => collarCoordR negative lam (toCollar q)
  have hd : 0 < regDepth lam (-q.1.im) q.2 := by
    unfold regDepth
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (lam ‖q.2‖)]
  have hA : ContDiffAt ℝ ∞ A q :=
    (cda_collarCoordR negative hδ hp hd).comp q contDiff_toCollar.contDiffAt
  have hc : 0 < (A q).1 := neg_pos.mpr hn
  have hb := collarRadius_bounds hc.le (A q).2.1
  have h₁ : 0 < collarRadius1 (A q).1 (A q).2.1 := by
    have hp₀ : 0 < normalRadius-(A q).1 := sub_pos.mpr hD
    exact hp₀.trans_le hb.1
  have h₂ : 0 < collarRadius2 (A q).1 (A q).2.1 := by
    have hp₀ : 0 < normalRadius-(A q).1 := sub_pos.mpr hD
    exact hp₀.trans_le hb.2.1
  obtain ⟨eA,heA⟩ := localCorner_invertible negative lam hδ hp q hn hζ
  obtain ⟨eR,heR⟩ := radialPolar_invertible (A q) hc h₁ h₂
  refine ⟨eA.trans eR,?_⟩
  change eR.toContinuousLinearMap.comp eA.toContinuousLinearMap = fderiv ℝ (radialPolar ∘ A) q
  rw [fderiv_comp q ((radialPolar_contDiffAt (A q) hc.ne').differentiableAt (by simp))
    (hA.differentiableAt (by simp)),← heA,← heR]

end PCTS
end Poincare4D.ParentCollarLead
