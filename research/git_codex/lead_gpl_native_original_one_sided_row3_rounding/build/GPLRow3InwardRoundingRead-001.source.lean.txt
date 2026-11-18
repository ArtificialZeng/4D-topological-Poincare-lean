import GPLRow3InwardRounding

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff

namespace Poincare4D.Thm51Rows34

/-- Terminal read of the strip in angle and signed meridian depth. -/
def inwardRoundingRead (β : S1) (δ : ℝ) (b : Bool) (p : ℝ × ℝ) : ℂ × ℂ :=
  let v := inwardPositive δ p.2
  ((1 + v)⁻¹ • (Circle.exp p.1 : ℂ),
    (compressionPhase β (roundingAngle b p.2 v) : ℂ))

private theorem circleRead_smooth : ContDiff ℝ ∞ (fun θ : ℝ => (Circle.exp θ : ℂ)) := by
  simp only [Circle.coe_exp]
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

private theorem phaseRead_smooth (β : S1) :
    ContDiff ℝ ∞ (fun α : ℝ => (compressionPhase β α : ℂ)) :=
  contDiff_const.mul (circleRead_smooth.comp (contDiff_const.mul contDiff_id))

theorem inwardRoundingRead_smooth (β : S1) {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    ContDiff ℝ ∞ (inwardRoundingRead β δ b) := by
  have hV : ContDiff ℝ ∞ (fun p : ℝ × ℝ => inwardPositive δ p.2) :=
    (inwardPositive_smooth δ).comp contDiff_snd
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 + inwardPositive δ p.2)⁻¹) :=
    (contDiff_const.add hV).inv (fun p => ne_of_gt (by
      have h := (inwardPositive_bounds (s := p.2) hδ).1
      linarith))
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => roundingAngle b p.2 (inwardPositive δ p.2)) :=
    contDiff_const.mul ((contDiff_snd.sub hV).div_const 2)
  exact (hR.smul (circleRead_smooth.comp contDiff_fst)).prodMk ((phaseRead_smooth β).comp hA)

private theorem compressionBandDirection_meridian (u : S1) {δ : ℝ} (hsmall : δ < 1)
    (b : Bool) (s : ℝ) (hs : compressionMeridian u b s ∈ compressionBand δ b) :
    compressionBandDirection hsmall b ⟨compressionMeridian u b s,hs⟩ = u := by
  apply Subtype.ext
  let r : ℝ := (1 + max s 0)⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith [le_max_right s 0])
  change ‖r • (u : ℂ)‖⁻¹ • (r • (u : ℂ)) = (u : ℂ)
  rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.property,
    mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The smooth formula is the literal terminal sample on the original
signed meridian through the chosen torus direction. -/
theorem inwardRoundingRead_eq_sample (β : S1) (θ s : ℝ) {δ : ℝ}
    (hsmall : δ < 1) (b : Bool) (hs : |s| ≤ δ) :
    ∃ hp : compressionMeridian (Circle.exp θ) b s ∈ compressionBand δ b,
      inwardRoundingCoords β hsmall b (1,⟨compressionMeridian (Circle.exp θ) b s,hp⟩) =
        inwardRoundingRead β δ b (θ,s) := by
  let u : S1 := Circle.exp θ
  change ∃ hp : compressionMeridian u b s ∈ compressionBand δ b,
      inwardRoundingCoords β hsmall b (1,⟨compressionMeridian u b s,hp⟩) =
        inwardRoundingRead β δ b (θ,s)
  have hd := compressionDepth_meridian u b
    (show s ∈ Ioo (-1) 1 from ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩)
  have hp : compressionMeridian u b s ∈ compressionBand δ b := by
    change |compressionDepth b (compressionMeridian u b s)| ≤ δ
    rwa [hd]
  refine ⟨hp,?_⟩
  unfold inwardRoundingCoords inwardRoundingRead
  dsimp only
  rw [hd, compressionBandDirection_meridian u hsmall b s hp, inwardRoundingProfile_terminal]

private theorem circleRead_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun x : ℝ => (Circle.exp x : ℂ)) ((Circle.exp θ : ℂ) * Complex.I) θ := by
  simpa only [Circle.coe_exp, id, Function.comp_def, one_mul] using
    (((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp (θ : ℂ)
      ((hasDerivAt_id (θ : ℂ)).mul_const Complex.I)).comp_ofReal)

private theorem inwardPositive_hasDerivAt_zero (δ : ℝ) :
    HasDerivAt (inwardPositive δ) 0 0 := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (x / δ)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  have hs := h.differentiable (by simp) 0
  have hd := (hasDerivAt_id (0 : ℝ)).mul hs.hasDerivAt
  convert hd using 1 <;> first
    | rfl
    | simp [Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))]

/-- At the seam the depth derivative is entirely in the second circle
and the angular derivative is entirely in the first circle. -/
theorem inwardRoundingRead_rim_rank (β : S1) {δ : ℝ} (hδ : 0 < δ) (b : Bool) (θ : ℝ) :
    Function.Injective (fderiv ℝ (inwardRoundingRead β δ b) (θ,0)) := by
  let k : ℝ := if b then 1 else -1
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let ξ := (Circle.exp θ : ℂ) * Complex.I
  let ζ := (β : ℂ) * ((2 * Real.pi * (k / 2)) •
    ((Circle.exp (2 * Real.pi * roundingAngle b 0 (inwardPositive δ 0)) : ℂ) * Complex.I))
  have hv := inwardPositive_hasDerivAt_zero δ
  have hv0 : inwardPositive δ 0 = 0 := inwardPositive_of_nonpos hδ le_rfl
  have hr : HasDerivAt (fun x : ℝ => (1 + inwardPositive δ x)⁻¹) 0 0 := by
    have h := (hv.const_add 1).inv (by rw [hv0, add_zero]; exact one_ne_zero)
    convert h using 1
    simp
  have ha : HasDerivAt (fun x : ℝ => roundingAngle b x (inwardPositive δ x)) (k / 2) 0 := by
    simpa [roundingAngle, k, div_eq_mul_inv, mul_assoc] using
      (((hasDerivAt_id (0 : ℝ)).sub hv).div_const 2).const_mul k
  have hphase : HasDerivAt (fun x : ℝ => (compressionPhase β (roundingAngle b x
      (inwardPositive δ x)) : ℂ)) ζ 0 := by
    have hd := circleRead_hasDerivAt (2 * Real.pi * roundingAngle b 0 (inwardPositive δ 0))
    exact (hd.scomp 0 (ha.const_mul (2 * Real.pi))).const_mul (β : ℂ)
  have hcircle : HasFDerivAt (fun p : ℝ × ℝ => (Circle.exp p.1 : ℂ))
      (A.smulRight ξ) (θ,0) := by
    have hf := (circleRead_hasDerivAt θ).hasFDerivAt
    have hc := hf.comp (θ,0) A.hasFDerivAt
    convert hc using 1 <;> rfl
  have hfirst := (hr.comp_hasFDerivAt (θ,0) B.hasFDerivAt).smul hcircle
  have hfirst' : HasFDerivAt (fun p : ℝ × ℝ => (1 + inwardPositive δ p.2)⁻¹ •
    (Circle.exp p.1 : ℂ)) (A.smulRight ξ) (θ,0) := by
    convert hfirst using 1 <;> first
      | rfl
      | simp [A, B, hv0]
  have hsecond : HasFDerivAt (fun p : ℝ × ℝ => (compressionPhase β (roundingAngle b p.2
      (inwardPositive δ p.2)) : ℂ)) (B.smulRight ζ) (θ,0) := by
    have hf := hphase.hasFDerivAt
    have hc := hf.comp (θ,0) B.hasFDerivAt
    convert hc using 1 <;> rfl
  have hd : fderiv ℝ (inwardRoundingRead β δ b) (θ,0) =
      (A.smulRight ξ).prod (B.smulRight ζ) :=
    (hfirst'.prodMk hsecond).fderiv
  have hunit (u : S1) : (u : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.property]; exact one_ne_zero)
  have hξ : ξ ≠ 0 := mul_ne_zero (hunit _) Complex.I_ne_zero
  have hk : k / 2 ≠ 0 := by cases b <;> norm_num [k]
  have hζ : ζ ≠ 0 := mul_ne_zero (hunit _) (smul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne') hk)
    (mul_ne_zero (hunit _) Complex.I_ne_zero))
  rw [hd]
  intro x y hxy
  apply Prod.ext
  · apply (smul_left_injective ℝ hξ)
    exact congrArg Prod.fst hxy
  · apply (smul_left_injective ℝ hζ)
    exact congrArg Prod.snd hxy

open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- The actual terminal sphere, read along the original angular meridians
on either signed band, is the literal evaluation of the smooth formula
under the original strip map. -/
theorem row3InwardRounded_meridian {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    {δ : ℝ} (hδ : 0 < δ) (hwidth : δ ≤ 1 / 7) (b : Bool) (θ s : ℝ) (hs : |s| ≤ δ) :
    ∃ h : inwardRoundingRead (R.compression a.1 a.2).phase δ b (θ,s) ∈ row3InwardStrip,
      row3InwardRounded R a hδ hwidth (compressionMeridian (Circle.exp θ) b s) =
        row3InwardStripMap Q a ⟨inwardRoundingRead (R.compression a.1 a.2).phase δ b (θ,s),h⟩ := by
  let β := (R.compression a.1 a.2).phase
  let u : S1 := Circle.exp θ
  have hsmall : δ < 1 := hwidth.trans_lt (by norm_num)
  obtain ⟨hp,he⟩ := inwardRoundingRead_eq_sample β θ s hsmall b hs
  let p : compressionBand δ b := ⟨compressionMeridian u b s,hp⟩
  have hm : inwardRoundingRead β δ b (θ,s) ∈ row3InwardStrip :=
    he ▸ inwardRoundingCoords_mem β hδ hsmall b (1,p)
  refine ⟨hm, (row3InwardRounded_band R a hδ hwidth b p).trans ?_⟩
  apply congrArg (row3InwardStripMap Q a)
  exact Subtype.ext he

end Poincare4D.Thm51Rows34
