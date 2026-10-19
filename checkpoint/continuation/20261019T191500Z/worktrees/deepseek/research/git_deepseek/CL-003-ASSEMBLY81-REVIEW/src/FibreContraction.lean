import ScaleJoint

/-!
# Fibre contraction with a variable factor

The first half of the disk-fixing contraction of Lemma 8.1 (Freedman p. 427, Diagram 8.2: "an ambient isotopy which
may be taken to be the identity near `d`"): the complex fibre coordinate `w` is contracted radially towards a centre
`c` on the ball `‖w - c‖ < R` by the piecewise-linear profile of `BoxShrink`, with a contraction factor
`ℓ (θ, y₁) ∈ [l₀, 1]` depending continuously on the other two coordinates. Where `ℓ = 1` the map is the identity;
this is how a disk `{θ = θ₀, y₁ = y₁ᶜ}` (on which `ℓ = 1`) is fixed pointwise while points away from it are
contracted towards `c`. The inverse is the same construction with `scaleInv`; joint continuity of the profile
family in `(ℓ, r)` is `ScaleJoint`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

section FibreContraction

variable (c : ℂ) (R : ℝ) (ℓ : Real.Angle × ℝ → ℝ)

/-- The normalised distance of the fibre coordinate from the centre. -/
def fibreNorm (p : Ambient) : ℝ := ‖p.2.2 - c‖ / R

theorem continuous_fibreNorm : Continuous (fibreNorm c R) :=
  (continuous_snd.snd.sub continuous_const).norm.div_const _

/-- The contraction: `w ↦ c + scale (ℓ (θ, y₁)) (fibreNorm p) • (w - c)`. -/
def fibreContractionMap (p : Ambient) : Ambient :=
  (p.1, p.2.1, c + (scale (ℓ (p.1, p.2.1)) (fibreNorm c R p) : ℂ) * (p.2.2 - c))

/-- The inverse: the same with `scaleInv`. -/
def fibreContractionInvMap (p : Ambient) : Ambient :=
  (p.1, p.2.1, c + (scaleInv (ℓ (p.1, p.2.1)) (fibreNorm c R p) : ℂ) * (p.2.2 - c))

variable {R} (hR : 0 < R) {l₀ : ℝ} (hl₀ : 0 < l₀) (hℓ0 : ∀ q, l₀ ≤ ℓ q) (hℓ1 : ∀ q, ℓ q ≤ 1)

include hR in
theorem fibreNorm_nonneg (p : Ambient) : 0 ≤ fibreNorm c R p := div_nonneg (norm_nonneg _) hR.le

include hl₀ hℓ0 in
theorem ℓ_pos (q : Real.Angle × ℝ) : 0 < ℓ q := hl₀.trans_le (hℓ0 q)

theorem fibreContractionMap_fst (p : Ambient) : (fibreContractionMap c R ℓ p).1 = p.1 := rfl

theorem fibreContractionMap_snd_fst (p : Ambient) : (fibreContractionMap c R ℓ p).2.1 = p.2.1 := rfl

theorem fibreContractionMap_sub (p : Ambient) :
    (fibreContractionMap c R ℓ p).2.2 - c = (scale (ℓ (p.1, p.2.1)) (fibreNorm c R p) : ℂ) * (p.2.2 - c) := by
  simp [fibreContractionMap]

theorem fibreContractionInvMap_sub (p : Ambient) :
    (fibreContractionInvMap c R ℓ p).2.2 - c =
      (scaleInv (ℓ (p.1, p.2.1)) (fibreNorm c R p) : ℂ) * (p.2.2 - c) := by
  simp [fibreContractionInvMap]

include hR hl₀ hℓ0 in
theorem fibreNorm_fibreContractionMap (p : Ambient) :
    fibreNorm c R (fibreContractionMap c R ℓ p) = profile (ℓ (p.1, p.2.1)) (fibreNorm c R p) := by
  unfold fibreNorm
  rw [fibreContractionMap_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (scale_pos (ℓ_pos ℓ hl₀ hℓ0 _) _), mul_div_assoc]
  exact scale_mul (fibreNorm_nonneg c hR p)

include hR hl₀ hℓ0 hℓ1 in
theorem fibreNorm_fibreContractionInvMap (p : Ambient) :
    fibreNorm c R (fibreContractionInvMap c R ℓ p) = profileInv (ℓ (p.1, p.2.1)) (fibreNorm c R p) := by
  unfold fibreNorm
  rw [fibreContractionInvMap_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (scaleInv_pos (ℓ_pos ℓ hl₀ hℓ0 _) (hℓ1 _) _), mul_div_assoc]
  exact scaleInv_mul (ℓ_pos ℓ hl₀ hℓ0 _) (hℓ1 _) (fibreNorm_nonneg c hR p)

include hR hl₀ hℓ0 hℓ1 in
theorem fibreContractionInvMap_fibreContractionMap (p : Ambient) :
    fibreContractionInvMap c R ℓ (fibreContractionMap c R ℓ p) = p := by
  have hN := fibreNorm_fibreContractionMap c ℓ hR hl₀ hℓ0 p
  have hkey := scaleInv_profile_mul_scale (ℓ_pos ℓ hl₀ hℓ0 (p.1, p.2.1)) (hℓ1 (p.1, p.2.1))
    (fibreNorm_nonneg c hR p)
  have h1 : (fibreContractionInvMap c R ℓ (fibreContractionMap c R ℓ p)).2.2 - c = p.2.2 - c := by
    rw [fibreContractionInvMap_sub, fibreContractionMap_fst, fibreContractionMap_snd_fst, hN,
      fibreContractionMap_sub, ← mul_assoc, ← Complex.ofReal_mul, hkey, Complex.ofReal_one, one_mul]
  exact Prod.ext rfl (Prod.ext rfl (sub_left_injective h1))

include hR hl₀ hℓ0 hℓ1 in
theorem fibreContractionMap_fibreContractionInvMap (p : Ambient) :
    fibreContractionMap c R ℓ (fibreContractionInvMap c R ℓ p) = p := by
  have hN := fibreNorm_fibreContractionInvMap c ℓ hR hl₀ hℓ0 hℓ1 p
  have hkey := scale_profileInv_mul_scaleInv (ℓ_pos ℓ hl₀ hℓ0 (p.1, p.2.1)) (hℓ1 (p.1, p.2.1))
    (fibreNorm_nonneg c hR p)
  have h1 : (fibreContractionMap c R ℓ (fibreContractionInvMap c R ℓ p)).2.2 - c = p.2.2 - c := by
    rw [fibreContractionMap_sub]
    show (scale (ℓ ((fibreContractionInvMap c R ℓ p).1, (fibreContractionInvMap c R ℓ p).2.1))
      (fibreNorm c R (fibreContractionInvMap c R ℓ p)) : ℂ) * ((fibreContractionInvMap c R ℓ p).2.2 - c) = _
    rw [hN, fibreContractionInvMap_sub, ← mul_assoc, ← Complex.ofReal_mul]
    show ((scale (ℓ (p.1, p.2.1)) (profileInv (ℓ (p.1, p.2.1)) (fibreNorm c R p)) *
      scaleInv (ℓ (p.1, p.2.1)) (fibreNorm c R p) : ℝ) : ℂ) * (p.2.2 - c) = p.2.2 - c
    rw [hkey, Complex.ofReal_one, one_mul]
  exact Prod.ext rfl (Prod.ext rfl (sub_left_injective h1))

variable (hℓ : Continuous ℓ)

include hℓ in
theorem continuous_fibreContractionMap : Continuous (fibreContractionMap c R ℓ) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_scale₂.comp
      ((hℓ.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk (continuous_fibreNorm c R)))).mul
      (continuous_snd.snd.sub continuous_const))))

include hℓ hl₀ hℓ0 hℓ1 in
theorem continuous_fibreContractionInvMap : Continuous (fibreContractionInvMap c R ℓ) := by
  have hpair : Continuous fun p : Ambient => (ℓ (p.1, p.2.1), fibreNorm c R p) :=
    (hℓ.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk (continuous_fibreNorm c R)
  have hmaps : ∀ p : Ambient, (ℓ (p.1, p.2.1), fibreNorm c R p) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ 1} :=
    fun p => ⟨ℓ_pos ℓ hl₀ hℓ0 _, hℓ1 _⟩
  have hs : Continuous fun p : Ambient => scaleInv (ℓ (p.1, p.2.1)) (fibreNorm c R p) :=
    continuousOn_scaleInv₂.comp_continuous hpair hmaps
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_const.add
    ((Complex.continuous_ofReal.comp hs).mul (continuous_snd.snd.sub continuous_const))))

include hR hl₀ hℓ0 hℓ1 hℓ

/-- **The fibre contraction** with variable factor `ℓ`: a homeomorphism of the model. -/
def fibreContraction : Ambient ≃ₜ Ambient where
  toFun := fibreContractionMap c R ℓ
  invFun := fibreContractionInvMap c R ℓ
  left_inv := fibreContractionInvMap_fibreContractionMap c ℓ hR hl₀ hℓ0 hℓ1
  right_inv := fibreContractionMap_fibreContractionInvMap c ℓ hR hl₀ hℓ0 hℓ1
  continuous_toFun := continuous_fibreContractionMap c ℓ hℓ
  continuous_invFun := continuous_fibreContractionInvMap c ℓ hl₀ hℓ0 hℓ1 hℓ

theorem fibreContraction_apply (p : Ambient) :
    fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p = fibreContractionMap c R ℓ p := rfl

theorem fibreContraction_fst (p : Ambient) : (fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p).1 = p.1 := rfl

theorem fibreContraction_snd_fst (p : Ambient) : (fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p).2.1 = p.2.1 := rfl

/-- The identity outside the ball `‖w - c‖ < R`. -/
theorem fibreContraction_apply_of_one_le {p : Ambient} (h : 1 ≤ fibreNorm c R p) :
    fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p = p := by
  rw [fibreContraction_apply]
  obtain ⟨θ, y, w⟩ := p
  simp only [fibreContractionMap, scale_eq_one h, Complex.ofReal_one, one_mul, add_sub_cancel]

/-- The identity where the factor is `1`. -/
theorem fibreContraction_apply_of_eq_one {p : Ambient} (h : ℓ (p.1, p.2.1) = 1) :
    fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p = p := by
  rw [fibreContraction_apply]
  obtain ⟨θ, y, w⟩ := p
  simp only at h
  simp only [fibreContractionMap, h, scale_one, Complex.ofReal_one, one_mul, add_sub_cancel]

theorem fibreNorm_fibreContraction (p : Ambient) :
    fibreNorm c R (fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p) = profile (ℓ (p.1, p.2.1)) (fibreNorm c R p) :=
  fibreNorm_fibreContractionMap c ℓ hR hl₀ hℓ0 p

/-- The distance to the centre never increases. -/
theorem norm_sub_fibreContraction_le (p : Ambient) :
    ‖(fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p).2.2 - c‖ ≤ ‖p.2.2 - c‖ := by
  have h := fibreNorm_fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p
  unfold fibreNorm at h
  have h2 := profile_le_self (hℓ1 (p.1, p.2.1)) (fibreNorm_nonneg c hR p)
  unfold fibreNorm at h2
  rw [← h] at h2
  exact (div_le_div_iff_of_pos_right hR).1 h2

/-- On the inner half-ball the distance to the centre is multiplied by the factor. -/
theorem norm_sub_fibreContraction_of_le_half {p : Ambient} (h : fibreNorm c R p ≤ 1 / 2) :
    ‖(fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p).2.2 - c‖ = ℓ (p.1, p.2.1) * ‖p.2.2 - c‖ := by
  have hN := fibreNorm_fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p
  rw [profile_of_le_half h] at hN
  unfold fibreNorm at hN
  rw [div_eq_iff hR.ne'] at hN
  rw [hN]
  field_simp

/-- Points of the solid torus of radius `r ≥ ‖c‖ + R` stay in it (the ball of the contraction lies in it). -/
theorem fibreContraction_mem_solidTorus {r : ℝ} (hr : ‖c‖ + R ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p ∈ solidTorus r := by
  by_cases h : 1 ≤ fibreNorm c R p
  · rw [fibreContraction_apply_of_one_le c ℓ hR hl₀ hℓ0 hℓ1 hℓ h]; exact hp
  · have h' : ‖p.2.2 - c‖ < R := by
      have := not_le.1 h
      unfold fibreNorm at this
      rwa [div_lt_one hR] at this
    show ‖(fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p).2‖ ≤ r
    rw [Prod.norm_def, fibreContraction_snd_fst]
    refine max_le ((le_max_left _ _).trans hp) ?_
    calc ‖(fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p).2.2‖
        ≤ ‖c‖ + ‖(fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p).2.2 - c‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖c‖ + ‖p.2.2 - c‖ := add_le_add le_rfl (norm_sub_fibreContraction_le c ℓ hR hl₀ hℓ0 hℓ1 hℓ p)
      _ ≤ ‖c‖ + R := add_le_add le_rfl h'.le
      _ ≤ r := hr

/-- The identity outside the solid torus of radius `r ≥ ‖c‖ + R`, provided the factor is `1` for `|y₁| ≥ r`. -/
theorem fibreContraction_apply_of_notMem_solidTorus {r : ℝ} (hr : ‖c‖ + R ≤ r) (hℓr : ∀ q, r ≤ |q.2| → ℓ q = 1)
    {p : Ambient} (hp : p ∉ solidTorus r) : fibreContraction c ℓ hR hl₀ hℓ0 hℓ1 hℓ p = p := by
  have hn : r < ‖p.2‖ := lt_of_not_ge hp
  rw [Prod.norm_def, Real.norm_eq_abs] at hn
  rcases max_cases |p.2.1| ‖p.2.2‖ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hn
    exact fibreContraction_apply_of_eq_one c ℓ hR hl₀ hℓ0 hℓ1 hℓ (hℓr _ hn.le)
  · rw [h] at hn
    refine fibreContraction_apply_of_one_le c ℓ hR hl₀ hℓ0 hℓ1 hℓ ?_
    unfold fibreNorm
    rw [one_le_div hR]
    have := norm_sub_norm_le p.2.2 c
    linarith

end FibreContraction

end Poincare4D.BingShrinking.Whitehead

end
