import DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField

set_option autoImplicit false

open Set Filter
open scoped Manifold ContDiff _root_.Topology RealInnerProductSpace

noncomputable section
/-! Height-reversed lift with the original positive and negative Morse blocks. -/
namespace Poincare4D.B2S.LowerModel

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm posPart negPart recombine)

variable {n : ℕ}

def liftScale (c₀ s a : ℝ) : ℝ := Real.sqrt ((s - c₀) + Real.sqrt ((s - c₀) ^ 2 + a))

def modelLift {k : ℕ} (hk : k ≤ n) (c₀ s : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  recombine hk
    ((‖posPart hk y‖ / liftScale c₀ s (‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2)) • negPart hk y)
    ((liftScale c₀ s (‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2) / ‖posPart hk y‖) • posPart hk y)

section ModelLift

variable {k : ℕ} (hk : k ≤ n)

theorem modelLift_spec {c₀ s : ℝ} (hs : c₀ < s) {y : Fin n → ℝ} (hu : posPart hk y ≠ 0) :
    morseNormalForm hk c₀ (modelLift hk c₀ s y) = s ∧
      ‖posPart hk (modelLift hk c₀ s y)‖⁻¹ • posPart hk (modelLift hk c₀ s y) =
        ‖posPart hk y‖⁻¹ • posPart hk y ∧
      ‖posPart hk (modelLift hk c₀ s y)‖ • negPart hk (modelLift hk c₀ s y) =
        ‖posPart hk y‖ • negPart hk y ∧
      (c₀ < morseNormalForm hk c₀ y → modelLift hk c₀ (morseNormalForm hk c₀ y) y = y) := by
  have hsplit := DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm_split hk
  have hA : 0 < ‖posPart hk y‖ := norm_pos_iff.mpr hu
  have hgen : ∀ s' : ℝ, c₀ < s' →
      0 < liftScale c₀ s' (‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2) ∧
      liftScale c₀ s' (‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2) ^ 2 =
        (s' - c₀) + Real.sqrt ((s' - c₀) ^ 2 + ‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2) ∧
      Real.sqrt ((s' - c₀) ^ 2 + ‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2) ^ 2 =
        (s' - c₀) ^ 2 + ‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2 ∧
      0 ≤ Real.sqrt ((s' - c₀) ^ 2 + ‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2) := by
    intro s' hs'
    have hR0 := Real.sqrt_nonneg ((s' - c₀) ^ 2 + ‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2)
    refine ⟨Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by positivity), hR0⟩
  have hActive : ∀ s' : ℝ, posPart hk (modelLift hk c₀ s' y) =
      (liftScale c₀ s' (‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2) / ‖posPart hk y‖) •
        posPart hk y := by
    intro s'
    unfold modelLift
    exact ModelField.posPart_recombine hk _ _
  have hOther : ∀ s' : ℝ, negPart hk (modelLift hk c₀ s' y) =
      (‖posPart hk y‖ / liftScale c₀ s' (‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2)) •
        negPart hk y := by
    intro s'
    unfold modelLift
    exact ModelField.negPart_recombine hk _ _
  obtain ⟨hL, hL2, hR2, hR0⟩ := hgen s hs
  have hActives := hActive s
  have hOthers := hOther s
  set A := ‖posPart hk y‖ with hAdef
  set B := ‖negPart hk y‖ with hBdef
  set L := liftScale c₀ s (A ^ 2 * B ^ 2) with hLdef
  set R := Real.sqrt ((s - c₀) ^ 2 + A ^ 2 * B ^ 2) with hRdef
  have hnormneg : ‖posPart hk (modelLift hk c₀ s y)‖ = L := by
    rw [hActives, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hL hA)]
    exact div_mul_cancel₀ L hA.ne'
  have hnormpos : ‖negPart hk (modelLift hk c₀ s y)‖ = A / L * B := by
    rw [hOthers, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hA hL)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsplit, hnormneg, hnormpos]
    have hLne : L ≠ 0 := hL.ne'
    have hB0 : 0 ≤ B := norm_nonneg _
    have hkey : A ^ 2 * B ^ 2 = L ^ 2 * L ^ 2 - 2 * (s - c₀) * L ^ 2 := by
      rw [hL2]; nlinarith [hR2]
    field_simp
    linear_combination -hkey
  · rw [hnormneg, hActives, smul_smul]
    congr 1
    field_simp
  · rw [hnormneg, hOthers, smul_smul]
    congr 1
    field_simp
  · intro hy
    set s₀ := morseNormalForm hk c₀ y with hs₀def
    have hs₀ : s₀ = c₀ + (1 / 2) * (A ^ 2 - B ^ 2) := hsplit c₀ y
    obtain ⟨hL', hL2', hR2', hR0'⟩ := hgen s₀ hy
    have hB0 : 0 ≤ B := norm_nonneg _
    have hRval : Real.sqrt ((s₀ - c₀) ^ 2 + A ^ 2 * B ^ 2) = (A ^ 2 + B ^ 2) / 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      rw [hs₀]; ring
    have hLA : liftScale c₀ s₀ (A ^ 2 * B ^ 2) = A := by
      have h2 : liftScale c₀ s₀ (A ^ 2 * B ^ 2) ^ 2 = A ^ 2 := by
        rw [hL2', hRval, hs₀]; ring
      nlinarith [hL', hA, sq_nonneg (liftScale c₀ s₀ (A ^ 2 * B ^ 2) - A),
        sq_nonneg (liftScale c₀ s₀ (A ^ 2 * B ^ 2) + A)]
    unfold modelLift
    rw [← hAdef, ← hBdef, hLA, div_self hA.ne', one_smul, one_smul]
    exact DifferentialGeometry.Topology.Morse.CellAttachment.recombine_decompose hk y

theorem modelLift_congr {c₀ s : ℝ} {y y' : Fin n → ℝ} (hu : posPart hk y ≠ 0)
    (hu' : posPart hk y' ≠ 0)
    (hdir : ‖posPart hk y‖⁻¹ • posPart hk y = ‖posPart hk y'‖⁻¹ • posPart hk y')
    (hprod : ‖posPart hk y‖ • negPart hk y = ‖posPart hk y'‖ • negPart hk y') :
    modelLift hk c₀ s y = modelLift hk c₀ s y' := by
  have _hne : posPart hk y ≠ 0 ∧ posPart hk y' ≠ 0 := ⟨hu, hu'⟩
  have hA : ‖posPart hk y‖ ^ 2 * ‖negPart hk y‖ ^ 2 =
      ‖posPart hk y'‖ ^ 2 * ‖negPart hk y'‖ ^ 2 := by
    have h1 := congrArg (fun w => ‖w‖ ^ 2) hprod
    simp only [norm_smul, norm_norm, mul_pow] at h1
    exact h1
  have key : ∀ z : Fin n → ℝ, modelLift hk c₀ s z =
      recombine hk
        ((liftScale c₀ s (‖posPart hk z‖ ^ 2 * ‖negPart hk z‖ ^ 2))⁻¹ •
          (‖posPart hk z‖ • negPart hk z))
        (liftScale c₀ s (‖posPart hk z‖ ^ 2 * ‖negPart hk z‖ ^ 2) •
          (‖posPart hk z‖⁻¹ • posPart hk z)) := by
    intro z
    unfold modelLift
    rw [smul_smul, smul_smul, div_eq_inv_mul, div_eq_mul_inv]
  rw [key y, key y', hA, hdir, hprod]

theorem contDiffOn_modelLift (c₀ : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => modelLift hk c₀ z.1 z.2)
      {z | c₀ < z.1 ∧ posPart hk z.2 ≠ 0} := by
  have hActive : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => posPart hk z.2)
      {z | c₀ < z.1 ∧ posPart hk z.2 ≠ 0} :=
    ((ModelField.posPartL hk).contDiff.comp contDiff_snd).contDiffOn
  have hOther : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => negPart hk z.2)
      {z | c₀ < z.1 ∧ posPart hk z.2 ≠ 0} :=
    ((ModelField.negPartL hk).contDiff.comp contDiff_snd).contDiffOn
  have hN : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => ‖posPart hk z.2‖)
      {z | c₀ < z.1 ∧ posPart hk z.2 ≠ 0} :=
    hActive.norm ℝ (fun z hz => hz.2)
  have hP2 : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => ‖negPart hk z.2‖ ^ 2)
      {z | c₀ < z.1 ∧ posPart hk z.2 ≠ 0} :=
    ((contDiff_norm_sq ℝ).comp
      ((ModelField.negPartL hk).contDiff.comp contDiff_snd)).contDiffOn
  have hN0 : ∀ z ∈ {z : ℝ × (Fin n → ℝ) | c₀ < z.1 ∧ posPart hk z.2 ≠ 0},
      ‖posPart hk z.2‖ ≠ 0 := fun z hz => norm_ne_zero_iff.mpr hz.2
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => z.1 - c₀)
      {z | c₀ < z.1 ∧ posPart hk z.2 ≠ 0} :=
    (contDiff_fst.sub contDiff_const).contDiffOn
  have hin : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) =>
      Real.sqrt ((z.1 - c₀) ^ 2 + ‖posPart hk z.2‖ ^ 2 * ‖negPart hk z.2‖ ^ 2))
      {z | c₀ < z.1 ∧ posPart hk z.2 ≠ 0} := by
    refine ((hc.pow 2).add ((hN.pow 2).mul hP2)).sqrt ?_
    intro z hz
    have h1 : 0 < z.1 - c₀ := sub_pos.mpr hz.1
    positivity
  have hL : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) =>
      liftScale c₀ z.1 (‖posPart hk z.2‖ ^ 2 * ‖negPart hk z.2‖ ^ 2))
      {z | c₀ < z.1 ∧ posPart hk z.2 ≠ 0} := by
    refine (hc.add hin).sqrt ?_
    intro z hz
    have h1 : 0 < z.1 - c₀ := sub_pos.mpr hz.1
    positivity
  have hL0 : ∀ z ∈ {z : ℝ × (Fin n → ℝ) | c₀ < z.1 ∧ posPart hk z.2 ≠ 0},
      liftScale c₀ z.1 (‖posPart hk z.2‖ ^ 2 * ‖negPart hk z.2‖ ^ 2) ≠ 0 := by
    intro z hz
    have h1 : 0 < z.1 - c₀ := sub_pos.mpr hz.1
    unfold liftScale
    positivity
  have hA := (hL.div hN hN0).smul hActive
  have hB := (hN.div hL hL0).smul hOther
  have hR := (ModelField.recombineL hk).contDiff.comp_contDiffOn (hB.prodMk hA)
  refine hR.congr ?_
  intro z _
  simp only [Function.comp_apply, ModelField.recombineL_apply, modelLift]
  rfl

theorem hasDerivAt_modelLift {c₀ s r₀ : ℝ} (hr₀ : 0 < r₀) (hs : c₀ < s) {y : Fin n → ℝ}
    (hu : posPart hk y ≠ 0) (hbig : r₀ / 2 ≤ morseNorm n (modelLift hk c₀ s y)) :
    HasDerivAt (fun s => modelLift hk c₀ s y)
      (-(ModelField.modelField k r₀ (modelLift hk c₀ s y))) s := by
  set u := posPart hk y with hu_def
  set v := negPart hk y with hv_def
  set w := ‖u‖ with hw_def
  set a := ‖u‖ ^ 2 * ‖v‖ ^ 2 with ha_def
  have hw : 0 < w := norm_pos_iff.2 hu
  have ha : 0 ≤ a := by positivity
  set D := s - c₀ with hD_def
  have hD : 0 < D := by rw [hD_def]; linarith
  set R := Real.sqrt (D ^ 2 + a) with hR_def
  have hR2 : R ^ 2 = D ^ 2 + a := Real.sq_sqrt (by positivity)
  have hDR : D ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  have hR : 0 < R := lt_of_lt_of_le hD hDR
  set L := liftScale c₀ s a with hL_def
  have hL2 : L ^ 2 = D + R := Real.sq_sqrt (by linarith)
  have hL : 0 < L := Real.sqrt_pos.2 (by linarith)
  have hDs : HasDerivAt (fun t : ℝ => t - c₀) 1 s := by
    simpa using (hasDerivAt_id s).sub_const c₀
  have hRs : HasDerivAt (fun t : ℝ => Real.sqrt ((t - c₀) ^ 2 + a)) (D / R) s := by
    have h1 : HasDerivAt (fun t : ℝ => (t - c₀) ^ 2 + a) (2 * D * 1) s := by
      have := (hDs.pow 2).add_const a
      convert this using 1
      simp [hD_def]
    have h2 := h1.sqrt (by positivity)
    convert h2 using 1
    rw [← hR_def]
    field_simp
  have hLs : HasDerivAt (fun t : ℝ => liftScale c₀ t a) (L / (2 * R)) s := by
    have h1 : HasDerivAt (fun t : ℝ => (t - c₀) + Real.sqrt ((t - c₀) ^ 2 + a)) (1 + D / R) s :=
      hDs.add hRs
    have h2 := h1.sqrt (by rw [← hD_def, ← hR_def]; linarith)
    have hval : (1 + D / R) / (2 * Real.sqrt (s - c₀ + Real.sqrt ((s - c₀) ^ 2 + a))) =
        L / (2 * R) := by
      change (1 + D / R) / (2 * L) = L / (2 * R)
      field_simp
      nlinarith [hL2]
    rw [hval] at h2
    exact h2
  have hg : HasDerivAt (fun t : ℝ => liftScale c₀ t a / w) ((L / (2 * R)) / w) s :=
    hLs.div_const w
  have hh : HasDerivAt (fun t : ℝ => w / liftScale c₀ t a)
      (-(w * (L / (2 * R))) / L ^ 2) s := by
    have := (hasDerivAt_const s w).div hLs hL.ne'
    convert this using 1
    simp only [zero_mul, zero_sub]
    rfl
  have hpair : HasDerivAt
      (fun t : ℝ => ((w / liftScale c₀ t a) • v, (liftScale c₀ t a / w) • u))
      ((-(w * (L / (2 * R))) / L ^ 2) • v, ((L / (2 * R)) / w) • u) s :=
    (hh.smul_const v).prodMk (hg.smul_const u)
  have hcomp := (ModelField.recombineL hk).hasFDerivAt.comp_hasDerivAt s hpair
  have hfun : (fun t => modelLift hk c₀ t y) =
      (ModelField.recombineL hk) ∘
        (fun t : ℝ => ((w / liftScale c₀ t a) • v, (liftScale c₀ t a / w) • u)) := by
    funext t
    simp only [Function.comp_apply, ModelField.recombineL_apply]
    rfl
  rw [hfun]
  convert hcomp using 1
  rw [ModelField.recombineL_apply]
  have hlift : modelLift hk c₀ s y = recombine hk ((w / L) • v) ((L / w) • u) := rfl
  have hnormsq : morseNorm n (modelLift hk c₀ s y) ^ 2 = 2 * R := by
    rw [DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_eq_negPart_add_posPart hk,
      hlift, ModelField.posPart_recombine, ModelField.negPart_recombine, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hw hL),
      abs_of_pos (div_pos hL hw)]
    have hv2 : w ^ 2 * ‖v‖ ^ 2 = a := rfl
    field_simp
    rw [← hw_def]
    linear_combination (w ^ 2 * (L ^ 2 + D - R)) * hL2 - w ^ 2 * hR2 + w ^ 2 * hv2
  have htheta : ModelField.theta r₀ (modelLift hk c₀ s y) = (2 * R)⁻¹ := by
    rw [ModelField.theta_eq hr₀ hbig, hnormsq]
  have hActive : posPart hk (-(ModelField.modelField k r₀ (modelLift hk c₀ s y))) =
      ((L / (2 * R)) / w) • u := by
    rw [ModelField.posPart_neg, ModelField.posPart_modelField, neg_neg, htheta, hlift,
      ModelField.posPart_recombine, smul_smul]
    congr 1
    field_simp
  have hOther : negPart hk (-(ModelField.modelField k r₀ (modelLift hk c₀ s y))) =
      (-(w * (L / (2 * R))) / L ^ 2) • v := by
    rw [ModelField.negPart_neg, ModelField.negPart_modelField, htheta, hlift,
      ModelField.negPart_recombine, smul_smul, ← neg_smul]
    congr 1
    field_simp
  rw [← hOther, ← hActive,
    DifferentialGeometry.Topology.Morse.CellAttachment.recombine_decompose]

end ModelLift

end Poincare4D.B2S.LowerModel
