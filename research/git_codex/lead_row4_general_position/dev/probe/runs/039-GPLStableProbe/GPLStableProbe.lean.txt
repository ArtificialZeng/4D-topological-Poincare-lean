import GPLDisk
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.GPL

/-- A positive uniform margin covers ALL pairs, including non-incidences. -/
theorem compact_incidence_margin {P : Type*} [TopologicalSpace P] {C : Set P}
    (hC : IsCompact C) (d : P → E) (L : P → E →L[ℝ] E)
    (hd : ContinuousOn d C) (hL : ContinuousOn L C)
    (ht : ∀ p ∈ C, d p = 0 → (L p).det ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ C, m ≤ max ‖d p‖ |(L p).det| := by
  have hc : ContinuousOn (fun p => max ‖d p‖ |(L p).det|) C := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hd.domRestrict.norm.max
      ((ContinuousLinearMap.continuous_det.comp hL.domRestrict).abs)
  apply hC.exists_forall_le' hc
  intro p hp
  by_cases hz : d p = 0
  · exact (abs_pos.mpr (ht p hp hz)).trans_le (le_max_right _ _)
  · exact (norm_pos_iff.mpr hz).trans_le (le_max_left _ _)

/-- Explicit half-margin test: it prevents NEW degenerate incidences as well. -/
theorem stable_new_incidence {P : Type*} {C : Set P} {d d' : P → E}
    {L L' : P → E →L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (hmargin : ∀ p ∈ C, m ≤ max ‖d p‖ |(L p).det|)
    (hval : ∀ p ∈ C, ‖d' p - d p‖ < m / 2)
    (hdet : ∀ p ∈ C, |(L' p).det - (L p).det| < m / 2) :
    ∀ p ∈ C, d' p = 0 → (L' p).det ≠ 0 := by
  intro p hp hi hz
  have ha := hval p hp
  have hb := hdet p hp
  rw [hi, zero_sub, norm_neg] at ha
  rw [hz, zero_sub, abs_neg] at hb
  have hlt := max_lt ha hb
  have hle := hmargin p hp
  linarith

/-- Determinant modulus on the explicit operator ball R+1, with δ≤1.
This is the compact-uniform-continuity modulus, not a claimed polynomial bound. -/
theorem determinant_modulus (R m : ℝ) (_hR : 0 < R) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ L L' : E →L[ℝ] E, ‖L‖ ≤ R → ‖L' - L‖ < δ →
        |L'.det - L.det| < m / 2 := by
  have hc := (isCompact_closedBall (0 : E →L[ℝ] E) (R + 1)).uniformContinuousOn_of_continuous
    ContinuousLinearMap.continuous_det.continuousOn
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hc (m / 2) (by linarith)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, min_le_left _ _, ?_⟩
  intro L L' hL hh
  have hsmall : ‖L' - L‖ < 1 := hh.trans_le (min_le_left _ _)
  have hL' : ‖L'‖ ≤ R + 1 := by
    have htri : ‖L'‖ ≤ ‖L' - L‖ + ‖L‖ := by
      calc
        ‖L'‖ = ‖(L' - L) + L‖ := by rw [sub_add_cancel]
        _ ≤ ‖L' - L‖ + ‖L‖ := norm_add_le _ _
    linarith
  have hnear : dist L L' < δ := by
    rw [dist_eq_norm, norm_sub_rev]
    exact hh.trans_le (min_le_right _ _)
  have hout := hmod L (mem_closedBall_zero_iff.mpr (by linarith)) L'
    (mem_closedBall_zero_iff.mpr hL') hnear
  simpa only [Real.dist_eq, abs_sub_comm] using hout

/-- Uniform C¹-type stability over a compact reference family of sheet operators.
R bounds the FULL reference coprod and therefore both reference sheet fields. -/
theorem compact_operator_stability {P : Type*} [TopologicalSpace P] {C : Set P}
    (hC : IsCompact C) (d : P → E) (L : P → E →L[ℝ] E)
    (hd : ContinuousOn d C) (hL : ContinuousOn L C)
    (ht : ∀ p ∈ C, d p = 0 → (L p).det ≠ 0) :
    ∃ m R δ : ℝ, 0 < m ∧ 0 < R ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ p ∈ C, m ≤ max ‖d p‖ |(L p).det|) ∧
      (∀ p ∈ C, ‖L p‖ ≤ R) ∧
      (∀ d' : P → E, ∀ L' : P → E →L[ℝ] E,
        (∀ p ∈ C, ‖d' p - d p‖ < m / 2) →
        (∀ p ∈ C, ‖L' p - L p‖ < δ) →
        ∀ p ∈ C, d' p = 0 → (L' p).det ≠ 0) := by
  obtain ⟨m, hm, hmargin⟩ := compact_incidence_margin hC d L hd hL ht
  obtain ⟨R, hR, hbound⟩ := (hC.image_of_continuousOn hL).isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hδ1, hmod⟩ := determinant_modulus R m hR hm
  refine ⟨m, R, δ, hm, hR, hδ, hδ1, hmargin,
    fun p hp => hbound _ (mem_image_of_mem _ hp), ?_⟩
  intro d' L' hval hop
  exact stable_new_incidence hm hmargin hval
    (fun p hp => hmod _ _ (hbound _ (mem_image_of_mem _ hp)) (hop p hp))

theorem coprod_variation_le (a a' b : ℂ →L[ℝ] E) :
    ‖a'.coprod b - a.coprod b‖ ≤ ‖a' - a‖ := by
  have he : a'.coprod b - a.coprod b = (a' - a).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
    apply ContinuousLinearMap.ext
    intro p
    change (a' p.1 + b p.2) - (a p.1 + b p.2) = a' p.1 - a p.1
    abel
  rw [he]
  exact ((a' - a).opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))

/-- Actual C¹ sheet statement with explicit m/2 value tolerance and a positive
operator tolerance δ. R bounds the full reference coprod on the compact set. -/
theorem c1_sheet_stability {C : Set E} (hC : IsCompact C) {f g : ℂ → E}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (ht : ∀ p ∈ C, f p.1 = g p.2 → SheetTransverse f g p.1 p.2) :
    ∃ m R δ : ℝ, 0 < m ∧ 0 < R ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ p ∈ C, m ≤ max ‖f p.1 - g p.2‖
        |((fderiv ℝ f p.1).coprod (fderiv ℝ g p.2)).det|) ∧
      (∀ p ∈ C, ‖(fderiv ℝ f p.1).coprod (fderiv ℝ g p.2)‖ ≤ R) ∧
      ∀ f' : ℂ → E,
        (∀ p ∈ C, ‖f' p.1 - f p.1‖ < m / 2) →
        (∀ p ∈ C, ‖fderiv ℝ f' p.1 - fderiv ℝ f p.1‖ < δ) →
        ∀ p ∈ C, f' p.1 = g p.2 → SheetTransverse f' g p.1 p.2 := by
  let L : E → E →L[ℝ] E := fun p => (fderiv ℝ f p.1).coprod (fderiv ℝ g p.2)
  have hL : Continuous L := by
    have he : L = fun p => (fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      (fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) := by
      funext p
      apply ContinuousLinearMap.ext
      intro q
      rfl
    rw [he]
    exact (((hf.continuous_fderiv (by norm_num)).comp continuous_fst).clm_comp_const _).add
      (((hg.continuous_fderiv (by norm_num)).comp continuous_snd).clm_comp_const _)
  obtain ⟨m, R, δ, hm, hR, hδ, hδ1, hmargin, hbound, hstable⟩ :=
    compact_operator_stability hC (fun p => f p.1 - g p.2) L
      ((hf.continuous.comp continuous_fst).sub (hg.continuous.comp continuous_snd)).continuousOn
      hL.continuousOn (fun p hp hi => ht p hp (sub_eq_zero.mp hi))
  refine ⟨m, R, δ, hm, hR, hδ, hδ1, hmargin, hbound, ?_⟩
  intro f' hval hder p hp hi
  apply hstable (fun q => f' q.1 - g q.2)
    (fun q => (fderiv ℝ f' q.1).coprod (fderiv ℝ g q.2)) ?_ ?_ p hp (sub_eq_zero.mpr hi)
  · intro q hq
    have he : f' q.1 - g q.2 - (f q.1 - g q.2) = f' q.1 - f q.1 := by abel
    simpa only [he] using hval q hq
  · intro q hq
    exact (coprod_variation_le _ _ _).trans_lt (hder q hq)

end Poincare4D.GPL
