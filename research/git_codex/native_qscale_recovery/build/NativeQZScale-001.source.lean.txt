import NativeQScaleTarget

/-!
# DS188 — CP2: actual positive scalar q-zeta scale

This module proves CP2 only.  Starting from the already compiled original-formula
CP1 producer `NativeQStayCheckpoint.native_qstay_from_original` (which supplies
the whole actual `F.flow` segment inside the actual q-chart `rm` ball), it proves
that the actual `nativeTransverseZeta` at the actual point `x = χ y` is a
positive scalar multiple of the actual `posPart hk y`.

The proof is a direct native port of the reference positive-scalar argument
(`CancelTransverse.lean:800–1017`): the coordinate product
`negPart i * posPart j` is constant along the actual q-chart flow segment, the
negative part never vanishes on the actual tube, and an intermediate-value
argument shows that the endpoint negative parts have the same sign.  No `hstay`,
transport, positive-zeta or scaling certificate is an input.  The conclusion is
CP2 only; CP3 (`qChartZ` coefficients and whole q-ball nonvanishing) is not
claimed here.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQScaleTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-! ## Coordinate derivatives of the model positive/negative parts -/

private theorem hasDerivAt_negPart_coord {n k : ℕ} (hk : k ≤ n) {r₀ : ℝ}
    {γ : ℝ → Fin n → ℝ} {t₀ t₁ : ℝ}
    (hγ : ∀ t ∈ Icc t₀ t₁, HasDerivAt γ (ModelField.modelField k r₀ (γ t)) t)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (i : Fin k) :
    HasDerivAt (fun s => ModelField.negPart hk (γ s) i)
      (ModelField.theta r₀ (γ t) * ModelField.negPart hk (γ t) i) t := by
  have := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t
    (ModelField.hasDerivAt_negPart_curve hk hγ ht)
  refine this.congr_deriv ?_
  simp

private theorem hasDerivAt_posPart_coord {n k : ℕ} (hk : k ≤ n) {r₀ : ℝ}
    {γ : ℝ → Fin n → ℝ} {t₀ t₁ : ℝ}
    (hγ : ∀ t ∈ Icc t₀ t₁, HasDerivAt γ (ModelField.modelField k r₀ (γ t)) t)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (j : Fin (n - k)) :
    HasDerivAt (fun s => ModelField.posPart hk (γ s) j)
      (-(ModelField.theta r₀ (γ t) * ModelField.posPart hk (γ t) j)) t := by
  have := (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t
    (ModelField.hasDerivAt_posPart_curve hk hγ ht)
  refine this.congr_deriv ?_
  simp

/-- The actual coordinate product `negPart i * posPart j` is constant along the
model flow followed by the actual chart inverse. -/
private theorem negPart_mul_posPart_const_coord {n k : ℕ} (hk : k ≤ n) {r₀ : ℝ}
    {γ : ℝ → Fin n → ℝ} {t₀ t₁ : ℝ}
    (hγ : ∀ t ∈ Icc t₀ t₁, HasDerivAt γ (ModelField.modelField k r₀ (γ t)) t)
    (i : Fin k) (j : Fin (n - k)) :
    ∀ t ∈ Icc t₀ t₁, ModelField.negPart hk (γ t) i * ModelField.posPart hk (γ t) j =
      ModelField.negPart hk (γ t₀) i * ModelField.posPart hk (γ t₀) j := by
  have hd : ∀ t ∈ Icc t₀ t₁,
      HasDerivAt (fun s => ModelField.negPart hk (γ s) i *
        ModelField.posPart hk (γ s) j) 0 t := by
    intro t ht
    have := (hasDerivAt_negPart_coord hk hγ ht i).mul
      (hasDerivAt_posPart_coord hk hγ ht j)
    convert this using 1; ring
  refine constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hd) fun t ht => ?_
  exact (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt

/-! ## Reverse-segment containment for the actual projection -/

/-- From whole-segment containment for `x` derive the reverse-segment containment
for the actual level projection `F.π c₂ x`. -/
theorem flow_segment_pi_mem_qChartBall
    {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b ({p,q} : Finset (CappedCylinder (U:Set P)))}
    (F : RelativeGradientFlow D)
    {hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P)))}
    {c₂ : ℝ} {x : CappedCylinder (U:Set P)}
    (hstay : ∀ s ∈ uIcc 0 (g x - c₂),
      F.flow s x ∈ (D.chart q hq).χ '' {z | morseNorm 5 z < D.rm q hq}) :
    ∀ s ∈ uIcc 0 (c₂ - g x),
      F.flow s (F.π c₂ x) ∈
        (D.chart q hq).χ '' {z | morseNorm 5 z < D.rm q hq} := by
  intro s hs
  change F.flow s (F.flow (g x - c₂) x) ∈ _
  rw [F.add]
  apply hstay
  rw [mem_uIcc] at hs ⊢
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; constructor <;> linarith
  · left; constructor <;> linarith

/-! ## CP2: positive scalar transport of the actual positive part -/

/-- The actual q-zeta at the actual q-chart point is a positive scalar multiple
of the actual `posPart` of `y`, assuming the already proved whole actual flow
segment containment.  This is the native port of the direct reference argument. -/
theorem exists_smul_posPart_of_stay
    {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b ({p,q} : Finset (CappedCylinder (U:Set P)))}
    (F : RelativeGradientFlow D) (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P)))}
    {c₂ ν lo hi : ℝ} (hc₂ : c₂ = g q - ν) (hν : 0 < ν)
    (hc₂ab : c₂ ∈ Ioo a b)
    (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂)
    {y : Fin 5 → ℝ} (hyrm : morseNorm 5 y < D.rm q hq)
    (hx : (D.chart q hq).χ y ∈ nativeTransverseTube F hq lo hi c₂)
    (hstay : ∀ s ∈ uIcc 0 (g ((D.chart q hq).χ y) - c₂),
      F.flow s ((D.chart q hq).χ y) ∈
        (D.chart q hq).χ '' {z | morseNorm 5 z < D.rm q hq}) :
    ∃ μ : ℝ, 0 < μ ∧
      nativeTransverseZeta F hq c₂ ((D.chart q hq).χ y) =
        μ • posPart (D.chart q hq).hk y := by
  have hyR : morseNorm 5 y ≤ (D.chart q hq).R := hyrm.le.trans (D.hrm q hq).2
  have hsymm : (D.chart q hq).χ.symm ((D.chart q hq).χ y) = y :=
    (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y hyR)
  set T : ℝ := c₂ - g ((D.chart q hq).χ y) with hTdef
  have hstayπ : ∀ s ∈ uIcc 0 T,
      F.flow s (F.π c₂ ((D.chart q hq).χ y)) ∈
        (D.chart q hq).χ '' {z | morseNorm 5 z < D.rm q hq} := by
    simpa only [hTdef] using
      flow_segment_pi_mem_qChartBall (D := D) (F := F) (hq := hq) (c₂ := c₂)
        (x := (D.chart q hq).χ y) hstay
  have hderiv : ∀ s ∈ Icc (min 0 T) (max 0 T),
      HasDerivAt (fun r => (D.chart q hq).χ.symm
        (F.flow r (F.π c₂ ((D.chart q hq).χ y))))
        (ModelField.modelField (D.chart q hq).k (D.chart q hq).r₀
          ((D.chart q hq).χ.symm (F.flow s (F.π c₂ ((D.chart q hq).χ y))))) s := by
    have h := F.hasDerivAt_symm_flow_Icc (p := q) hq
      (x := F.π c₂ ((D.chart q hq).χ y)) (t₀ := min 0 T) (t₁ := max 0 T) hstayπ
    simpa only [hTdef] using h
  have hconst (i : Fin (D.chart q hq).k) (j : Fin (5 - (D.chart q hq).k)) :=
    negPart_mul_posPart_const_coord (D.chart q hq).hk hderiv i j
  have hflowT : F.flow T (F.π c₂ ((D.chart q hq).χ y)) = (D.chart q hq).χ y := by
    change F.flow T (F.flow (g ((D.chart q hq).χ y) - c₂) ((D.chart q hq).χ y)) =
      (D.chart q hq).χ y
    rw [F.add]
    rw [show (g ((D.chart q hq).χ y) - c₂) + T = 0 by rw [hTdef]; ring, F.flow_zero]
  have hprod : ∀ (i : Fin (D.chart q hq).k) (j : Fin (5 - (D.chart q hq).k)),
      ModelField.negPart (D.chart q hq).hk y i *
        ModelField.posPart (D.chart q hq).hk y j =
      ModelField.negPart (D.chart q hq).hk
          ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) i *
        ModelField.posPart (D.chart q hq).hk
          ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) j := by
    intro i j
    have h0 := hconst i j 0 left_mem_uIcc
    have hT := hconst i j T right_mem_uIcc
    rw [F.flow_zero] at h0
    rw [hflowT, hsymm] at hT
    exact hT.trans h0.symm
  have hwnz : ModelField.negPart (D.chart q hq).hk
      ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) ≠ 0 := by
    intro hzero
    have hns := TransverseField.normSq_negPart_w (F := F) (hq := hq) hg hc₂ hreg hc₂ab hx
    have hns' : ‖ModelField.negPart (D.chart q hq).hk
        ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y)))‖ ^ 2 =
        ‖ModelField.posPart (D.chart q hq).hk
          ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y)))‖ ^ 2 + 2 * ν := by
      simpa only [nativeTransverseCoordinates] using hns
    rw [hzero, norm_zero] at hns'
    nlinarith [sq_nonneg ‖ModelField.posPart (D.chart q hq).hk
      ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y)))‖, hν]
  have hnynz : ModelField.negPart (D.chart q hq).hk y ≠ 0 := by
    intro hy0
    have hle : min (0 : ℝ) T ≤ max 0 T := min_le_max
    have hmem0 : (0 : ℝ) ∈ Icc (min 0 T) (max 0 T) :=
      ⟨min_le_left _ _, le_max_left _ _⟩
    rcases le_or_gt 0 T with hT0 | hT0
    · have hmax : max (0 : ℝ) T = T := max_eq_right hT0
      have h1 : ModelField.negPart (D.chart q hq).hk
          ((D.chart q hq).χ.symm (F.flow (max 0 T) (F.π c₂ ((D.chart q hq).χ y)))) = 0 := by
        rw [hmax, hflowT, hsymm]; exact hy0
      have hall := ModelField.negPart_eq_zero_of_right (D.chart q hq).hr₀ hderiv h1 hle
      have h0eq := hall 0 hmem0
      rw [F.flow_zero] at h0eq
      exact hwnz h0eq
    · have hmin : min (0 : ℝ) T = T := min_eq_right hT0.le
      have h0 : ModelField.negPart (D.chart q hq).hk
          ((D.chart q hq).χ.symm (F.flow (min 0 T) (F.π c₂ ((D.chart q hq).χ y)))) = 0 := by
        rw [hmin, hflowT, hsymm]; exact hy0
      have hall := ModelField.negPart_eq_zero_of_left (D.chart q hq).hr₀ hderiv h0 hle
      have h0eq := hall 0 hmem0
      rw [F.flow_zero] at h0eq
      exact hwnz h0eq
  by_cases hv : ModelField.posPart (D.chart q hq).hk y = 0
  · obtain ⟨i, hi⟩ : ∃ i, ModelField.negPart (D.chart q hq).hk
        ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hwnz (by ext i; exact h i)
    have hwzero : ModelField.posPart (D.chart q hq).hk
        ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) = 0 := by
      ext j
      have h := hprod i j
      have hpyj : ModelField.posPart (D.chart q hq).hk y j = 0 := by rw [hv]; rfl
      rw [hpyj, mul_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hi
    refine ⟨1, one_pos, ?_⟩
    change ModelField.posPart (D.chart q hq).hk
        ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) =
      (1 : ℝ) • ModelField.posPart (D.chart q hq).hk y
    rw [hwzero, hv, smul_zero]
  · obtain ⟨j₀, hj₀⟩ : ∃ j, ModelField.posPart (D.chart q hq).hk y j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (by ext j; exact h j)
    obtain ⟨i₀, hi₀⟩ : ∃ i, ModelField.negPart (D.chart q hq).hk y i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hnynz (by ext i; exact h i)
    have hne : ModelField.negPart (D.chart q hq).hk y i₀ *
        ModelField.posPart (D.chart q hq).hk y j₀ ≠ 0 := mul_ne_zero hi₀ hj₀
    have hprod0 := hprod i₀ j₀
    have hw0 : ModelField.negPart (D.chart q hq).hk
        ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) i₀ ≠ 0 := by
      intro h
      exact hne (by rw [hprod0, h, zero_mul])
    set hh : ℝ → ℝ := fun s => ModelField.negPart (D.chart q hq).hk
        ((D.chart q hq).χ.symm (F.flow s (F.π c₂ ((D.chart q hq).χ y)))) i₀ with hhdef
    have hhcont : ContinuousOn hh (uIcc 0 T) := by
      change ContinuousOn hh (Icc (min 0 T) (max 0 T))
      refine HasDerivAt.continuousOn ?_
      intro s hs
      have := hasDerivAt_negPart_coord (D.chart q hq).hk hderiv hs i₀
      simpa only [hhdef] using this
    have hh0 : hh 0 = ModelField.negPart (D.chart q hq).hk
        ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) i₀ := by
      simp only [hhdef, F.flow_zero]
    have hhT : hh T = ModelField.negPart (D.chart q hq).hk y i₀ := by
      simp only [hhdef]
      rw [hflowT, hsymm]
    have hnever : ∀ s ∈ uIcc 0 T, hh s ≠ 0 := by
      intro s hs hs0
      have h1 := hconst i₀ j₀ s hs
      have h3 := hconst i₀ j₀ T right_mem_uIcc
      have hs0' : ModelField.negPart (D.chart q hq).hk
          ((D.chart q hq).χ.symm (F.flow s (F.π c₂ ((D.chart q hq).χ y)))) i₀ = 0 := hs0
      rw [hs0', zero_mul] at h1
      rw [hflowT, hsymm] at h3
      rw [← h1] at h3
      exact hne h3
    have hpos : 0 < hh 0 * hh T := by
      rcases lt_trichotomy (hh 0 * hh T) 0 with hlt | heq | hgt
      · exfalso
        have hmem : (0 : ℝ) ∈ uIcc (hh 0) (hh T) := by
          rcases mul_neg_iff.1 hlt with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨by rw [min_le_iff]; right; exact hb.le,
              by rw [le_max_iff]; left; exact ha.le⟩
          · exact ⟨by rw [min_le_iff]; left; exact ha.le,
              by rw [le_max_iff]; right; exact hb.le⟩
        obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hhcont hmem
        exact hnever s hs hs0
      · exfalso
        rcases mul_eq_zero.1 heq with h' | h'
        · exact hnever 0 left_mem_uIcc h'
        · exact hnever T right_mem_uIcc h'
      · exact hgt
    rw [hh0, hhT] at hpos
    refine ⟨ModelField.negPart (D.chart q hq).hk y i₀ /
      ModelField.negPart (D.chart q hq).hk
        ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) i₀, ?_, ?_⟩
    · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact div_pos hb ha
      · exact div_pos_of_neg_of_neg hb ha
    · change ModelField.posPart (D.chart q hq).hk
          ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) =
        (ModelField.negPart (D.chart q hq).hk y i₀ /
          ModelField.negPart (D.chart q hq).hk
            ((D.chart q hq).χ.symm (F.π c₂ ((D.chart q hq).χ y))) i₀) •
          ModelField.posPart (D.chart q hq).hk y
      ext j
      simp only [PiLp.smul_apply, smul_eq_mul]
      have h := hprod i₀ j
      field_simp [hw0]
      linarith

/-! ## The exact CP2 target -/

theorem nativeQScaleTarget_proof [_instT2 : T2Space P] :
    nativeQScaleTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  intro p q D F hg hp hq hk ε hε hchart hlt
  dsimp only
  intro hc₂ab hreg y hy
  dsimp only
  intro hx
  have hyrm : morseNorm 5 y < D.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le
    nlinarith [(hchart q hq).2, hε]
  have hν : 0 < ((D.chart q hq).r₀ ^ 2 / 2 + ε) / 2 := by
    have := (D.chart q hq).hr₀
    positivity
  have hstay := NativeQStayCheckpoint.native_qstay_from_original
    (p := p) (q := q) D F hg hp hq hε hchart hlt (y := y) hy hx
  exact exists_smul_posPart_of_stay (D := D) (F := F) (hg := hg) (hq := hq)
    (c₂ := g q - ((D.chart q hq).r₀ ^ 2 / 2 + ε) / 2)
    (ν := ((D.chart q hq).r₀ ^ 2 / 2 + ε) / 2)
    rfl hν hc₂ab hreg hyrm hx hstay

end Poincare4D.NativeRelativeCriticalSwap.NativeQScaleTargets
