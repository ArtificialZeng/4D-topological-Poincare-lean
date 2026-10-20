import NativeFlowLevelComparison

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {D:GradientLikeStrip fiveModel g a b crit}

theorem nocommon_of_agree (F:RelativeGradientFlow D) (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {D' : GradientLikeStrip fiveModel g a b crit}
    (F':RelativeGradientFlow D')
    {p q : (CappedCylinder (U:Set P))} (hp : p ∈ crit) (hq : q ∈ crit) (hpq : q ≠ p)
    (hχ : ∀ q' hq', (D'.chart q' hq').χ = (D.chart q' hq').χ)
    (hk : ∀ q' hq', (D'.chart q' hq').k = (D.chart q' hq').k)
    (hsmall : ∀ q' hq', D'.smallBall q' hq' ⊆ D.smallBall q' hq')
    {ε c δ r' : ℝ} (hε : 0 < ε) (hr' : 0 < r') (hr'ε : r' ^ 2 < ε) (hr'δ : r' ^ 4 ≤ 2 * ε * δ)
    (hrmp : 4 * ε < D'.rm p hp ^ 2) (hrmq : 4 * ε < D'.rm q hq ^ 2)
    (hV : ∀ x, g p + ε / 2 ≤ g x → g x ≤ g q - ε / 2 → D'.V x = D.V x)
    (hc : g p + ε < c) (hcq : c < g q - ε)
    (hlev : ∀ y, g y ∈ Icc (g p + ε) (g q - ε) → ∀ p' hp', y ∉ D.smallBall p' hp')
    (htube : Disjoint (F.flow (g p + ε - c) '' ((D.chart p hp).χ '' D.rightTube p hp ε δ))
      (F.flow (g q - ε - c) '' ((D.chart q hq).χ '' D.leftTube q hq ε δ))) :
    ∀ x ∈ (D'.chart p hp).χ '' {y | morseNorm 5 y < r'}, ∀ t,
      F'.flow t x ∉ (D'.chart q hq).χ '' {y | morseNorm 5 y < r'} := by
  rintro _ ⟨y, hy, rfl⟩ t ⟨y', hy', hxt⟩
  replace hxt := hxt.symm
  have hy : morseNorm 5 y < r' := hy
  have hy' : morseNorm 5 y' < r' := hy'
  have hpa : a < g p := (D'.f_mem_Ioo p hp).1
  have hqb : g q < b := (D'.f_mem_Ioo q hq).2
  have hpq' : p ≠ q := Ne.symm hpq
  have hrmp' := D'.rm_pos p hp
  have hrmq' := D'.rm_pos q hq
  have hr'rmp : r' < D'.rm p hp :=
    lt_of_pow_lt_pow_left₀ 2 hrmp'.le (show r' ^ 2 < D'.rm p hp ^ 2 by linarith)
  have hr'rmq : r' < D'.rm q hq :=
    lt_of_pow_lt_pow_left₀ 2 hrmq'.le (show r' ^ 2 < D'.rm q hq ^ 2 by linarith)
  have hyrm : morseNorm 5 y < D'.rm p hp := hy.trans hr'rmp
  have hy'rm : morseNorm 5 y' < D'.rm q hq := hy'.trans hr'rmq
  have hyR : morseNorm 5 y ≤ (D'.chart p hp).R := hyrm.le.trans (D'.hrm p hp).2
  have hy'R : morseNorm 5 y' ≤ (D'.chart q hq).R := hy'rm.le.trans (D'.hrm q hq).2
  have hysq : morseNorm 5 y ^ 2 < r' ^ 2 :=
    pow_lt_pow_left₀ hy (ModelField.morseNorm_nonneg y) two_ne_zero
  have hy'sq : morseNorm 5 y' ^ 2 < r' ^ 2 :=
    pow_lt_pow_left₀ hy' (ModelField.morseNorm_nonneg y') two_ne_zero
  have hsqy := morseNorm_sq_eq_negPart_add_posPart (D'.chart p hp).hk y
  have hsqy' := morseNorm_sq_eq_negPart_add_posPart (D'.chart q hq).hk y'
  have hu0 := sq_nonneg ‖negPart (D'.chart p hp).hk y‖
  have hv0 := sq_nonneg ‖posPart (D'.chart p hp).hk y‖
  have hu0' := sq_nonneg ‖negPart (D'.chart q hq).hk y'‖
  have hv0' := sq_nonneg ‖posPart (D'.chart q hq).hk y'‖
  have hfy : g ((D'.chart p hp).χ y) = morseNormalForm (D'.chart p hp).hk (g p) y :=
    (D'.chart p hp).hnorm y hyR
  have hfy' : g ((D'.chart q hq).χ y') = morseNormalForm (D'.chart q hq).hk (g q) y' :=
    (D'.chart q hq).hnorm y' hy'R
  have hnfy := morseNormalForm_split (D'.chart p hp).hk (g p) y
  have hnfy' := morseNormalForm_split (D'.chart q hq).hk (g q) y'
  have hfylt : g ((D'.chart p hp).χ y) < g p + ε := by
    rw [hfy, hnfy]; linarith [hsqy, hu0, hysq, hr'ε]
  have hfy'gt : g q - ε < g ((D'.chart q hq).χ y') := by
    rw [hfy', hnfy']; linarith [hsqy', hv0', hy'sq, hr'ε]
  have ht : t < 0 := by
    by_contra h
    have := F'.f_flow_le hf ((D'.chart p hp).χ y) (not_lt.1 h)
    rw [hxt] at this
    linarith
  have hback : F'.flow (-t) ((D'.chart q hq).χ y') = (D'.chart p hp).χ y := by
    rw [← hxt, F'.flow_neg_flow]
  have hdisj := D'.disjoint p hp q hq hpq'
  have hyb : (D'.chart p hp).χ y ∈ (D'.chart p hp).χ '' Metric.ball 0 (D'.chart p hp).R' :=
    ⟨y, (D'.chart p hp).mem_ball_of_le hyR, rfl⟩
  have hy'b : (D'.chart q hq).χ y' ∈ (D'.chart q hq).χ '' Metric.ball 0 (D'.chart q hq).R' :=
    ⟨y', (D'.chart q hq).mem_ball_of_le hy'R, rfl⟩
  have hlev' : ∀ y, g y ∈ Icc (g p + ε) (g q - ε) → ∀ p' hp', y ∉ D'.smallBall p' hp' :=
    fun y hy p' hp' h => hlev y hy p' hp' (hsmall p' hp' h)
  have hcab : c ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hcU : ∀ y, g y = c → dfV fiveModel g D'.V y = -1 := fun y hy =>
    D'.dfV_eq_neg_one_of_level hcab (fun p' hp' y' hy' hfy' =>
      hlev' y' (by rw [hfy']; exact ⟨hc.le, hcq.le⟩) p' hp' hy') hy
  have hexitq : ∃ T₁, g (F'.flow T₁ ((D'.chart q hq).χ y')) = g q - ε ∧
      F'.flow T₁ ((D'.chart q hq).χ y') ∈ (D'.chart q hq).χ '' D'.leftTube q hq ε δ := by
    by_cases hu' : negPart (D'.chart q hq).hk y' = 0
    · exfalso
      have hmem := F'.flow_mem_of_negPart_eq_zero hq hy'rm hu' (t := -t) (by linarith)
      rw [hback] at hmem
      exact hdisj.notMem_of_mem_left hyb (image_mono (fun z hz =>
        (D'.chart q hq).le_subset_ball (hy'R.trans_lt (D'.chart q hq).hRR') hz.1) hmem)
    · obtain ⟨t₁, ht₁, hft₁, hstay, hprod⟩ := F'.exists_exit_desc hf hq hε (y := y')
        (by linarith [hsqy', hu0', hy'sq, hr'ε, hrmq]) hu'
        (by rw [hnfy']; linarith [hsqy', hv0', hy'sq, hr'ε])
      obtain ⟨y₁, hy₁, hy₁w⟩ := hstay t₁ (right_mem_Icc.2 ht₁)
      have hy₁R : morseNorm 5 y₁ ≤ (D'.chart q hq).R := by
        have h1 : morseNorm 5 y₁ ^ 2 ≤ (D'.chart q hq).R ^ 2 := by
          have h2 := (D'.hrm q hq).2
          have h3 : D'.rm q hq ^ 2 ≤ (D'.chart q hq).R ^ 2 :=
            pow_le_pow_left₀ hrmq'.le h2 2
          linarith [show morseNorm 5 y₁ ^ 2 ≤ _ from hy₁, hsqy', hu0', hy'sq, hr'ε]
        exact MorseNormalChart.morseNorm_le_of_sq_le (D'.chart q hq).R_pos.le h1
      have hsymm : (D'.chart q hq).χ.symm (F'.flow t₁ ((D'.chart q hq).χ y')) = y₁ := by
        rw [← hy₁w, (D'.chart q hq).χ.left_inv ((D'.chart q hq).hsrc y₁ hy₁R)]
      rw [hsymm] at hprod
      refine ⟨t₁, hft₁, y₁, ⟨?_, ?_⟩, hy₁w⟩
      · rw [← (D'.chart q hq).hnorm y₁ hy₁R, hy₁w]; exact hft₁
      · have hprod' : ‖negPart (D'.chart q hq).hk y'‖ ^ 2 * ‖posPart (D'.chart q hq).hk y'‖ ^ 2 ≤
            r' ^ 4 := by
          have h1 : ‖negPart (D'.chart q hq).hk y'‖ ^ 2 ≤ r' ^ 2 := by linarith [hsqy', hv0', hy'sq]
          have h2 : ‖posPart (D'.chart q hq).hk y'‖ ^ 2 ≤ r' ^ 2 := by linarith [hsqy', hu0', hy'sq]
          calc _ ≤ r' ^ 2 * r' ^ 2 := mul_le_mul h1 h2 hv0' (by positivity)
            _ = r' ^ 4 := by ring
        exact le_of_mul_le_mul_left (hprod.trans (hprod'.trans hr'δ)) (by positivity)
  have hexitp : ∃ T₂, g (F'.flow T₂ ((D'.chart p hp).χ y)) = g p + ε ∧
      F'.flow T₂ ((D'.chart p hp).χ y) ∈ (D'.chart p hp).χ '' D'.rightTube p hp ε δ := by
    by_cases hv : posPart (D'.chart p hp).hk y = 0
    · exfalso
      have hmem := F'.flow_mem_of_posPart_eq_zero hp hyrm hv (t := t) ht.le
      rw [hxt] at hmem
      exact hdisj.notMem_of_mem_right hy'b (image_mono (fun z hz =>
        (D'.chart p hp).le_subset_ball (hyR.trans_lt (D'.chart p hp).hRR') hz.1) hmem)
    · obtain ⟨t₂, ht₂, hft₂, hstay, hprod⟩ := F'.exists_exit_asc hf hp hε (y := y)
        (by linarith [hsqy, hv0, hysq, hr'ε, hrmp]) hv
        (by rw [hnfy]; linarith [hsqy, hu0, hysq, hr'ε])
      obtain ⟨y₂, hy₂, hy₂w⟩ := hstay (-t₂) (left_mem_Icc.2 (by linarith))
      have hy₂R : morseNorm 5 y₂ ≤ (D'.chart p hp).R := by
        have h1 : morseNorm 5 y₂ ^ 2 ≤ (D'.chart p hp).R ^ 2 := by
          have h2 := (D'.hrm p hp).2
          have h3 : D'.rm p hp ^ 2 ≤ (D'.chart p hp).R ^ 2 :=
            pow_le_pow_left₀ hrmp'.le h2 2
          linarith [show morseNorm 5 y₂ ^ 2 ≤ _ from hy₂, hsqy, hv0, hysq, hr'ε]
        exact MorseNormalChart.morseNorm_le_of_sq_le (D'.chart p hp).R_pos.le h1
      have hsymm : (D'.chart p hp).χ.symm (F'.flow (-t₂) ((D'.chart p hp).χ y)) = y₂ := by
        rw [← hy₂w, (D'.chart p hp).χ.left_inv ((D'.chart p hp).hsrc y₂ hy₂R)]
      rw [hsymm] at hprod
      refine ⟨-t₂, hft₂, y₂, ⟨?_, ?_⟩, hy₂w⟩
      · rw [← (D'.chart p hp).hnorm y₂ hy₂R, hy₂w]; exact hft₂
      · have hprod' : ‖negPart (D'.chart p hp).hk y‖ ^ 2 * ‖posPart (D'.chart p hp).hk y‖ ^ 2 ≤
            r' ^ 4 := by
          have h1 : ‖negPart (D'.chart p hp).hk y‖ ^ 2 ≤ r' ^ 2 := by linarith [hsqy, hv0, hysq]
          have h2 : ‖posPart (D'.chart p hp).hk y‖ ^ 2 ≤ r' ^ 2 := by linarith [hsqy, hu0, hysq]
          calc _ ≤ r' ^ 2 * r' ^ 2 := mul_le_mul h1 h2 hv0 (by positivity)
            _ = r' ^ 4 := by ring
        exact le_of_mul_le_mul_left (hprod.trans (hprod'.trans hr'δ)) (by positivity)
  obtain ⟨T₁, hfT₁, hwL⟩ := hexitq
  obtain ⟨T₂, hfT₂, hwR⟩ := hexitp
  have hunitL : ∀ y, g y ∈ uIcc (g q - ε) c → ∀ p' hp', y ∉ D'.smallBall p' hp' := by
    intro y hy
    rw [uIcc_of_ge hcq.le] at hy
    exact hlev' y ⟨by linarith [hy.1], hy.2⟩
  have hunitR : ∀ y, g y ∈ uIcc (g p + ε) c → ∀ p' hp', y ∉ D'.smallBall p' hp' := by
    intro y hy
    rw [uIcc_of_le hc.le] at hy
    exact hlev' y ⟨hy.1, by linarith [hy.2]⟩
  have hζL : g (F'.flow (g q - ε - c) (F'.flow T₁ ((D'.chart q hq).χ y'))) = c := by
    have := F'.f_flow_eq_sub_of_levels hf (x := F'.flow T₁ ((D'.chart q hq).χ y'))
      (T := g q - ε - c) (by rw [hfT₁]; exact ⟨by linarith, by linarith⟩)
      (by rw [hfT₁, sub_sub_cancel]; exact hcab) (by rw [hfT₁, sub_sub_cancel]; exact hunitL)
      _ right_mem_uIcc
    rw [this, hfT₁]; ring
  have hζR : g (F'.flow (g p + ε - c) (F'.flow T₂ ((D'.chart p hp).χ y))) = c := by
    have := F'.f_flow_eq_sub_of_levels hf (x := F'.flow T₂ ((D'.chart p hp).χ y))
      (T := g p + ε - c) (by rw [hfT₂]; exact ⟨by linarith, by linarith⟩)
      (by rw [hfT₂, sub_sub_cancel]; exact hcab) (by rw [hfT₂, sub_sub_cancel]; exact hunitR)
      _ right_mem_uIcc
    rw [this, hfT₂]; ring
  have hζeq : F'.flow (g q - ε - c) (F'.flow T₁ ((D'.chart q hq).χ y')) =
      F'.flow (g p + ε - c) (F'.flow T₂ ((D'.chart p hp).χ y)) := by
    rw [← hback, F'.add, F'.add] at hζR ⊢
    rw [F'.add] at hζL ⊢
    rw [F'.flow_level_unique hf hcU hζL hζR]
  have hUo := isOpen_between (M := CappedCylinder (U:Set P)) hf.continuous (g p + ε / 2) (g q - ε / 2)
  have hV' : ∀ x ∈ {x : (CappedCylinder (U:Set P)) | g p + ε / 2 < g x ∧ g x < g q - ε / 2}, D.V x = D'.V x :=
    fun x hx => (hV x hx.1.le hx.2.le).symm
  have hunitL₀ : ∀ y, g y ∈ uIcc (g q - ε) c → ∀ p' hp', y ∉ D.smallBall p' hp' := by
    intro y hy
    rw [uIcc_of_ge hcq.le] at hy
    exact hlev y ⟨by linarith [hy.1], hy.2⟩
  have hunitR₀ : ∀ y, g y ∈ uIcc (g p + ε) c → ∀ p' hp', y ∉ D.smallBall p' hp' := by
    intro y hy
    rw [uIcc_of_le hc.le] at hy
    exact hlev y ⟨hy.1, by linarith [hy.2]⟩
  have hL := flow_eq_of_agree_levels F F' hf (ℓ := g q - ε) (c := c)
    ⟨by linarith, by linarith⟩ hcab hunitL₀ hUo hV' (fun y hy => by
      rw [uIcc_of_ge hcq.le] at hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩) hfT₁
  have hR := flow_eq_of_agree_levels F F' hf (ℓ := g p + ε) (c := c)
    ⟨by linarith, by linarith⟩ hcab hunitR₀ hUo hV' (fun y hy => by
      rw [uIcc_of_le hc.le] at hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩) hfT₂
  have hwL' : F'.flow T₁ ((D'.chart q hq).χ y') ∈ (D.chart q hq).χ '' D.leftTube q hq ε δ := by
    rw [← hχ q hq, ← leftTube_eq hq (hk q hq)]; exact hwL
  have hwR' : F'.flow T₂ ((D'.chart p hp).χ y) ∈ (D.chart p hp).χ '' D.rightTube p hp ε δ := by
    rw [← hχ p hp, ← rightTube_eq hp (hk p hp)]; exact hwR
  refine Set.disjoint_left.1 htube ⟨_, hwR', hR.symm⟩ ⟨_, hwL', ?_⟩
  rw [← hL, hζeq]

end Poincare4D.NativeRelativeCriticalSwap
