import WhitneyChartTransport
import ConnectedWhitneyThickening
import WhitneyWholeImmersion

/-! The reference Whitney move acts on the ACTUAL connected-finger sheets.
The uniform smooth thickening, not an assumed neighborhood recognition,
provides its input. One actual sheet moves and the other is stationary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ConnectedWhitneyMove
open Set Metric Topology KinkyPlumbing ReferenceWhitneyIsotopy
open scoped ContDiff Manifold
open WhitneyStandardCoordinates CoreWhitneyFraming

def chart {s : ℝ} (hs : 0 < s) : OpenPartialHomeomorph Standard Ambient :=
  (lensChart hs).trans (thickeningChart s)

theorem chart_apply {s : ℝ} (hs : 0 < s) (y : Standard) :
    chart hs y = thickening s (lensChart hs y) := thickeningChart_apply s _

theorem reference_domain_fst_re_pos {s η : ℝ} (hs : 0 < s) (hη : η < 1/16)
    {y : Standard} (hy : y ∈ whitneyDom 4 η) : 0 < (chart hs y).1.re := by
  have h2 : |y 2| < η := by simpa [coordN] using hy.2.2 2 (by omega)
  have h3 : |y 3| < η := by simpa [coordN] using hy.2.2 3 (by omega)
  rw [chart_apply,lensChart_apply]
  change 0 < 1-2*y 3+2*y 2+(y 3)^2+(y 2)^2
  have hl := (abs_lt.mp h2).1
  have hu := (abs_lt.mp h3).2
  nlinarith [sq_nonneg (y 3),sq_nonneg (y 2)]

theorem reference_domain_fst_re_close {s η : ℝ} (hs : 0 < s)
    (hη : 0 < η) (hη1 : η < 1) {y : Standard} (hy : y ∈ whitneyDom 4 η) :
    |(chart hs y).1.re - 1| < 6 * η := by
  have h2 : |y 2| < η := by simpa [coordN] using hy.2.2 2 (by omega)
  have h3 : |y 3| < η := by simpa [coordN] using hy.2.2 3 (by omega)
  have hs2 : (y 2)^2 < η^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg (y 2)) hη.le).mpr h2
  have hs3 : (y 3)^2 < η^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg (y 3)) hη.le).mpr h3
  have hηsq : η^2 < η := by nlinarith [mul_pos hη (sub_pos.mpr hη1)]
  rw [chart_apply,lensChart_apply]
  change |1-2*y 3+2*y 2+(y 3)^2+(y 2)^2-1| < 6*η
  obtain ⟨h2l,h2u⟩ := abs_lt.mp h2
  obtain ⟨h3l,h3u⟩ := abs_lt.mp h3
  apply abs_lt.mpr
  constructor <;> nlinarith [sq_nonneg (y 3),sq_nonneg (y 2)]

theorem abs_sub_one_le_abs_sq_sub_one {x : ℝ} (hx : 0 ≤ x) :
    |x-1| ≤ |x^2-1| := by
  by_cases hx1 : 1 ≤ x
  · have hsq : 0 ≤ x^2-1 := by nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr hx1),abs_of_nonneg hsq]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  · have hx1' : x ≤ 1 := le_of_not_ge hx1
    have hsq : x^2-1 ≤ 0 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1')]
    rw [abs_of_nonpos (sub_nonpos.mpr hx1'),abs_of_nonpos hsq]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1')]

theorem contDiffOn_chart {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ∞ (chart hs) (chart hs).source := by
  exact (contDiffOn_thickeningChart s).comp
    ((contDiffOn_lensChart hs).mono inter_subset_left) inter_subset_right

theorem contDiffOn_chart_symm {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ∞ (chart hs).symm (chart hs).target := by
  exact (contDiffOn_lensChart_symm hs).comp
    ((contDiffOn_thickeningChart_symm s).mono inter_subset_left) inter_subset_right

theorem exists_reference_domain {s : ℝ} (hs : 0 < s) :
    ∃ η : ℝ, 0 < η ∧ η < 1/16 ∧ whitneyDom 4 η ⊆ (chart hs).source := by
  obtain ⟨δ,hδ,huniform⟩ := exists_uniform_normal_disk
  let η := min (1/64 : ℝ) (δ/16)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη16 : η < 1/16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη1 : η < 1 := lt_trans hη16 (by norm_num)
  refine ⟨η,hη,hη16,fun y hy => ?_⟩
  refine ⟨reference_domain_subset_source hs hη1 hy, ?_⟩
  change lensChart hs y ∈ (thickeningChart s).source
  rw [lensChart_apply]
  apply huniform
  have hn := reference_normal_small hy
  have hηδ : η ≤ δ/16 := min_le_right _ _
  linarith

def positiveCoordinates (s : ℝ) (z : Plane) : Standard := ![z.im / s, 0, z.re - 1, 0]
def negativeCoordinates (s : ℝ) (z : Plane) : Standard :=
  ![(WhitneyCayleyCoordinates.backward s (z.im : Plane)).re,
    (WhitneyCayleyCoordinates.backward s (z.im : Plane)).im, 0, z.re + 1]

theorem positiveCoordinates_in_A (s : ℝ) (z : Plane) :
    positiveCoordinates s z ∈ whitneyA 4 2 := by
  refine ⟨by simp [positiveCoordinates,coordN],fun j hj => ?_⟩
  by_cases hj4 : j < 4
  · have he : j = 3 := by omega
    simp [he,positiveCoordinates,coordN]
  · simp [coordN,hj4]

theorem negativeCoordinates_in_B {s : ℝ} (hs : 0 < s) (z : Plane) :
    negativeCoordinates s z ∈ whitneyB 4 2 := by
  refine ⟨?_,fun j hj hj2 => ?_⟩
  · simpa [negativeCoordinates,coordN] using
      WhitneyCayleyCoordinates.backward_real_on_circle hs z.im
  · have he : j = 2 := by omega
    simp [he,negativeCoordinates,coordN]

theorem positive_lens {s : ℝ} (hs : 0 < s) (z : Plane) :
    lensChart hs (positiveCoordinates s z) =
      (⟨z.im,z.im ^ 2 - s ^ 2⟩,((z.re - 1 : ℝ) : Plane) * Complex.I) := by
  rw [reference_A_coordinates hs (positiveCoordinates_in_A s z)]
  have he : s * (z.im / s) = z.im := mul_div_cancel₀ z.im (ne_of_gt hs)
  apply Prod.ext
  · change (⟨s * (z.im / s),(s * (z.im / s)) ^ 2 - s ^ 2⟩ : Plane) = _
    rw [he]
  · apply Complex.ext <;> simp [positiveCoordinates]

theorem negative_lens {s : ℝ} (hs : 0 < s) (z : Plane) :
    lensChart hs (negativeCoordinates s z) = ((z.im : Plane),((z.re + 1 : ℝ) : Plane)) := by
  rw [lensChart_apply]
  change (WhitneyCayleyCoordinates.forward s
    (WhitneyCayleyCoordinates.backward s (z.im : Plane)), ((z.re + 1 : ℝ) : Plane)) = _
  rw [WhitneyCayleyCoordinates.forward_backward hs (WhitneyCayleyCoordinates.real_mem_target hs z.im)]

theorem chart_positive {s : ℝ} (hs : 0 < s) (z : Plane) :
    chart hs (positiveCoordinates s z) = ConnectedFinger.map (s ^ 2) z := by
  rw [chart_apply,positive_lens hs,thickening_lower_sheet]
  congr 1
  apply Complex.ext <;> simp [ConnectedFinger.positiveSource]

theorem chart_negative {s : ℝ} (hs : 0 < s) (z : Plane) :
    chart hs (negativeCoordinates s z) = ConnectedFinger.map (s ^ 2) z := by
  rw [chart_apply,negative_lens hs,thickening_upper_sheet]
  congr 1
  apply Complex.ext <;> simp [ConnectedFinger.negativeSource]

theorem positive_in_chart {s δ : ℝ} (hs : 0 < s)
    (huniform : ∀ (r : ℝ) (z w : Plane), ‖w‖ < δ → (z,w) ∈ (thickeningChart r).source)
    {z : Plane} (hz : |z.re - 1| < δ) : positiveCoordinates s z ∈ (chart hs).source := by
  refine ⟨(mem_lensChart_source hs _).mpr (by norm_num [positiveCoordinates]),?_⟩
  change lensChart hs (positiveCoordinates s z) ∈ (thickeningChart s).source
  rw [positive_lens hs]
  apply huniform
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] using hz

theorem negative_in_chart {s δ : ℝ} (hs : 0 < s)
    (huniform : ∀ (r : ℝ) (z w : Plane), ‖w‖ < δ → (z,w) ∈ (thickeningChart r).source)
    {z : Plane} (hz : |z.re + 1| < δ) : negativeCoordinates s z ∈ (chart hs).source := by
  refine ⟨(mem_lensChart_source hs _).mpr ?_,?_⟩
  · exact WhitneyCayleyCoordinates.backward_mem_source hs
      (WhitneyCayleyCoordinates.real_mem_target hs z.im)
  · change lensChart hs (negativeCoordinates s z) ∈ (thickeningChart s).source
    rw [negative_lens hs]
    apply huniform
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hz

theorem central_positive_in_chart {s : ℝ} (hs : 0 < s) {z : Plane} (hz : z.re = 1) :
    positiveCoordinates s z ∈ (chart hs).source := by
  obtain ⟨δ,hδ,huniform⟩ := exists_uniform_normal_disk
  exact positive_in_chart hs huniform (by simpa [hz] using hδ)

theorem central_negative_in_chart {s : ℝ} (hs : 0 < s) {z : Plane} (hz : z.re = -1) :
    negativeCoordinates s z ∈ (chart hs).source := by
  obtain ⟨δ,hδ,huniform⟩ := exists_uniform_normal_disk
  exact negative_in_chart hs huniform (by simpa [hz] using hδ)

theorem original_crossing_covered {s : ℝ} (hs : 0 < s) {z w : Plane}
    (hz : 0 < z.re) (hw : w.re ≤ 0)
    (he : ConnectedFinger.map (s ^ 2) z = ConnectedFinger.map (s ^ 2) w) :
    ConnectedFinger.map (s ^ 2) z ∈ chart hs '' (whitneyA 4 2 ∩ (chart hs).source) ∧
    ConnectedFinger.map (s ^ 2) w ∈ chart hs '' (whitneyB 4 2 ∩ (chart hs).source) := by
  rcases (ConnectedFinger.map_eq_iff (s ^ 2) z w).mp he with h | h
  · subst w
    exact False.elim (not_lt_of_ge hw hz)
  · rcases h.2.2 with h | h
    · exact ⟨⟨positiveCoordinates s z,⟨positiveCoordinates_in_A s z,
          central_positive_in_chart hs h.1⟩,chart_positive hs z⟩,
        ⟨negativeCoordinates s w,⟨negativeCoordinates_in_B hs w,
          central_negative_in_chart hs h.2⟩,chart_negative hs w⟩⟩
    · exact False.elim (by linarith [h.1])

/-- The ENTIRE positive half of the immersion is controlled in the support
neighborhood. The whole-plane uniform normal disk is essential here. -/
theorem whole_positive_covered {s δ η : ℝ} (hs : 0 < s)
    (huniform : ∀ (r : ℝ) (z w : Plane), ‖w‖ < δ → (z,w) ∈ (thickeningChart r).source)
    (hη : 0 < η) (hη1 : η < 1) (hηδ : η ≤ δ/16)
    {z : Plane} (hz : 0 < z.re)
    (hmem : ConnectedFinger.map (s ^ 2) z ∈ chart hs '' whitneyDom 4 η) :
    ConnectedFinger.map (s ^ 2) z ∈ chart hs '' (whitneyA 4 2 ∩ (chart hs).source) := by
  obtain ⟨y,hy,he⟩ := hmem
  have hc : |z.re^2-1| < 6*η := by
    rw [← ConnectedFinger.map_fst_re (s ^ 2) z,← he]
    exact reference_domain_fst_re_close hs hη hη1 hy
  have hzδ : |z.re-1| < δ :=
    lt_of_le_of_lt (abs_sub_one_le_abs_sq_sub_one hz.le) (by linarith)
  exact ⟨positiveCoordinates s z,⟨positiveCoordinates_in_A s z,
    positive_in_chart hs huniform hzδ⟩,chart_positive hs z⟩

/-- The same statement for the ENTIRE stationary half, not just an already
selected local sheet. -/
theorem whole_negative_covered {s δ η : ℝ} (hs : 0 < s)
    (huniform : ∀ (r : ℝ) (z w : Plane), ‖w‖ < δ → (z,w) ∈ (thickeningChart r).source)
    (hη : 0 < η) (hη1 : η < 1) (hηδ : η ≤ δ/16)
    {z : Plane} (hz : z.re ≤ 0)
    (hmem : ConnectedFinger.map (s ^ 2) z ∈ chart hs '' whitneyDom 4 η) :
    ConnectedFinger.map (s ^ 2) z ∈ chart hs '' (whitneyB 4 2 ∩ (chart hs).source) := by
  obtain ⟨y,hy,he⟩ := hmem
  have hc : |z.re^2-1| < 6*η := by
    rw [← ConnectedFinger.map_fst_re (s ^ 2) z,← he]
    exact reference_domain_fst_re_close hs hη hη1 hy
  have ha : |z.re+1| ≤ |z.re^2-1| := by
    have hh := abs_sub_one_le_abs_sq_sub_one (neg_nonneg.mpr hz)
    rwa [show -z.re-1 = -(z.re+1) by ring,abs_neg,neg_sq] at hh
  have hzδ : |z.re+1| < δ := lt_of_le_of_lt ha (by linarith)
  exact ⟨negativeCoordinates s z,⟨negativeCoordinates_in_B hs z,
    negative_in_chart hs huniform hzδ⟩,chart_negative hs z⟩

/-- Actual compactly supported smooth Whitney separation of two complete
strips of the connected finger immersion. This is a concrete operation on
F_s, not an existence statement conditional on an unspecified framed disk. -/
theorem exists_actual_whitney_move {s : ℝ} (hs : 0 < s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧
      ∃ C : Set Ambient, IsCompact C ∧
        ∃ Φ : ℝ → Ambient ≃ₘ[ℝ] Ambient,
          ContDiff ℝ ∞ (fun p : ℝ × Ambient => Φ p.1 p.2) ∧
          ContDiff ℝ ∞ (fun p : ℝ × Ambient => (Φ p.1).symm p.2) ∧
          (∀ t x, x ∉ C → Φ t x = x ∧ (Φ t).symm x = x) ∧
          (∀ t, t ≤ 0 → ∀ x, Φ t x = x) ∧
          (∀ t, 1 ≤ t → ∀ x, Φ t x = Φ 1 x) ∧
          Disjoint
            (Φ 1 '' (ConnectedFinger.map (s ^ 2) '' {z : Plane | |z.re - 1| < ρ}))
            (ConnectedFinger.map (s ^ 2) '' {z : Plane | |z.re + 1| < ρ}) := by
  obtain ⟨δ,hδ,huniform⟩ := exists_uniform_normal_disk
  obtain ⟨η,hη,_,hdom⟩ := exists_reference_domain hs
  obtain ⟨C,hC,_,_,Φ,hΦ,hΦi,hfix,hzero,hone,_,hdisj⟩ :=
    WhitneyChartTransport.exists_move (chart hs) (contDiffOn_chart hs)
      (contDiffOn_chart_symm hs) hη hdom
  let ρ := min δ (1/4 : ℝ)
  refine ⟨ρ,lt_min hδ (by norm_num),min_le_right _ _,C,hC,Φ,hΦ,hΦi,hfix,hzero,hone,?_⟩
  apply hdisj.mono
  · apply image_mono
    rintro x ⟨z,hz,rfl⟩
    exact ⟨positiveCoordinates s z,
      ⟨positiveCoordinates_in_A s z,positive_in_chart hs huniform
        (lt_of_lt_of_le hz (min_le_left _ _))⟩,chart_positive hs z⟩
  · rintro x ⟨z,hz,rfl⟩
    exact ⟨negativeCoordinates s z,
      ⟨negativeCoordinates_in_B hs z,negative_in_chart hs huniform
        (lt_of_lt_of_le hz (min_le_left _ _))⟩,chart_negative hs z⟩

/-- Full Whitney surgery on ONE connected source plane: a regular homotopy,
fixed outside a compact source set, ending in an actual closed embedding.
Every geometric input is discharged by the constructed polynomial model. -/
theorem exists_whole_connected_whitney_move {s : ℝ} (hs : 0 < s) :
    ∃ L : Set Plane, IsCompact L ∧
      ∃ G : ℝ → Plane → Ambient,
        ContDiff ℝ ∞ (fun p : ℝ × Plane => G p.1 p.2) ∧
        (∀ t z, _root_.Manifold.IsImmersionAt 𝓘(ℝ, Plane) 𝓘(ℝ, Ambient) ∞ (G t) z) ∧
        (∀ t, t ≤ 0 → ∀ z, G t z = ConnectedFinger.map (s ^ 2) z) ∧
        (∀ t z, z ∉ L → G t z = ConnectedFinger.map (s ^ 2) z) ∧
        IsClosedEmbedding (G 1) := by
  obtain ⟨δ,hδ,huniform⟩ := exists_uniform_normal_disk
  let η := min (1/64 : ℝ) (δ/16)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη16 : η < 1/16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη1 : η < 1 := lt_trans hη16 (by norm_num)
  have hηδ : η ≤ δ/16 := min_le_right _ _
  have hdom : whitneyDom 4 η ⊆ (chart hs).source := by
    intro y hy
    refine ⟨reference_domain_subset_source hs hη1 hy,?_⟩
    change lensChart hs y ∈ (thickeningChart s).source
    rw [lensChart_apply]
    apply huniform
    have hn := reference_normal_small hy
    linarith
  obtain ⟨C,hC,_,hCdom,Φ,hΦ,_,hfix,hzero,_,_,hdisj⟩ :=
    WhitneyChartTransport.exists_move (chart hs) (contDiffOn_chart hs)
      (contDiffOn_chart_symm hs) hη hdom
  have hfix' : ∀ t x, x ∉ C → Φ t x = x := fun t x hx => (hfix t x hx).1
  have hseam (z : Plane) (hz : z.re = 0) : ConnectedFinger.map (s ^ 2) z ∉ C := by
    intro hc
    obtain ⟨y,hy,he⟩ := hCdom hc
    have hh := reference_domain_fst_re_pos hs hη16 hy
    rw [he,ConnectedFinger.map_fst_re,hz] at hh
    norm_num at hh
  have hG := WhitneyWholeImmersion.contDiff_moved s Φ hΦ hC.isClosed hfix' hseam
  have hi : Function.Injective (WhitneyWholeImmersion.moved s Φ 1) := by
    apply WhitneyWholeImmersion.injective_moved_final s Φ hfix'
      (fun z hz hc => whole_positive_covered hs huniform hη hη1 hηδ hz (hCdom hc))
      (fun z hz hc => whole_negative_covered hs huniform hη hη1 hηδ hz (hCdom hc))
      (fun _ _ hz hw he => original_crossing_covered hs hz hw he) hdisj
  have hg1 : Continuous (WhitneyWholeImmersion.moved s Φ 1) :=
    (hG.comp (contDiff_const.prodMk contDiff_id)).continuous
  refine ⟨ConnectedFinger.map (s ^ 2) ⁻¹' C,WhitneyWholeImmersion.compact_preimage s hC,
    WhitneyWholeImmersion.moved s Φ,hG,?_,?_,?_,?_⟩
  · exact WhitneyWholeImmersion.isImmersionAt_moved s Φ hC.isClosed hfix' hseam
  · exact WhitneyWholeImmersion.moved_initial s Φ hzero
  · exact fun t z hz => WhitneyWholeImmersion.moved_fixed s Φ hfix' t z hz
  · exact IsClosedEmbedding.of_continuous_injective_isClosedMap hg1 hi
      (WhitneyWholeImmersion.proper_moved s Φ hC hfix' 1 hg1).isClosedMap

end Poincare4D.CoreReembedding.ConnectedWhitneyMove
