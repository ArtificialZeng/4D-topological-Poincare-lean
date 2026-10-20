import NativeThickFlowRegions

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
namespace RelativeGradientFlow
variable {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)

theorem π_mem_rightThick (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {p : (CappedCylinder (U:Set P))} (hp : p ∈ crit) {ε c r : ℝ}
    (hε : 0 < ε) (hr : r ^ 2 ≤ 2 * ε) (hrm : 6 * ε < D.rm p hp ^ 2) (hc : c ∈ Icc a b)
    (hpc : g p + ε < c) {x : (CappedCylinder (U:Set P))} (hx : x ∈ F.regularFlowDomain c) {s : ℝ} (hs : s ∈ uIcc 0 (g x - c))
    (hmem : F.flow s x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < r}) :
    F.π c x ∈ F.rightThick p hp ε c r := by
  set d := D.chart p hp with hd
  obtain ⟨y, hy, hyw⟩ := hmem
  have hy' : morseNorm 5 y < r := hy
  have hrm0 := D.rm_pos p hp
  have hr0 : 0 ≤ r := (ModelField.morseNorm_nonneg y).trans hy'.le
  have hrrm : r < D.rm p hp := by
    apply lt_of_pow_lt_pow_left₀ 2 hrm0.le; linarith
  have hyrm : morseNorm 5 y < D.rm p hp := hy'.trans hrrm
  have hyR : morseNorm 5 y ≤ d.R := hyrm.le.trans (D.hrm p hp).2
  have hsq := morseNorm_sq_eq_negPart_add_posPart d.hk y
  have hysq : morseNorm 5 y ^ 2 < r ^ 2 := by
    exact pow_lt_pow_left₀ hy' (ModelField.morseNorm_nonneg y) two_ne_zero
  have hfw : g (F.flow s x) = morseNormalForm d.hk (g p) y := by rw [← hyw]; exact d.hnorm y hyR
  have hnfy : morseNormalForm d.hk (g p) y < g p + ε := by
    rw [morseNormalForm_split]
    nlinarith [sq_nonneg ‖negPart d.hk y‖]
  have hunit := F.f_flow_eq_sub_of_mem_regularFlowDomain hf hc hx
  have hfws : g (F.flow s x) = g x - s := hunit s hs
  have hfx : g x < c := by
    by_contra hcon
    push Not at hcon
    rw [uIcc_of_le (by linarith)] at hs
    linarith [hs.2]
  rw [uIcc_of_ge (by linarith)] at hs hunit
  have hπ : g (F.π c x) = c := F.f_π hf hc hx
  have hv : posPart d.hk y ≠ 0 := by
    intro hv0
    have := F.f_flow_le_f_p_of_posPart_eq_zero hp hyrm hv0 (t := g x - c - s) (by linarith [hs.1])
    rw [hyw, F.add, show s + (g x - c - s) = g x - c by ring] at this
    change g (F.π c x) ≤ g p at this
    linarith
  have hball : 2 * ε + 2 * ‖negPart d.hk y‖ ^ 2 < D.rm p hp ^ 2 := by
    nlinarith [sq_nonneg ‖posPart d.hk y‖]
  obtain ⟨t, ht0, hft, hstay, -⟩ := F.exists_exit_asc hf hp hε hball hv hnfy.le
  rw [hyw] at hft hstay
  set B := 2 * ε + 2 * ‖negPart d.hk y‖ ^ 2 with hB
  have hSsub : {z : Fin 5 → ℝ | morseNorm 5 z ^ 2 ≤ B} ⊆ {z | morseNorm 5 z < D.rm p hp} :=
    fun z hz => lt_of_pow_lt_pow_left₀ 2 hrm0.le (lt_of_le_of_lt hz hball)
  have hODE : ∀ u ∈ Icc (-t) 0, F.flow u (F.flow s x) ∈ d.χ '' {z | morseNorm 5 z < D.rm p hp} :=
    fun u hu => image_mono hSsub (hstay u hu)
  have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
  have hγ0 : d.χ.symm (F.flow 0 (F.flow s x)) = y := by
    rw [F.flow_zero, ← hyw, d.χ.left_inv (d.hsrc y hyR)]
  have hprod := ModelField.normSq_negPart_mul_posPart_const d.hk hγ 0
    (right_mem_Icc.2 (by linarith))
  rw [hγ0] at hprod
  set e := F.flow (-t) (F.flow s x) with he
  have heO : e ∈ d.χ '' {z | morseNorm 5 z < D.rm p hp} := hODE (-t) (left_mem_Icc.2 (by linarith))
  have heball : e ∈ d.χ '' Metric.ball 0 d.R' := D.modelBall_subset_image_ball p hp heO
  have hez : e ∈ d.χ '' {z | morseNorm 5 z ≤ d.R} := D.modelBall_subset_image_le p hp heO
  have hfe : g e = morseNormalForm d.hk (g p) (d.χ.symm e) := d.f_eq_nf_symm hez
  have hzT : d.χ.symm e ∈ d.rightTube ε r := by
    refine ⟨by rw [← hfe]; exact hft, ?_⟩
    have h1 : ‖negPart d.hk (d.χ.symm e)‖ ^ 2 * ‖posPart d.hk (d.χ.symm e)‖ ^ 2 =
        ‖negPart d.hk y‖ ^ 2 * ‖posPart d.hk y‖ ^ 2 := hprod.symm
    have h2 := prod_le_morseNorm_pow_four d y
    have h3 : morseNorm 5 y ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy'.le 4
    rw [h1]; linarith
  have hes : e = F.flow (s - t) x := by rw [he, F.add]; ring_nf
  have hst : s - t ∈ Icc (g x - c) 0 := by
    refine ⟨?_, by linarith [hs.2]⟩
    by_contra hcon
    push Not at hcon
    have hanti : g (F.flow (g x - c) x) ≤ g (F.flow (s - t) x) :=
      F.f_flow_antitone hf x hcon.le
    have hπ' : g (F.flow (g x - c) x) = c := hπ
    rw [hes] at hft
    linarith
  have hfe' : g e = g x - (s - t) := by rw [hes]; exact hunit _ hst
  rw [F.mem_rightThick_iff]
  have : F.flow (c - (g p + ε)) (F.π c x) = e := by
    rw [π, F.add, hes]
    congr 1
    linarith
  rw [this]
  exact d.mem_image_of_symm_mem heball hzT

theorem π_mem_leftThick (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {q : (CappedCylinder (U:Set P))} (hq : q ∈ crit) {ε c r : ℝ}
    (hε : 0 < ε) (hr : r ^ 2 ≤ 2 * ε) (hrm : 6 * ε < D.rm q hq ^ 2) (hc : c ∈ Icc a b)
    (hqc : c < g q - ε) {x : (CappedCylinder (U:Set P))} (hx : x ∈ F.regularFlowDomain c) {s : ℝ} (hs : s ∈ uIcc 0 (g x - c))
    (hmem : F.flow s x ∈ (D.chart q hq).χ '' {y | morseNorm 5 y < r}) :
    F.π c x ∈ F.leftThick q hq ε c r := by
  set d := D.chart q hq with hd
  obtain ⟨y, hy, hyw⟩ := hmem
  have hy' : morseNorm 5 y < r := hy
  have hrm0 := D.rm_pos q hq
  have hr0 : 0 ≤ r := (ModelField.morseNorm_nonneg y).trans hy'.le
  have hrrm : r < D.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 hrm0.le; linarith
  have hyrm : morseNorm 5 y < D.rm q hq := hy'.trans hrrm
  have hyR : morseNorm 5 y ≤ d.R := hyrm.le.trans (D.hrm q hq).2
  have hsq := morseNorm_sq_eq_negPart_add_posPart d.hk y
  have hysq : morseNorm 5 y ^ 2 < r ^ 2 := by
    exact pow_lt_pow_left₀ hy' (ModelField.morseNorm_nonneg y) two_ne_zero
  have hfw : g (F.flow s x) = morseNormalForm d.hk (g q) y := by rw [← hyw]; exact d.hnorm y hyR
  have hnfy : g q - ε < morseNormalForm d.hk (g q) y := by
    rw [morseNormalForm_split]
    nlinarith [sq_nonneg ‖posPart d.hk y‖]
  have hunit := F.f_flow_eq_sub_of_mem_regularFlowDomain hf hc hx
  have hfws : g (F.flow s x) = g x - s := hunit s hs
  have hfx : c < g x := by
    by_contra hcon
    push Not at hcon
    rw [uIcc_of_ge (by linarith)] at hs
    linarith [hs.1]
  rw [uIcc_of_le (by linarith)] at hs hunit
  have hπ : g (F.π c x) = c := F.f_π hf hc hx
  have hu : negPart d.hk y ≠ 0 := by
    intro hu0
    have := F.f_p_le_f_flow_of_negPart_eq_zero hq hyrm hu0 (t := g x - c - s) (by linarith [hs.2])
    rw [hyw, F.add, show s + (g x - c - s) = g x - c by ring] at this
    change g q ≤ g (F.π c x) at this
    linarith
  have hball : 2 * ε + 2 * ‖posPart d.hk y‖ ^ 2 < D.rm q hq ^ 2 := by
    nlinarith [sq_nonneg ‖negPart d.hk y‖]
  obtain ⟨t, ht0, hft, hstay, -⟩ := F.exists_exit_desc hf hq hε hball hu hnfy.le
  rw [hyw] at hft hstay
  set B := 2 * ε + 2 * ‖posPart d.hk y‖ ^ 2 with hB
  have hSsub : {z : Fin 5 → ℝ | morseNorm 5 z ^ 2 ≤ B} ⊆ {z | morseNorm 5 z < D.rm q hq} :=
    fun z hz => lt_of_pow_lt_pow_left₀ 2 hrm0.le (lt_of_le_of_lt hz hball)
  have hODE : ∀ u ∈ Icc 0 t, F.flow u (F.flow s x) ∈ d.χ '' {z | morseNorm 5 z < D.rm q hq} :=
    fun u hu => image_mono hSsub (hstay u hu)
  have hγ := F.hasDerivAt_symm_flow_Icc hq hODE
  have hγ0 : d.χ.symm (F.flow 0 (F.flow s x)) = y := by
    rw [F.flow_zero, ← hyw, d.χ.left_inv (d.hsrc y hyR)]
  have hprod := ModelField.normSq_negPart_mul_posPart_const d.hk hγ t (right_mem_Icc.2 ht0)
  rw [hγ0] at hprod
  set e := F.flow t (F.flow s x) with he
  have heO : e ∈ d.χ '' {z | morseNorm 5 z < D.rm q hq} := hODE t (right_mem_Icc.2 ht0)
  have heball : e ∈ d.χ '' Metric.ball 0 d.R' := D.modelBall_subset_image_ball q hq heO
  have hez : e ∈ d.χ '' {z | morseNorm 5 z ≤ d.R} := D.modelBall_subset_image_le q hq heO
  have hfe : g e = morseNormalForm d.hk (g q) (d.χ.symm e) := d.f_eq_nf_symm hez
  have hzT : d.χ.symm e ∈ d.leftTube ε r := by
    refine ⟨by rw [← hfe]; exact hft, ?_⟩
    have h1 : ‖negPart d.hk (d.χ.symm e)‖ ^ 2 * ‖posPart d.hk (d.χ.symm e)‖ ^ 2 =
        ‖negPart d.hk y‖ ^ 2 * ‖posPart d.hk y‖ ^ 2 := hprod
    have h2 := prod_le_morseNorm_pow_four d y
    have h3 : morseNorm 5 y ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy'.le 4
    rw [h1]; linarith
  have hes : e = F.flow (s + t) x := by rw [he, F.add]
  have hst : s + t ∈ Icc 0 (g x - c) := by
    refine ⟨by linarith [hs.1], ?_⟩
    by_contra hcon
    push Not at hcon
    have hanti : g (F.flow (s + t) x) ≤ g (F.flow (g x - c) x) :=
      F.f_flow_antitone hf x hcon.le
    have hπ' : g (F.flow (g x - c) x) = c := hπ
    rw [hes] at hft
    linarith
  have hfe' : g e = g x - (s + t) := by rw [hes]; exact hunit _ hst
  rw [F.mem_leftThick_iff]
  have : F.flow (c - (g q - ε)) (F.π c x) = e := by
    rw [π, F.add, hes]
    congr 1
    linarith
  rw [this]
  exact d.mem_image_of_symm_mem heball hzT

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
