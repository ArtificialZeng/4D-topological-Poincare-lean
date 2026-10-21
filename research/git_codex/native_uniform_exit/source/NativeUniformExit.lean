import NativeModelFlowExits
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
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

namespace RelativeGradientFlow
variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)

/-- The actual exit is in the original left tube: the native coordinate
ODE preserves the product of the squared positive and negative norms.
The exit level and whole controlled coordinate trajectory are retained. -/
theorem exists_exit_mem_leftTube (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {q : CappedCylinder (U:Set P)} (hq : q ∈ crit) {ε : ℝ} (hε : 0 < ε)
    {y : Fin 5 → ℝ}
    (hball : 2*ε + 2*‖posPart (D.chart q hq).hk y‖ ^ 2 < D.rm q hq ^ 2)
    (hu : negPart (D.chart q hq).hk y ≠ 0)
    (hlevel : g q-ε ≤ morseNormalForm (D.chart q hq).hk (g q) y)
    {ρ : ℝ}
    (hρ : 4*(‖negPart (D.chart q hq).hk y‖ ^ 2 *
      ‖posPart (D.chart q hq).hk y‖ ^ 2) ≤ ρ ^ 4) :
    ∃ t, 0 ≤ t ∧ g (F.flow t ((D.chart q hq).χ y)) = g q-ε ∧
      (∀ s ∈ Icc 0 t, F.flow s ((D.chart q hq).χ y) ∈ (D.chart q hq).χ ''
        {z | morseNorm 5 z ^ 2 ≤ 2*ε + 2*‖posPart (D.chart q hq).hk y‖ ^ 2}) ∧
      F.flow t ((D.chart q hq).χ y) ∈ (D.chart q hq).χ '' (D.chart q hq).leftTube ε ρ := by
  let d := D.chart q hq
  obtain ⟨t,ht,hft,hstay,_⟩ := F.exists_exit_desc hg hq hε hball hu hlevel
  refine ⟨t,ht,hft,hstay,?_⟩
  have hrm0 := D.rm_pos q hq
  let B := 2*ε + 2*‖posPart d.hk y‖ ^ 2
  have hsub : {z : Fin 5 → ℝ | morseNorm 5 z ^ 2 ≤ B} ⊆
      {z | morseNorm 5 z < D.rm q hq} :=
    fun z hz => lt_of_pow_lt_pow_left₀ 2 hrm0.le (lt_of_le_of_lt hz hball)
  have hODE : ∀ s ∈ Icc 0 t, F.flow s (d.χ y) ∈ d.χ ''
      {z | morseNorm 5 z < D.rm q hq} :=
    fun s hs => image_mono hsub (hstay s hs)
  have hγ := F.hasDerivAt_symm_flow_Icc hq hODE
  have hyB : morseNorm 5 y ^ 2 ≤ B := by
    rw [morseNormalForm_split] at hlevel
    rw [morseNorm_sq_eq_negPart_add_posPart d.hk]
    linarith
  have hyrm : morseNorm 5 y < D.rm q hq := hsub hyB
  have hyR : morseNorm 5 y ≤ d.R := hyrm.le.trans (D.hrm q hq).2
  have hγ0 : d.χ.symm (F.flow 0 (d.χ y)) = y := by
    rw [F.flow_zero,d.χ.left_inv (d.hsrc y hyR)]
  have hprod := ModelField.normSq_negPart_mul_posPart_const d.hk hγ t (right_mem_Icc.mpr ht)
  rw [hγ0] at hprod
  have heO : F.flow t (d.χ y) ∈ d.χ '' {z | morseNorm 5 z < D.rm q hq} :=
    hODE t (right_mem_Icc.mpr ht)
  have heball := D.modelBall_subset_image_ball q hq heO
  have hele := D.modelBall_subset_image_le q hq heO
  have hfe : g (F.flow t (d.χ y)) =
      morseNormalForm d.hk (g q) (d.χ.symm (F.flow t (d.χ y))) := d.f_eq_nf_symm hele
  refine d.mem_image_of_symm_mem heball ⟨by rw [← hfe]; exact hft,?_⟩
  rw [hprod]
  exact hρ

omit [T2Space P] in
private theorem leftSphere_at_critical_level (r : CappedCylinder (U:Set P))
    (hr : r ∈ crit) (ε : ℝ) :
    F.leftSphere r hr ε (g r-ε) = (D.chart r hr).χ '' (D.chart r hr).leftModelSphere ε := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [sub_self,F.flow_zero]
  · intro hx
    exact ⟨x,hx,by rw [sub_self,F.flow_zero]⟩

omit [T2Space P] in
private theorem leftThick_at_critical_level (r : CappedCylinder (U:Set P))
    (hr : r ∈ crit) (ε ρ : ℝ) :
    F.leftThick r hr ε (g r-ε) ρ = (D.chart r hr).χ '' (D.chart r hr).leftTube ε ρ := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [sub_self,F.flow_zero]
  · intro hx
    exact ⟨x,hx,by rw [sub_self,F.flow_zero]⟩

omit [T2Space P] in
private theorem leftTube_zero_subset {q : CappedCylinder (U:Set P)}
    (d : MorseNormalChart fiveModel g q) {ε : ℝ} (hε : 0 < ε) :
    d.leftTube ε 0 ⊆ d.leftModelSphere ε := by
  rintro z ⟨hz1,hz2⟩
  have h1 := d.normSq_negPart_of_mem_leftTube ⟨hz1,hz2⟩
  have hv : ‖posPart d.hk z‖ ^ 2 = 0 := by
    have h0 : (0:ℝ) ^ 4 = 0 := by norm_num
    rw [h0] at hz2
    nlinarith [sq_nonneg ‖posPart d.hk z‖,sq_nonneg ‖negPart d.hk z‖,
      mul_nonneg (sq_nonneg ‖negPart d.hk z‖) (sq_nonneg ‖posPart d.hk z‖)]
  refine ⟨norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hv),?_⟩
  rw [h1,hv,add_zero]

/-- Actual thin negative coordinates give a uniform exit into ANY open
neighborhood of the original left sphere. The endpoint's original level
g r-epsilon is part of the conclusion, not a supplied exit certificate. -/
theorem exists_uniform_exit_of_small_negPart (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (r : CappedCylinder (U:Set P)) (hr : r ∈ crit) {ε : ℝ}
    (hε : 0 < ε) (hrm : 8*ε < D.rm r hr ^ 2)
    {O : Set (CappedCylinder (U:Set P))} (hO : IsOpen O)
    (hSO : F.leftSphere r hr ε (g r-ε) ⊆ O) :
    ∃ δ > 0, ∀ y : Fin 5 → ℝ, morseNorm 5 y ^ 2 < 2*ε →
      ‖negPart (D.chart r hr).hk y‖ < δ → negPart (D.chart r hr).hk y ≠ 0 →
      ∃ t, 0 ≤ t ∧ F.flow t ((D.chart r hr).χ y) ∈ O ∧
        g (F.flow t ((D.chart r hr).χ y)) = g r-ε := by
  let d := D.chart r hr
  have hrm0 := D.rm_pos r hr
  have hR : 3*ε ≤ d.R ^ 2 := by
    have h2 := pow_le_pow_left₀ hrm0.le (D.hrm r hr).2 2
    linarith
  have hsub : F.leftThick r hr ε (g r-ε) 0 ⊆ O := by
    rw [F.leftThick_at_critical_level]
    refine (image_mono (leftTube_zero_subset d hε)).trans ?_
    rwa [← F.leftSphere_at_critical_level]
  have hsqrt : 0 < Real.sqrt (2*ε) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2 : Real.sqrt (2*ε) ^ 2 ≤ 2*ε := by
    rw [Real.sq_sqrt (by positivity)]
  obtain ⟨ρ,⟨hρ0,_⟩,hρO⟩ := F.exists_leftThick_subset r hr hε le_rfl hsqrt hsqrt2 hR
    (g r-ε) hO hsub
  refine ⟨ρ ^ 2 / Real.sqrt (8*ε),by positivity,fun y hysq hu hu0 => ?_⟩
  have hsq := morseNorm_sq_eq_negPart_add_posPart d.hk y
  have hball : 2*ε + 2*‖posPart d.hk y‖ ^ 2 < D.rm r hr ^ 2 := by
    nlinarith [sq_nonneg ‖negPart d.hk y‖]
  have hnf : g r-ε < morseNormalForm d.hk (g r) y := by
    rw [morseNormalForm_split]
    nlinarith [sq_nonneg ‖posPart d.hk y‖]
  have hprod : 4*(‖negPart d.hk y‖ ^ 2 * ‖posPart d.hk y‖ ^ 2) ≤ ρ ^ 4 := by
    have h8 : 0 < Real.sqrt (8*ε) := Real.sqrt_pos.mpr (by positivity)
    have hu' : ‖negPart d.hk y‖ * Real.sqrt (8*ε) < ρ ^ 2 := by
      rwa [lt_div_iff₀ h8] at hu
    have hu2 := pow_lt_pow_left₀ hu' (by positivity) two_ne_zero
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hu2
    have hv : ‖posPart d.hk y‖ ^ 2 ≤ 2*ε := by
      nlinarith [sq_nonneg ‖negPart d.hk y‖]
    have hn0 : 0 ≤ ‖negPart d.hk y‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hv hn0]
  obtain ⟨t,ht,hft,_,hmem⟩ := F.exists_exit_mem_leftTube hg hr hε hball hu0 hnf.le hprod
  refine ⟨t,ht,hρO ?_,hft⟩
  rw [F.leftThick_at_critical_level]
  exact hmem

/-- A whole small original model ball has a uniform geometric exit into
the prescribed open neighborhood of its original left sphere, for every
non-stable initial point. D/F and both actual physical ends are unchanged. -/
theorem exists_uniform_exit (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (r : CappedCylinder (U:Set P)) (hr : r ∈ crit) {ε : ℝ}
    (hε : 0 < ε) (hrm : 8*ε < D.rm r hr ^ 2)
    {O : Set (CappedCylinder (U:Set P))} (hO : IsOpen O)
    (hSO : F.leftSphere r hr ε (g r-ε) ⊆ O) :
    ∃ ρ > 0, ∀ y : Fin 5 → ℝ, morseNorm 5 y < ρ →
      negPart (D.chart r hr).hk y ≠ 0 →
      ∃ t, 0 ≤ t ∧ F.flow t ((D.chart r hr).χ y) ∈ O ∧
        g (F.flow t ((D.chart r hr).χ y)) = g r-ε := by
  obtain ⟨δ,hδ,hδO⟩ := F.exists_uniform_exit_of_small_negPart hg r hr hε hrm hO hSO
  have hsqrt : 0 < Real.sqrt (2*ε) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨min δ (Real.sqrt (2*ε)),lt_min hδ hsqrt,fun y hy hn => ?_⟩
  have hyδ : morseNorm 5 y < δ := hy.trans_le (min_le_left _ _)
  have hy2 : morseNorm 5 y < Real.sqrt (2*ε) := hy.trans_le (min_le_right _ _)
  have hysq : morseNorm 5 y ^ 2 < 2*ε :=
    (Real.lt_sqrt (ModelField.morseNorm_nonneg y)).mp hy2
  refine hδO y hysq ?_ hn
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart r hr).hk y
  have hnle : ‖negPart (D.chart r hr).hk y‖ ≤ morseNorm 5 y :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (ModelField.morseNorm_nonneg y) two_ne_zero).mp
      (by nlinarith [sq_nonneg ‖posPart (D.chart r hr).hk y‖])
  exact hnle.trans_lt hyδ

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
