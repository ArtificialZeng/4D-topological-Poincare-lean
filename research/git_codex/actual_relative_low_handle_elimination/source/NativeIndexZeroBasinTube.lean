import NativeModelFlowConfinement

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

/-- The actual native forward basin used by the 0/1 bridge. No reference
boundaryless flow or successful cancelling-pair certificate is involved. -/
def indexZeroBasin (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) :
    Set (CappedCylinder (U:Set P)) :=
  {x | ∃ t, 0 ≤ t ∧ F.flow t x ∈
    (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}}

theorem isOpen_indexZeroBasin (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) :
    IsOpen (F.indexZeroBasin p hp) := by
  have heq : F.indexZeroBasin p hp = ⋃ t ∈ Ici (0:ℝ),
      F.flow t ⁻¹' ((D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}) := by
    ext x
    simp only [indexZeroBasin, mem_setOf_eq, mem_iUnion, mem_preimage, mem_Ici,
      exists_prop]
  rw [heq]
  exact isOpen_biUnion fun t _ => (D.isOpen_modelBall p hp).preimage (F.continuous_flow t)

private theorem index_zero_negPart {p : CappedCylinder (U:Set P)} (hp : p ∈ crit)
    (hk : (D.chart p hp).k = 0) (y : Fin 5 → ℝ) :
    negPart (D.chart p hp).hk y = 0 := by
  ext i
  have := i.isLt
  omega

theorem flow_mem_indexZeroBasin_iff {p : CappedCylinder (U:Set P)} {hp : p ∈ crit}
    (hk : (D.chart p hp).k = 0) {x : CappedCylinder (U:Set P)} (t : ℝ) :
    F.flow t x ∈ F.indexZeroBasin p hp ↔ x ∈ F.indexZeroBasin p hp := by
  have hforward : ∀ {x : CappedCylinder (U:Set P)}, x ∈ F.indexZeroBasin p hp →
      ∀ t : ℝ, F.flow t x ∈ F.indexZeroBasin p hp := by
    rintro x ⟨s, hs, y, hy, hyx⟩ t
    rcases le_or_gt t s with hts | hts
    · refine ⟨s-t, sub_nonneg.mpr hts, ?_⟩
      have heq : F.flow (s-t) (F.flow t x) = F.flow s x := by
        rw [F.add]; congr 1; ring
      rw [heq]
      exact ⟨y, hy, hyx⟩
    · refine ⟨0, le_rfl, ?_⟩
      rw [F.flow_zero]
      have hstay := F.flow_mem_of_negPart_eq_zero hp hy (index_zero_negPart hp hk y)
        (t:=t-s) (by linarith)
      have heq : F.flow (t-s) ((D.chart p hp).χ y) = F.flow t x := by
        rw [hyx, F.add]; congr 1; ring
      rw [heq] at hstay
      exact image_mono (fun z hz => hz.1.trans_lt hy) hstay
  refine ⟨fun hx => ?_, fun hx => hforward hx t⟩
  have := hforward hx (-t)
  simpa only [F.flow_neg_flow] using this

-- The scalar estimate is the pure-model calculation of DG Strip.Terminal:22.
-- It is proved here from the already loaded model ODE lemmas: importing the
-- boundaryless terminal object would need a new reference build.
private theorem normSq_posPart_mul_le {k : ℕ} (hk : k ≤ 5)
    {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀) {γ : ℝ → Fin 5 → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (ModelField.modelField k r₀ (γ t)) t)
    (hθ : ∀ t ∈ Icc 0 T, θ₀ ≤ ModelField.theta r₀ (γ t)) :
    ‖posPart hk (γ T)‖ ^ 2 * (1+2*θ₀*T) ≤ ‖posPart hk (γ 0)‖ ^ 2 := by
  have hanti := ModelField.normSq_posPart_antitoneOn hk hr₀ hγ
  have hc0 : 0 ≤ ‖posPart hk (γ T)‖ ^ 2 := sq_nonneg _
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt
      (fun s => ‖posPart hk (γ s)‖ ^ 2 + 2*θ₀*‖posPart hk (γ T)‖ ^ 2*s)
      (-(2*ModelField.theta r₀ (γ t)*‖posPart hk (γ t)‖ ^ 2) +
        2*θ₀*‖posPart hk (γ T)‖ ^ 2) t := by
    intro t ht
    have := (ModelField.hasDerivAt_normSq_posPart_curve hk hγ ht).add
      ((hasDerivAt_id' (x:=t)).const_mul (2*θ₀*‖posPart hk (γ T)‖ ^ 2))
    rw [mul_one] at this
    exact this
  have hm : AntitoneOn
      (fun s => ‖posPart hk (γ s)‖ ^ 2 + 2*θ₀*‖posPart hk (γ T)‖ ^ 2*s) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f':=fun t => -(2*ModelField.theta r₀ (γ t)*‖posPart hk (γ t)‖ ^ 2) +
        2*θ₀*‖posPart hk (γ T)‖ ^ 2)
      (HasDerivAt.continuousOn hd) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have ht' := Ioo_subset_Icc_self ht
      have h1 := hθ t ht'
      have h2 := hanti ht' (right_mem_Icc.mpr hT) ht'.2
      have h4 := (ModelField.theta_pos hr₀ (γ t)).le
      nlinarith [mul_le_mul h1 h2 hc0 h4]
  have := hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [mul_zero, add_zero] at this
  linarith

/-- Uniform attraction on a whole closed original index-zero model ball.
The time is independent of the initial point. The direction of the actual
native flow is derived from its model ODE, rather than assumed to attract. -/
theorem index_zero_uniform_attraction {p : CappedCylinder (U:Set P)} (hp : p ∈ crit)
    (hk : (D.chart p hp).k = 0) {r : ℝ} (hr : 0 ≤ r) (hrm : r < D.rm p hp)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T, 0 ≤ T ∧ ∀ y : Fin 5 → ℝ, morseNorm 5 y ≤ r → ∀ t, T ≤ t →
      F.flow t ((D.chart p hp).χ y) ∈
        (D.chart p hp).χ '' {z | morseNorm 5 z < ρ} := by
  let d := D.chart p hp
  let θ₀ : ℝ := (r^2+d.r₀^2)⁻¹
  have hr₀ := d.hr₀
  have hθ₀ : 0 < θ₀ := by dsimp [θ₀]; positivity
  obtain ⟨T,hT0,hT⟩ : ∃ T, 0 ≤ T ∧ r^2 < ρ^2*(1+2*θ₀*T) := by
    have hpos : 0 < 2*θ₀*ρ^2 := by positivity
    refine ⟨r^2/(2*θ₀*ρ^2), by positivity, ?_⟩
    have h := mul_div_cancel₀ (r^2) hpos.ne'
    nlinarith [sq_pos_of_pos hρ]
  refine ⟨T,hT0,fun y hy t ht => ?_⟩
  have ht0 : 0 ≤ t := hT0.trans ht
  have hyn : negPart d.hk y = 0 := index_zero_negPart hp hk y
  have hstay : ∀ s, 0 ≤ s → F.flow s (d.χ y) ∈ d.χ ''
      {z | morseNorm 5 z ≤ morseNorm 5 y ∧ negPart d.hk z = 0} :=
    fun s hs => F.flow_mem_of_negPart_eq_zero hp (hy.trans_lt hrm) hyn hs
  have hsub : {z : Fin 5 → ℝ | morseNorm 5 z ≤ morseNorm 5 y ∧ negPart d.hk z = 0} ⊆
      {z | morseNorm 5 z < D.rm p hp} := fun z hz => (hz.1.trans hy).trans_lt hrm
  have hODE : ∀ s ∈ Icc 0 t, F.flow s (d.χ y) ∈ d.χ ''
      {z | morseNorm 5 z < D.rm p hp} :=
    fun s hs => image_mono hsub (hstay s hs.1)
  have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
  have hθ : ∀ s ∈ Icc 0 t, θ₀ ≤ ModelField.theta d.r₀ (d.χ.symm (F.flow s (d.χ y))) := by
    intro s hs
    have hmem := d.symm_mem (hsub.trans (d.lt_subset_ball (D.rm_lt_R' p hp).le))
      (hstay s hs.1)
    exact ModelField.theta_ge_of_le d.hr₀ (hmem.1.trans hy)
  have hdecay := normSq_posPart_mul_le d.hk d.hr₀ ht0 hγ hθ
  obtain ⟨z,⟨hz1,hz2⟩,hzx⟩ := hstay t ht0
  have hγ0 : d.χ.symm (F.flow 0 (d.χ y)) = y := by
    rw [F.flow_zero, d.χ.left_inv (d.hsrc y ((hy.trans_lt hrm).le.trans (D.hrm p hp).2))]
  have hγt : d.χ.symm (F.flow t (d.χ y)) = z := by
    rw [← hzx, d.χ.left_inv (d.hsrc z ((hz1.trans hy).trans hrm.le |>.trans (D.hrm p hp).2))]
  rw [hγ0,hγt] at hdecay
  have hzsq := morseNorm_sq_eq_negPart_add_posPart d.hk z
  have hysq := morseNorm_sq_eq_negPart_add_posPart d.hk y
  rw [hz2,norm_zero] at hzsq
  rw [hyn,norm_zero] at hysq
  have hyr : morseNorm 5 y ^ 2 ≤ r^2 :=
    pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy 2
  have hfac : 0 < 1+2*θ₀*t := by positivity
  have hTt : 1+2*θ₀*T ≤ 1+2*θ₀*t := by nlinarith
  have hρfac := mul_le_mul_of_nonneg_left hTt (sq_nonneg ρ)
  have hmul : morseNorm 5 z ^ 2*(1+2*θ₀*t) < ρ^2*(1+2*θ₀*t) := by nlinarith
  have hlt : morseNorm 5 z ^ 2 < ρ^2 := lt_of_mul_lt_mul_right hmul hfac.le
  exact ⟨z,lt_of_pow_lt_pow_left₀ 2 hρ.le hlt,hzx⟩

/-- A single actual entry into an original index-zero chart produces a
whole open family of forward trajectories, contained for ALL positive time
in one compact subset of the original native interior. The same family is
uniformly attracted into every smaller normal ball. This supplies the
controlled basin side of a boundary-relative 0/1 bridge. -/
theorem exists_index_zero_basin_tube
    (hint : ∀ p hp x, x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
      nativeModel.IsInteriorPoint x)
    {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) (hk : (D.chart p hp).k = 0)
    {x : CappedCylinder (U:Set P)} {T : ℝ} (hT : 0 ≤ T)
    (hentry : F.flow T x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}) :
    ∃ O K : Set (CappedCylinder (U:Set P)),
      IsOpen O ∧ x ∈ O ∧ IsCompact K ∧ K ⊆ nativeModel.interior _ ∧ O ⊆ K ∧
      (∀ y ∈ O, ∀ t, 0 ≤ t → F.flow t y ∈ K) ∧
      ∀ ρ > 0, ∃ S, 0 ≤ S ∧ ∀ y ∈ O, ∀ t, S ≤ t →
        F.flow t y ∈ (D.chart p hp).χ '' {z | morseNorm 5 z < ρ} := by
  let d := D.chart p hp
  obtain ⟨z,hz,hzx⟩ := hentry
  change morseNorm 5 z < D.rm p hp at hz
  obtain ⟨r,hzr,hrm⟩ := exists_between hz
  have hr : 0 < r := (ModelField.morseNorm_nonneg z).trans_lt hzr
  let C : Set (CappedCylinder (U:Set P)) := d.χ '' {w | morseNorm 5 w ≤ r}
  let O : Set (CappedCylinder (U:Set P)) := F.flow T ⁻¹' (d.χ '' {w | morseNorm 5 w < r})
  let K : Set (CappedCylinder (U:Set P)) :=
    (fun q : ℝ × CappedCylinder (U:Set P) => F.flow q.1 q.2) '' (Icc (-T) 0 ×ˢ C)
  have hC : IsCompact C := d.isCompact_image_of_subset (isCompact_morseNorm_le r)
    (hrm.trans (D.rm_lt_R' p hp)) (fun w hw => hw)
  have hCint : C ⊆ nativeModel.interior _ := by
    intro y hy
    apply hint p hp y
    exact D.modelBall_subset_image_ball p hp
      (image_mono (fun w hw => hw.trans_lt hrm) hy)
  have hO : IsOpen O := (d.isOpen_image_of_lt (hrm.trans (D.rm_lt_R' p hp)).le).preimage
    (F.continuous_flow T)
  have hxO : x ∈ O := ⟨z,hzr,hzx⟩
  have hK : IsCompact K := (isCompact_Icc.prod hC).image F.smooth.continuous
  have hKint : K ⊆ nativeModel.interior _ := by
    rintro y ⟨⟨s,w⟩,⟨hs,hw⟩,rfl⟩
    exact (F.flow_interior_iff w s).mpr (hCint hw)
  have hforward : ∀ y ∈ O, ∀ t, 0 ≤ t → F.flow t y ∈ K := by
    intro y hy t ht
    obtain ⟨w,hw,hwy⟩ := hy
    change morseNorm 5 w < r at hw
    have heq : F.flow (t-T) (d.χ w) = F.flow t y := by
      rw [hwy,F.add]; congr 1; ring
    rcases le_or_gt t T with htT | htT
    · exact ⟨(t-T,d.χ w),⟨⟨by linarith,by linarith⟩,⟨w,hw.le,rfl⟩⟩,heq⟩
    · have hstay := F.flow_mem_of_negPart_eq_zero hp (hw.trans hrm)
        (index_zero_negPart hp hk w) (t:=t-T) (by linarith)
      rw [heq] at hstay
      have hmemC : F.flow t y ∈ C := image_mono (fun v hv => hv.1.trans hw.le) hstay
      exact ⟨(0,F.flow t y),⟨⟨by linarith,le_rfl⟩,hmemC⟩,F.flow_zero _⟩
  refine ⟨O,K,hO,hxO,hK,hKint,fun y hy => ?_,hforward,?_⟩
  · simpa only [F.flow_zero] using hforward y hy 0 le_rfl
  · intro ρ hρ
    obtain ⟨S,hS,hsmall⟩ := F.index_zero_uniform_attraction hp hk hr.le hrm hρ
    refine ⟨T+S,add_nonneg hT hS,fun y hy t ht => ?_⟩
    obtain ⟨w,hw,hwy⟩ := hy
    change morseNorm 5 w < r at hw
    have hmem := hsmall w hw.le (t-T) (by linarith)
    have heq : F.flow (t-T) (d.χ w) = F.flow t y := by
      rw [hwy,F.add]; congr 1; ring
    rwa [heq] at hmem

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
