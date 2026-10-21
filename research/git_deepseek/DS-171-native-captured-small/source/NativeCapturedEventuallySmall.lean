import NativeBasinCaptured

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

/-- Pure model scalar decay along a coordinate ODE segment, on the original
five-dimensional model. This is the small private calculation of
`DG/Morse/Strip/Terminal.lean:22-53`, restated from the already loaded
`ModelField` lemmas so that no `Boundaryless`-terminal object is required.
It keeps the Morse index `k` arbitrary. -/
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

/-- Genuine eventual shrinking for the actual native stable-slice captured
set, at an arbitrary Morse index `(D.chart r hr).k`. From one literal
`nativeCaptured` entry, the forward orbit remains in the original compact
model ball by the inherited native confinement, and the positive scalar rate
bound integrates the actual coordinate-ODE derivative of `normSq_posPart` to
force every later time into the chart image of the stable slice at any
prescribed radius. No Boundaryless, terminal, pair, or new entry hypothesis
is used; the witness time is an arbitrary real. -/
theorem nativeCaptured_eventually_small
    {r : CappedCylinder (U:Set P)} {hr : r ∈ crit}
    {x : CappedCylinder (U:Set P)} (hx : x ∈ F.nativeCaptured r hr)
    {rho : ℝ} (hrho : 0 < rho) :
    ∃ T : ℝ, ∀ t, T ≤ t → F.flow t x ∈ (D.chart r hr).χ ''
      {y | morseNorm 5 y < rho ∧ negPart (D.chart r hr).hk y = 0} := by
  set d := D.chart r hr with hd
  obtain ⟨T₀, hT₀⟩ := hx
  obtain ⟨y₀, ⟨hy₀, hu₀⟩, hyx⟩ := hT₀
  have hr₀ := d.hr₀
  have hy₀R : morseNorm 5 y₀ ≤ d.R := hy₀.le.trans (D.hrm r hr).2
  have hstay : ∀ s, 0 ≤ s → F.flow s (F.flow T₀ x) ∈ d.χ ''
      {z | morseNorm 5 z ≤ morseNorm 5 y₀ ∧ negPart d.hk z = 0} := fun s hs => by
    have := F.flow_mem_of_negPart_eq_zero hr hy₀ hu₀ hs
    rwa [hyx] at this
  have hsub : {z : Fin 5 → ℝ | morseNorm 5 z ≤ morseNorm 5 y₀ ∧ negPart d.hk z = 0} ⊆
      {z | morseNorm 5 z < D.rm r hr} := fun z hz => lt_of_le_of_lt hz.1 hy₀
  have hODE : ∀ T, ∀ s ∈ Icc 0 T,
      F.flow s (F.flow T₀ x) ∈ d.χ '' {z | morseNorm 5 z < D.rm r hr} :=
    fun T s hs => image_mono hsub (hstay s hs.1)
  set θ₀ : ℝ := (morseNorm 5 y₀ ^ 2 + d.r₀ ^ 2)⁻¹ with hθ₀def
  have hθ₀ : 0 < θ₀ := by positivity
  obtain ⟨T, hT0, hT⟩ : ∃ T, 0 ≤ T ∧
      morseNorm 5 y₀ ^ 2 < rho ^ 2 * (1 + 2 * θ₀ * T) := by
    have hpos : 0 < 2 * θ₀ * rho ^ 2 := by positivity
    refine ⟨morseNorm 5 y₀ ^ 2 / (2 * θ₀ * rho ^ 2), by positivity, ?_⟩
    have h := mul_div_cancel₀ (morseNorm 5 y₀ ^ 2) hpos.ne'
    nlinarith [sq_nonneg rho]
  refine ⟨T₀ + T, fun t ht => ?_⟩
  have hs : 0 ≤ t - T₀ := by linarith
  have heq : F.flow t x = F.flow (t - T₀) (F.flow T₀ x) := by
    rw [F.add]
    congr 1
    ring
  rw [heq]
  obtain ⟨z, ⟨hz1, hz2⟩, hzx⟩ := hstay (t - T₀) hs
  refine ⟨z, ⟨?_, hz2⟩, hzx⟩
  have hγ := F.hasDerivAt_symm_flow_Icc hr (hODE (t - T₀))
  have hθ : ∀ s ∈ Icc 0 (t - T₀),
      θ₀ ≤ ModelField.theta d.r₀ (d.χ.symm (F.flow s (F.flow T₀ x))) := fun s hs' => by
    have hmem := d.symm_mem (hsub.trans (d.lt_subset_ball (D.rm_lt_R' r hr).le))
      (hstay s hs'.1)
    exact ModelField.theta_ge_of_le hr₀ hmem.1
  have hdecay := normSq_posPart_mul_le d.hk hr₀ hs hγ hθ
  have hγ0 : d.χ.symm (F.flow 0 (F.flow T₀ x)) = y₀ := by
    rw [F.flow_zero, ← hyx, d.χ.left_inv (d.hsrc y₀ hy₀R)]
  have hγt : d.χ.symm (F.flow (t - T₀) (F.flow T₀ x)) = z := by
    rw [← hzx, d.χ.left_inv (d.hsrc z (hz1.trans hy₀R))]
  rw [hγ0, hγt] at hdecay
  have hz' := morseNorm_sq_eq_negPart_add_posPart d.hk z
  have hy' := morseNorm_sq_eq_negPart_add_posPart d.hk y₀
  rw [hz2, norm_zero] at hz'
  rw [hu₀, norm_zero] at hy'
  have hpos : 0 < 1 + 2 * θ₀ * (t - T₀) := by positivity
  have hlt : morseNorm 5 z ^ 2 * (1 + 2 * θ₀ * (t - T₀)) <
      rho ^ 2 * (1 + 2 * θ₀ * (t - T₀)) := by
    have hTt : 1 + 2 * θ₀ * T ≤ 1 + 2 * θ₀ * (t - T₀) := by nlinarith
    have := mul_le_mul_of_nonneg_left hTt (sq_nonneg rho)
    nlinarith
  have hlt' : morseNorm 5 z ^ 2 < rho ^ 2 := lt_of_mul_lt_mul_right hlt hpos.le
  exact lt_of_pow_lt_pow_left₀ 2 hrho.le hlt'

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
