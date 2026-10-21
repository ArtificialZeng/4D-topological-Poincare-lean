import NativeIndexZeroFlowRayTarget

/-!
# CL-NATIVE-INDEXZERO-FLOW-RAY: actual radial trajectories in an index-zero chart

Root dispatch `9dc84d2b4`. This is the native port of reference
`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelSetup.lean:63-156`
(`flow_ray_of_index_zero`, with its helpers `modelField_index_zero_apply` and `morseNorm_smul`). The reference module
is NOT imported. The setting is the same actual `W = CappedCylinder (U : Set P)`, model `fiveModel`,
`D : GradientLikeStrip fiveModel g a b crit` and actual `F : RelativeGradientFlow D`. There is no `Boundaryless`, and
the Boundaryless reference `D.flow` is not used.

**Statement.** For an original index-zero `p`, an initial `y` with `‖y‖ < rm`, and a time `t ≥ 0`:
`F.flow t (χ y) = χ (l • y)` with `0 < l ≤ 1`.

**Proof.** Everything below is proved from the actual flow; nothing is assumed.
- **Model ball.** By `F.flow_mem_of_negPart_eq_zero`, the trajectory stays in the closed `‖y‖`-ball of the chart.
- **Chart ODE.** By `F.hasDerivAt_symm_flow_Icc`, its chart curve `γ` solves `γ' = modelField 0 r₀ γ = −θ(γ) γ`.
- **Ray.** Every 2×2 minor `γᵢ yⱼ − γⱼ yᵢ` solves the scalar linear ODE `m' = −θ m` with `m(0) = 0`, so it vanishes
  by Grönwall. Hence `γ(s) ∈ ℝ y`.
- **Sign.** The ray coefficient never vanishes: `γ(s) = 0` would give `F.flow s x = p`, hence `x = p`, by
  `F.flow_crit` and `F.flow_neg_flow`, contradicting injectivity of the chart. By the intermediate value theorem it
  stays positive.
- **Bound.** `‖γ‖ ≤ ‖y‖` gives `l ≤ 1`.
- **`y = 0`.** Then `l = 1`, by `F.flow_crit`.

The final check proves EXACTLY root's `NativeRadialFlowTargets.nativeIndexZeroFlowRayTarget`.

Not done here: the cancellation itself, CancelField/CancelFlow, and the quantitative q/p moves (Codex) and
restriction (DS183). Not claimed: Whitney/DET, 2-3 cancellation, a global product, Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.IndexZeroFlowRay
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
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

/-- Port of reference `CancelSetup.lean:22`: the index-zero model field is radial. -/
theorem modelField_index_zero_apply' {n k : ℕ} (hk : k = 0) (r₀ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    ModelField.modelField k r₀ y i = -(ModelField.theta r₀ y * y i) := by
  subst hk
  simp [ModelField.modelField, ModelField.modelDesc]

/-- Port of reference `CancelSetup.lean:27`. -/
theorem morseNorm_smul' {n : ℕ} (l : ℝ) (y : Fin n → ℝ) : morseNorm n (l • y) = |l| * morseNorm n y := by
  change ‖(WithLp.toLp 2 (l • y) : EuclideanSpace ℝ (Fin n))‖ = _
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- **The actual native index-zero flow ray** (native port of reference `CancelSetup.lean:63`,
`flow_ray_of_index_zero`). -/
theorem native_flow_ray_of_index_zero {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {p : CappedCylinder (U:Set P)} (hp : p ∈ crit)
    (hk : (D.chart p hp).k = 0) {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp) {t : ℝ} (ht : 0 ≤ t) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ F.flow t ((D.chart p hp).χ y) = (D.chart p hp).χ (l • y) := by
  set d := D.chart p hp with hd
  set x := d.χ y with hx
  have hr₀ := d.hr₀
  have hyR : morseNorm 5 y ≤ d.R := hy.le.trans (D.hrm p hp).2
  have hysrc : y ∈ d.χ.source := d.hsrc y hyR
  have hyn : negPart d.hk y = 0 := by
    ext i
    have := i.isLt
    omega
  -- the actual flow stays in the closed ‖y‖-ball of the index-zero chart
  have hstay : ∀ s ∈ Icc 0 t, F.flow s x ∈ d.χ '' {z | morseNorm 5 z ≤ morseNorm 5 y} :=
    fun s hs => image_mono (fun z hz => hz.1) (F.flow_mem_of_negPart_eq_zero hp hy hyn hs.1)
  have hmodel : ∀ s ∈ Icc 0 t, F.flow s x ∈ d.χ '' {z | morseNorm 5 z < D.rm p hp} :=
    fun s hs =>
      image_mono (fun z (hz : morseNorm 5 z ≤ morseNorm 5 y) => hz.trans_lt hy) (hstay s hs)
  set γ : ℝ → Fin 5 → ℝ := fun s => d.χ.symm (F.flow s x) with hγ
  have hγ' : ∀ s ∈ Icc 0 t, HasDerivAt γ (ModelField.modelField d.k d.r₀ (γ s)) s :=
    F.hasDerivAt_symm_flow_Icc hp hmodel
  have hγ0 : γ 0 = y := by
    change d.χ.symm (F.flow 0 x) = y
    rw [F.flow_zero, hx, d.χ.left_inv hysrc]
  have hγle : ∀ s ∈ Icc 0 t, morseNorm 5 (γ s) ≤ morseNorm 5 y := by
    intro s hs
    obtain ⟨z, hz, hzs⟩ := hstay s hs
    change morseNorm 5 (d.χ.symm (F.flow s x)) ≤ _
    rw [← hzs, d.χ.left_inv (d.hsrc z (le_trans hz hyR))]
    exact hz
  have hχγ : ∀ s ∈ Icc 0 t, d.χ (γ s) = F.flow s x := fun s hs =>
    d.symm_image_eq (D.modelBall_subset_image_ball p hp (hmodel s hs))
  have hcoord : ∀ s ∈ Icc 0 t, ∀ i,
      HasDerivAt (fun s => γ s i) (-(ModelField.theta d.r₀ (γ s) * γ s i)) s := by
    intro s hs i
    have := hasDerivAt_pi.1 (hγ' s hs) i
    rwa [modelField_index_zero_apply' hk] at this
  obtain ⟨C, -, hC⟩ := ModelField.exists_theta_bound hr₀ hγ'
  -- every 2×2 minor solves m' = -θ m with m(0) = 0, hence vanishes (Grönwall)
  have hminor : ∀ s ∈ Icc 0 t, ∀ i j, γ s i * y j = γ s j * y i := by
    intro s hs i j
    set m : ℝ → ℝ := fun s => γ s i * y j - γ s j * y i with hm
    have hm' : ∀ s ∈ Icc 0 t, HasDerivAt m (-(ModelField.theta d.r₀ (γ s) * m s)) s := by
      intro s hs
      have h2 := ((hcoord s hs i).mul_const (y j)).sub ((hcoord s hs j).mul_const (y i))
      convert h2 using 1
      simp only [hm]; ring
    have hcont : ContinuousOn m (Icc 0 t) := HasDerivAt.continuousOn hm'
    have hbound := norm_le_gronwallBound_of_norm_deriv_right_le (f := m)
      (f' := fun s => -(ModelField.theta d.r₀ (γ s) * m s)) (δ := 0) (K := C) (ε := 0) (a := 0)
      (b := t) hcont (fun s hs => (hm' s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by
        change ‖γ 0 i * y j - γ 0 j * y i‖ ≤ 0
        rw [hγ0, mul_comm (y i), sub_self, norm_zero])
      (fun s hs => by
        rw [norm_neg, norm_mul, Real.norm_eq_abs, abs_of_pos (ModelField.theta_pos hr₀ _),
          add_zero]
        exact mul_le_mul_of_nonneg_right (hC s (Ico_subset_Icc_self hs)) (norm_nonneg _)) s hs
    rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at hbound
    simp only [hm] at hbound
    linarith
  by_cases hy0 : y = 0
  · refine ⟨1, one_pos, le_rfl, ?_⟩
    rw [one_smul, hx, hy0, d.hχ0, F.flow_crit hp]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hy0
  have hi₀ : y i₀ ≠ 0 := hi₀
  have hray : ∀ s ∈ Icc 0 t, γ s = (γ s i₀ / y i₀) • y := by
    intro s hs
    funext j
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith [hminor s hs j i₀]
  -- the ray coefficient never vanishes: otherwise the orbit would be the stationary point p
  have hne : ∀ s ∈ Icc 0 t, γ s i₀ ≠ 0 := by
    intro s hs h0
    have hγs : γ s = 0 := by rw [hray s hs, h0, zero_div, zero_smul]
    have h1 : F.flow s x = p := by rw [← hχγ s hs, hγs, d.hχ0]
    have h2 : x = p := by
      have := congrArg (F.flow (-s)) h1
      rwa [F.flow_neg_flow, F.flow_crit hp] at this
    apply hy0
    have h2' : d.χ y = d.χ 0 := by rw [d.hχ0]; exact h2
    exact d.χ.injOn hysrc (d.hsrc 0 (by rw [morseNorm_zero]; exact d.R_pos.le)) h2'
  have hcontγ : ContinuousOn (fun s => γ s i₀ * y i₀) (Icc 0 t) :=
    (HasDerivAt.continuousOn (fun s hs => hcoord s hs i₀)).mul continuousOn_const
  have hpos : 0 < γ t i₀ * y i₀ := by
    by_contra hle
    have hle' : γ t i₀ * y i₀ ≤ 0 := not_lt.mp hle
    have h0 : 0 < γ 0 i₀ * y i₀ := by rw [hγ0]; exact mul_self_pos.2 hi₀
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hcontγ ⟨hle', h0.le⟩
    exact hne s hs ((mul_eq_zero.1 hs0).resolve_right hi₀)
  have htI : t ∈ Icc 0 t := right_mem_Icc.2 ht
  refine ⟨γ t i₀ / y i₀, ?_, ?_, ?_⟩
  · have : γ t i₀ / y i₀ = (γ t i₀ * y i₀) / (y i₀ ^ 2) := by field_simp
    rw [this]
    exact div_pos hpos (by positivity)
  · have h1 := hγle t htI
    rw [hray t htI, morseNorm_smul'] at h1
    have hny : 0 < morseNorm 5 y := lt_of_le_of_ne (ModelField.morseNorm_nonneg y)
      fun h => hy0 ((ModelField.morseNorm_eq_zero_iff y).1 h.symm)
    have : |γ t i₀ / y i₀| ≤ 1 := le_of_mul_le_mul_right (by linarith) hny
    exact (abs_le.1 this).2
  · exact (hχγ t htI).symm.trans (congrArg d.χ (hray t htI))

/-- The actual flow ray proves EXACTLY root's `NativeRadialFlowTargets.nativeIndexZeroFlowRayTarget`. -/
theorem nativeIndexZeroFlowRayTarget_holds :
    NativeRadialFlowTargets.nativeIndexZeroFlowRayTarget (P := P) (U := U) (g := g) (a := a) (b := b)
      (crit := crit) := by
  unfold NativeRadialFlowTargets.nativeIndexZeroFlowRayTarget
  intro D F p hp hk y hy t ht
  exact native_flow_ray_of_index_zero F hp hk hy ht

end Poincare4D.NativeRelativeCriticalSwap.IndexZeroFlowRay
