/- Provenance: DS179 positive-time-change construction, generalized
to independent new numerical window and finite chart index set, with explicit
scalar-map application repairs. The
integral/uniqueness argument uses neither old nor new chart-index equality. -/
import NativeLocalRateFlowTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateTimeChange
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CountableMorseSupplier
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- **Actual positive bounded time change.** For two genuine relative
gradient flows whose fields differ by a positive bounded continuous factor,
the new flow is the old flow reparametrized by a strictly monotone continuous
bijection of the real line.  The orbit integral is the reciprocal of the
scaling factor along the old trajectory; its inverse is the reparametrization.
The final global uniqueness is the `nativeModel` one, not a boundaryless
reinterpretation: `fiveModel.Boundaryless` is false. -/
theorem exists_native_reparam
    {g₁ : CappedCylinder (U:Set P)→ℝ}
    {D : GradientLikeStrip fiveModel g a b crit}
    {a' b' : ℝ} {crit' : Finset (CappedCylinder (U:Set P))}
    {D₁ : GradientLikeStrip fiveModel g₁ a' b' crit'}
    (F : RelativeGradientFlow D) (F₁ : RelativeGradientFlow D₁)
    {φ : CappedCylinder (U:Set P)→ℝ} (hφ : Continuous φ) {m M₀ : ℝ}
    (hm : 0 < m) (hb : ∀ x, m ≤ φ x ∧ φ x ≤ M₀)
    (hV : ∀ x, D₁.V x = φ x • D.V x) (x : CappedCylinder (U:Set P)) :
    ∃ τ : ℝ→ℝ, StrictMono τ ∧ τ 0 = 0 ∧ Function.Surjective τ ∧
      ∀ t, F₁.flow t x = F.flow (τ t) x := by
  set γ : ℝ → CappedCylinder (U:Set P) := fun t => F.flow t x with hγdef
  have hγ : IsMIntegralCurve γ D.V := F.integral x
  have hγn : IsMIntegralCurve γ (toNativeField D.V) := F.native_integral x
  have hγc : Continuous γ := hγ.continuous
  have hφpos : ∀ y, 0 < φ y := fun y => hm.trans_le (hb y).1
  have hM₀ : 0 < M₀ := hm.trans_le ((hb x).1.trans (hb x).2)
  set ψ : ℝ → ℝ := fun u => (φ (γ u))⁻¹ with hψdef
  have hψc : Continuous ψ := (hφ.comp hγc).inv₀ fun u => (hφpos _).ne'
  have hψpos : ∀ u, 0 < ψ u := fun u => inv_pos.2 (hφpos _)
  have hψlow : ∀ u, M₀⁻¹ ≤ ψ u := fun u => inv_anti₀ (hφpos _) (hb _).2
  set θ : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, ψ v with hθdef
  have hθ : ∀ u, HasDerivAt θ (ψ u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable _ _)
      (hψc.stronglyMeasurableAtFilter _ _) hψc.continuousAt
  have hθ0 : θ 0 = 0 := by simp [hθdef]
  have hθmono : StrictMono θ := strictMono_of_deriv_pos fun u => by
    rw [(hθ u).deriv]; exact hψpos u
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun u => (hθ u).continuousAt
  have hθdiff : Differentiable ℝ θ := fun u => (hθ u).differentiableAt
  have hlow : ∀ u v, u ≤ v → M₀⁻¹ * (v - u) ≤ θ v - θ u := fun u v huv =>
    Convex.mul_sub_le_image_sub_of_le_deriv convex_univ hθc.continuousOn
      hθdiff.differentiableOn (fun w _ => by rw [(hθ w).deriv]; exact hψlow w) u (mem_univ _)
      v (mem_univ _) huv
  have hM₀inv : 0 < M₀⁻¹ := inv_pos.2 hM₀
  have htop : Tendsto θ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hM₀inv)
    filter_upwards [eventually_ge_atTop 0] with u hu
    have := hlow 0 u hu
    rw [hθ0] at this
    simpa using this
  have hbot : Tendsto θ atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hM₀inv)
    filter_upwards [eventually_le_atBot 0] with u hu
    have := hlow u 0 hu
    rw [hθ0] at this
    simp only [id]
    linarith
  have hsurj : Function.Surjective θ := hθc.surjective htop hbot
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective θ hθmono hsurj with he
  have he_apply : ∀ u, e u = θ u := fun u => rfl
  set σ : ℝ → ℝ := fun s => e.symm s with hσdef
  have hσθ : ∀ s, θ (σ s) = s := fun s => by
    rw [← he_apply]; exact e.apply_symm_apply s
  have hσ0 : σ 0 = 0 := hθmono.injective (by rw [hσθ 0, hθ0])
  have hσmono : StrictMono σ := e.symm.strictMono
  have hσsurj : Function.Surjective σ := e.symm.surjective
  have hσc : Continuous σ := e.symm.continuous
  have hσderiv : ∀ s, HasDerivAt σ (φ (γ (σ s))) s := by
    intro s
    have h := HasDerivAt.of_local_left_inverse hσc.continuousAt (hθ (σ s)) (hψpos _).ne'
      (Eventually.of_forall hσθ)
    simpa [hψdef] using h
  set δ : ℝ → CappedCylinder (U:Set P) := fun s => γ (σ s) with hδdef
  have hδ : IsMIntegralCurve δ D₁.V := by
    intro s
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) fiveModel γ (σ s)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (D.V (γ (σ s)))) := hγ (σ s)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (φ (γ (σ s)))) :=
      (hasDerivAt_iff_hasFDerivAt.1 (hσderiv s)).hasMFDerivAt
    have h3 := h1.comp s h2
    have heq : ((1 : ℝ →L[ℝ] ℝ).smulRight (D.V (γ (σ s)))).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (φ (γ (σ s)))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (D₁.V (δ s)) := by
      apply ContinuousLinearMap.ext
      intro r
      change (r*φ (γ (σ s))) • D.V (γ (σ s))=r • D₁.V (δ s)
      rw [hV]
      change (r*φ (γ (σ s))) • D.V (γ (σ s))=r • (φ (γ (σ s)) • D.V (γ (σ s)))
      rw [smul_smul]
    rw [← heq]
    exact h3
  have hδnative : IsMIntegralCurve δ (toNativeField D₁.V) := by
    intro s
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) nativeModel γ (σ s)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (toNativeField D.V (γ (σ s)))) := hγn (σ s)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (φ (γ (σ s)))) :=
      (hasDerivAt_iff_hasFDerivAt.1 (hσderiv s)).hasMFDerivAt
    have h3 := h1.comp s h2
    have hVn : toNativeField D₁.V (δ s) =
        φ (δ s) • toNativeField D.V (δ s) := by
      simp only [hδdef, toNativeField, hV, map_smul]
    have heq : ((1 : ℝ →L[ℝ] ℝ).smulRight (toNativeField D.V (γ (σ s)))).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (φ (γ (σ s)))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (toNativeField D₁.V (δ s)) := by
      apply ContinuousLinearMap.ext
      intro r
      change (r*φ (γ (σ s))) • toNativeField D.V (γ (σ s))=r • toNativeField D₁.V (δ s)
      rw [hVn]
      change (r*φ (γ (σ s))) • toNativeField D.V (γ (σ s))=
        r • (φ (γ (σ s)) • toNativeField D.V (γ (σ s)))
      rw [smul_smul]
    rw [← heq]
    exact h3
  have hflow : (fun s => F₁.flow s x) = δ :=
    NativeFlow.integralCurve_eq (I := nativeModel)
      ((toNativeField_smooth D₁.V D₁.smooth).of_le (by simp : (1:ℕ∞ω)≤∞))
      (F₁.native_integral x) hδnative (t₀ := 0) (by
        change F₁.flow 0 x = F.flow (σ 0) x
        rw [hσ0, F₁.initial, F.initial])
  exact ⟨σ, hσmono, hσ0, hσsurj, fun s => congrFun hflow s⟩

/-- Forward hitting is equivalent under an actual positive bounded time
change.  The two trajectories are the same physical orbit, traversed in the
same direction, so the sets hit at nonnegative times agree. -/
theorem exists_native_nonneg_flow_mem_iff
    {g₁ : CappedCylinder (U:Set P)→ℝ}
    {D : GradientLikeStrip fiveModel g a b crit}
    {a' b' : ℝ} {crit' : Finset (CappedCylinder (U:Set P))}
    {D₁ : GradientLikeStrip fiveModel g₁ a' b' crit'}
    (F : RelativeGradientFlow D) (F₁ : RelativeGradientFlow D₁)
    {φ : CappedCylinder (U:Set P)→ℝ} (hφ : Continuous φ) {m M₀ : ℝ}
    (hm : 0 < m) (hb : ∀ x, m ≤ φ x ∧ φ x ≤ M₀)
    (hV : ∀ x, D₁.V x = φ x • D.V x) (x : CappedCylinder (U:Set P))
    (S : Set (CappedCylinder (U:Set P))) :
    (∃ t, 0 ≤ t ∧ F₁.flow t x ∈ S) ↔ ∃ t, 0 ≤ t ∧ F.flow t x ∈ S := by
  obtain ⟨σ, hσmono, hσ0, hσsurj, hflow⟩ := exists_native_reparam F F₁ hφ hm hb hV x
  constructor
  · rintro ⟨t, ht, hmem⟩
    refine ⟨σ t, ?_, by rwa [hflow] at hmem⟩
    rw [← hσ0]; exact hσmono.monotone ht
  · rintro ⟨t, ht, hmem⟩
    obtain ⟨s, rfl⟩ := hσsurj t
    refine ⟨s, ?_, by rwa [hflow]⟩
    rw [← hσ0] at ht
    exact hσmono.le_iff_le.1 ht

/-- Unrestricted hitting is equivalent under an actual positive bounded time
change. -/
theorem exists_native_flow_mem_iff
    {g₁ : CappedCylinder (U:Set P)→ℝ}
    {D : GradientLikeStrip fiveModel g a b crit}
    {a' b' : ℝ} {crit' : Finset (CappedCylinder (U:Set P))}
    {D₁ : GradientLikeStrip fiveModel g₁ a' b' crit'}
    (F : RelativeGradientFlow D) (F₁ : RelativeGradientFlow D₁)
    {φ : CappedCylinder (U:Set P)→ℝ} (hφ : Continuous φ) {m M₀ : ℝ}
    (hm : 0 < m) (hb : ∀ x, m ≤ φ x ∧ φ x ≤ M₀)
    (hV : ∀ x, D₁.V x = φ x • D.V x) (x : CappedCylinder (U:Set P))
    (S : Set (CappedCylinder (U:Set P))) :
    (∃ t, F₁.flow t x ∈ S) ↔ ∃ t, F.flow t x ∈ S := by
  obtain ⟨σ, -, -, hσsurj, hflow⟩ := exists_native_reparam F F₁ hφ hm hb hV x
  constructor
  · rintro ⟨t, hmem⟩
    exact ⟨σ t, by rwa [hflow] at hmem⟩
  · rintro ⟨t, hmem⟩
    obtain ⟨s, rfl⟩ := hσsurj t
    exact ⟨s, by rwa [hflow]⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateTimeChange
