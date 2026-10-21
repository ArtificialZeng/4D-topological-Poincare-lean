import NativeRescaledStrip

/-!
# CL-NATIVE-RESCALED-STRIP CP1: the rescaled field on the two actual physical ends

Root dispatch `9f2eb6537`, CP1. Same actual `W = CappedCylinder (U : Set P)`, model `fiveModel`, arbitrary finite
`crit`, no `Boundaryless`.

The rescaled field is `D₂.V x = (1 + μ x (σ' (g x) − 1))⁻¹ • D.V x`. Its factor is `1` at every physical-end point:
- if the end point is in the band, then `μ = 0` there, by the band cutoff's actual boundary output
  `∀ x ∈ nativeModel.boundary W, g x ∈ Ioo a' b' → ∀ᶠ y in 𝓝 x, μ y = 0`;
- otherwise `g x` lies outside `[a₃, b₃]`, where `σ = id`, so `σ' (g x) = 1`.

The ends equal the boundary by `CappedBoundary.boundary_eq_ends`. Hence `D₂.V = D.V` on both ends, and the actual
native tangency `NativeFlow.TangentToEnds U (toNativeField D.V)`, the old `htan`, transfers to `D₂`. The chart-ball
images of `D₂` are those of `D`, so the interiority hypothesis `hint` transfers too.

* `rescaled_V_eq_on_ends`: pointwise physical-end equality, for any field of the rescaled form.
* `tangentToEnds_of_V_eq_on_ends`: transfer of native end tangency.
* `exists_native_rescaled_strip_ends`: the core strip of `NativeRescaledStrip`, together with physical-end equality,
  the transferred `htan` and the transferred `hint`.

Not done here: the new relative flow (Codex, via `exists_relative_gradient_flow` on the transferred `htan`), the time
change (DS179), and basins / good pairs (Codex).
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.RescaledStrip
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

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The rescaling factor is `1` at every point of the two actual physical ends. -/
theorem rescale_factor_eq_one_on_ends {μ : CappedCylinder (U:Set P) → ℝ} {σ : ℝ → ℝ}
    {a' b' a₃ b₃ : ℝ} (hσid : ∀ t, t ∉ Ioo a₃ b₃ → σ t = t) (h₃ : a' < a₃ ∧ b₃ < b')
    (hμend : ∀ x ∈ nativeModel.boundary (CappedCylinder (U:Set P)), g x ∈ Ioo a' b' →
      ∀ᶠ y in 𝓝 x, μ y = 0)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P))) :
    (1 + μ x * (deriv σ (g x) - 1))⁻¹ = 1 := by
  have hbdy : x ∈ nativeModel.boundary (CappedCylinder (U:Set P)) := by
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]; exact hx
  by_cases hgx : g x ∈ Ioo a' b'
  · have hμx : μ x = 0 := (hμend x hbdy hgx).self_of_nhds
    simp [hμx]
  · have hout := Rearrange.mem_outer_of_notMem h₃ hgx
    have hd : deriv σ (g x) = 1 := deriv_eq_one_of_notMem' hσid (by
      rcases hout with h | h
      · exact Or.inl h
      · exact Or.inr h)
    simp [hd]

omit [T2Space P] in
/-- **CP1: physical-end equality.** A field of the rescaled form equals the old field on both actual physical ends. -/
theorem rescaled_V_eq_on_ends {g₁ : CappedCylinder (U:Set P) → ℝ}
    {D : GradientLikeStrip fiveModel g a b crit} {D₂ : GradientLikeStrip fiveModel g₁ a b crit}
    {μ : CappedCylinder (U:Set P) → ℝ} {σ : ℝ → ℝ} {a' b' a₃ b₃ : ℝ}
    (hV : ∀ x, D₂.V x = (1 + μ x * (deriv σ (g x) - 1))⁻¹ • D.V x)
    (hσid : ∀ t, t ∉ Ioo a₃ b₃ → σ t = t) (h₃ : a' < a₃ ∧ b₃ < b')
    (hμend : ∀ x ∈ nativeModel.boundary (CappedCylinder (U:Set P)), g x ∈ Ioo a' b' →
      ∀ᶠ y in 𝓝 x, μ y = 0) :
    ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), D₂.V x = D.V x := by
  intro x hx
  rw [hV x, rescale_factor_eq_one_on_ends hσid h₃ hμend hx, one_smul]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- **Transfer of the actual native end tangency.** If two fields agree on both physical ends, the old `htan`
gives the new one. -/
theorem tangentToEnds_of_V_eq_on_ends {V V₂ : (x : CappedCylinder (U:Set P)) → TangentSpace fiveModel x}
    (hends : ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), V₂ x = V x)
    (htan : NativeFlow.TangentToEnds U (toNativeField V)) :
    NativeFlow.TangentToEnds U (toNativeField V₂) := by
  intro z hz
  have hz' : toNativeField V₂ z = toNativeField V z := by
    unfold toNativeField
    rw [hends z hz]
  rw [hz']
  exact htan z hz

omit [T2Space P] in
/-- **CP1 bundled: the actual native rescaled strip with physical-end equality.** This is the core strip of
`exists_native_rescaled_strip`, plus three things: `D₂.V = D.V` on both actual physical ends, the transferred
actual native end tangency, and the transferred chart-ball interiority. -/
theorem exists_native_rescaled_strip_ends (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {a' b' : ℝ} (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b)
    (D : GradientLikeStrip fiveModel g a b crit) (μ : CappedCylinder (U:Set P) → ℝ)
    (hμ : ContMDiffOn fiveModel 𝓘(ℝ, ℝ) ∞ μ (g ⁻¹' Ioo a' b')) (hμ01 : ∀ x, μ x ∈ Icc 0 1)
    (hμV : ∀ x ∈ g ⁻¹' Ioo a' b', (mfderiv fiveModel 𝓘(ℝ, ℝ) μ x) (D.V x) = 0)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ t, 0 < deriv σ t) {a₃ b₃ : ℝ}
    (hσid : ∀ t, t ∉ Ioo a₃ b₃ → σ t = t) (h₃ : a' < a₃ ∧ b₃ < b') (Rn rmn : ∀ p ∈ crit, ℝ)
    (hRn : ∀ p hp, 4 * (D.chart p hp).r₀ < Rn p hp ∧ Rn p hp ≤ (D.chart p hp).R)
    (hrmn : ∀ p hp, 2 * (D.chart p hp).r₀ < rmn p hp ∧ rmn p hp ≤ D.rm p hp ∧ rmn p hp ≤ Rn p hp)
    (hconst : ∀ p hp, ∀ y, morseNorm 5 y ≤ Rn p hp →
      μ ((D.chart p hp).χ y) * (σ (g ((D.chart p hp).χ y)) - g ((D.chart p hp).χ y)) =
        μ p * (σ (g p) - g p) ∧
      μ ((D.chart p hp).χ y) * (deriv σ (g ((D.chart p hp).χ y)) - 1) = 0)
    (hμend : ∀ x ∈ nativeModel.boundary (CappedCylinder (U:Set P)), g x ∈ Ioo a' b' →
      ∀ᶠ y in 𝓝 x, μ y = 0) :
    ∃ D₂ : GradientLikeStrip fiveModel (Rearrange.rearranged g μ σ) a b crit,
      (∀ p hp, (D₂.chart p hp).χ = (D.chart p hp).χ ∧ (D₂.chart p hp).k = (D.chart p hp).k ∧
        (D₂.chart p hp).r₀ = (D.chart p hp).r₀ ∧ (D₂.chart p hp).R' = (D.chart p hp).R' ∧
        (D₂.chart p hp).R = Rn p hp) ∧
      (∀ p hp, D₂.rm p hp = rmn p hp) ∧
      (∃ φ : CappedCylinder (U:Set P) → ℝ, Continuous φ ∧
        (∃ m M₀, 0 < m ∧ ∀ x, m ≤ φ x ∧ φ x ≤ M₀) ∧ (∀ x, D₂.V x = φ x • D.V x) ∧
        ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ φ ∧ ∀ x, φ x = (1 + μ x * (deriv σ (g x) - 1))⁻¹) ∧
      (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), D₂.V x = D.V x) ∧
      (NativeFlow.TangentToEnds U (toNativeField D.V) →
        NativeFlow.TangentToEnds U (toNativeField D₂.V)) ∧
      ((∀ p hp x, x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
          nativeModel.IsInteriorPoint x) →
        ∀ p hp x, x ∈ (D₂.chart p hp).χ '' Metric.ball 0 (D₂.chart p hp).R' →
          nativeModel.IsInteriorPoint x) := by
  obtain ⟨D₂, hch, hrm, φ, hφc, hφb, hV, hφs, hφeq⟩ := exists_native_rescaled_strip hg ha hab' hb D μ hμ
    hμ01 hμV σ hσ hσ' hσid h₃ Rn rmn hRn hrmn hconst
  have hends : ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), D₂.V x = D.V x :=
    rescaled_V_eq_on_ends (D := D) (D₂ := D₂) (fun x => by rw [hV x, hφeq x]) hσid h₃ hμend
  refine ⟨D₂, hch, hrm, ⟨φ, hφc, hφb, hV, hφs, hφeq⟩, hends,
    tangentToEnds_of_V_eq_on_ends hends, fun hint p hp x hx => hint p hp x ?_⟩
  rw [(hch p hp).1, (hch p hp).2.2.2.1] at hx
  exact hx

end Poincare4D.NativeRelativeCriticalSwap.RescaledStrip
