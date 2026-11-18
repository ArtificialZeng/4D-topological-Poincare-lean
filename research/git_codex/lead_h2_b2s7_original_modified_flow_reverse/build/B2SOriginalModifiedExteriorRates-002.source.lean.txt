import B2SOriginalModifiedFirstTimes

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeFlow

private theorem real_rate_bounds_on_Icc {g r : ℝ → ℝ} {s t a b : ℝ} (hst : s ≤ t)
    (hg : ∀ u, HasDerivAt g (r u) u) (hr : ∀ u ∈ Icc s t, r u ∈ Icc a b) :
    a*(t-s) ≤ g t-g s ∧ g t-g s ≤ b*(t-s) := by
  have hcont : ContinuousOn g (Icc s t) := fun u _ => (hg u).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ g (interior (Icc s t)) :=
    fun u _ => (hg u).differentiableAt.differentiableWithinAt
  have hlo : ∀ u ∈ interior (Icc s t), a ≤ deriv g u := by
    intro u hu
    rw [(hg u).deriv]
    exact (hr u (interior_subset hu)).1
  have hhi : ∀ u ∈ interior (Icc s t), deriv g u ≤ b := by
    intro u hu
    rw [(hg u).deriv]
    exact (hr u (interior_subset hu)).2
  exact ⟨(convex_Icc s t).mul_sub_le_image_sub_of_le_deriv hcont hd hlo s
      (left_mem_Icc.2 hst) t (right_mem_Icc.2 hst) hst,
    (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le hcont hd hhi s
      (left_mem_Icc.2 hst) t (right_mem_Icc.2 hst) hst⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {K O : Set (W U)} {L : W U → ℝ}

namespace OriginalSupportedAscentField

variable (A : OriginalSupportedAscentField C K O L)

omit [T2Space P] in
/-- Outside the original strip the exact old rate bounds remain valid. -/
theorem modified_off_strip_rate (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) {x : W U}
    (hx : S.f x ∉ Ioo C.a C.b) : dfV fiveModel S.f A.field x ∈ Icc (-1) 0 := by
  have h : x ∉ A.changeSupport := fun hx' => hx (hOs (A.support_in hx'))
  simp only [dfV,A.agreement x h]
  exact C.strip.rate x

omit [T2Space P] in
theorem modified_exact_height_of_unit_rate {γ : ℝ → W U}
    (hγ : IsMIntegralCurve γ (toNativeField A.field)) {s t : ℝ} (hst : s ≤ t)
    (hunit : ∀ u ∈ Icc s t, dfV fiveModel S.f A.field (γ u) = -1) :
    S.f (γ t) = S.f (γ s) - (t-s) := by
  have h := real_rate_bounds_on_Icc hst (A.modified_height_derivative hγ)
    (a := -1) (b := -1) (fun u hu => by rw [hunit u hu]; exact ⟨le_rfl,le_rfl⟩)
  linarith [h.1,h.2]

omit [T2Space P] in
/-- The forward lower and backward upper exterior estimates use one
identical pair of old unit collars and the old rate off the strip. -/
theorem modified_exterior_bounds
    (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) {w : ℝ}
    (hw : 0 < w)
    (hunit : ∀ x, S.f x ∈ Icc C.a (C.a+w) ∪ Icc (C.b-w) C.b →
      x ∉ A.changeSupport ∧ dfV fiveModel S.f A.field x = -1)
    {γ : ℝ → W U} (hγ : IsMIntegralCurve γ (toNativeField A.field)) :
    (∀ t : ℝ, 0 ≤ t → S.f (γ 0) ≤ C.a+w →
      S.f (γ t) ≤ S.f (γ 0) ∧ S.f (γ 0)-t ≤ S.f (γ t)) ∧
    (∀ t : ℝ, 0 ≤ t → C.b-w ≤ S.f (γ 0) →
      S.f (γ 0) ≤ S.f (γ (-t)) ∧ S.f (γ (-t)) ≤ S.f (γ 0)+t) := by
  constructor
  · intro t ht hx
    let f := fun u => S.f (γ u)
    have hfc : Continuous f := S.smooth.continuous.comp hγ.continuous
    have hd (u : ℝ) (hu : f u = C.a+w) : HasDerivAt f (-1) u := by
      have h := A.modified_height_derivative hγ u
      have hp : S.f (γ u) ∈ Icc C.a (C.a+w) := by
        change f u ∈ _
        rw [hu]
        exact ⟨by linarith,le_rfl⟩
      rwa [(hunit _ (Or.inl hp)).2] at h
    have hb := (signed_level_barrier hfc hd hx).1
    have hr (u : ℝ) (hu : u ∈ Icc 0 t) : dfV fiveModel S.f A.field (γ u) ∈ Icc (-1) 0 := by
      by_cases h : C.a ≤ f u
      · rw [(hunit _ (Or.inl ⟨h,hb u hu.1⟩)).2]
        exact ⟨le_rfl,by norm_num⟩
      · exact A.modified_off_strip_rate hOs (fun hz => h hz.1.le)
    have he := real_rate_bounds_on_Icc ht (A.modified_height_derivative hγ) hr
    constructor <;> linarith [he.1,he.2]
  · intro t ht hx
    let f : ℝ → ℝ := fun u => -S.f (γ (-u))
    have hfc : Continuous f := (S.smooth.continuous.comp (hγ.continuous.comp continuous_neg)).neg
    have hdf (u : ℝ) : HasDerivAt f (dfV fiveModel S.f A.field (γ (-u))) u := by
      have h := ((A.modified_height_derivative hγ (-u)).comp u (hasDerivAt_neg' (x:=u))).neg
      change HasDerivAt f (-(dfV fiveModel S.f A.field (γ (-u)) * (-1))) u at h
      simpa only [mul_neg_one,neg_neg] using h
    have hd (u : ℝ) (hu : f u = -(C.b-w)) : HasDerivAt f (-1) u := by
      have h := hdf u
      have hp : S.f (γ (-u)) ∈ Icc (C.b-w) C.b := by
        rw [show S.f (γ (-u)) = C.b-w from neg_injective hu]
        exact ⟨le_rfl,by linarith⟩
      rwa [(hunit _ (Or.inr hp)).2] at h
    have hz : f 0 ≤ -(C.b-w) := by simpa only [f,neg_zero] using neg_le_neg hx
    have hb := (signed_level_barrier hfc hd hz).1
    have hr (u : ℝ) (hu : u ∈ Icc 0 t) : dfV fiveModel S.f A.field (γ (-u)) ∈ Icc (-1) 0 := by
      by_cases h : S.f (γ (-u)) ≤ C.b
      · have hbelow : C.b-w ≤ S.f (γ (-u)) := neg_le_neg_iff.mp (hb u hu.1)
        rw [(hunit _ (Or.inr ⟨hbelow,h⟩)).2]
        exact ⟨le_rfl,by norm_num⟩
      · exact A.modified_off_strip_rate hOs (fun hz => h hz.2.le)
    have he := real_rate_bounds_on_Icc ht hdf hr
    change -(1 : ℝ)*(t-0) ≤ -S.f (γ (-t)) - (-S.f (γ (-0))) ∧
      -S.f (γ (-t)) - (-S.f (γ (-0))) ≤ 0*(t-0) at he
    rw [neg_zero] at he
    constructor <;> linarith [he.1,he.2]

end OriginalSupportedAscentField
end Poincare4D.B2S
