import B2SOriginalModifiedReverseCapture

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeFlow

/-- The nonnegative first time at the lower level on an actual trajectory. -/
def OriginalFirstLowerTime (g : ℝ → ℝ) (a t : ℝ) : Prop :=
  0 ≤ t ∧ g t = a ∧ ∀ u ∈ Ico 0 t, a < g u

/-- The nonnegative reverse duration to the upper level on the same trajectory. -/
def OriginalFirstUpperTime (g : ℝ → ℝ) (b t : ℝ) : Prop :=
  0 ≤ t ∧ g (-t) = b ∧ ∀ u ∈ Ico 0 t, g (-u) < b

theorem OriginalFirstLowerTime.unique {g : ℝ → ℝ} {a t t' : ℝ}
    (h : OriginalFirstLowerTime g a t) (h' : OriginalFirstLowerTime g a t') : t = t' := by
  rcases lt_trichotomy t t' with ht | ht | ht
  · exact False.elim ((h'.2.2 t ⟨h.1,ht⟩).ne' h.2.1)
  · exact ht
  · exact False.elim ((h.2.2 t' ⟨h'.1,ht⟩).ne' h'.2.1)

theorem OriginalFirstUpperTime.unique {g : ℝ → ℝ} {b t t' : ℝ}
    (h : OriginalFirstUpperTime g b t) (h' : OriginalFirstUpperTime g b t') : t = t' := by
  rcases lt_trichotomy t t' with ht | ht | ht
  · exact False.elim ((h'.2.2 t ⟨h.1,ht⟩).ne h.2.1)
  · exact ht
  · exact False.elim ((h.2.2 t' ⟨h'.1,ht⟩).ne h'.2.1)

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
/-- Move the origin along the same actual trajectory between its two first
hits. The durations translate by the signed displacement, preserving their
sum and the original lower and upper marks. -/
theorem modified_first_times_translate (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b)
    {Φ : W U → ℝ → W U} (hγ : ∀ x, IsMIntegralCurve (Φ x) (toNativeField A.field))
    (hadd : ∀ x s t, Φ x (t+s) = Φ (Φ x s) t)
    {x : W U} (hx : S.f (Φ x 0) ∈ Icc C.a C.b) {l u s : ℝ}
    (hl : OriginalFirstLowerTime (S.f ∘ Φ x) C.a l)
    (hu : OriginalFirstUpperTime (S.f ∘ Φ x) C.b u)
    (hs : s ∈ Icc (-u) l) :
    OriginalFirstLowerTime (S.f ∘ Φ (Φ x s)) C.a (l-s) ∧
    OriginalFirstUpperTime (S.f ∘ Φ (Φ x s)) C.b (u+s) := by
  have hback := (A.modified_strict_backward_above_level hOs (hγ x) (Or.inl rfl) hx.1).2
  have hfor := (A.modified_strict_forward_below_level hOs (hγ x) (Or.inr rfl) hx.2).2
  constructor
  · refine ⟨sub_nonneg.2 hs.2,?_,?_⟩
    · rw [Function.comp_apply,← hadd,sub_add_cancel]
      exact hl.2.1
    · intro t ht
      rw [Function.comp_apply,← hadd]
      by_cases h : 0 ≤ t+s
      · exact hl.2.2 (t+s) ⟨h,by linarith [ht.2]⟩
      · have hn := hback (-(t+s)) (neg_pos.mpr (lt_of_not_ge h))
        rwa [neg_neg] at hn
  · refine ⟨by linarith [hs.1],?_,?_⟩
    · rw [Function.comp_apply,← hadd,show -(u+s)+s = -u by ring]
      exact hu.2.1
    · intro t ht
      rw [Function.comp_apply,← hadd]
      by_cases h : 0 < -t+s
      · exact hfor _ h
      · have hn : -(-t+s) ∈ Ico 0 u :=
          ⟨neg_nonneg.mpr (le_of_not_gt h),by linarith [ht.2]⟩
        have hv := hu.2.2 (-(-t+s)) hn
        simpa only [Function.comp_apply,neg_neg] using hv

/-- Read both finite first durations from a single existing whole flow.
Its physical ends are the original ends in both signed directions. -/
theorem modified_bidirectional_times
    (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) (hnr : OriginalNoReturn C K O)
    (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L)
    (hKcrit : ∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ K)
    {Φ : W U → ℝ → W U} (h0 : ∀ x, Φ x 0 = x)
    (hγ : ∀ x, IsMIntegralCurve (Φ x) (toNativeField A.field)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, S.f x ∈ Icc C.a C.b →
      ∃ l ∈ Icc 0 B, ∃ u ∈ Icc 0 B,
        OriginalFirstLowerTime (S.f ∘ Φ x) C.a l ∧
        OriginalFirstUpperTime (S.f ∘ Φ x) C.b u ∧
        ∀ t ∈ Icc (-u) l, S.f (Φ x t) ∈ Icc C.a C.b := by
  obtain ⟨B₀,hB₀,hLower⟩ := A.modified_first_lower_bounded hK hO hOK hOs hnr hL hKcrit
  obtain ⟨B₁,hB₁,hUpper⟩ := A.modified_first_upper_bounded hK hO hOK hOs hnr hL hKcrit
  refine ⟨max B₀ B₁,hB₀.trans_le (le_max_left _ _),?_⟩
  intro x hx
  have hstart : S.f (Φ x 0) ∈ Icc C.a C.b := by rwa [h0]
  obtain ⟨l,hl,hlEq,hlStay,hlFirst⟩ := hLower (hγ x) hstart
  obtain ⟨u,hu,huEq,huStay,huFirst⟩ := hUpper (hγ x) hstart
  refine ⟨l,⟨hl.1,hl.2.trans (le_max_left _ _)⟩,
    u,⟨hu.1,hu.2.trans (le_max_right _ _)⟩,⟨hl.1,hlEq,hlFirst⟩,⟨hu.1,huEq,huFirst⟩,?_⟩
  intro t ht
  by_cases h : 0 ≤ t
  · exact hlStay t ⟨h,ht.2⟩
  · have hn := huStay (-t) ⟨neg_nonneg.mpr (le_of_not_ge h),neg_le.1 ht.1⟩
    rwa [neg_neg] at hn

end OriginalSupportedAscentField
end Poincare4D.B2S
