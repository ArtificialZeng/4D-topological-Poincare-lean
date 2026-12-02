import B2SOriginalModifiedExteriorRates
import NativeCancelTimeCalculus

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeFlow NativeCancelTimeCalculus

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

/-- The existing native cancellation-time interface for the very same
whole-carrier field and flow. Its single collar width works in both
directions, including the exterior old-rate bounds. -/
theorem exists_native_transit_on_original_modified_flow
    (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) (hnr : OriginalNoReturn C K O)
    (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L)
    (hKcrit : ∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ K)
    {Φ : W U → ℝ → W U} (h0 : ∀ x, Φ x 0 = x)
    (hγ : ∀ x, IsMIntegralCurve (Φ x) (toNativeField A.field))
    (hadd : ∀ x s t, Φ x (t+s) = Φ (Φ x s) t)
    (hΦ : ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ (fun z : ℝ × W U => Φ z.2 z.1)) :
    ∃ (c : SourceData fiveModel S.f C.a C.b) (T : Transit c),
      T.cancellationField = A.field ∧ ∀ x t, T.cancellationFlow t x = Φ x t := by
  obtain ⟨w,hw,hw2,hunit⟩ := A.modified_unit_height_collars hOs
  have hab : C.a < C.b := C.window.2.1.trans (C.window.2.2.1.trans C.window.2.2.2.1)
  have hreg (x : W U) (hx : S.f x = C.a ∨ S.f x = C.b) :
      ¬ IsCriticalPointAt fiveModel S.f x := by
    have hmem : S.f x ∈ Icc C.a (C.a+w) ∪ Icc (C.b-w) C.b := by
      rcases hx with h | h
      · rw [h]
        exact Or.inl ⟨le_rfl,by linarith⟩
      · rw [h]
        exact Or.inr ⟨by linarith,le_rfl⟩
    have hu := (hunit x hmem).2
    intro hcrit
    change mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x = 0 at hcrit
    simp [dfV,hcrit] at hu
  let c : SourceData fiveModel S.f C.a C.b :=
    ⟨original_height_smooth_five S,hab,originalBand_compact C,hreg,w,hw,hw2⟩
  let Ψ : Flow ℝ (W U) := {
    toFun := fun t x => Φ x t
    cont' := hΦ.continuous
    map_add' := fun t s x => hadd x s t
    map_zero' := h0 }
  have hfΦ := jointFlow_smooth_five_of_native Φ hΦ
  obtain ⟨B,_,hfirst⟩ := A.modified_bidirectional_times hK hO hOK hOs hnr hL hKcrit h0 hγ
  refine ⟨c,{
    cancellationField := A.field
    cancellationFlow := Ψ
    isMIntegralCurve_cancellationFlow := fun x => integralCurve_five_of_native A.field (Φ x) (hγ x)
    smoothTime := fun t => (original_height_smooth_five S).comp
      (hfΦ.comp (contMDiff_const.prodMk contMDiff_id))
    f_cancellationFlow_le_b' := ?_
    f_cancellationFlow_neg_ge_a' := ?_
    lower_bounds := ?_
    upper_bounds := ?_
    f_cancellationFlow_lower_collar := ?_
    f_cancellationFlow_upper_collar := ?_
    f_cancellationFlow_lt_of_le_a' := ?_
    b'_lt_f_cancellationFlow_of_le := ?_
    reaches_bottom := ?_
    reaches_top := ?_ },rfl,fun _ _ => rfl⟩
  · intro x hx t ht
    exact (A.modified_strict_forward_below_level hOs (hγ x) (Or.inr rfl)
      (by rw [h0]; exact hx)).1 t ht
  · intro x hx t ht
    exact (A.modified_strict_backward_above_level hOs (hγ x) (Or.inl rfl)
      (by rw [h0]; exact hx)).1 t ht
  · intro x hx t ht
    have h := (A.modified_exterior_bounds hOs hw hunit (hγ x)).1 t ht
      (by rw [h0]; exact hx.le)
    rwa [h0] at h
  · intro x hx t ht
    have h := (A.modified_exterior_bounds hOs hw hunit (hγ x)).2 t ht
      (by rw [h0]; exact hx.le)
    rwa [h0] at h
  · intro x t ht hp
    have h := A.modified_exact_height_of_unit_rate (hγ x) ht
      (fun u hu => (hunit _ (Or.inl ⟨(hp u hu).1,(hp u hu).2.le⟩)).2)
    rwa [h0,sub_zero] at h
  · intro x t ht hp
    have h := A.modified_exact_height_of_unit_rate (hγ x) ht
      (fun u hu => (hunit _ (Or.inr ⟨(hp u hu).1.le,(hp u hu).2⟩)).2)
    rwa [h0,sub_zero] at h
  · intro x t₀ t hx ht
    let γ := fun v => Φ x (v+t₀)
    have hγ' : IsMIntegralCurve γ (toNativeField A.field) := (hγ x).comp_add t₀
    have hx' : S.f (γ 0) ≤ C.a := by simpa only [γ,zero_add] using hx
    have h := (A.modified_strict_forward_below_level hOs hγ' (Or.inl rfl) hx').2
      (t-t₀) (sub_pos.2 ht)
    simpa only [γ,sub_add_cancel] using h
  · intro x t₀ t hx ht
    let γ := fun v => Φ x (v+t₀)
    have hγ' : IsMIntegralCurve γ (toNativeField A.field) := (hγ x).comp_add t₀
    have hx' : C.b ≤ S.f (γ 0) := by simpa only [γ,zero_add] using hx
    have h := (A.modified_strict_backward_above_level hOs hγ' (Or.inr rfl) hx').2
      (t₀-t) (sub_pos.2 ht)
    simpa only [γ,show -(t₀-t)+t₀=t by ring] using h
  · intro x hx
    obtain ⟨l,_,_,_,hl,_,_⟩ := hfirst x hx
    exact ⟨l,hl.1,hl.2.1,hl.2.2⟩
  · intro x hx
    obtain ⟨_,_,u,_,_,hu,_⟩ := hfirst x hx
    exact ⟨u,hu.1,hu.2.1,hu.2.2⟩

end OriginalSupportedAscentField
end Poincare4D.B2S
