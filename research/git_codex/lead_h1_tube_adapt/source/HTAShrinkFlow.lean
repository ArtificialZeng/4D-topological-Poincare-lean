import HA4Tube

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The globally regular flow supplied by the T1 hypothesis. -/
structure HTAFlow (R : (w : W U) → TangentSpace nativeModel w) where
  map : W U → ℝ → W U
  zero : ∀ w, map w 0 = w
  curve : ∀ w, IsMIntegralCurve (map w) R
  group : ∀ w s t, map w (t + s) = map (map w s) t
  strata : ∀ w t (e : Side), map w t ∈ sideSet U e ↔ w ∈ sideSet U e
  support : ∀ w t, map w t ∈ tsupport R ↔ w ∈ tsupport R
  stationary : ∀ w, w ∉ tsupport R → ∀ t, map w t = w
  smooth : ContMDiff (𝓘(ℝ).prod nativeModel) nativeModel ∞
    (fun q : ℝ × W U => map q.2 q.1)

theorem hta_flow_exists (h : ha_flowRegularityTarget U)
    {R : (w : W U) → TangentSpace nativeModel w}
    (hs : ContMDiff nativeModel nativeModel.tangent ∞
      (fun w => (⟨w, R w⟩ : TangentBundle nativeModel (W U))))
    (ht : NativeFlow.TangentToEnds U R) (hc : IsCompact (tsupport R)) :
    Nonempty (HTAFlow R) := by
  obtain ⟨F, h0, hcurve, hgroup, hstrata, hsupport, hstationary, hsmooth⟩ := h R hs ht hc
  exact ⟨⟨F, h0, hcurve, hgroup, hstrata, hsupport, hstationary, hsmooth⟩⟩

variable {R : (w : W U) → TangentSpace nativeModel w} (F : HTAFlow R)

theorem HTAFlow.cancel (w : W U) (s : ℝ) : F.map (F.map w s) (-s) = w := by
  rw [← F.group, neg_add_cancel, F.zero]

theorem HTAFlow.fixed_smooth (s : ℝ) :
    ContMDiff nativeModel nativeModel ∞ (fun w => F.map w s) :=
  F.smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- Fixed-time flow with the negative-time inverse. -/
def HTAFlow.homeomorph (s : ℝ) : W U ≃ₜ W U where
  toFun := fun w => F.map w s
  invFun := fun w => F.map w (-s)
  left_inv := fun w => F.cancel w s
  right_inv := fun w => by simpa only [neg_neg] using F.cancel w (-s)
  continuous_toFun := (F.fixed_smooth s).continuous
  continuous_invFun := (F.fixed_smooth (-s)).continuous

theorem HTAFlow.interior (w : W U) (s : ℝ) :
    F.map w s ∈ interiorStratum U ↔ w ∈ interiorStratum U := by
  change F.map w s ∉ sideSet U .bottom ∪ sideSet U .top ↔
    w ∉ sideSet U .bottom ∪ sideSet U .top
  simp only [mem_union, F.strata]

/-- A supported flow preserves any set containing its support. -/
theorem HTAFlow.in_set {G : Set (W U)} (hG : tsupport R ⊆ G)
    {w : W U} (hw : w ∈ G) (s : ℝ) : F.map w s ∈ G := by
  by_cases hs : w ∈ tsupport R
  · exact hG ((F.support w s).mpr hs)
  · rw [F.stationary w hs s]
    exact hw

end Poincare4D.H1.Handle
