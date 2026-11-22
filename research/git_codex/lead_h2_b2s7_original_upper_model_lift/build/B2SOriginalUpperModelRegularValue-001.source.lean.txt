import B2SOriginalUpperModelSupplier

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C}

theorem OriginalUpperModelTube.lower_lt_cut (T : OriginalUpperModelTube X) :
    S.f C.p < T.cq := by
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hanti : Antitone (S.f ∘ X.gamma) := by
    intro a b hab
    change S.f (X.gamma b) ≤ S.f (X.gamma a)
    rw [← show b - a + a = b by ring, X.orbit]
    exact C.flow.f_flow_le hf _ (sub_nonneg.mpr hab)
  have ht : T.δ / 2 ∈ Ioo 0 T.δ := ⟨by linarith [T.time_pos], by linarith [T.time_pos]⟩
  have hle : S.f C.p ≤ S.f (X.gamma (T.δ / 2 + T.τ)) :=
    le_of_tendsto (hf.continuous.continuousAt.tendsto.comp X.lower_limit)
      ((eventually_ge_atTop (T.δ / 2 + T.τ)).mono fun _ ha => hanti ha)
  exact hle.trans_lt (T.orbit (T.δ / 2) ht).1.1.1

theorem OriginalUpperModelTube.cut_regular (T : OriginalUpperModelTube X)
    {x : W U} (hx : S.f x = T.cq) : ¬ IsCriticalPointAt nativeModel S.f x := by
  intro h
  rcases (X.critical_exact x (hx.symm ▸ T.cut_mem)).mp h with hp | hq
  · exact (ne_of_lt T.lower_lt_cut) (hp ▸ hx)
  · exact (ne_of_gt T.cut_lt) (hq ▸ hx)

theorem exists_originalUpperModelTube_regular [T2Space P] (X : OneCrossing C) :
    ∃ T : OriginalUpperModelTube X, S.f C.p < T.cq ∧
      ∀ x : W U, S.f x = T.cq → ¬ IsCriticalPointAt nativeModel S.f x := by
  obtain ⟨T⟩ := exists_originalUpperModelTube X
  exact ⟨T, T.lower_lt_cut, fun _ hx => T.cut_regular hx⟩

end Poincare4D.B2S
