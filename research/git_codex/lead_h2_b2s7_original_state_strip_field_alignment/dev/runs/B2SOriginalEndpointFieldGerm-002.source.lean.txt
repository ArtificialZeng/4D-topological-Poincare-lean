import B2SOriginalAlignmentRates

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C}

namespace OriginalStripAlignment

/-- An alignment of the original crossing retains the literal strip model
on a Euclidean neighborhood of zero in each of its two actual endpoint
charts. Both endpoint cases use the same aligned field. -/
theorem endpoint_model_neighborhood {ℓ : ℝ} {Q : OriginalSweptRoom X ℓ}
    (F : OriginalStripAlignment Q (closure (range X.gamma)))
    (p : W U) (hp : p ∈ ({C.p,C.q} : Finset (W U))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ C.strip.rm p hp ∧
      ∀ y : Fin 5 → ℝ, morseNorm 5 y < δ →
        mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (C.strip.chart p hp).χ.symm
          ((C.strip.chart p hp).χ y) (F.alignedField ((C.strip.chart p hp).χ y)) =
          ModelField.modelField (C.strip.chart p hp).k (C.strip.chart p hp).r₀ y := by
  let d := C.strip.chart p hp
  have hΓ : p ∈ closure (range X.gamma) := by
    rw [crossing_closure_range X]
    exact Or.inr (by simpa only [Finset.mem_insert,Finset.mem_singleton,mem_insert_iff,
      mem_singleton_iff] using hp)
  have h0 : d.χ (0 : Fin 5 → ℝ) ∈ F.plateau := by
    rw [d.hχ0]
    exact F.inner_in hΓ
  have hc : ContinuousAt d.χ (0 : Fin 5 → ℝ) :=
    ((d.hχ.contMDiffAt (Metric.isOpen_ball.mem_nhds d.zero_mem_ball))).continuousAt
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (F.plateau_open.mem_nhds h0))
  refine ⟨min ε (C.strip.rm p hp), lt_min hε (C.strip.rm_pos p hp), min_le_right _ _, ?_⟩
  intro y hy
  exact F.endpoint_model hp y (hy.trans_le (min_le_right _ _))
    (he (mem_ball_of_morseNorm_lt (hy.trans_le (min_le_left _ _))))

end OriginalStripAlignment

end Poincare4D.B2S
