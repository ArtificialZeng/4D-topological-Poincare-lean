import CompactNormalReadingCore

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Classical

namespace Poincare4D.NormalTubeParallelTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [T2Space X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (hr : 0<r) (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (f : CellBoundary 3→X) (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)

include hr in
/-- Actual Sard selection on the genuine compact normal core of the original
map. The produced a is arbitrarily small and is a regular normal value at
EVERY point of the original open preimage domain, not just a chosen chart.
No regular-value/transverse/finite-intersection certificate is an input. -/
theorem exists_small_regular_normal_value {ε : ℝ} (hε : 0<ε) :
    ∃a : NormalBall r, ‖a.val‖<ε ∧
      ∀v : normalDomain O f hf, normalReading O T f hf v=a.val→
        Surjective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalReading O T f hf) v) := by
  let δ := r/2
  have hδ : 0<δ := half_pos hr
  have hδr : δ<r := half_lt_self hr
  let N := normalReading O T f hf
  let K := normalReadingCore O T f hf δ
  have hK : IsCompact K := normalReadingCore_compact O T f hf hδr
  let bad : Set E2 := N '' {v | v∈K ∧ ¬Surjective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) N v)}
  have hnull : volume bad=0 := (normalReading_smooth O T f hf).sard_of_isCompact hK volume
  have hae : ∀ᵐa ∂volume,a∉bad := (measure_eq_zero_iff_ae_notMem).mp hnull
  have hmin : 0<min ε δ := lt_min hε hδ
  obtain ⟨a,ha,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0:E2) hmin).ne' (ae_restrict_of_ae hae)
  have han : ‖a‖<min ε δ := by simpa only [mem_ball,dist_zero_right] using ha
  have har : ‖a‖<r := (han.trans_le (min_le_right _ _)).trans hδr
  refine ⟨⟨a,har⟩,han.trans_le (min_le_left _ _),?_⟩
  intro v hv
  by_contra hcrit
  apply hgood
  refine ⟨v,⟨?_,hcrit⟩,hv⟩
  change ‖normalReading O T f hf v‖≤δ
  rw [hv]
  exact (han.trans_le (min_le_right _ _)).le

end Poincare4D.NormalTubeParallelTransversality
