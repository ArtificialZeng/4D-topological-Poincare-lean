import SmallNormalRegularValues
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
  {iota : Type} [Fintype iota]
  (f : iota → CellBoundary 3 → X)
  (hf : ∀ i, ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (f i))

include hr in
/-- Finite-union Sard selection for a genuinely finite ORIGINAL family of
attaching maps in the SAME old tube. Every bad normal value is the image of
the actual compact normal-reading core of one original map; the finite union
of these null sets is null, so ONE arbitrarily small actual normal ball point
is regular for ALL maps simultaneously. No separate per-map witness is
combined and no regular-value/finite/transversality certificate is an input.
The indexing type may be empty. -/
theorem exists_small_common_regular_normal_value {ε : ℝ} (hε : 0<ε) :
    ∃a : NormalBall r, ‖a.val‖<ε ∧
      ∀ i (v : normalDomain O (f i) (hf i)),
        normalReading O T (f i) (hf i) v=a.val→
        Surjective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2)
          (normalReading O T (f i) (hf i)) v) := by
  let δ := r/2
  have hδ : 0<δ := half_pos hr
  have hδr : δ<r := half_lt_self hr
  let bad : iota → Set E2 := fun i =>
    (normalReading O T (f i) (hf i)) ''
      {v | v∈normalReadingCore O T (f i) (hf i) δ ∧
        ¬Surjective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2)
          (normalReading O T (f i) (hf i)) v)}
  have hbad : ∀ i, volume (bad i)=0 := by
    intro i
    exact (normalReading_smooth O T (f i) (hf i)).sard_of_isCompact
      (normalReadingCore_compact O T (f i) (hf i) hδr) volume
  have hunion : volume (⋃ i, bad i)=0 := by
    rw [measure_iUnion_null_iff]
    exact hbad
  have hae : ∀ᵐa ∂volume,a∉⋃ i, bad i :=
    (measure_eq_zero_iff_ae_notMem).mp hunion
  have hmin : 0<min ε δ := lt_min hε hδ
  obtain ⟨a,ha,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0:E2) hmin).ne' (ae_restrict_of_ae hae)
  have han : ‖a‖<min ε δ := by simpa only [mem_ball,dist_zero_right] using ha
  have har : ‖a‖<r := (han.trans_le (min_le_right _ _)).trans hδr
  refine ⟨⟨a,har⟩,han.trans_le (min_le_left _ _),?_⟩
  intro i v hv
  by_contra hcrit
  have hmem : a∈bad i := by
    refine ⟨v,⟨?_,hcrit⟩,hv⟩
    change ‖normalReading O T (f i) (hf i) v‖≤δ
    rw [hv]
    exact (han.trans_le (min_le_right _ _)).le
  exact hgood (mem_iUnion.mpr ⟨i,hmem⟩)

end Poincare4D.NormalTubeParallelTransversality
