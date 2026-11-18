import B2SAtlasLocalCharts

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.B2S.AtlasBridge
open ManifoldRelativeImmersion (JFour)

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L] [IsManifold I4 ∞ L]

/-- The alternate atlas. The original topological space is kept throughout. -/
@[instance_reducible] def halfSpaceCharted : ChartedSpace H4 L where
  atlas := range halfChart
  chartAt := halfChart
  mem_chart_source := center_mem_positiveChart
  chart_mem_atlas := fun x => mem_range_self x

theorem chartAt_eq (x : L) :
    letI : ChartedSpace H4 L := halfSpaceCharted
    chartAt H4 x = halfChart x := rfl

/-- Exact source of the transition in real coordinates, including the model range. -/
theorem transition_source (x y : L) :
    JFour.symm ⁻¹' ((halfChart x).symm.trans (halfChart y)).source ∩ range JFour =
      ((positiveChart x).symm.trans (positiveChart y)).source := by
  ext z
  change (((JFour.symm z).val ∈ (positiveChart x).target ∧
    (positiveChart x).symm (JFour.symm z).val ∈ (positiveChart y).source) ∧ z ∈ range JFour) ↔
    (z ∈ (positiveChart x).target ∧ (positiveChart x).symm z ∈ (positiveChart y).source)
  constructor
  · rintro ⟨hz, hrange⟩
    rwa [show (JFour.symm z).val = z from JFour.right_inv hrange] at hz
  · intro hz
    have hrange := positiveChart_target_range x hz.1
    refine ⟨?_, hrange⟩
    rwa [show (JFour.symm z).val = z from JFour.right_inv hrange]

theorem transition_read (x y : L) :
    EqOn (JFour ∘ ((halfChart x).symm.trans (halfChart y)) ∘ JFour.symm)
      ((positiveChart x).symm.trans (positiveChart y))
      (((positiveChart x).symm.trans (positiveChart y)).source) := by
  intro z hz
  have hx : z ∈ (positiveChart x).target := hz.1
  have hy : (positiveChart x).symm z ∈ (positiveChart y).source := hz.2
  change JFour (halfChart y ((positiveChart x).symm (JFour.symm z).val)) =
    positiveChart y ((positiveChart x).symm z)
  rw [show (JFour.symm z).val = z from JFour.right_inv (positiveChart_target_range x hx)]
  exact halfChart_read y hy

theorem halfSpaceManifold :
    letI : ChartedSpace H4 L := halfSpaceCharted
    IsManifold JFour ∞ L := by
  let : ChartedSpace H4 L := halfSpaceCharted
  apply isManifold_of_contDiffOn JFour ∞ L
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  rw [transition_source]
  exact (((positiveChart x).symm.trans (positiveChart y)).contMDiffOn_toFun.contDiffOn).congr
    (transition_read x y)

theorem extChartAt_source_eq (x : L) :
    letI : ChartedSpace H4 L := halfSpaceCharted
    (extChartAt JFour x).source = (positiveChart x).source := by
  let : ChartedSpace H4 L := halfSpaceCharted
  rw [extChartAt_source, chartAt_eq, halfChart_source]

theorem extChartAt_target_eq (x : L) :
    letI : ChartedSpace H4 L := halfSpaceCharted
    (extChartAt JFour x).target = (positiveChart x).target := by
  let : ChartedSpace H4 L := halfSpaceCharted
  rw [extChartAt, chartAt_eq, OpenPartialHomeomorph.extend_target]
  ext z
  change ((JFour.symm z).val ∈ (positiveChart x).target ∧ z ∈ range JFour) ↔
    z ∈ (positiveChart x).target
  constructor
  · rintro ⟨hz, hrange⟩
    rwa [show (JFour.symm z).val = z from JFour.right_inv hrange] at hz
  · intro hz
    have hrange := positiveChart_target_range x hz
    exact ⟨(show (JFour.symm z).val = z from JFour.right_inv hrange).symm ▸ hz, hrange⟩

theorem extChartAt_read (x : L) {y : L} (hy : y ∈ (positiveChart x).source) :
    letI : ChartedSpace H4 L := halfSpaceCharted
    extChartAt JFour x y = positiveChart x y := halfChart_read x hy

theorem extChartAt_inverse (x : L) {z : R4} (hz : z ∈ (positiveChart x).target) :
    letI : ChartedSpace H4 L := halfSpaceCharted
    (extChartAt JFour x).symm z = (positiveChart x).symm z := by
  change (positiveChart x).symm (JFour.symm z).val = (positiveChart x).symm z
  rw [show (JFour.symm z).val = z from JFour.right_inv (positiveChart_target_range x hz)]

theorem extChartAt_center_height (x : L) :
    letI : ChartedSpace H4 L := halfSpaceCharted
    extChartAt JFour x x 0 = 1 := by
  let : ChartedSpace H4 L := halfSpaceCharted
  rw [extChartAt_read x (center_mem_positiveChart x), positiveChart_center]

theorem halfSpaceInterior (x : L) :
    letI : ChartedSpace H4 L := halfSpaceCharted
    JFour.IsInteriorPoint x := by
  let : ChartedSpace H4 L := halfSpaceCharted
  unfold ModelWithCorners.IsInteriorPoint
  have h := extChartAt_center_height x
  rw [model_read, interior_range_modelWithCornersEuclideanHalfSpace] at *
  change 0 < extChartAt (𝓡∂ 4) x x 0
  rw [h]
  exact zero_lt_one

theorem oldToHalf_smooth :
    letI : ChartedSpace H4 L := halfSpaceCharted
    ContMDiff I4 JFour ∞ (id : L → L) := by
  let : ChartedSpace H4 L := halfSpaceCharted
  intro x
  refine contMDiffAt_iff_target.mpr ⟨continuousAt_id, ?_⟩
  have hs : ContMDiffAt I4 𝓘(ℝ,R4) ∞ (positiveChart x) x :=
    (positiveChart x).contMDiffOn_toFun.contMDiffAt
      ((positiveChart x).open_source.mem_nhds (center_mem_positiveChart x))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(positiveChart x).open_source.mem_nhds (center_mem_positiveChart x)] with y hy
  exact extChartAt_read x hy

theorem halfToOld_smooth :
    letI : ChartedSpace H4 L := halfSpaceCharted
    ContMDiff JFour I4 ∞ (id : L → L) := by
  let : ChartedSpace H4 L := halfSpaceCharted
  let : IsManifold JFour ∞ L := halfSpaceManifold
  intro x
  have hx := center_mem_positiveChart x
  have hinv : ContMDiffAt 𝓘(ℝ,R4) I4 ∞ (positiveChart x).symm (extChartAt JFour x x) := by
    rw [extChartAt_read x hx]
    exact (positiveChart x).contMDiffOn_invFun.contMDiffAt
      ((positiveChart x).open_target.mem_nhds ((positiveChart x).toPartialEquiv.map_source hx))
  have hcomp := hinv.comp x (contMDiffAt_extChartAt (I := JFour) (n := ∞) (x := x))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(positiveChart x).open_source.mem_nhds hx] with y hy
  change y = (positiveChart x).symm (extChartAt JFour x y)
  rw [extChartAt_read x hy]
  exact ((positiveChart x).toPartialEquiv.left_inv hy).symm

/-- Smooth identity equivalence between the original and alternate atlases. -/
def atlasIdentity :
    letI : ChartedSpace H4 L := halfSpaceCharted
    L ≃ₘ⟮I4,JFour⟯ L := by
  let : ChartedSpace H4 L := halfSpaceCharted
  exact {
    toEquiv := Equiv.refl L
    contMDiff_toFun := oldToHalf_smooth
    contMDiff_invFun := halfToOld_smooth }

theorem atlasBridge_holds : AtlasBridgeTarget L :=
  ⟨halfSpaceCharted, halfSpaceManifold, halfSpaceInterior, atlasIdentity, fun _ => ⟨rfl, rfl⟩⟩

end Poincare4D.B2S.AtlasBridge
