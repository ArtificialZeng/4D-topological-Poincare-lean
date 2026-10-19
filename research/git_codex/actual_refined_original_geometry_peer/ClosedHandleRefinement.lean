import ActualGloballyRegularSphereLevels
import AttachingNormalCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.RegularChartFamilyRefinement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres RegularMorseSphereLevels

/-- The true existing model region is monotone in BOTH height and radius. -/
theorem modelHandle_range_mono {n k : ℕ} (hk : k≤n) {h h' r r' : ℝ}
    (hh : 0<h) (hh' : 0<h') (hr : 0<r) (hr' : 0<r')
    (hle : h'≤h) (rle : r'≤r) :
    range (modelHandleMap hk h' r')⊆range (modelHandleMap hk h r) := by
  rw [modelHandleMap_range hk h' r' hh' hr',modelHandleMap_range hk h r hh hr]
  intro y hy
  refine ⟨hy.1.trans ?_,?_⟩
  · nlinarith
  · nlinarith [hy.2]

variable {n k : ℕ} {hk : k≤n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

theorem shrink_handle_scales_le (D : MorseChart n k hk c I f) (s : ℝ) (hs : 0<s)
    (hR : s≤D.R) (hS : s≤D.smoothRadius) :
    handleHeight (shrink D s hs hR hS)≤handleHeight D ∧
      handleRadius (shrink D s hs hR hS)≤handleRadius D := by
  have hsm : s≤min D.R D.smoothRadius := le_min hR hS
  have hm := lt_min D.radius_pos D.smoothRadius_pos
  rw [shrink_handleHeight,shrink_handleRadius]
  dsimp [handleHeight,handleRadius]
  constructor <;> nlinarith

/-- Genuine ambient range inclusion of the newly SMALLER handle. The chart
is shared, but equality of its two handle images is NOT asserted. -/
theorem shrink_closedHandle_range_subset (D : MorseChart n k hk c I f)
    (s : ℝ) (hs : 0<s) (hR : s≤D.R) (hS : s≤D.smoothRadius) :
    range (closedHandle (shrink D s hs hR hS))⊆range (closedHandle D) := by
  have hscale := shrink_handle_scales_le D s hs hR hS
  have hm := modelHandle_range_mono hk
    (attachingHeight_pos D) (attachingHeight_pos (shrink D s hs hR hS))
    (beltNormalRadius_pos D) (beltNormalRadius_pos (shrink D s hs hR hS)) hscale.1 hscale.2
  rintro x ⟨q,rfl⟩
  obtain ⟨w,hw⟩ := hm ⟨q,rfl⟩
  refine ⟨w,?_⟩
  change D.χ (modelHandleMap hk (handleHeight D) (handleRadius D) w)=
    D.χ (modelHandleMap hk (handleHeight (shrink D s hs hR hS))
      (handleRadius (shrink D s hs hR hS)) q)
  exact congrArg D.χ hw

theorem gapChart_closedHandle_range_subset (D : MorseChart n k hk c I f)
    {delta : ℝ} (hd : 0<delta) :
    range (closedHandle (gapChart D hd))⊆range (closedHandle D) :=
  shrink_closedHandle_range_subset D (gapRadius D delta) (gapRadius_bounds D hd).1
    (gapRadius_bounds D hd).2.1 (gapRadius_bounds D hd).2.2.1

section ActualRegular
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : TopologicalSpace.Opens P} {g : ProperCobordism.CappedCylinder (U:Set P)→ℝ}
  {k : ℕ} {hk : k≤5} {c : ℝ}
variable {D₀ : MorseChart 5 k hk c ProperMorseHandleCharts.fiveModel g}

/-- The root's ACTUALLY selected regular chart has a genuinely nested handle. -/
theorem regularSphereChart_closedHandle_range_subset (S : RegularSphereChart D₀) :
    range (closedHandle S.chart)⊆range (closedHandle D₀) := by
  rw [S.chart_eq]
  exact gapChart_closedHandle_range_subset D₀ S.positive

end ActualRegular
end Poincare4D.RegularChartFamilyRefinement
