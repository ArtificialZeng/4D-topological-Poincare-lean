import H1I2NetComponents
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem neat_frontier_in_band (R : OriginalRealization U) {X : Set (W U)}
    (N : NeatFrontier U X) (m h : ℕ)
    (hdeep : X ⊆ {w | R.inputs.level m < R.function w})
    (htail : {w | R.inputs.level h ≤ R.function w} ⊆ X) :
    frontier X ⊆ band R m (h+1) := by
  have hi : {w | R.inputs.level h < R.function w} ⊆ interior X :=
    interior_maximal (fun w (hw : R.inputs.level h < R.function w) => htail hw.le)
      (isOpen_lt continuous_const R.data.smooth.continuous)
  intro w hw
  refine ⟨hdeep ((neat_isClosed N).frontier_subset hw), ?_⟩
  have hb : R.function w ≤ R.inputs.level h :=
    le_of_not_gt (fun hgt => hw.2 (hi hgt))
  exact hb.trans_lt (level_strictMono R (Nat.lt_succ_self h))

/-- Finitely many components of the actual open band piece meet Fr X. -/
theorem neat_frontier_band_finite (R : OriginalRealization U) {X : Set (W U)}
    (N : NeatFrontier U X) (m h : ℕ)
    (hdeep : X ⊆ {w | R.inputs.level m < R.function w})
    (htail : {w | R.inputs.level h ≤ R.function w} ⊆ X) :
    ∃ s : Finset (X ∩ band R m (h+1) : Set (W U)),
      ∀ x : (X ∩ band R m (h+1) : Set (W U)), x.val ∈ frontier X →
        ∃ y ∈ s, connectedComponent x = connectedComponent y := by
  let B := band R m (h+1)
  have hB : IsOpen B :=
    (isOpen_lt continuous_const R.data.smooth.continuous).inter
      (isOpen_lt R.data.smooth.continuous continuous_const)
  let K : Set (X ∩ B : Set (W U)) := Subtype.val ⁻¹' frontier X
  have hK : IsCompact K := by
    apply Subtype.isCompact_iff.mpr
    have he : (Subtype.val : (X ∩ B : Set (W U)) → W U) '' K = frontier X := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hw
        exact ⟨⟨w, (neat_isClosed N).frontier_subset hw,
          neat_frontier_in_band R N m h hdeep htail hw⟩, hw, rfl⟩
    rw [he]
    exact frontier_compact_of_upper_tail R h htail
  exact neat_open_piece_finite_components N B hB hK
end Poincare4D.H1.Handle.H1I2
