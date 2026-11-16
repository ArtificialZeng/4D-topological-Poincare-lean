import H1I2R3SidePaths
import H1I2NetFrontier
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

theorem finite_paths_common_band (R : OriginalRealization U) (m h j : ℕ)
    (s : Fin j → Side) (p q : Fin j → W U) (γ : ∀ i, Path (p i) (q i))
    (hγ : ∀ i t, γ i t ∈ {w | R.inputs.level m < R.function w} ∩ sideSet U (s i)) :
    ∃ b, h ≤ b ∧ ∀ i t, γ i t ∈ band R m b ∩ sideSet U (s i) := by
  have hc : IsCompact (⋃ i, range (γ i)) :=
    isCompact_iUnion (fun i => isCompact_range (γ i).continuous)
  obtain ⟨k,hk⟩ := R.exhaustion.exists_superset_of_isCompact hc
  refine ⟨max h (k+1),le_max_left _ _,?_⟩
  intro i t
  have hmem := hk (mem_iUnion.mpr ⟨i,⟨t,rfl⟩⟩)
  rw [R.exhaustion_eq k] at hmem
  have hle : R.function (γ i t) ≤ R.inputs.level k := hmem
  have hkb : k < max h (k+1) := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)
  exact ⟨⟨(hγ i t).1, hle.trans_lt (level_strictMono R hkb)⟩,(hγ i t).2⟩

/-- Every finite list of OLD ambient-joined side pairs admits side paths in one
finite protected band, with the uniform lower depth exactly one. -/
theorem finite_old_pairs_side_paths (R : OriginalRealization U) {X : Set (W U)}
    (m h j : ℕ) (hdeep : X ⊆ {w | R.inputs.level (m+1) < R.function w})
    (s : Fin j → Side) (x y : ∀ i, {w : X | w.val ∈ sideSet U (s i)})
    (hxy : ∀ i, Joined (x i).val (y i).val) :
    ∃ b, h ≤ b ∧ ∃ γ : ∀ i, Path (x i).val.val (y i).val.val,
      ∀ i t, γ i t ∈ band R m b ∩ sideSet U (s i) := by
  classical
  have hpaths := fun i => joined_side_above_level R m hdeep (s i) (x i) (y i) (hxy i)
  choose γ hγ using hpaths
  obtain ⟨b,hb,hband⟩ := finite_paths_common_band R m h j s
    (fun i => (x i).val.val) (fun i => (y i).val.val) γ hγ
  exact ⟨b,hb,γ,hband⟩
end Poincare4D.H1.Handle.H1I2
