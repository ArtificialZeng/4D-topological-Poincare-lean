import HTAShrinkFlow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A finite bump construction over a compact set, without a countability hypothesis on P. -/
theorem hta_compact_cutoff {K O : Set (W U)} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∃ b : W U → ℝ,
      ContMDiff nativeModel 𝓘(ℝ) ∞ b ∧ IsCompact (tsupport b) ∧
      tsupport b ⊆ O ∧ ∀ w ∈ K, b =ᶠ[𝓝 w] 1 := by
  classical
  have hex : ∀ w : K, ∃ f : SmoothBumpFunction nativeModel w.1, tsupport f ⊆ O := by
    intro w
    obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport
      (I := nativeModel) w.1).mem_iff.mp (hO.mem_nhds (hKO w.2))
    exact ⟨f, hf⟩
  choose f hf using hex
  let A : K → Set (W U) := fun i => interior {w | f i w = 1}
  have hcover : K ⊆ ⋃ i, A i := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w, hw⟩,
      mem_interior_iff_mem_nhds.mpr (f ⟨w, hw⟩).eventuallyEq_one⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover A (fun _ => isOpen_interior) hcover
  let b : W U → ℝ := fun w => 1 - ∏ i ∈ t, (1 - f i w)
  have hsmooth : ContMDiff nativeModel 𝓘(ℝ) ∞ b :=
    contMDiff_const.sub (ContMDiff.prod (fun i _ => contMDiff_const.sub (f i).contMDiff))
  let C : Set (W U) := ⋃ i ∈ t, tsupport (f i)
  have hC : IsCompact C := t.finite_toSet.isCompact_biUnion
    (fun i _ => (f i).hasCompactSupport)
  have hsupport : tsupport b ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro w hw
    by_contra hn
    have hz : ∀ i ∈ t, f i w = 0 := by
      intro i hi
      by_contra hnz
      exact hn (mem_iUnion₂.mpr ⟨i, hi, subset_tsupport (f i) hnz⟩)
    have hprod : ∏ i ∈ t, (1 - f i w) = 1 :=
      Finset.prod_eq_one (fun i hi => by rw [hz i hi, sub_zero])
    exact hw (by change 1 - ∏ i ∈ t, (1 - f i w) = 0; rw [hprod, sub_self])
  refine ⟨b, hsmooth, hC.of_isClosed_subset (isClosed_tsupport b) hsupport,
    hsupport.trans ?_, ?_⟩
  · intro w hw
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hw
    exact hf i hwi
  · intro w hw
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp (ht hw)
    filter_upwards [isOpen_interior.mem_nhds hwi] with y hy
    have hfy : f i y = 1 := interior_subset (s := {w : W U | f i w = 1}) hy
    have hprod : ∏ j ∈ t, (1 - f j y) = 0 :=
      Finset.prod_eq_zero hi (by rw [hfy, sub_self])
    change 1 - ∏ j ∈ t, (1 - f j y) = 1
    rw [hprod, sub_zero]

end Poincare4D.H1.Handle
