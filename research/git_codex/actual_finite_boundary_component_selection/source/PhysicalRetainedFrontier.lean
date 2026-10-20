import ActualPhysicalRetainedTopology
import DifferentialGeometry.Topology.Manifold.LocalExtrema

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualFiniteBoundaryComponentSelection
section Generic

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]

/-- At a regular physical level, a retained point cannot be interior to a set
contained in the closed superlevel: that would force a forbidden local minimum. -/
private theorem level_not_interior {f : M → ℝ} {a : ℝ}
    {S : Set M} (hSraw : ∀ x ∈ S, a ≤ f x) {x : M}
    (hx : f x = a) (hr : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) f x ≠ 0) :
    x ∉ interior S := by
  intro hi
  have hmin : IsLocalMin f x := by
    change ∀ᶠ y in 𝓝 x, f x ≤ f y
    filter_upwards [isOpen_interior.mem_nhds hi] with y hy
    rw [hx]
    exact hSraw y (interior_subset hy)
  have hz := hmin.mvfderiv_eq_zero (I := 𝓘(ℝ,Euclidean4))
    BoundarylessManifold.isInteriorPoint
  apply hr
  ext v
  apply (NormedSpace.fromTangentSpace (f x)).injective
  simpa [mvfderiv] using congrArg (fun L => L v) hz

private theorem frontier_eq_level_inter
    {f : M → ℝ} (hf : Continuous f) {a : ℝ} {S : Set M}
    (hclosed : IsClosed S) (hSraw : ∀ x ∈ S, a ≤ f x)
    (hreg : ∀ x, f x = a → mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) f x ≠ 0)
    (V : Set M) (hV : IsOpen V) (hSV : S ⊆ V)
    (hcompare : ∀ x ∈ V, x ∈ S ↔ a ≤ f x) :
    frontier S = S ∩ {x | f x = a} := by
  ext x
  rw [frontier, hclosed.closure_eq]
  constructor
  · rintro ⟨hxS, hxnot⟩
    refine ⟨hxS, le_antisymm ?_ (hSraw x hxS)⟩
    by_contra h
    have hlt : a < f x := lt_of_not_ge h
    have hO : IsOpen (V ∩ {y | a < f y}) :=
      hV.inter (isOpen_lt continuous_const hf)
    have hsub : V ∩ {y | a < f y} ⊆ S := by
      intro y hy
      exact (hcompare y hy.1).mpr hy.2.le
    exact hxnot (hO.subset_interior_iff.mpr hsub ⟨hSV hxS, hlt⟩)
  · rintro ⟨hxS, hxlevel⟩
    exact ⟨hxS, level_not_interior hSraw hxlevel (hreg x hxlevel)⟩

end Generic

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualClosedCompactComponentDeletion ActualOpenHalfhandleFootPairChart
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (m : ℕ)


/-- Literal physical frontier identity, supplied from original regularity and
actual relative component saturation, not a frontier-transport assumption. -/
theorem original_bottom_retained_frontier_eq :
    frontier ((bottom (U:Set P)) ⁻¹' retainedSet R m) =
      ((bottom (U:Set P)) ⁻¹' retainedSet R m) ∩
        {x : P | R.bottom_function x = R.inputs.level m} := by
  obtain ⟨V, hV, hSV, hret⟩ := exists_actual_retention_neighborhood R m
  apply frontier_eq_level_inter R.data.bottom_smooth.continuous
    ((original_retention_topology R m).1.preimage (bottom (U:Set P)).continuous)
    (fun x hx => by rw [← R.bottom_baseline]; exact hx.1)
    (original_bottom_level_regular R m)
    ((bottom (U:Set P)) ⁻¹' V) (hV.preimage (bottom (U:Set P)).continuous)
    (fun x hx => hSV hx)
  intro x hx
  change bottom (U:Set P) x ∈ retainedSet R m ↔ R.inputs.level m ≤ R.bottom_function x
  simpa only [R.bottom_baseline] using hret (bottom (U:Set P) x) hx

/-- The retained physical-level carrier and literal physical frontier are
point-preservingly homeomorphic, with no carrier replacement assumption. -/
def original_bottom_retained_frontier_homeomorph :
    {x : {x : P // R.bottom_function x = R.inputs.level m} //
      bottom (U:Set P) x.val ∈ retainedSet R m} ≃ₜ
        frontier ((bottom (U:Set P)) ⁻¹' retainedSet R m) where
  toFun x := ⟨x.val.val,
    (Set.ext_iff.mp (original_bottom_retained_frontier_eq R m) x.val.val).mpr
      ⟨x.property, x.val.property⟩⟩
  invFun x := ⟨⟨x.val, by
    have h := (Set.ext_iff.mp (original_bottom_retained_frontier_eq R m) (x : P)).mp x.property
    exact h.2⟩, by
    have h := (Set.ext_iff.mp (original_bottom_retained_frontier_eq R m) (x : P)).mp x.property
    exact h.1⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- Finiteness belongs to the literal physical frontier and is derived from
actual retained regular-level compactness and topology. -/
theorem original_bottom_retained_frontier_finite_components :
    Finite (ConnectedComponents (frontier ((bottom (U:Set P)) ⁻¹' retainedSet R m))) := by
  let L := {x : P // R.bottom_function x = R.inputs.level m}
  let K : Set L := {x | bottom (U:Set P) x.val ∈ retainedSet R m}
  let _ : CompactSpace L := original_bottom_level_compact R m
  let _ : LocallyPathConnectedSpace L := physical_level_locallyPathConnected
    R.bottom_function R.data.bottom_smooth (R.inputs.level m) (original_bottom_level_regular R m)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (original_bottom_level_retained_clopen R m).1.isCompact
  let _ : LocallyPathConnectedSpace K :=
    (original_bottom_level_retained_clopen R m).2.locallyPathConnectedSpace
  let _ : CompactSpace {x : {x : P // R.bottom_function x = R.inputs.level m} //
      bottom (U:Set P) x.val ∈ retainedSet R m} := by
    change CompactSpace K
    infer_instance
  let _ : LocallyPathConnectedSpace {x : {x : P // R.bottom_function x = R.inputs.level m} //
      bottom (U:Set P) x.val ∈ retainedSet R m} := by
    change LocallyPathConnectedSpace K
    infer_instance
  let _ := (original_bottom_retained_frontier_homeomorph R m).compactSpace
  let _ := (original_bottom_retained_frontier_homeomorph R m).locallyPathConnectedSpace
  infer_instance

/-- Literal physical frontier identity, supplied from original regularity and
actual relative component saturation, not a frontier-transport assumption. -/
theorem original_top_retained_frontier_eq :
    frontier ((top (U:Set P)) ⁻¹' retainedSet R m) =
      ((top (U:Set P)) ⁻¹' retainedSet R m) ∩
        {x : U | R.top_function x = R.inputs.level m} := by
  obtain ⟨V, hV, hSV, hret⟩ := exists_actual_retention_neighborhood R m
  apply frontier_eq_level_inter R.data.top_smooth.continuous
    ((original_retention_topology R m).1.preimage (top (U:Set P)).continuous)
    (fun x hx => by rw [← R.top_baseline]; exact hx.1)
    (original_top_level_regular R m)
    ((top (U:Set P)) ⁻¹' V) (hV.preimage (top (U:Set P)).continuous)
    (fun x hx => hSV hx)
  intro x hx
  change top (U:Set P) x ∈ retainedSet R m ↔ R.inputs.level m ≤ R.top_function x
  simpa only [R.top_baseline] using hret (top (U:Set P) x) hx

/-- The retained physical-level carrier and literal physical frontier are
point-preservingly homeomorphic, with no carrier replacement assumption. -/
def original_top_retained_frontier_homeomorph :
    {x : {x : U // R.top_function x = R.inputs.level m} //
      top (U:Set P) x.val ∈ retainedSet R m} ≃ₜ
        frontier ((top (U:Set P)) ⁻¹' retainedSet R m) where
  toFun x := ⟨x.val.val,
    (Set.ext_iff.mp (original_top_retained_frontier_eq R m) x.val.val).mpr
      ⟨x.property, x.val.property⟩⟩
  invFun x := ⟨⟨x.val, by
    have h := (Set.ext_iff.mp (original_top_retained_frontier_eq R m) (x : U)).mp x.property
    exact h.2⟩, by
    have h := (Set.ext_iff.mp (original_top_retained_frontier_eq R m) (x : U)).mp x.property
    exact h.1⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- Finiteness belongs to the literal physical frontier and is derived from
actual retained regular-level compactness and topology. -/
theorem original_top_retained_frontier_finite_components :
    Finite (ConnectedComponents (frontier ((top (U:Set P)) ⁻¹' retainedSet R m))) := by
  let L := {x : U // R.top_function x = R.inputs.level m}
  let K : Set L := {x | top (U:Set P) x.val ∈ retainedSet R m}
  let _ : CompactSpace L := original_top_level_compact R m
  let _ : LocallyPathConnectedSpace L := physical_level_locallyPathConnected
    R.top_function R.data.top_smooth (R.inputs.level m) (original_top_level_regular R m)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (original_top_level_retained_clopen R m).1.isCompact
  let _ : LocallyPathConnectedSpace K :=
    (original_top_level_retained_clopen R m).2.locallyPathConnectedSpace
  let _ : CompactSpace {x : {x : U // R.top_function x = R.inputs.level m} //
      top (U:Set P) x.val ∈ retainedSet R m} := by
    change CompactSpace K
    infer_instance
  let _ : LocallyPathConnectedSpace {x : {x : U // R.top_function x = R.inputs.level m} //
      top (U:Set P) x.val ∈ retainedSet R m} := by
    change LocallyPathConnectedSpace K
    infer_instance
  let _ := (original_top_retained_frontier_homeomorph R m).compactSpace
  let _ := (original_top_retained_frontier_homeomorph R m).locallyPathConnectedSpace
  infer_instance

end Poincare4D.ActualFiniteBoundaryComponentSelection
