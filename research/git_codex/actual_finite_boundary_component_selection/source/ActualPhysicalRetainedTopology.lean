import PhysicalRegularTailTopology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualFiniteBoundaryComponentSelection
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualClosedCompactComponentDeletion ActualOpenHalfhandleFootPairChart

private theorem lpc_open_comparison
    {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    (f : M → ℝ) (a : ℝ) (ι : M → X) (hι : Continuous ι) (g : X → ℝ)
    (hbaseline : ∀ x, g (ι x) = f x) (S : Set X)
    (hSraw : ∀ x ∈ S, a ≤ g x)
    [LocallyPathConnectedSpace {x : M // a ≤ f x}]
    (V : Set X) (hV : IsOpen V) (hSV : S ⊆ V)
    (hret : ∀ x ∈ V, x ∈ S ↔ a ≤ g x) :
    LocallyPathConnectedSpace (ι ⁻¹' S) := by
  let A := {x : M // a ≤ f x}
  let O : Set A := {x | ι x.val ∈ V}
  have hO : IsOpen O := hV.preimage (hι.comp continuous_subtype_val)
  let _ : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  let e : O ≃ₜ (ι ⁻¹' S) := {
    toFun := fun x => ⟨x.val.val, (hret _ x.property).mpr
      (by rw [hbaseline]; exact x.val.property)⟩
    invFun := fun x => ⟨⟨x.val, by rw [← hbaseline]; exact hSraw _ x.property⟩,
      hSV x.property⟩
    left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := fun x => by apply Subtype.ext; rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_subtype_val }
  exact e.locallyPathConnectedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (m : ℕ)
include R

/-- SAME-R physical regularity, no added critical-point hypothesis. -/
theorem original_bottom_level_regular :
    ∀ x : P, R.bottom_function x = R.inputs.level m →
      mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) R.bottom_function x ≠ 0 := by
  intro x hx
  exact R.inputs.bottom_regular m x ⟨hx.ge, hx.le.trans (R.inputs.lower m).le⟩

/-- The ACTUAL physical retained trace is locally path connected, as a
relative open subset of its internally produced regular raw-tail atlas. -/
theorem original_bottom_retained_locallyPathConnected :
    LocallyPathConnectedSpace ((bottom (U:Set P)) ⁻¹' retainedSet R m) := by
  let _ : LocallyPathConnectedSpace {x : P // R.inputs.level m ≤ R.bottom_function x} :=
    physical_superlevel_locallyPathConnected R.bottom_function R.data.bottom_smooth
      (R.inputs.level m) (original_bottom_level_regular R m)
  obtain ⟨V, hV, hSV, hret⟩ := exists_actual_retention_neighborhood R m
  exact lpc_open_comparison R.bottom_function (R.inputs.level m) (bottom (U:Set P))
    (bottom (U:Set P)).continuous R.function R.bottom_baseline (retainedSet R m)
    (fun _ hx => hx.1) V hV hSV hret

/-- The SAME actual physical inclusion is closed, using the actual original
continuous retraction, not an assumed proper inclusion. -/
theorem original_bottom_closedEmbedding : IsClosedEmbedding (bottom (U:Set P)) := by
  apply Function.LeftInverse.isClosedEmbedding
    (f := R.bottom_retraction) (g := bottom (U:Set P))
  · intro x
    exact DFunLike.congr_fun R.bottom_retracts x
  · exact R.bottom_retraction.continuous
  · exact (bottom (U:Set P)).continuous

/-- The physical regular full level is compact by the actual closed physical
inclusion and the original compact sublevel, with its inherited topology. -/
theorem original_bottom_level_compact :
    CompactSpace {x : P // R.bottom_function x = R.inputs.level m} := by
  have hc : IsCompact {w : CappedCylinder (U:Set P) | R.function w = R.inputs.level m} :=
    (R.data.sublevels (R.inputs.level m)).of_isClosed_subset
      (isClosed_eq R.data.smooth.continuous continuous_const) (fun _ hw => hw.le)
  have hp := (original_bottom_closedEmbedding R).isCompact_preimage hc
  have he : (bottom (U:Set P)) ⁻¹' {w | R.function w = R.inputs.level m} =
      {x : P | R.bottom_function x = R.inputs.level m} := by
    ext x
    change R.function (bottom (U:Set P) x) = R.inputs.level m ↔
      R.bottom_function x = R.inputs.level m
    rw [R.bottom_baseline]
  rw [he] at hp
  exact isCompact_iff_compactSpace.mp hp

/-- On the actual physical regular level the retained locus is relatively
clopen, transported from the SAME W-level clopen theorem. -/
theorem original_bottom_level_retained_clopen :
    IsClopen {x : {x : P // R.bottom_function x = R.inputs.level m} |
      bottom (U:Set P) x.val ∈ retainedSet R m} := by
  let L := {w : CappedCylinder (U:Set P) // R.function w = R.inputs.level m}
  let F : {x : P // R.bottom_function x = R.inputs.level m} → L :=
    fun x => ⟨bottom (U:Set P) x.val, by rw [R.bottom_baseline]; exact x.property⟩
  have hF : Continuous F := ((bottom (U:Set P)).continuous.comp continuous_subtype_val).subtype_mk _
  exact (original_retention_topology R m).2.2.preimage hF

/-- Finitely many components of the actual retained part of the physical
regular level, with all topology/compactness supplied from the original R. -/
theorem original_bottom_retained_level_finite_components :
    Finite (ConnectedComponents {x : {x : P // R.bottom_function x = R.inputs.level m} //
      bottom (U:Set P) x.val ∈ retainedSet R m}) := by
  let L := {x : P // R.bottom_function x = R.inputs.level m}
  let S : Set L := {x | bottom (U:Set P) x.val ∈ retainedSet R m}
  let _ : CompactSpace L := original_bottom_level_compact R m
  let _ : LocallyPathConnectedSpace L := physical_level_locallyPathConnected
    R.bottom_function R.data.bottom_smooth (R.inputs.level m) (original_bottom_level_regular R m)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (original_bottom_level_retained_clopen R m).1.isCompact
  let _ : LocallyConnectedSpace S := (original_bottom_level_retained_clopen R m).2.locallyConnectedSpace
  change Finite (ConnectedComponents S)
  infer_instance

/-- SAME-R physical regularity, no added critical-point hypothesis. -/
theorem original_top_level_regular :
    ∀ x : U, R.top_function x = R.inputs.level m →
      mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) R.top_function x ≠ 0 := by
  intro x hx
  exact R.inputs.top_regular m x ⟨hx.ge, hx.le.trans (R.inputs.lower m).le⟩

/-- The ACTUAL physical retained trace is locally path connected, as a
relative open subset of its internally produced regular raw-tail atlas. -/
theorem original_top_retained_locallyPathConnected :
    LocallyPathConnectedSpace ((top (U:Set P)) ⁻¹' retainedSet R m) := by
  let _ : LocallyPathConnectedSpace {x : U // R.inputs.level m ≤ R.top_function x} :=
    physical_superlevel_locallyPathConnected R.top_function R.data.top_smooth
      (R.inputs.level m) (original_top_level_regular R m)
  obtain ⟨V, hV, hSV, hret⟩ := exists_actual_retention_neighborhood R m
  exact lpc_open_comparison R.top_function (R.inputs.level m) (top (U:Set P))
    (top (U:Set P)).continuous R.function R.top_baseline (retainedSet R m)
    (fun _ hx => hx.1) V hV hSV hret

/-- The SAME actual physical inclusion is closed, using the actual original
continuous retraction, not an assumed proper inclusion. -/
theorem original_top_closedEmbedding : IsClosedEmbedding (top (U:Set P)) := by
  apply Function.LeftInverse.isClosedEmbedding
    (f := R.top_retraction) (g := top (U:Set P))
  · intro x
    exact DFunLike.congr_fun R.top_retracts x
  · exact R.top_retraction.continuous
  · exact (top (U:Set P)).continuous

/-- The physical regular full level is compact by the actual closed physical
inclusion and the original compact sublevel, with its inherited topology. -/
theorem original_top_level_compact :
    CompactSpace {x : U // R.top_function x = R.inputs.level m} := by
  have hc : IsCompact {w : CappedCylinder (U:Set P) | R.function w = R.inputs.level m} :=
    (R.data.sublevels (R.inputs.level m)).of_isClosed_subset
      (isClosed_eq R.data.smooth.continuous continuous_const) (fun _ hw => hw.le)
  have hp := (original_top_closedEmbedding R).isCompact_preimage hc
  have he : (top (U:Set P)) ⁻¹' {w | R.function w = R.inputs.level m} =
      {x : U | R.top_function x = R.inputs.level m} := by
    ext x
    change R.function (top (U:Set P) x) = R.inputs.level m ↔
      R.top_function x = R.inputs.level m
    rw [R.top_baseline]
  rw [he] at hp
  exact isCompact_iff_compactSpace.mp hp

/-- On the actual physical regular level the retained locus is relatively
clopen, transported from the SAME W-level clopen theorem. -/
theorem original_top_level_retained_clopen :
    IsClopen {x : {x : U // R.top_function x = R.inputs.level m} |
      top (U:Set P) x.val ∈ retainedSet R m} := by
  let L := {w : CappedCylinder (U:Set P) // R.function w = R.inputs.level m}
  let F : {x : U // R.top_function x = R.inputs.level m} → L :=
    fun x => ⟨top (U:Set P) x.val, by rw [R.top_baseline]; exact x.property⟩
  have hF : Continuous F := ((top (U:Set P)).continuous.comp continuous_subtype_val).subtype_mk _
  exact (original_retention_topology R m).2.2.preimage hF

/-- Finitely many components of the actual retained part of the physical
regular level, with all topology/compactness supplied from the original R. -/
theorem original_top_retained_level_finite_components :
    Finite (ConnectedComponents {x : {x : U // R.top_function x = R.inputs.level m} //
      top (U:Set P) x.val ∈ retainedSet R m}) := by
  let L := {x : U // R.top_function x = R.inputs.level m}
  let S : Set L := {x | top (U:Set P) x.val ∈ retainedSet R m}
  let _ : CompactSpace L := original_top_level_compact R m
  let _ : LocallyPathConnectedSpace L := physical_level_locallyPathConnected
    R.top_function R.data.top_smooth (R.inputs.level m) (original_top_level_regular R m)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (original_top_level_retained_clopen R m).1.isCompact
  let _ : LocallyConnectedSpace S := (original_top_level_retained_clopen R m).2.locallyConnectedSpace
  change Finite (ConnectedComponents S)
  infer_instance

end Poincare4D.ActualFiniteBoundaryComponentSelection
