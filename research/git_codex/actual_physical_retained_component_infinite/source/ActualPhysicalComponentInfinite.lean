import ActualPhysicalFiniteComponents
import Mathlib.Topology.Perfect

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualPhysicalRetainedComponentInfinite
open ActualFiniteBoundaryComponentSelection

section LocalGeometry
variable {M : Type} [TopologicalSpace M] [ChartedSpace Poincare4D.Euclidean4 M]

/-- Original regularity rules out a neighborhood trapped on the lower side of
a level. This works at physical regular-boundary points as well as strict points. -/
private theorem exists_strict_point_in_open
    {f : M → ℝ} {a : ℝ}
    (hr : ∀ x, f x = a → mfderiv 𝓘(ℝ,Poincare4D.Euclidean4) 𝓘(ℝ,ℝ) f x ≠ 0)
    {x : M} (hx : a ≤ f x) {O : Set M} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ y ∈ O, a < f y := by
  by_cases hlt : a < f x
  · exact ⟨x, hxO, hlt⟩
  · have heq : f x = a := le_antisymm (le_of_not_gt hlt) hx
    by_contra hn
    have hmax : IsLocalMax f x := by
      change ∀ᶠ y in 𝓝 x, f y ≤ f x
      filter_upwards [hO.mem_nhds hxO] with y hy
      rw [heq]
      by_contra hfy
      exact hn ⟨y, hy, lt_of_not_ge hfy⟩
    have hz := hmax.mvfderiv_eq_zero (I := 𝓘(ℝ,Poincare4D.Euclidean4))
      BoundarylessManifold.isInteriorPoint
    apply hr x heq
    ext v
    apply (NormedSpace.fromTangentSpace (f x)).injective
    simpa [mvfderiv] using congrArg (fun L => L v) hz

/-- Every actual component contains a NONEMPTY AMBIENT OPEN set, using an
open component only in the relative retained topology plus true regularity.
In particular a closed-level boundary point is not mistaken for ambient interior. -/
private theorem component_contains_open
    {f : M → ℝ} (hf : Continuous f) {a : ℝ} {S : Set M}
    [LocallyPathConnectedSpace S]
    (hr : ∀ x, f x = a → mfderiv 𝓘(ℝ,Poincare4D.Euclidean4) 𝓘(ℝ,ℝ) f x ≠ 0)
    (hSraw : ∀ x ∈ S, a ≤ f x)
    (V : Set M) (hV : IsOpen V) (hSV : S ⊆ V)
    (hcompare : ∀ x ∈ V, x ∈ S ↔ a ≤ f x) (x : S) :
    ∃ O : Set M, IsOpen O ∧ O.Nonempty ∧
      O ⊆ connectedComponentIn S x.val := by
  have hopen : IsOpen (connectedComponent x) := isOpen_connectedComponent
  obtain ⟨W, hW, hWC⟩ := isOpen_induced_iff.mp hopen
  have hxW : x.val ∈ W := by
    have hxC : x ∈ connectedComponent x := mem_connectedComponent
    rw [← hWC] at hxC
    exact hxC
  obtain ⟨y, hy, hfy⟩ := exists_strict_point_in_open hr (hSraw _ x.property)
    (hW.inter hV) ⟨hxW, hSV x.property⟩
  let O := (W ∩ V) ∩ {z | a < f z}
  have hO : IsOpen O := (hW.inter hV).inter (isOpen_lt continuous_const hf)
  refine ⟨O, hO, ⟨y, hy, hfy⟩, ?_⟩
  intro z hz
  have hzS : z ∈ S := (hcompare z hz.1.2).mpr hz.2.le
  have hzC : (⟨z, hzS⟩ : S) ∈ connectedComponent x := by
    rw [← hWC]
    exact hz.1.1
  rw [connectedComponentIn_eq_image x.property]
  exact ⟨⟨z, hzS⟩, hzC, rfl⟩

end LocalGeometry

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualOpenHalfhandleFootPairChart
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (m : ℕ)
include R

/-- The original cap already provides infinitely many real U-points. -/
theorem original_top_infinite : Infinite U := by
  obtain ⟨e⟩ := R.cap_euclidean
  exact Infinite.of_injective e.symm e.symm.injective

/-- The physical puncture has infinitely many actual points via its cap inclusion. -/
theorem original_bottom_infinite : Infinite P := by
  let _ : Infinite U := original_top_infinite R
  exact Infinite.of_injective (Subtype.val : U → P) Subtype.val_injective


/-- Each actual physical retained component contains a genuine nonempty open
physical neighborhood. No InfiniteClosedComp or chosen-point certificate is input. -/
theorem original_bottom_component_contains_open
    (x : (bottom (U:Set P)) ⁻¹' retainedSet R m) :
    ∃ O : Set P, IsOpen O ∧ O.Nonempty ∧
      O ⊆ connectedComponentIn ((bottom (U:Set P)) ⁻¹' retainedSet R m) x.val := by
  let _ : LocallyPathConnectedSpace ((bottom (U:Set P)) ⁻¹' retainedSet R m) :=
    original_bottom_retained_locallyPathConnected R m
  obtain ⟨V, hV, hSV, hret⟩ := exists_actual_retention_neighborhood R m
  apply component_contains_open (S := (bottom (U:Set P)) ⁻¹' retainedSet R m)
    R.data.bottom_smooth.continuous
    (original_bottom_level_regular R m)
    (fun y hy => by rw [← R.bottom_baseline]; exact hy.1)
    ((bottom (U:Set P)) ⁻¹' V) (hV.preimage (bottom (U:Set P)).continuous)
    (fun y hy => hSV hy) _ x
  intro y hy
  change bottom (U:Set P) y ∈ retainedSet R m ↔ R.inputs.level m ≤ R.bottom_function y
  simpa only [R.bottom_baseline] using hret (bottom (U:Set P) y) hy

/-- Infinitely many actual ambient points in EVERY physical retained component,
including regular-boundary and possible whole-space cases. -/
theorem original_bottom_componentIn_infinite
    (x : (bottom (U:Set P)) ⁻¹' retainedSet R m) :
    Set.Infinite (connectedComponentIn ((bottom (U:Set P)) ⁻¹' retainedSet R m) x.val) := by
  let _ : ConnectedSpace P := original_bottom_connectedSpace R
  let _ : Infinite P := original_bottom_infinite R
  obtain ⟨O, hO, ⟨y, hy⟩, hsub⟩ := original_bottom_component_contains_open R m x
  have hInf : Set.Infinite O := infinite_of_mem_nhds y (hO.mem_nhds hy)
  exact hInf.mono hsub

/-- The precise intrinsic supplier needed to realize distinct endpoints for
multiple finite forest incidences in the SAME physical component. -/
theorem original_bottom_connectedComponent_infinite
    (x : (bottom (U:Set P)) ⁻¹' retainedSet R m) :
    Set.Infinite (connectedComponent x) := by
  have h := original_bottom_componentIn_infinite R m x
  rw [connectedComponentIn_eq_image x.property] at h
  exact h.of_image

/-- Each actual physical retained component contains a genuine nonempty open
physical neighborhood. No InfiniteClosedComp or chosen-point certificate is input. -/
theorem original_top_component_contains_open
    (x : (top (U:Set P)) ⁻¹' retainedSet R m) :
    ∃ O : Set U, IsOpen O ∧ O.Nonempty ∧
      O ⊆ connectedComponentIn ((top (U:Set P)) ⁻¹' retainedSet R m) x.val := by
  let _ : LocallyPathConnectedSpace ((top (U:Set P)) ⁻¹' retainedSet R m) :=
    original_top_retained_locallyPathConnected R m
  obtain ⟨V, hV, hSV, hret⟩ := exists_actual_retention_neighborhood R m
  apply component_contains_open (S := (top (U:Set P)) ⁻¹' retainedSet R m)
    R.data.top_smooth.continuous
    (original_top_level_regular R m)
    (fun y hy => by rw [← R.top_baseline]; exact hy.1)
    ((top (U:Set P)) ⁻¹' V) (hV.preimage (top (U:Set P)).continuous)
    (fun y hy => hSV hy) _ x
  intro y hy
  change top (U:Set P) y ∈ retainedSet R m ↔ R.inputs.level m ≤ R.top_function y
  simpa only [R.top_baseline] using hret (top (U:Set P) y) hy

/-- Infinitely many actual ambient points in EVERY physical retained component,
including regular-boundary and possible whole-space cases. -/
theorem original_top_componentIn_infinite
    (x : (top (U:Set P)) ⁻¹' retainedSet R m) :
    Set.Infinite (connectedComponentIn ((top (U:Set P)) ⁻¹' retainedSet R m) x.val) := by
  let _ : ConnectedSpace U := original_top_connectedSpace R
  let _ : Infinite U := original_top_infinite R
  obtain ⟨O, hO, ⟨y, hy⟩, hsub⟩ := original_top_component_contains_open R m x
  have hInf : Set.Infinite O := infinite_of_mem_nhds y (hO.mem_nhds hy)
  exact hInf.mono hsub

/-- The precise intrinsic supplier needed to realize distinct endpoints for
multiple finite forest incidences in the SAME physical component. -/
theorem original_top_connectedComponent_infinite
    (x : (top (U:Set P)) ⁻¹' retainedSet R m) :
    Set.Infinite (connectedComponent x) := by
  have h := original_top_componentIn_infinite R m x
  rw [connectedComponentIn_eq_image x.property] at h
  exact h.of_image

end Poincare4D.ActualPhysicalRetainedComponentInfinite
