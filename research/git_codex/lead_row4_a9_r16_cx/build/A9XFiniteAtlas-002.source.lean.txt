import GPLCompactWindowSupply

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff

namespace Poincare4D.A9X
open Thm51Rows34.R2 GPL.Global

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
  {M : IntersectionAmbient X}

/-- Each native atlas slot covers a fixed part of the literal parameter space.
All reads use the same terminal map and the same source chart system. -/
structure FiniteNativeReads (atlas : FiniteAtlas M) (C : OrientedCharts Plane A)
    (f : C(A,X)) where
  patch : Fin atlas.count → Set A
  cover : C.regular ⊆ ⋃ i, patch i
  inside : ∀ i a, a ∈ patch i → M.into (f a) ∈ (M.charts.chart (atlas.anchor i)).source
  smooth : ∀ i a, a ∈ patch i → a ∈ C.regular →
    ContDiffAt ℝ ∞ ((M.charts.chart (atlas.anchor i)) ∘ M.into ∘ f ∘ (C.chart a).symm)
      (C.chart a a)
  rank_two : ∀ i a, a ∈ patch i → a ∈ C.regular →
    Function.Injective (fderiv ℝ
      ((M.charts.chart (atlas.anchor i)) ∘ M.into ∘ f ∘ (C.chart a).symm) (C.chart a a))

private theorem centeredRead {C : OrientedCharts Plane A} {f : C(A,X)} {a : A}
    (ha : a ∈ C.regular) {i : M.Space}
    (hi : M.into (f a) ∈ (M.charts.chart i).source)
    (hs : ContDiffAt ℝ ∞ ((M.charts.chart i) ∘ M.into ∘ f ∘ (C.chart a).symm) (C.chart a a))
    (hr : Function.Injective
      (fderiv ℝ ((M.charts.chart i) ∘ M.into ∘ f ∘ (C.chart a).symm) (C.chart a a))) :
    ContDiffAt ℝ ∞ (sheetCoordinates M C f a (f a)) (C.chart a a) ∧
      Function.Injective (fderiv ℝ (sheetCoordinates M C f a (f a)) (C.chart a a)) := by
  let x := M.into (f a)
  let u := C.chart a
  let v := M.charts.chart i
  let c := M.charts.chart x
  let raw := M.into ∘ f ∘ u.symm
  let z := u a
  have hua : a ∈ u.source := C.mem_source a ha
  have hraw : raw z = x := by
    change M.into (f (u.symm (u a))) = M.into (f a)
    rw [u.left_inv hua]
  have hcx : x ∈ c.source :=
    M.charts.mem_source x (M.charts.source_subset i hi)
  have hb : ContinuousAt raw z :=
    (M.into.continuous.comp f.continuous).continuousAt.comp (u.symm.continuousAt (u.map_source hua))
  have hv : ∀ᶠ y in 𝓝 z, raw y ∈ v.source := by
    apply hb.preimage_mem_nhds
    rw [hraw]
    exact v.open_source.mem_nhds hi
  have hlocal : (v ∘ raw) z = v x := congrArg v hraw
  have htrans : ContDiffAt ℝ ∞ (c ∘ v.symm) ((v ∘ raw) z) := by
    rw [hlocal]
    exact transition_smooth_at M.charts i x x hi hcx
  have heq : sheetCoordinates M C f a (f a) =ᶠ[𝓝 z] (c ∘ v.symm) ∘ (v ∘ raw) := by
    filter_upwards [hv] with y hy
    change c (raw y) = c (v.symm (v (raw y)))
    rw [v.left_inv hy]
  change ContDiffAt ℝ ∞ (v ∘ raw) z at hs
  change Function.Injective (fderiv ℝ (v ∘ raw) z) at hr
  constructor
  · exact (htrans.comp z hs).congr_of_eventuallyEq heq
  · have hdet := M.charts.positive_transition i x x hi hcx
    have hin : Function.Injective (fderiv ℝ (c ∘ v.symm) (v x)) := by
      refine LinearMap.ker_eq_bot.mp ?_
      by_contra h
      exact hdet.ne' ((LinearMap.det_eq_zero_iff_ker_ne_bot).mpr h)
    rw [← hlocal] at hin
    rw [heq.fderiv_eq, fderiv_comp z (htrans.differentiableAt (by simp)) (hs.differentiableAt (by simp))]
    exact hin.comp hr

/-- Assemble the full immersion from compatible reads in the finitely many
slots of one native atlas. No second global surface is used on overlaps. -/
def immersionOfFiniteReads {atlas : FiniteAtlas M} {C : OrientedCharts Plane A}
    {f : C(A,X)} (P : FiniteNativeReads atlas C f) : ImmersedSurface M f where
  source := C
  image_regular a ha := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (P.cover ha)
    exact M.charts.source_subset _ (P.inside i a hi)
  smooth a ha := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (P.cover ha)
    exact (centeredRead ha (P.inside i a hi) (P.smooth i a hi ha) (P.rank_two i a hi ha)).1
  rank_two a ha := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (P.cover ha)
    exact (centeredRead ha (P.inside i a hi) (P.smooth i a hi ha) (P.rank_two i a hi ha)).2

theorem finiteReads_compactWindow {D : Geometry M} {C : OrientedCharts Plane A}
    {f : C(A,X)} (P : FiniteNativeReads D.atlas C f) {K : Set A}
    (hK : IsCompact K) (hr : K ⊆ C.regular) :
    ∃ W : Window D (immersionOfFiniteReads P), W.window = K :=
  compactWindow_holds (immersionOfFiniteReads P) D K hK hr

end Poincare4D.A9X
