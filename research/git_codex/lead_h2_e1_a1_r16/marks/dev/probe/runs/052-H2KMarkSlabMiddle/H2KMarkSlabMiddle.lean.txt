import H2KMarkRawCaps
import H2KMarkRidgeAtlas
import H2KSlabGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem mark_slab_depth_lt_two (O : AnchoredOutput seed) (i : ℕ) :
    (shortDepth O i:ℝ) < 2 := by
  change 2*squeezeScale O i < 2
  linarith [squeezeScale_le O i]

theorem mark_slab_height_rank (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) (x : W U) :
    Surjective (mfderiv nativeModel 𝓘(ℝ) (fun y => 1-slabHeight O i j y) x) := by
  apply mark_noncritical_surjective
  let d := (shortDepth O i:ℝ)
  have hd : 0 < d := shortDepth_pos O i
  have hsm := ((contMDiff_const (c := (1:ℝ))).sub (slabHeight_smooth O i j)).contMDiffAt (x := x)
  cases hs : slabSide O i j
  · have hh : HasDerivAt (fun t : ℝ => 1-(8*t)/d) (-(8/d)) (level U x) := by
      simpa using (((hasDerivAt_id (level U x)).const_mul (8:ℝ)).div_const d).const_sub (1:ℝ)
    apply CappedEndRounding.noncritical_of_vertical_derivative U _ x hsm _ _ (neg_ne_zero.2
      (div_ne_zero (by norm_num) hd.ne')) hh
    intro y
    simp [slabHeight,stripDepth,hs,d]
    rfl
  · have hh : HasDerivAt (fun t : ℝ => 1-8*(1-t)/d) (8/d) (level U x) := by
      simpa [neg_div] using ((((hasDerivAt_id (level U x)).const_sub (1:ℝ)).const_mul (8:ℝ)).div_const d).const_sub (1:ℝ)
    apply CappedEndRounding.noncritical_of_vertical_derivative U _ x hsm _ _
      (div_ne_zero (by norm_num) hd.ne') hh
    intro y
    simp [slabHeight,stripDepth,hs,d]
    rfl

/-- Each genuine slab point over the interior of its base has a chart,
including the physical face and the inward cap, with its exact read. -/
theorem mark_slab_chart_over_base_interior (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    {T : Set (W U)} (x : T) {p : P ⊕ U} (hp : p ∈ interior (baseFor O i j)) {a : WidthTwo}
    (ha : a ≤ shortDepth O i) (hx : x.val = (boundaryCollar U).map (p,a))
    (hg : ∀ᶠ y in 𝓝 x.val, y ∈ T ↔ y ∈ (slabTriad O i j).carrier) : HasMarkChart x := by
  let K := boundaryCollar U
  let d := shortDepth O i
  let A := baseFor O i j
  have hf : ∀ s ∈ interior A, s ∈ A := fun _ hs => interior_subset hs
  by_cases ha' : a < d
  · let D := interior A ×ˢ Iio d
    have hD : IsOpen (K.map '' D) :=
      collar_open_image_shallow (isOpen_interior.prod isOpen_Iio)
        (fun q hq => (show (q.2:ℝ) < (d:ℝ) from hq.2).trans (mark_slab_depth_lt_two O i))
    have hIn : K.map '' D ⊆ (slabTriad O i j).carrier := by
      apply image_mono
      exact fun q hq => ⟨interior_subset hq.1,q.2.property.1,hq.2.le⟩
    have hmem : x.val ∈ K.map '' D := hx.symm ▸ mem_image_of_mem _ ⟨hp,ha'⟩
    refine ⟨∅,e1a_uncut_chart x (mem_interior_iff_mem_nhds.2 ?_) (notMem_empty _)⟩
    filter_upwards [hg,hD.mem_nhds hmem] with y hy h
    exact hy.2 (hIn h)
  · have hEq : a = d := ha.antisymm (le_of_not_gt ha')
    have ha0 : 0 < (a:ℝ) := by rw [hEq]; exact shortDepth_pos O i
    have ha2 : (a:ℝ) < 2 := by rw [hEq]; exact mark_slab_depth_lt_two O i
    let D := interior A ×ˢ {z : WidthTwo | (z:ℝ) < 2}
    have hD : IsOpen (K.map '' D) :=
      collar_open_image_shallow (isOpen_interior.prod (isOpen_Iio.preimage continuous_subtype_val))
        (fun q hq => hq.2)
    have hmem : x.val ∈ K.map '' D := hx.symm ▸ mem_image_of_mem _ ⟨hp,ha2⟩
    have hb : x.val ∉ cylinderBoundary U := by
      intro h
      have hz := (physicalDepth_zero_iff x.val).2 h
      rw [hx] at hz
      cases p
      · change ((a:ℝ)/8) * (1-(a:ℝ)/8) = 0 at hz
        exact (mul_pos (by linarith : 0 < (a:ℝ)/8) (by linarith : 0 < 1-(a:ℝ)/8)).ne' hz
      · change (1-(a:ℝ)/8) * (1-(1-(a:ℝ)/8)) = 0 at hz
        exact (mul_pos (by linarith : 0 < 1-(a:ℝ)/8) (by linarith : 0 < 1-(1-(a:ℝ)/8))).ne' hz
    refine ⟨∅,mark_indoor_scalar_chart x hb (fun y => 1-slabHeight O i j y)
      (.of_forall ((contMDiff_const (c := (1:ℝ))).sub (slabHeight_smooth O i j)))
      (mark_slab_height_rank O i j _) ?_⟩
    filter_upwards [hg,hD.mem_nhds hmem] with y hy hz
    obtain ⟨q,hq,rfl⟩ := hz
    rw [hy,slabHeight_read O i j (hf _ hq.1),sub_nonneg,
      div_le_iff₀ (show 0 < (d:ℝ) from shortDepth_pos O i),one_mul]
    change (K.map q ∈ K.map '' (A ×ˢ Icc collarZero d)) ↔ (q.2:ℝ) ≤ (d:ℝ)
    constructor
    · rintro ⟨z,hz,he⟩
      exact (K.embedding.injective he) ▸ hz.2.2
    · exact fun h => ⟨q,⟨hf _ hq.1,q.2.property.1,h⟩,rfl⟩

end Poincare4D.H2K
