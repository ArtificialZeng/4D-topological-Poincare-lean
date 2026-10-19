import Poincare4D.GlobalPlumbingInteriorCharts
import Poincare4D.GlobalPlumbingInterior
import Poincare4D.GlobalPlumbingSeamOpen
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! An actual four-dimensional topological atlas on the intrinsic interior
of the compact plumbing quotient, built from the two piece charts and the
two actual seam charts. -/

noncomputable section

open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.GlobalPlumbingInteriorAtlas

open GlobalPlumbingInteriorCharts GlobalPlumbingInterior

private theorem realization_injective (negative : Bool) :
    Function.Injective (KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius)) :=
  Subtype.val_injective.comp
    (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).injective

theorem localGood_region_or_port (negative : Bool) (p : LocalPatch negative)
    (hp : p ∈ localGood negative) :
    p ∈ localRegion negative ∨
      ∃ b : Bool, ∃ a : Torus, ‖(a.2 : Plane)‖ < normalRadius ∧
        localPorts negative (b, a) = p := by
  let v := KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius) p
  have hv : v ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius :=
    (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius) p).2
  have hr : normalRadius ≤ portRadius := by norm_num
  have hbounds : ‖v.1‖ ≤ portRadius ∧ ‖v.2‖ ≤ portRadius := by
    rcases hv with h | h
    · exact ⟨h.1, h.2.trans hr⟩
    · exact ⟨h.1.trans hr, h.2⟩
  by_cases hc : v ∈ localSource
  · exact Or.inl hc
  · right
    change ‖v.1‖ < normalRadius ∨ ‖v.2‖ < normalRadius at hp
    rcases hp with hn | hn
    · have hv2 : ‖v.2‖ = portRadius := by
        apply le_antisymm hbounds.2
        by_contra h
        exact hc (Or.inr ⟨hn, lt_of_not_ge h⟩)
      let a : Torus :=
        (⟨KinkyPlumbing.planeTwist negative v.2, by
          apply mem_sphere_zero_iff_norm.mpr
          simpa using hv2⟩,
         ⟨KinkyPlumbing.planeTwist negative v.1, by
          apply mem_closedBall_zero_iff.mpr
          simpa using hn.le⟩)
      refine ⟨true, a, ?_, ?_⟩
      · simpa [a] using hn
      · apply realization_injective negative
        change KinkyPlumbing.signedSwap negative
          (KinkyPlumbing.planeTwist negative v.2,
            KinkyPlumbing.planeTwist negative v.1) = v
        simp
    · have hv1 : ‖v.1‖ = portRadius := by
        apply le_antisymm hbounds.1
        by_contra h
        exact hc (Or.inl ⟨lt_of_not_ge h, hn⟩)
      let a : Torus :=
        (⟨v.1, mem_sphere_zero_iff_norm.mpr hv1⟩,
         ⟨v.2, mem_closedBall_zero_iff.mpr hn.le⟩)
      refine ⟨false, a, hn, ?_⟩
      apply realization_injective negative
      rfl

theorem outsideGood_region_or_port (p : Outside) (hp : p ∈ outsideGood) :
    p ∈ outsideRegion ∨
      ∃ b : Bool, ∃ a : Torus, ‖(a.2 : Plane)‖ < normalRadius ∧
        outsidePort b a = p := by
  have hd (b : Bool) : portRadius ≤ dist (p.1 : Plane) (GlobalSelfPlumbing.center b) := by
    by_contra h
    have hlt := lt_of_not_ge h
    have hnot := p.1.2.2
    apply hnot
    cases b
    · exact Or.inl (by simpa [GlobalSelfPlumbing.center] using hlt)
    · exact Or.inr (by simpa [GlobalSelfPlumbing.center] using hlt)
  by_cases h1 : portRadius < dist (p.1 : Plane) 1
  · by_cases h2 : portRadius < dist (p.1 : Plane) (-1)
    · exact Or.inl ⟨hp.1, h1, h2, hp.2⟩
    · right
      have he : dist (p.1 : Plane) (-1) = portRadius :=
        le_antisymm (le_of_not_gt h2) (by simpa [GlobalSelfPlumbing.center] using hd true)
      let a : Torus :=
        (⟨(p.1 : Plane) - GlobalSelfPlumbing.center true, by
          apply mem_sphere_zero_iff_norm.mpr
          simpa [dist_eq_norm, GlobalSelfPlumbing.center] using he⟩, p.2)
      refine ⟨true, a, hp.2, ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        simp [outsidePort, a]
      · rfl
  · right
    have he : dist (p.1 : Plane) 1 = portRadius :=
      le_antisymm (le_of_not_gt h1) (by simpa [GlobalSelfPlumbing.center] using hd false)
    let a : Torus :=
      (⟨(p.1 : Plane) - GlobalSelfPlumbing.center false, by
        apply mem_sphere_zero_iff_norm.mpr
        simpa [dist_eq_norm, GlobalSelfPlumbing.center] using he⟩, p.2)
    refine ⟨false, a, hp.2, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [outsidePort, a]
    · rfl

theorem localGood_covered (negative : Bool) (p : LocalPatch negative)
    (hp : p ∈ localGood negative) :
    localInclusion negative p ∈ range (localChart negative) ∪
      ⋃ b : Bool, range (GlobalPlumbingSeam.seamMap negative b) := by
  rcases localGood_region_or_port negative p hp with hc | ⟨b, a, ha, rfl⟩
  · left
    rw [range_localChart]
    exact ⟨p, hc, rfl⟩
  · right
    exact mem_iUnion.mpr ⟨b, GlobalPlumbingSeam.localPort_mem_range_seamMap negative b a ha⟩

theorem outsideGood_covered (negative : Bool) (p : Outside)
    (hp : p ∈ outsideGood) :
    outsideInclusion negative p ∈ range (outsideChart negative) ∪
      ⋃ b : Bool, range (GlobalPlumbingSeam.seamMap negative b) := by
  rcases outsideGood_region_or_port p hp with hc | ⟨b, a, ha, rfl⟩
  · left
    rw [range_outsideChart]
    exact ⟨p, hc, rfl⟩
  · right
    exact mem_iUnion.mpr ⟨b, GlobalPlumbingSeam.outsidePort_mem_range_seamMap negative b a ha⟩

theorem interiorSet_covered (negative : Bool) :
    interiorSet negative ⊆ range (localChart negative) ∪ range (outsideChart negative) ∪
      ⋃ b : Bool, range (GlobalPlumbingSeam.seamMap negative b) := by
  rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · rcases localGood_covered negative p hp with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  · rcases outsideGood_covered negative p hp with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def ambientEquiv : Ambient ≃L[ℝ] E4 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [KinkyPlumbing.finrank_ambient, finrank_euclideanSpace_fin])

theorem localChart_mem_interior (negative : Bool) (p : localSource) :
    localChart negative p ∈ interiorSet negative := by
  apply (localInclusion_mem_iff negative _).mpr
  change _ < normalRadius ∨ _ < normalRadius
  rw [realization_localLift]
  exact p.2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

theorem outsideChart_mem_interior (negative : Bool) (p : outsideSource) :
    outsideChart negative p ∈ interiorSet negative :=
  (outsideInclusion_mem_iff negative _).mpr ⟨p.2.1, p.2.2.2.2⟩

theorem seamMap_mem_interior (negative b : Bool) (p : GlobalPlumbingSeam.Source) :
    GlobalPlumbingSeam.seamMap negative b p ∈ interiorSet negative := by
  by_cases hl : p ∈ GlobalPlumbingSeam.lowPiece
  · rw [GlobalPlumbingSeam.seamMap_low negative b ⟨p, hl⟩]
    apply (localInclusion_mem_iff negative _).mpr
    change _ < normalRadius ∨ _ < normalRadius
    rw [GlobalPlumbingSeam.tubeMap_realization]
    cases b
    · exact Or.inr p.2.2.2
    · exact Or.inl (by simpa [GlobalPlumbingSeam.lowTube] using p.2.2.2)
  · rw [GlobalPlumbingSeam.seamMap_high negative b
      ⟨p, GlobalPlumbingSeam.not_low_mem_high hl⟩]
    apply (outsideInclusion_mem_iff negative _).mpr
    refine ⟨?_, p.2.2.2⟩
    change ‖GlobalSelfPlumbing.center b + (p : Ambient).1‖ < 3
    have h := norm_add_le (GlobalSelfPlumbing.center b) (p : Ambient).1
    rw [norm_center] at h
    have hu := p.2.2.1
    norm_num [portRadius, GlobalPlumbingSeam.width] at hu
    linarith

inductive ChartIndex where
  | localPiece
  | outside
  | seam (side : Bool)

def sourceSet : ChartIndex → Set Ambient
  | .localPiece => localSource
  | .outside => outsideSource
  | .seam _ => GlobalPlumbingSeam.source

theorem isOpen_sourceSet (i : ChartIndex) : IsOpen (sourceSet i) := by
  cases i with
  | localPiece => exact isOpen_localSource
  | outside => exact isOpen_outsideSource
  | seam _ => exact GlobalPlumbingSeam.isOpen_source

theorem sourceSet_nonempty (i : ChartIndex) : Nonempty (sourceSet i) := by
  cases i with
  | localPiece =>
    exact ⟨⟨0, Or.inl (by norm_num [KinkyPlumbing.tube, normalRadius, portRadius])⟩⟩
  | outside =>
    exact ⟨⟨0, by norm_num [sourceSet, outsideSource, normalRadius, portRadius]⟩⟩
  | seam _ =>
    exact ⟨⟨((portRadius : Plane), 0), by
      norm_num [sourceSet, GlobalPlumbingSeam.source, GlobalPlumbingSeam.width,
        normalRadius, portRadius]⟩⟩

def chartMap (negative : Bool) : (i : ChartIndex) → sourceSet i → Space negative
  | .localPiece => localChart negative
  | .outside => outsideChart negative
  | .seam b => GlobalPlumbingSeam.seamMap negative b

theorem chartMap_mem_interior (negative : Bool) (i : ChartIndex) (p : sourceSet i) :
    chartMap negative i p ∈ interiorSet negative := by
  cases i with
  | localPiece => exact localChart_mem_interior negative p
  | outside => exact outsideChart_mem_interior negative p
  | seam b => exact seamMap_mem_interior negative b p

def interiorChartMap (negative : Bool) (i : ChartIndex) : sourceSet i → InteriorSpace negative :=
  fun p => ⟨chartMap negative i p, chartMap_mem_interior negative i p⟩

theorem exists_chartMap (negative : Bool) (x : InteriorSpace negative) :
    ∃ i : ChartIndex, x ∈ range (interiorChartMap negative i) := by
  rcases interiorSet_covered negative x.2 with (h | h) | h
  · rcases h with ⟨p, hp⟩
    exact ⟨.localPiece, p, Subtype.ext hp⟩
  · rcases h with ⟨p, hp⟩
    exact ⟨.outside, p, Subtype.ext hp⟩
  · rcases mem_iUnion.mp h with ⟨b, p, hp⟩
    exact ⟨.seam b, p, Subtype.ext hp⟩

def coordinateMap (i : ChartIndex) : sourceSet i → E4 :=
  ambientEquiv ∘ Subtype.val

theorem isOpenEmbedding_coordinateMap (i : ChartIndex) :
    IsOpenEmbedding (coordinateMap i) :=
  ambientEquiv.toHomeomorph.isOpenEmbedding.comp (isOpen_sourceSet i).isOpenEmbedding_subtypeVal

def sourceCoordinateChart (i : ChartIndex) : OpenPartialHomeomorph (sourceSet i) E4 := by
  letI := sourceSet_nonempty i
  exact (isOpenEmbedding_coordinateMap i).toOpenPartialHomeomorph (coordinateMap i)

theorem sourceCoordinateChart_source (i : ChartIndex) :
    (sourceCoordinateChart i).source = univ := by
  let := sourceSet_nonempty i
  exact (isOpenEmbedding_coordinateMap i).toOpenPartialHomeomorph_source (coordinateMap i)

theorem isOpenEmbedding_chartMap (negative : Bool) (i : ChartIndex) :
    IsOpenEmbedding (chartMap negative i) := by
  cases i with
  | localPiece => exact isOpenEmbedding_localChart negative
  | outside => exact isOpenEmbedding_outsideChart negative
  | seam b => exact GlobalPlumbingSeamOpen.isOpenEmbedding_seamMap negative b

theorem isOpenEmbedding_interiorChartMap (negative : Bool) (i : ChartIndex) :
    IsOpenEmbedding (interiorChartMap negative i) :=
  .of_comp _ (isOpenEmbedding_interiorInclusion negative) (isOpenEmbedding_chartMap negative i)

def atlasChart (negative : Bool) (i : ChartIndex) :
    OpenPartialHomeomorph (InteriorSpace negative) E4 :=
  (sourceCoordinateChart i).lift_openEmbedding (isOpenEmbedding_interiorChartMap negative i)

theorem atlasChart_source (negative : Bool) (i : ChartIndex) :
    (atlasChart negative i).source = range (interiorChartMap negative i) := by
  rw [atlasChart, OpenPartialHomeomorph.lift_openEmbedding_source,
    sourceCoordinateChart_source, image_univ]

theorem exists_atlasChart (negative : Bool) (x : InteriorSpace negative) :
    ∃ i : ChartIndex, x ∈ (atlasChart negative i).source := by
  simpa only [atlasChart_source] using exists_chartMap negative x

/-- The actual four charts cover the intrinsic interior, giving its existing
subspace topology a real four-dimensional topological atlas. -/
@[instance_reducible]
def chartedSpaceInterior (negative : Bool) : ChartedSpace E4 (InteriorSpace negative) where
  atlas := range (atlasChart negative)
  chartAt x := atlasChart negative (Classical.choose (exists_atlasChart negative x))
  mem_chart_source x := Classical.choose_spec (exists_atlasChart negative x)
  chart_mem_atlas _x := mem_range_self _

end Poincare4D.GlobalPlumbingInteriorAtlas
