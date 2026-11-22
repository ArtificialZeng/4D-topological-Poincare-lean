import I5XPlanarZeroCollar

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem innermostSubdiskLeaf_of_innermostContour (h : innermostContourLeaf) :
    I5C.InnermostSubdiskLeaf U := by
  intro X N B D hL
  let f : Disk 2 → ℝ := N.ρ ∘ D.map
  let g : Disk 2 → ℝ := fun z => f z - N.c
  obtain ⟨hg, hcompact, hn, hr⟩ := paired_contour_input D hL
  obtain ⟨e, he, hei, hed, heK, heS, heB⟩ := h g hg hcompact hn hr
  have hLevel : contourLevel g = I5C.interiorMeet X D := contourLevel_paired_eq D
  have heb : e '' sphere 0 1 ⊆ I5C.interiorMeet X D := hLevel ▸ heS
  let q : Disk 2 → ℝ := g ∘ e
  have hq : ContDiff ℝ ∞ q := hg.comp he
  have hq₀ (z : Disk 2) (hz : z ∈ sphere 0 1) : q z = 0 :=
    (heS (mem_image_of_mem e hz)).2
  have hqB (z : Disk 2) (hz : z ∈ ball 0 1) : q z ≠ 0 := by
    intro hqz
    exact disjoint_left.mp heB (mem_image_of_mem e hz)
      ⟨heK (mem_image_of_mem _ (ball_subset_closedBall hz)), hqz⟩
  have hqreg (z : Disk 2) (hz : z ∈ sphere 0 1) : fderiv ℝ q z ≠ 0 := by
    rw [show q = g ∘ e from rfl,
      fderiv_comp z (g := g) (f := e) (hg.differentiable (by simp) _) (he.differentiable (by simp) _)]
    intro heq
    apply hr (e z) (heS (mem_image_of_mem e hz))
    apply ContinuousLinearMap.ext
    intro v
    have hs : Surjective (fderiv ℝ e z) :=
      LinearMap.injective_iff_surjective.mp (hed z (sphere_subset_closedBall hz))
    obtain ⟨w, rfl⟩ := hs v
    exact DFunLike.congr_fun heq w
  obtain ⟨R₁, hR₁, hOpen⟩ := planar_open_enlargement he hed isOpen_ball heK
  obtain ⟨R₂, hR₂, hClean⟩ := planar_exterior_zero_free hq hq₀ hqreg
  let R := min R₁ R₂
  have hR : 1 < R := lt_min hR₁ hR₂
  let V := e '' ball 0 R
  obtain ⟨hV, hVV⟩ := hOpen R (min_le_left _ _)
  have hcover : e '' closedBall 0 1 ⊆ V := image_mono (closedBall_subset_ball hR)
  have hzero (z : Disk 2) (hz : z ∈ ball 0 R) : q z = 0 ↔ z ∈ sphere 0 1 := by
    refine ⟨fun hzq => ?_, hq₀ z⟩
    have hzle : ‖z‖ ≤ 1 := by
      by_contra hn'
      exact hClean z ⟨ball_subset_ball (min_le_right _ _) hz,
        fun h => hn' (mem_closedBall_zero_iff.mp h)⟩ hzq
    have hzge : 1 ≤ ‖z‖ := le_of_not_gt fun hi => hqB z (mem_ball_zero_iff.mpr hi) hzq
    exact mem_sphere_zero_iff_norm.mpr (le_antisymm hzle hzge)
  have hDeriv (z : Disk 2) : fderiv ℝ q z = fderiv ℝ (f ∘ e) z := by
    let h' : ContDiff ℝ ∞ (f ∘ e) := ((N.smooth.comp D.smooth).contDiff.comp he)
    exact ((h'.differentiable (by simp) z).hasFDerivAt.sub_const N.c).fderiv
  have hneg (z : Disk 2) (hz : q z < 0) : D.map (e z) ∈ Xᶜ := by
    intro hm
    exact (not_le.mpr (sub_neg.mp hz)) ((Set.ext_iff.mp N.eq _).mp hm)
  have hpos (z : Disk 2) (hz : 0 < q z) : D.map (e z) ∈ interior X := by
    rw [neat_interior_eq N]
    exact sub_pos.mp hz
  have hout (w : Disk 2) (hw : w ∈ V \ e '' closedBall 0 1) :
      ∃ z ∈ ball 0 R \ closedBall 0 1, e z = w := by
    obtain ⟨z, hz, hz'⟩ := hw.1
    exact ⟨z, ⟨hz, fun hm => hw.2 ⟨z, hm, hz'⟩⟩, hz'⟩
  obtain ⟨hin, hcollar, ht⟩ | ⟨hin, hcollar, ht⟩ :=
    radial_signs_of_regular_circle hR hq hzero hqreg
  · refine ⟨.subtract, e, V, he.contMDiff, hei, hed, heK, hV, hVV, hcover, heb, ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact hpos z (hin z hz)
    · intro z hz
      change fderiv ℝ (f ∘ e) z z < 0
      rw [← hDeriv]
      exact ht z hz
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hout w hw
      exact hneg z (hcollar z hz)
  · refine ⟨.attach, e, V, he.contMDiff, hei, hed, heK, hV, hVV, hcover, heb, ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact hneg z (hin z hz)
    · intro z hz
      change 0 < fderiv ℝ (f ∘ e) z z
      rw [← hDeriv]
      exact ht z hz
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hout w hw
      exact hpos z (hcollar z hz)

theorem rankCostAtLeastTwo_of_innermostContour (h : innermostContourLeaf) :
    rankedTradeCostAtLeastTwoTarget U :=
  rankCostAtLeastTwo_of_paired_subdisk (innermostSubdiskLeaf_of_innermostContour h)

theorem i5GeometryW_of_disk_approximation_and_innermostContour
    (R : OriginalRealization U) (hDisks : I5C.TransverseDiskApproximationLeaf U)
    (hContour : innermostContourLeaf) : i5GeometryW R :=
  i5GeometryW_of_paired_disk_leaves R hDisks (innermostSubdiskLeaf_of_innermostContour hContour)

end Poincare4D.H1.Handle.I5X
