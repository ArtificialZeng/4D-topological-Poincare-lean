import R11FRelativeProduct
import R11FCanonicalUse
import R11FLevelInterior

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port
open FiniteBranchingPlumbingTower
open ManifoldRelativeImmersion (JFour)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

section Necessity
variable {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree}
  {ρ : ThreadingRequestR3 R S₀ S₁ Q}
  {c : ReturnedChartR3 ρ} {g : C(disk (2 * rootR Q),S₁)} {D A : Set S₁} {p q : S₁}
  (f : MarkedProductFit c g D A p q)

theorem MarkedProductFit.open_covers :
    range g ⊆ f.adapted.chart.target ∧ range c.returned.chart ⊆ f.adapted.chart.target := by
  constructor
  · rintro _ ⟨z,rfl⟩
    have hz : (z.val,0) ∈ closedBall (0 : ℂ) (2 * rootR Q) ×ˢ closedBall (0 : ℂ) ρ.radius :=
      ⟨z.property,mem_closedBall_self ρ.radius_ok.1.le⟩
    rw [← f.center_read z]
    exact f.adapted.chart.map_source (f.adapted.room (f.in_room hz))
  · rintro _ ⟨z,rfl⟩
    have hr : 0 ≤ rootR Q := (FiniteKinkPorts.outerRadius_pos _).le
    have hz₀ := mem_closedBall_zero_iff.mp z.1.property
    have hz : (z.1.val,z.2.val) ∈ closedBall (0 : ℂ) (2 * rootR Q) ×ˢ closedBall (0 : ℂ) ρ.radius :=
      ⟨mem_closedBall_zero_iff.mpr (hz₀.trans (by linarith)),z.2.property⟩
    rw [← f.handle_read z]
    exact f.adapted.chart.map_source (f.adapted.room (f.in_room hz))

include f in
theorem MarkedProductFit.interior_disk_return [ChartedSpace (EuclideanHalfSpace 4) S₁] :
    (∀ x ∈ range g, JFour.IsInteriorPoint x) ∧
    (∀ x ∈ range c.returned.chart, JFour.IsInteriorPoint x) :=
  ⟨fun _ h => interior_of_open_standard_chart f.adapted.chart (f.open_covers.1 h),
    fun _ h => interior_of_open_standard_chart f.adapted.chart (f.open_covers.2 h)⟩

end Necessity

variable {seed : OriginalRealization U} (C : CanonicalReturns seed)

abbrev CanonicalBRelativeProductAtlas (i : ℕ) (j : C.BIndex i) :=
  RelativeProductAtlas _ _ (C.bReturn i j).returned.chart (canonicalBGlue C i j).glue
    (range (C.bD i j)) (range (C.bA i j)) (C.bFirst i j) (C.bSecond i j)

abbrev CanonicalXRelativeProductAtlas (i : ℕ) (j : C.XIndex i) :=
  RelativeProductAtlas _ _ (C.xReturn i j).returned.chart (canonicalXGlue C i j).glue
    (range (C.xD i j)) (range (C.xA i j)) (C.xFirst i j) (C.xSecond i j)

theorem canonicalB_fit_iff_relative_product_atlas (i : ℕ) (j : C.BIndex i) :
    canonicalBProductFitLeaf C i j ↔ Nonempty (CanonicalBRelativeProductAtlas C i j) :=
  productFit_iff_relativeAtlas

theorem canonicalX_fit_iff_relative_product_atlas (i : ℕ) (j : C.XIndex i) :
    canonicalXProductFitLeaf C i j ↔ Nonempty (CanonicalXRelativeProductAtlas C i j) :=
  productFit_iff_relativeAtlas

/-- The fitted witness provides a Euclidean ambient chart around the
whole actual disk and also around the full original compact return. -/
theorem canonicalB_fit_has_open_disk_and_return (i : ℕ) (j : C.BIndex i)
    (h : canonicalBProductFitLeaf C i j) :
    ∃ E : OpenPartialHomeomorph Standard (C.h3.toR3.T.N (i+1) 7),
      range (canonicalBGlue C i j).glue ⊆ E.target ∧
      range (C.bReturn i j).returned.chart ⊆ E.target := by
  obtain ⟨f⟩ := h
  exact ⟨f.adapted.chart,f.open_covers⟩

/-- Make the choices once. The rooms, moves and belts below all use
this exact atlas. -/
def canonicalChartsOfRelativeProducts
    (hb : ∀ i j, Nonempty (CanonicalBRelativeProductAtlas C i j))
    (hx : ∀ i j, Nonempty (CanonicalXRelativeProductAtlas C i j)) : CanonicalChartFamily C where
  b := fun i j => (canonicalB_marked_of_fit C i j
    ⟨markedProductFitOfAtlas (hb i j).some⟩).some
  x := fun i j => (canonicalX_marked_of_fit C i j
    ⟨markedProductFitOfAtlas (hx i j).some⟩).some

/-- Assembly in which the two fit proofs are supplied by the common pasting
lemma. Production of the compatible relative atlases is the open input. -/
theorem canonical_h5_of_relative_products
    (hb : ∀ i j, Nonempty (CanonicalBRelativeProductAtlas C i j))
    (hx : ∀ i j, Nonempty (CanonicalXRelativeProductAtlas C i j))
    (rooms : CanonicalRooms C (canonicalChartsOfRelativeProducts C hb hx))
    (moves : CanonicalExtensions C (canonicalChartsOfRelativeProducts C hb hx))
    (belts : canonicalFinalBeltsLeaf C moves) : Nonempty (CanonicalH5Output C) :=
  canonical_h5_of_leaves C (canonicalChartsOfRelativeProducts C hb hx) rooms moves belts

/-- The upstream active witness stays an explicit hypothesis. -/
theorem canonical_active_h5_of_relative_products (h : actualActiveReturns seed) :
    let K := (canonicalReturns h).returns
    ∀ (hb : ∀ i j, Nonempty (CanonicalBRelativeProductAtlas K i j))
      (hx : ∀ i j, Nonempty (CanonicalXRelativeProductAtlas K i j)),
      let A := canonicalChartsOfRelativeProducts K hb hx
      CanonicalRooms K A → ∀ m : CanonicalExtensions K A,
        canonicalFinalBeltsLeaf K m → Nonempty (CanonicalH5Output K) :=
  fun hb hx rooms m belts => canonical_h5_of_relative_products _ hb hx rooms m belts

end Poincare4D.R11F
