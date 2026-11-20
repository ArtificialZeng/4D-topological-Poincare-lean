import A2GRealizationTubes
import A2GCollarTopology
import A2GCollarSmooth

/-!
# Realization-adapted smooth closed boundary collar on `W U`

Constructs `realizationBoundaryCollar (R : OriginalRealization U) : BoundaryCollar U` and its
width-three smooth closed extension `realizationWidthThreeMap R`, certifying:
* exact frozen `BoundaryCollar U` of width two,
* closed embedding with exact interior `univ ×ˢ [0, 2)` and exact frontier `univ ×ˢ {2}`,
* disjoint bottom and top face collars,
* `ContMDiff nativeModel nativeModel ∞` and injective `mfderiv` at every point on both faces
  with respect to `CappedBoundary.cappedChartedSpace`,
* exact affine compatibility with `R.function` and noncriticality on the entire collar.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2G
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open NativeComparisonTransport DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem realizationBottom_mem_nhd (R : OriginalRealization U) (p : P) (a : Set.Icc (0 : ℝ) 3) :
    collarBottom U 3 (realizationBottomWidth R) (realizationBottomWidth_bounds R) (p, a) ∈
      R.data.bottom_neighborhood ∩ R.data.neighborhood := by
  by_cases h0 : R.bottom_function p ≤ 0
  · have hle : realizationBottomWidth R p ≤ bottomTubeEps R 0 :=
      shrinkFn_le_zero (bottomTubeEps_pos R) _
    have hmul : (a : ℝ) * realizationBottomWidth R p ≤ 3 * bottomTubeEps R 0 := by
      have ha1 : (a : ℝ) * realizationBottomWidth R p ≤ 3 * realizationBottomWidth R p :=
        mul_le_mul_of_nonneg_right a.property.2 (realizationBottomWidth_bounds R p).1.le
      linarith
    exact (exists_bottom_tube R 0).choose_spec.2.2 _
      (show R.bottom_function p ≤ ((0 : ℕ) : ℝ) by simpa using h0) hmul
  · have hpos : 0 < R.bottom_function p := lt_of_not_ge h0
    let k : ℕ := Nat.floor (R.bottom_function p)
    have hkle : (k : ℝ) ≤ R.bottom_function p := Nat.floor_le hpos.le
    have hlt : R.bottom_function p ≤ ((k + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one (R.bottom_function p)).le
    have hle : realizationBottomWidth R p ≤ bottomTubeEps R (k + 1) :=
      shrinkFn_le_of_nat_le (bottomTubeEps_pos R) k hkle
    have hmul : (a : ℝ) * realizationBottomWidth R p ≤ 3 * bottomTubeEps R (k + 1) := by
      have ha1 : (a : ℝ) * realizationBottomWidth R p ≤ 3 * realizationBottomWidth R p :=
        mul_le_mul_of_nonneg_right a.property.2 (realizationBottomWidth_bounds R p).1.le
      linarith
    exact (exists_bottom_tube R (k + 1)).choose_spec.2.2 _ hlt hmul

theorem realizationTop_mem_nhd (R : OriginalRealization U) (u : U) (a : Set.Icc (0 : ℝ) 3) :
    collarTop U 3 (realizationTopWidth R) (realizationTopWidth_bounds R) (u, a) ∈
      R.data.top_neighborhood ∩ R.data.neighborhood := by
  by_cases h0 : R.top_function u ≤ 0
  · have hle : realizationTopWidth R u ≤ topTubeEps R 0 :=
      shrinkFn_le_zero (topTubeEps_pos R) _
    have hmul : 1 - 3 * topTubeEps R 0 ≤ 1 - (a : ℝ) * realizationTopWidth R u := by
      have ha1 : (a : ℝ) * realizationTopWidth R u ≤ 3 * realizationTopWidth R u :=
        mul_le_mul_of_nonneg_right a.property.2 (realizationTopWidth_bounds R u).1.le
      linarith
    exact (exists_top_tube R 0).choose_spec.2.2 u _ (by simpa [topSublevel] using h0) rfl hmul
  · have hpos : 0 < R.top_function u := lt_of_not_ge h0
    let k : ℕ := Nat.floor (R.top_function u)
    have hkle : (k : ℝ) ≤ R.top_function u := Nat.floor_le hpos.le
    have hlt : R.top_function u ≤ ((k + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one (R.top_function u)).le
    have hle : realizationTopWidth R u ≤ topTubeEps R (k + 1) :=
      shrinkFn_le_of_nat_le (topTubeEps_pos R) k hkle
    have hmul : 1 - 3 * topTubeEps R (k + 1) ≤ 1 - (a : ℝ) * realizationTopWidth R u := by
      have ha1 : (a : ℝ) * realizationTopWidth R u ≤ 3 * realizationTopWidth R u :=
        mul_le_mul_of_nonneg_right a.property.2 (realizationTopWidth_bounds R u).1.le
      linarith
    exact (exists_top_tube R (k + 1)).choose_spec.2.2 u _ hlt rfl hmul

/-- The realization-adapted smooth closed width-two `BoundaryCollar U`. -/
def realizationBoundaryCollar (R : OriginalRealization U) : BoundaryCollar U :=
  variableBoundaryCollar U
    (contMDiff_realizationBottomWidth R).continuous
    (contMDiff_realizationTopWidth R).continuous
    (realizationBottomWidth_bounds2 R)
    (realizationTopWidth_bounds2 R)

/-- Width-three smooth closed collar extending `realizationBoundaryCollar R`. -/
def realizationWidthThreeMap (R : OriginalRealization U) :
    C((P ⊕ U) × Set.Icc (0 : ℝ) 3, W U) :=
  collarCMap U
    (contMDiff_realizationBottomWidth R).continuous
    (contMDiff_realizationTopWidth R).continuous
    (realizationBottomWidth_bounds R)
    (realizationTopWidth_bounds R)

theorem realizationWidthThree_extends (R : OriginalRealization U) (m : P ⊕ U)
    (a : Set.Icc (0 : ℝ) 2) :
    realizationWidthThreeMap R (m, ⟨a.val, a.property.1, by linarith [a.property.2]⟩) =
      (realizationBoundaryCollar R).map (m, a) := by
  cases m <;> rfl

theorem realizationWidthThree_isClosedEmbedding (R : OriginalRealization U) :
    IsClosedEmbedding (realizationWidthThreeMap R) :=
  isClosedEmbedding_collarFun U (by norm_num)
    (contMDiff_realizationBottomWidth R).continuous
    (contMDiff_realizationTopWidth R).continuous
    (realizationBottomWidth_bounds R)
    (realizationTopWidth_bounds R)
    (realizationTopWidth_vanish R)

theorem realizationBoundaryCollar_isClosedEmbedding (R : OriginalRealization U) :
    IsClosedEmbedding (realizationBoundaryCollar R).map :=
  isClosedEmbedding_collarFun U (by norm_num)
    (contMDiff_realizationBottomWidth R).continuous
    (contMDiff_realizationTopWidth R).continuous
    (realizationBottomWidth_bounds2 R)
    (realizationTopWidth_bounds2 R)
    (realizationTopWidth_vanish R)

theorem realizationBoundaryCollar_disjoint_faces (R : OriginalRealization U) :
    Disjoint
      (range (fun q : P × Set.Icc (0 : ℝ) 2 => (realizationBoundaryCollar R).map (Sum.inl q.1, q.2)))
      (range (fun q : U × Set.Icc (0 : ℝ) 2 => (realizationBoundaryCollar R).map (Sum.inr q.1, q.2))) :=
  collarBottom_top_disjoint U (realizationBottomWidth_bounds2 R) (realizationTopWidth_bounds2 R)

theorem realizationBoundaryCollar_interior (R : OriginalRealization U) :
    interior (range (realizationBoundaryCollar R).map) =
      (realizationBoundaryCollar R).map '' (univ ×ˢ {a : Set.Icc (0 : ℝ) 2 | (a : ℝ) < 2}) :=
  interior_range_collarFun U (by norm_num)
    (contMDiff_realizationBottomWidth R).continuous
    (contMDiff_realizationTopWidth R).continuous
    (realizationBottomWidth_bounds2 R)
    (realizationTopWidth_bounds2 R)

theorem realizationBoundaryCollar_frontier (R : OriginalRealization U) :
    frontier (range (realizationBoundaryCollar R).map) =
      (realizationBoundaryCollar R).map '' (univ ×ˢ {⟨2, by norm_num⟩}) :=
  frontier_range_collarFun U (by norm_num)
    (contMDiff_realizationBottomWidth R).continuous
    (contMDiff_realizationTopWidth R).continuous
    (realizationBottomWidth_bounds2 R)
    (realizationTopWidth_bounds2 R)
    (realizationTopWidth_vanish R)

private instance fact_zero_lt_two : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
private instance fact_zero_lt_three : Fact ((0 : ℝ) < 3) := ⟨by norm_num⟩

theorem realizationBoundaryCollar_bottom_smooth (R : OriginalRealization U) :
    ContMDiff nativeModel nativeModel ∞
      (fun q : P × Set.Icc (0 : ℝ) 2 => (realizationBoundaryCollar R).map (Sum.inl q.1, q.2)) :=
  contMDiff_collarBottom U (contMDiff_realizationBottomWidth R) (realizationBottomWidth_bounds2 R)

theorem realizationBoundaryCollar_top_smooth (R : OriginalRealization U) :
    ContMDiff nativeModel nativeModel ∞
      (fun q : U × Set.Icc (0 : ℝ) 2 => (realizationBoundaryCollar R).map (Sum.inr q.1, q.2)) :=
  contMDiff_collarTop U (contMDiff_realizationTopWidth R) (realizationTopWidth_bounds2 R)

theorem realizationBoundaryCollar_bottom_immersion (R : OriginalRealization U)
    (q : P × Set.Icc (0 : ℝ) 2) :
    Injective (mfderiv nativeModel nativeModel
      (fun z : P × Set.Icc (0 : ℝ) 2 => (realizationBoundaryCollar R).map (Sum.inl z.1, z.2)) q) :=
  mfderiv_collarBottom_injective U (contMDiff_realizationBottomWidth R)
    (realizationBottomWidth_bounds2 R) q

theorem realizationBoundaryCollar_top_immersion (R : OriginalRealization U)
    (q : U × Set.Icc (0 : ℝ) 2) :
    Injective (mfderiv nativeModel nativeModel
      (fun z : U × Set.Icc (0 : ℝ) 2 => (realizationBoundaryCollar R).map (Sum.inr z.1, z.2)) q) :=
  mfderiv_collarTop_injective U (contMDiff_realizationTopWidth R)
    (realizationTopWidth_bounds2 R) q

theorem realizationWidthThree_bottom_smooth (R : OriginalRealization U) :
    ContMDiff nativeModel nativeModel ∞
      (fun q : P × Set.Icc (0 : ℝ) 3 => realizationWidthThreeMap R (Sum.inl q.1, q.2)) :=
  contMDiff_collarBottom U (contMDiff_realizationBottomWidth R) (realizationBottomWidth_bounds R)

theorem realizationWidthThree_top_smooth (R : OriginalRealization U) :
    ContMDiff nativeModel nativeModel ∞
      (fun q : U × Set.Icc (0 : ℝ) 3 => realizationWidthThreeMap R (Sum.inr q.1, q.2)) :=
  contMDiff_collarTop U (contMDiff_realizationTopWidth R) (realizationTopWidth_bounds R)

theorem realizationBoundaryCollar_level_bottom (R : OriginalRealization U)
    (p : P) (a : Set.Icc (0 : ℝ) 2) :
    R.function ((realizationBoundaryCollar R).map (Sum.inl p, a)) =
      R.bottom_function p + (a : ℝ) * realizationBottomWidth R p :=
  R.data.bottom_form (realizationBottom_mem_nhd R p ⟨a.val, a.property.1, by linarith [a.property.2]⟩).1

theorem realizationBoundaryCollar_level_top (R : OriginalRealization U)
    (u : U) (a : Set.Icc (0 : ℝ) 2) :
    R.function ((realizationBoundaryCollar R).map (Sum.inr u, a)) =
      R.top_function u + (a : ℝ) * realizationTopWidth R u := by
  classical
  let a3 : Set.Icc (0 : ℝ) 3 := ⟨a.val, a.property.1, by linarith [a.property.2]⟩
  have h := R.data.top_form (realizationTop_mem_nhd R u a3).1
  dsimp only [collarTop] at h
  rw [dite_eq_left u.property] at h
  change R.function ((realizationBoundaryCollar R).map (Sum.inr u, a)) =
    R.top_function u + (1 - (1 - (a : ℝ) * realizationTopWidth R u)) at h
  linarith

theorem realizationBoundaryCollar_noncritical (R : OriginalRealization U)
    {z : W U} (hz : z ∈ range (realizationBoundaryCollar R).map) :
    ¬ IsCriticalPointAt nativeModel R.function z := by
  obtain ⟨⟨p | u, a⟩, rfl⟩ := hz
  · exact R.data.noncritical _
      (realizationBottom_mem_nhd R p ⟨a.val, a.property.1, by linarith [a.property.2]⟩).2
  · exact R.data.noncritical _
      (realizationTop_mem_nhd R u ⟨a.val, a.property.1, by linarith [a.property.2]⟩).2

end Poincare4D.A2G
