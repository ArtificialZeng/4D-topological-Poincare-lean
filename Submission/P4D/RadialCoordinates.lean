import Submission.P4D.Port436
import Submission.P4D.OtherCoordinateMaximum

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centered radial scaling is checked in an actual original simplex even when
the multiplier exceeds one. Nonnegativity of the new center is explicit. -/
theorem radial_coordinates
    (L : Geometry.SimplicialComplex ℝ E) {e : Finset E} (he : e ∈ L.faces)
    {v x : E} (hv : v ∈ e) (hx : x ∈ convexHull ℝ (e : Set E)) {t : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ 1 - t + t * barycentricCoordinate L v x) :
    v + t • (x - v) ∈ convexHull ℝ (e : Set E) ∧
      ∀ w, barycentricCoordinate L w (v + t • (x - v)) =
        (if w = v then 1 - t else 0) + t * barycentricCoordinate L w x := by
  let q : E → ℝ := fun w => (if w = v then 1 - t else 0) + t * barycentricCoordinate L w x
  have hxL := L.convexHull_subset_space he hx
  have hq0 : ∀ w ∈ e, 0 ≤ q w := by
    intro w _
    by_cases hw : w = v
    · subst w
      simpa only [q, ite_true] using hc
    · simp only [q, ite_eq_right hw, zero_add]
      exact mul_nonneg ht (barycentricCoordinate_nonneg L hxL w)
  have hq1 : ∑ w ∈ e, q w = 1 := by
    dsimp only [q]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, coordinates_sum_on_face L he hx]
    simp [Finset.sum_ite_eq' e v, hv]
  have hqx : ∑ w ∈ e, q w • w = v + t • (x - v) := by
    dsimp only [q]
    simp_rw [add_smul, ite_smul, zero_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, coordinates_moment_on_face L he hx]
    simp only [Finset.sum_ite_eq' e v, hv, ite_true, sub_smul, one_smul, smul_sub]
    abel
  have hy := mem_convexHull_iff_exists_weights.mpr ⟨q, hq0, hq1, hqx⟩
  refine ⟨hy, fun w => ?_⟩
  rw [barycentricCoordinate_eq L he hy]
  by_cases hw : w ∈ e
  · rw [ite_eq_left hw]
    exact weights_eq (L.indep he) hy hq1 hqx w hw
  · rw [ite_eq_right hw, barycentricCoordinate_eq L he hx, ite_eq_right hw,
      ite_eq_right (fun h : w = v => hw (h ▸ hv))]
    simp

variable (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (v : E)

theorem otherMaximum_scaled {x y : E} (hx : x ∈ L.space) (hy : y ∈ L.space)
    {t : ℝ} (ht : 0 ≤ t)
    (hcoords : ∀ w, w ≠ v → barycentricCoordinate L w y = t * barycentricCoordinate L w x) :
    otherMaximum L v y = t * otherMaximum L v x := by
  apply le_antisymm
  · apply (otherMaximum_le_iff L v (mul_nonneg ht (otherMaximum_nonneg L v x))).mpr
    intro w _ hwv
    rw [hcoords w hwv]
    exact mul_le_mul_of_nonneg_left (coordinate_le_otherMaximum L v hx hwv) ht
  · obtain ⟨w, _, hmax⟩ := (insert v (simplicialComplexVertices L)).exists_mem_eq_sup'
      (Finset.insert_nonempty _ _) (fun w => if w = v then (0 : ℝ) else barycentricCoordinate L w x)
    change otherMaximum L v x = _ at hmax
    by_cases hwv : w = v
    · rw [ite_eq_left hwv] at hmax
      rw [hmax, mul_zero]
      exact otherMaximum_nonneg L v y
    · rw [ite_eq_right hwv] at hmax
      rw [hmax, ← hcoords w hwv]
      exact coordinate_le_otherMaximum L v hy hwv

theorem positiveCenter_radial
    {x : E} (hx : x ∈ positiveCenter L v) {t : ℝ} (ht : 0 ≤ t)
    (hc : 0 < 1 - t + t * barycentricCoordinate L v x) :
    v + t • (x - v) ∈ positiveCenter L v ∧
      barycentricCoordinate L v (v + t • (x - v)) = 1 - t + t * barycentricCoordinate L v x ∧
      otherMaximum L v (v + t • (x - v)) = t * otherMaximum L v x := by
  obtain ⟨e, he, hxe⟩ := L.mem_space_iff.mp hx.1
  have hve := vertex_mem_face_of_positiveCenter hx he hxe
  obtain ⟨hy, hcoords⟩ := radial_coordinates L he hve hxe ht hc.le
  have hyL := L.convexHull_subset_space he hy
  have hc' : barycentricCoordinate L v (v + t • (x - v)) =
      1 - t + t * barycentricCoordinate L v x := by simpa only [ite_true] using hcoords v
  refine ⟨⟨hyL, hc' ▸ hc⟩, hc', otherMaximum_scaled L v hx.1 hyL ht ?_⟩
  intro w hwv
  simpa only [ite_eq_right hwv, zero_add] using hcoords w

end EdwardsKirbyExpandedDerivedChart
