import Submission.P4D.Port436
import Submission.P4D.DualCellCoordinates

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordinates_sum_on_face
    (K : Geometry.SimplicialComplex ℝ E) {e : Finset E} (he : e ∈ K.faces)
    {x : E} (hx : x ∈ convexHull ℝ (e : Set E)) :
    ∑ w ∈ e, barycentricCoordinate K w x = 1 := by
  convert sum_weights hx using 1
  exact Finset.sum_congr rfl fun w hw => by rw [barycentricCoordinate_eq K he hx, ite_eq_left hw]

theorem coordinates_moment_on_face
    (K : Geometry.SimplicialComplex ℝ E) {e : Finset E} (he : e ∈ K.faces)
    {x : E} (hx : x ∈ convexHull ℝ (e : Set E)) :
    ∑ w ∈ e, barycentricCoordinate K w x • w = x := by
  convert sum_weights_smul hx using 1
  exact Finset.sum_congr rfl fun w hw => by rw [barycentricCoordinate_eq K he hx, ite_eq_left hw]

theorem coordinate_vertex
    {K : Geometry.SimplicialComplex ℝ E} {e : Finset E} (he : e ∈ K.faces)
    {v : E} (hv : v ∈ e) (w : E) :
    barycentricCoordinate K w v = if w = v then 1 else 0 := by
  have hvc : v ∈ convexHull ℝ (e : Set E) := subset_convexHull ℝ _ hv
  have hweights := weights_eq (K.indep he) hvc (w := fun u => if u = v then (1 : ℝ) else 0)
    (by simp [Finset.sum_ite_eq' e v, hv])
    (by simp [ite_smul, Finset.sum_ite_eq' e v, hv])
  rw [barycentricCoordinate_eq K he hvc]
  by_cases hw : w ∈ e
  · rw [ite_eq_left hw, hweights w hw]
  · rw [ite_eq_right hw, ite_eq_right (fun h : w = v => hw (h ▸ hv))]

theorem coordinate_le_one_on_face
    (K : Geometry.SimplicialComplex ℝ E) {e : Finset E} (he : e ∈ K.faces)
    {x : E} (hx : x ∈ convexHull ℝ (e : Set E)) {v : E} (hv : v ∈ e) :
    barycentricCoordinate K v x ≤ 1 := by
  rw [← coordinates_sum_on_face K he hx]
  exact Finset.single_le_sum (fun w _ => barycentricCoordinate_nonneg K
    (K.convexHull_subset_space he hx) w) hv

/-- Actual rational recombination of two dual-vertex factors, in the same ambient vector space. -/
noncomputable def recombine (K : Geometry.SimplicialComplex ℝ E) (v y z : E) : E :=
  let a := barycentricCoordinate K v y
  let b := barycentricCoordinate K v z
  (a + b - a * b)⁻¹ • (b • y + a • z - (a * b) • v)

/-- The decisive pointwise producer. The support-separation input is a geometric
face condition; there is no homeomorphism, collar, or desired deformation input. -/
theorem recombine_mem_dualVertex_and_coordinates
    (K : Geometry.SimplicialComplex ℝ E) {e : Finset E} (he : e ∈ K.faces)
    {v y z : E} (hv : v ∈ e)
    (hy : y ∈ convexHull ℝ (e : Set E)) (hz : z ∈ convexHull ℝ (e : Set E))
    (hymax : ∀ w, barycentricCoordinate K w y ≤ barycentricCoordinate K v y)
    (hzmax : ∀ w, barycentricCoordinate K w z ≤ barycentricCoordinate K v z)
    (hsep : ∀ w, w ≠ v → barycentricCoordinate K w y = 0 ∨ barycentricCoordinate K w z = 0) :
    let a := barycentricCoordinate K v y
    let b := barycentricCoordinate K v z
    let d := a + b - a * b
    0 < d ∧
      (∀ w, barycentricCoordinate K w (recombine K v y z) =
        (b * barycentricCoordinate K w y + a * barycentricCoordinate K w z -
          if w = v then a * b else 0) / d) ∧
      recombine K v y z ∈ (dualCell K {v}
        (K.down_closed he (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))).space := by
  dsimp only
  let a := barycentricCoordinate K v y
  let b := barycentricCoordinate K v z
  let d := a + b - a * b
  have hyK := K.convexHull_subset_space he hy
  have hzK := K.convexHull_subset_space he hz
  have ha : 0 < a := coordinate_pos_of_dominates hyK hymax
  have hb : 0 < b := coordinate_pos_of_dominates hzK hzmax
  have ha1 : a ≤ 1 := coordinate_le_one_on_face K he hy hv
  have hd : 0 < d := by
    have h := mul_nonneg hb.le (sub_nonneg.mpr ha1)
    dsimp only [d]
    nlinarith
  let q : E → ℝ := fun w =>
    (b * barycentricCoordinate K w y + a * barycentricCoordinate K w z -
      if w = v then a * b else 0) / d
  have hq0 : ∀ w ∈ e, 0 ≤ q w := by
    intro w hw
    apply div_nonneg _ hd.le
    by_cases hwv : w = v
    · subst w
      change 0 ≤ b * a + a * b - (if v = v then a * b else 0)
      simp only [ite_true]
      nlinarith
    · change 0 ≤ b * barycentricCoordinate K w y + a * barycentricCoordinate K w z -
        (if w = v then a * b else 0)
      rw [ite_eq_right hwv, sub_zero]
      exact add_nonneg (mul_nonneg hb.le (barycentricCoordinate_nonneg K hyK w))
        (mul_nonneg ha.le (barycentricCoordinate_nonneg K hzK w))
  have hq1 : ∑ w ∈ e, q w = 1 := by
    dsimp only [q]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, coordinates_sum_on_face K he hy,
      coordinates_sum_on_face K he hz]
    simp only [Finset.sum_ite_eq' e v, hv, ite_true, mul_one]
    have hnum : b + a - a * b = d := by dsimp only [d]; ring
    rw [hnum, div_self hd.ne']
  have hqx : ∑ w ∈ e, q w • w = recombine K v y z := by
    dsimp only [q, recombine]
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [← Finset.smul_sum]
    congr 1
    simp_rw [sub_smul, add_smul, ite_smul, zero_smul, mul_smul]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum,
      coordinates_moment_on_face K he hy, coordinates_moment_on_face K he hz]
    simp [Finset.sum_ite_eq' e v, hv, a, b]
  have hx : recombine K v y z ∈ convexHull ℝ (e : Set E) :=
    mem_convexHull_iff_exists_weights.mpr ⟨q, hq0, hq1, hqx⟩
  have hwq : ∀ w, barycentricCoordinate K w (recombine K v y z) = q w := by
    intro w
    rw [barycentricCoordinate_eq K he hx]
    by_cases hw : w ∈ e
    · rw [ite_eq_left hw]
      exact weights_eq (K.indep he) hx hq1 hqx w hw
    · rw [ite_eq_right hw]
      dsimp only [q]
      rw [barycentricCoordinate_eq K he hy, barycentricCoordinate_eq K he hz,
        ite_eq_right hw, ite_eq_right (fun h : w = v => hw (h ▸ hv))]
      simp [hw]
  have hqv : q v = a * b / d := by
    dsimp only [q]
    change (b * a + a * b - (if v = v then a * b else 0)) / d = a * b / d
    simp only [ite_true]
    congr 1
    ring
  refine ⟨hd, hwq, ?_⟩
  apply (mem_dualVertex_iff_dominates K _).mpr
  refine ⟨K.convexHull_subset_space he hx, fun w => ?_⟩
  rw [hwq w, hwq v, hqv]
  by_cases hwv : w = v
  · subst w
    rw [hqv]
  · change (_ - (if w = v then a * b else 0)) / d ≤ _
    rw [ite_eq_right hwv, sub_zero]
    apply (div_le_div_iff_of_pos_right hd).mpr
    rcases hsep w hwv with hwy | hwz
    · rw [hwy, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (hzmax w) ha.le
    · rw [hwz, mul_zero, add_zero]
      calc b * barycentricCoordinate K w y ≤ b * a :=
        mul_le_mul_of_nonneg_left (hymax w) hb.le
        _ = a * b := mul_comm _ _

end EdwardsKirbyDerivedHandlePair
