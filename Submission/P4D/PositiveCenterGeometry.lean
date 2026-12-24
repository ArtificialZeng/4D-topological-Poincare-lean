import Submission.P4D.Port436
import Submission.P4D.ActualProductHomeomorph
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.OpenStar

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def positiveCenter (L : Geometry.SimplicialComplex ℝ E) (v : E) : Set E :=
  {x | x ∈ L.space ∧ 0 < barycentricCoordinate L v x}

theorem positiveCenter_eq_openStar (L : Geometry.SimplicialComplex ℝ E) (v : E) :
    positiveCenter L v = openStar L v := by
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨hx, ?_⟩
    intro havoid
    obtain ⟨e, ⟨he, hve⟩, hxe⟩ := mem_iUnion₂.mp havoid
    rw [barycentricCoordinate_eq L he hxe, ite_eq_right hve] at hc
    exact lt_irrefl 0 hc
  · rintro ⟨hx, havoid⟩
    obtain ⟨e, he, hxe⟩ := exists_face_mem_openSimplex L hx
    have hve : v ∈ e := by
      by_contra hnot
      exact havoid (mem_iUnion₂.mpr ⟨e, ⟨he, hnot⟩, openSimplex_subset_convexHull _ hxe⟩)
    exact ⟨hx, coordinate_pos_of_openSimplex he hxe hve⟩

theorem vertex_mem_face_of_positiveCenter
    {L : Geometry.SimplicialComplex ℝ E} {v x : E} (hx : x ∈ positiveCenter L v)
    {e : Finset E} (he : e ∈ L.faces) (hxe : x ∈ convexHull ℝ (e : Set E)) : v ∈ e := by
  by_contra hnot
  have hc := hx.2
  rw [barycentricCoordinate_eq L he hxe, ite_eq_right hnot] at hc
  exact lt_irrefl 0 hc

theorem positiveCenter_projection
    (L A : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hA : A.faces ⊆ L.faces) {v x : E} (hvA : {v} ∈ A.faces)
    (hx : x ∈ positiveCenter L v)
    (hfilter : ∀ e ∈ L.faces, v ∈ e → e.filter (· ∈ A.vertices) ∈ A.faces) :
    0 < subcomplexBarycentricMass L A x ∧
      subcomplexBarycentricProjection L A x ∈ positiveCenter A v := by
  obtain ⟨e, he, hxe⟩ := L.mem_space_iff.mp hx.1
  have hve := vertex_mem_face_of_positiveCenter hx he hxe
  have hvf : v ∈ e.filter (· ∈ A.vertices) := Finset.mem_filter.mpr ⟨hve, hvA⟩
  have hm : 0 < subcomplexBarycentricMass L A x := by
    rw [subcomplexBarycentricMass_eq_sum_filter L A he hxe]
    have hvw : 0 < weights e x v := by
      simpa only [barycentricCoordinate_eq L he hxe, ite_eq_left hve] using hx.2
    exact hvw.trans_le (Finset.single_le_sum (fun w hw => weights_nonneg hxe
      (Finset.mem_filter.mp hw).1) hvf)
  have hp : subcomplexBarycentricProjection L A x ∈ A.space :=
    A.convexHull_subset_space (hfilter e he hve)
      (subcomplexBarycentricProjection_mem_convexHull_filter L A he hxe hm)
  refine ⟨hm, hp, ?_⟩
  rw [coordinate_subcomplex_eq hA hp, coordinate_projection L A hx.1 hm,
    ite_eq_left (show v ∈ A.vertices from hvA)]
  exact mul_pos (inv_pos.mpr hm) hx.2

/-- No maximum-weight hypothesis is needed for positive-center recombination. -/
theorem positiveCenter_recombine_coordinates
    (L : Geometry.SimplicialComplex ℝ E) {e : Finset E} (he : e ∈ L.faces)
    {v y z : E} (hv : v ∈ e)
    (hy : y ∈ convexHull ℝ (e : Set E)) (hz : z ∈ convexHull ℝ (e : Set E))
    (ha : 0 < barycentricCoordinate L v y) (hb : 0 < barycentricCoordinate L v z) :
    let a := barycentricCoordinate L v y
    let b := barycentricCoordinate L v z
    let d := a + b - a * b
    0 < d ∧
      (∀ w, barycentricCoordinate L w (recombine L v y z) =
        (b * barycentricCoordinate L w y + a * barycentricCoordinate L w z -
          if w = v then a * b else 0) / d) ∧
      recombine L v y z ∈ positiveCenter L v := by
  dsimp only
  let a := barycentricCoordinate L v y
  let b := barycentricCoordinate L v z
  let d := a + b - a * b
  have hyL := L.convexHull_subset_space he hy
  have hzL := L.convexHull_subset_space he hz
  have ha1 : a ≤ 1 := coordinate_le_one_on_face L he hy hv
  have hd : 0 < d := by
    have h := mul_nonneg hb.le (sub_nonneg.mpr ha1)
    dsimp only [d]
    nlinarith
  let q : E → ℝ := fun w =>
    (b * barycentricCoordinate L w y + a * barycentricCoordinate L w z -
      if w = v then a * b else 0) / d
  have hq0 : ∀ w ∈ e, 0 ≤ q w := by
    intro w hw
    apply div_nonneg _ hd.le
    by_cases hwv : w = v
    · subst w
      change 0 ≤ b * a + a * b - (if v = v then a * b else 0)
      simp only [ite_true]
      nlinarith
    · change 0 ≤ b * barycentricCoordinate L w y + a * barycentricCoordinate L w z -
        (if w = v then a * b else 0)
      rw [ite_eq_right hwv, sub_zero]
      exact add_nonneg (mul_nonneg hb.le (barycentricCoordinate_nonneg L hyL w))
        (mul_nonneg ha.le (barycentricCoordinate_nonneg L hzL w))
  have hq1 : ∑ w ∈ e, q w = 1 := by
    dsimp only [q]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, coordinates_sum_on_face L he hy,
      coordinates_sum_on_face L he hz]
    simp only [Finset.sum_ite_eq' e v, hv, ite_true, mul_one]
    have hnum : b + a - a * b = d := by dsimp only [d]; ring
    rw [hnum, div_self hd.ne']
  have hqx : ∑ w ∈ e, q w • w = recombine L v y z := by
    dsimp only [q, recombine]
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [← Finset.smul_sum]
    congr 1
    simp_rw [sub_smul, add_smul, ite_smul, zero_smul, mul_smul]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum,
      coordinates_moment_on_face L he hy, coordinates_moment_on_face L he hz]
    simp [Finset.sum_ite_eq' e v, hv, a, b]
  have hx : recombine L v y z ∈ convexHull ℝ (e : Set E) :=
    mem_convexHull_iff_exists_weights.mpr ⟨q, hq0, hq1, hqx⟩
  have hwq : ∀ w, barycentricCoordinate L w (recombine L v y z) = q w := by
    intro w
    rw [barycentricCoordinate_eq L he hx]
    by_cases hw : w ∈ e
    · rw [ite_eq_left hw]
      exact weights_eq (L.indep he) hx hq1 hqx w hw
    · rw [ite_eq_right hw]
      dsimp only [q]
      rw [barycentricCoordinate_eq L he hy, barycentricCoordinate_eq L he hz,
        ite_eq_right hw, ite_eq_right (fun h : w = v => hw (h ▸ hv))]
      simp [hw]
  refine ⟨hd, hwq, L.convexHull_subset_space he hx, ?_⟩
  rw [hwq v]
  change 0 < (b * a + a * b - (if v = v then a * b else 0)) / d
  simp only [ite_true]
  have heq : b * a + a * b - a * b = a * b := by ring
  rw [heq]
  exact div_pos (mul_pos ha hb) hd

end EdwardsKirbyExpandedDerivedChart
