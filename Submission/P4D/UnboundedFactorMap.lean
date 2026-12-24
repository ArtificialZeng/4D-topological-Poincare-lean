import Submission.P4D.Port436
import Submission.P4D.RadialCoordinates
import Submission.P4D.AllIndexDerivedPair

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

noncomputable def unitClamp (u : N) : closedBall (0 : N) 1 :=
  ⟨(max 1 ‖u‖)⁻¹ • u, by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (le_max_left (1 : ℝ) ‖u‖ |>.trans' zero_le_one))]
    exact (inv_mul_le_one₀ (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖u‖))).mpr
      (le_max_right _ _)⟩

theorem unitClamp_val_of_le {u : N} (hu : ‖u‖ ≤ 1) : (unitClamp u).val = u := by
  simp only [unitClamp, max_eq_left hu, inv_one, one_smul]

theorem unitClamp_val_of_ge {u : N} (hu : 1 ≤ ‖u‖) : (unitClamp u).val = ‖u‖⁻¹ • u := by
  simp only [unitClamp, max_eq_right hu]

theorem unitClamp_norm_of_ge {u : N} (hu : 1 ≤ ‖u‖) : ‖(unitClamp u).val‖ = 1 := by
  rw [unitClamp_val_of_ge hu, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ (by positivity)]

theorem continuous_unitClamp : Continuous (unitClamp : N → closedBall (0 : N) 1) := by
  exact (((continuous_const.max continuous_norm).inv₀
    (fun u => (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖u‖)).ne')).smul continuous_id).subtype_mk _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] {v : E} (hv : {v} ∈ L.faces)
  (f : closedBall (0 : N) 1 ≃ₜ (dualCell L {v} hv).space)

noncomputable def extendedFactorScale (u : N) : ℝ :=
  let a := barycentricCoordinate L v (f (unitClamp u))
  let R := max 1 ‖u‖
  R / (a + R * (1 - a))

noncomputable def extendedFactorValue (u : N) : E :=
  v + extendedFactorScale L hv f u • ((f (unitClamp u) : E) - v)

omit [Finite L.faces] in
theorem extendedFactor_den_pos (u : N) :
    0 < barycentricCoordinate L v (f (unitClamp u)) +
      max 1 ‖u‖ * (1 - barycentricCoordinate L v (f (unitClamp u))) := by
  obtain ⟨hy, hdom⟩ := (mem_dualVertex_iff_dominates L hv).mp (f (unitClamp u)).property
  have ha := coordinate_pos_of_dominates hy hdom
  obtain ⟨e, he, hye⟩ := L.mem_space_iff.mp hy
  have hve := vertex_mem_face_of_positiveCenter ⟨hy, ha⟩ he hye
  have ha1 := coordinate_le_one_on_face L he hye hve
  exact add_pos_of_pos_of_nonneg ha (mul_nonneg (le_max_left 1 ‖u‖ |>.trans' zero_le_one)
    (sub_nonneg.mpr ha1))

omit [Finite L.faces] in
theorem extendedFactor_center_algebra (u : N) :
    1 - extendedFactorScale L hv f u + extendedFactorScale L hv f u *
      barycentricCoordinate L v (f (unitClamp u)) =
      barycentricCoordinate L v (f (unitClamp u)) /
        (barycentricCoordinate L v (f (unitClamp u)) +
          max 1 ‖u‖ * (1 - barycentricCoordinate L v (f (unitClamp u)))) := by
  dsimp only [extendedFactorScale]
  field_simp [(extendedFactor_den_pos L hv f u).ne']
  ring

theorem extendedFactor_mem (u : N) :
    extendedFactorValue L hv f u ∈ positiveCenter L v := by
  obtain ⟨hy, hdom⟩ := (mem_dualVertex_iff_dominates L hv).mp (f (unitClamp u)).property
  have ha := coordinate_pos_of_dominates hy hdom
  have ht : 0 ≤ extendedFactorScale L hv f u :=
    div_nonneg (le_max_left 1 ‖u‖ |>.trans' zero_le_one) (extendedFactor_den_pos L hv f u).le
  have hc : 0 < 1 - extendedFactorScale L hv f u + extendedFactorScale L hv f u *
      barycentricCoordinate L v (f (unitClamp u)) := by
    rw [extendedFactor_center_algebra]
    exact div_pos ha (extendedFactor_den_pos L hv f u)
  exact (positiveCenter_radial L v ⟨hy, ha⟩ ht hc).1

omit [Finite L.faces] in
theorem extendedFactor_of_le {u : N} (hu : ‖u‖ ≤ 1) :
    extendedFactorValue L hv f u = f ⟨u, by simpa only [mem_closedBall, dist_zero_right] using hu⟩ := by
  have hucl : unitClamp u = (⟨u, by simpa only [mem_closedBall, dist_zero_right] using hu⟩ : closedBall (0 : N) 1) :=
    Subtype.ext (unitClamp_val_of_le hu)
  have ht : extendedFactorScale L hv f u = 1 := by
    dsimp only [extendedFactorScale]
    rw [max_eq_left hu]
    ring
  rw [extendedFactorValue, ht, one_smul, add_sub_cancel, hucl]

noncomputable def extendedFactor (u : N) : positiveCenter L v :=
  ⟨extendedFactorValue L hv f u, extendedFactor_mem L hv f u⟩

theorem continuous_extendedFactor [FiniteDimensional ℝ E] : Continuous (extendedFactor L hv f) := by
  have hy : Continuous (fun u : N => (f (unitClamp u) : E)) :=
    continuous_subtype_val.comp (f.continuous.comp continuous_unitClamp)
  have ha : Continuous (fun u : N => barycentricCoordinate L v (f (unitClamp u))) :=
    (continuousOn_barycentricCoordinate L v).comp_continuous hy fun u =>
      ((mem_dualVertex_iff_dominates L hv).mp (f (unitClamp u)).property).1
  have hR : Continuous (fun u : N => max 1 ‖u‖) := continuous_const.max continuous_norm
  have ht : Continuous (extendedFactorScale L hv f) :=
    hR.div (ha.add (hR.mul (continuous_const.sub ha))) fun u => (extendedFactor_den_pos L hv f u).ne'
  exact (continuous_const.add (ht.smul (hy.sub continuous_const))).subtype_mk _

end EdwardsKirbyExpandedDerivedChart
