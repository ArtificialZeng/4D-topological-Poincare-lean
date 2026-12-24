import Submission.P4D.Port436
import Submission.P4D.UnboundedFactorMap

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] {v : E} (hv : {v} ∈ L.faces)
  (f : closedBall (0 : N) 1 ≃ₜ (dualCell L {v} hv).space)
  (hboundary : ∀ p : closedBall (0 : N) 1, (f p : E) ∈ (upperLink L {v}).space ↔ ‖p.val‖ = 1)

omit [Finite L.faces] in
theorem extendedFactor_scale_pos (u : N) :
    0 < extendedFactorScale L hv f u :=
  div_pos (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖u‖)) (extendedFactor_den_pos L hv f u)

theorem extendedFactor_coordinates (u : N) :
    barycentricCoordinate L v (extendedFactorValue L hv f u) =
      barycentricCoordinate L v (f (unitClamp u)) /
        (barycentricCoordinate L v (f (unitClamp u)) +
          max 1 ‖u‖ * (1 - barycentricCoordinate L v (f (unitClamp u)))) ∧
    otherMaximum L v (extendedFactorValue L hv f u) =
      extendedFactorScale L hv f u * otherMaximum L v (f (unitClamp u)) := by
  obtain ⟨hy, hdom⟩ := (mem_dualVertex_iff_dominates L hv).mp (f (unitClamp u)).property
  have ha := coordinate_pos_of_dominates hy hdom
  have hc := extendedFactor_center_algebra L hv f u
  have hcp : 0 < 1 - extendedFactorScale L hv f u + extendedFactorScale L hv f u *
      barycentricCoordinate L v (f (unitClamp u)) := by
    rw [hc]
    exact div_pos ha (extendedFactor_den_pos L hv f u)
  obtain ⟨_, hcenter, hmax⟩ := positiveCenter_radial L v ⟨hy, ha⟩
    (extendedFactor_scale_pos L hv f u).le hcp
  exact ⟨hcenter.trans hc, hmax⟩

include hboundary

theorem extendedFactor_outside_coordinates {u : N} (hu : 1 ≤ ‖u‖) :
    otherMaximum L v (extendedFactorValue L hv f u) =
      ‖u‖ * barycentricCoordinate L v (extendedFactorValue L hv f u) ∧
    extendedFactorScale L hv f u =
      1 - barycentricCoordinate L v (extendedFactorValue L hv f u) +
        otherMaximum L v (extendedFactorValue L hv f u) := by
  have hybase := (hboundary (unitClamp u)).mpr (unitClamp_norm_of_ge hu)
  have hymax := ((mem_dualVertex_base_iff_otherMaximum L v hv).mp hybase).2
  obtain ⟨hc, hm⟩ := extendedFactor_coordinates L hv f u
  rw [hymax] at hm
  constructor
  · rw [hm, hc]
    dsimp only [extendedFactorScale]
    rw [max_eq_right hu]
    ring
  · rw [hc, hm]
    dsimp only [extendedFactorScale]
    let a := barycentricCoordinate L v (f (unitClamp u))
    let R := max 1 ‖u‖
    let d := a + R * (1 - a)
    have hd : d ≠ 0 := (extendedFactor_den_pos L hv f u).ne'
    change R / d = 1 - a / d + R / d * a
    field_simp [hd]
    dsimp only [d]
    ring

theorem extendedFactor_mem_dual_iff (u : N) :
    extendedFactorValue L hv f u ∈ (dualCell L {v} hv).space ↔ ‖u‖ ≤ 1 := by
  constructor
  · intro hp
    by_contra hnot
    have hgt : 1 < ‖u‖ := lt_of_not_ge hnot
    have hmax := (mem_dualVertex_iff_otherMaximum L v hv).mp hp |>.2
    have hc := (extendedFactor_mem L hv f u).2
    rw [(extendedFactor_outside_coordinates L hv f hboundary hgt.le).1] at hmax
    nlinarith
  · intro hu
    rw [extendedFactor_of_le L hv f hu]
    exact (f _).property

theorem injective_extendedFactor : Function.Injective (extendedFactor L hv f) := by
  intro u w h
  have heq : extendedFactorValue L hv f u = extendedFactorValue L hv f w := congrArg Subtype.val h
  by_cases hu : ‖u‖ ≤ 1
  · have hwu : ‖w‖ ≤ 1 := (extendedFactor_mem_dual_iff L hv f hboundary w).mp
      (heq ▸ (extendedFactor_mem_dual_iff L hv f hboundary u).mpr hu)
    rw [extendedFactor_of_le L hv f hu, extendedFactor_of_le L hv f hwu] at heq
    exact congrArg Subtype.val (f.injective (Subtype.ext heq))
  · have hw : ¬ ‖w‖ ≤ 1 := by
      intro hwu
      exact hu ((extendedFactor_mem_dual_iff L hv f hboundary u).mp
        (heq ▸ (extendedFactor_mem_dual_iff L hv f hboundary w).mpr hwu))
    obtain ⟨hMu, htu⟩ := extendedFactor_outside_coordinates L hv f hboundary (lt_of_not_ge hu).le
    obtain ⟨hMw, htw⟩ := extendedFactor_outside_coordinates L hv f hboundary (lt_of_not_ge hw).le
    have hn : ‖u‖ = ‖w‖ := by
      rw [heq] at hMu
      exact mul_right_cancel₀ (extendedFactor_mem L hv f w).2.ne' (hMu.symm.trans hMw)
    have ht : extendedFactorScale L hv f u = extendedFactorScale L hv f w := by
      rw [htu, htw, heq]
    have hy : (f (unitClamp u) : E) = f (unitClamp w) := by
      have hs : extendedFactorScale L hv f u • ((f (unitClamp u) : E) - v) =
          extendedFactorScale L hv f u • ((f (unitClamp w) : E) - v) := by
        exact add_left_cancel (heq.trans (by rw [extendedFactorValue, ← ht]))
      have hd := (smul_right_injective _ (extendedFactor_scale_pos L hv f u).ne') hs
      simpa only [sub_add_cancel] using congrArg (fun z : E => z + v) hd
    have hcl := congrArg Subtype.val (f.injective (Subtype.ext hy))
    rw [unitClamp_val_of_ge (lt_of_not_ge hu).le, unitClamp_val_of_ge (lt_of_not_ge hw).le, hn] at hcl
    exact (smul_right_injective _ (inv_ne_zero (zero_lt_one.trans (lt_of_not_ge hw)).ne')) hcl

end EdwardsKirbyExpandedDerivedChart
