import Submission.P4D.Port436
import Submission.P4D.UnboundedFactorInjective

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

include hv

/-- Every positive-center point outside the original dual factor has a genuine
normalization onto its complete actual base. -/
theorem normalize_outside_factor {x : E} (hx : x ∈ positiveCenter L v)
    (hout : barycentricCoordinate L v x < otherMaximum L v x) :
    let d := 1 - barycentricCoordinate L v x + otherMaximum L v x
    let y := v + d⁻¹ • (x - v)
    0 < d ∧ y ∈ (upperLink L {v}).space ∧
      barycentricCoordinate L v y = otherMaximum L v x / d := by
  dsimp only
  let c := barycentricCoordinate L v x
  let M := otherMaximum L v x
  let d := 1 - c + M
  have hd : 0 < d := by dsimp only [d]; linarith
  have hc : 1 - d⁻¹ + d⁻¹ * c = M / d := by
    field_simp [hd.ne']
    dsimp only [d]
    ring
  have hM : 0 < M := hx.2.trans hout
  have hcp : 0 < 1 - d⁻¹ + d⁻¹ * c := by rw [hc]; exact div_pos hM hd
  obtain ⟨hy, hyc, hyM⟩ := positiveCenter_radial L v hx (inv_pos.mpr hd).le hcp
  refine ⟨hd, (mem_dualVertex_base_iff_otherMaximum L v hv).mpr ⟨hy, ?_⟩, hyc.trans hc⟩
  rw [hyM, hyc, hc]
  exact inv_mul_eq_div d M

include hboundary

theorem surjective_extendedFactor : Function.Surjective (extendedFactor L hv f) := by
  intro x
  by_cases hin : (x : E) ∈ (dualCell L {v} hv).space
  · let y : (dualCell L {v} hv).space := ⟨x, hin⟩
    let u := (f.symm y).val
    have hu : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using (f.symm y).property
    refine ⟨u, Subtype.ext ?_⟩
    rw [show (extendedFactor L hv f u : E) = extendedFactorValue L hv f u from rfl,
      extendedFactor_of_le L hv f hu]
    exact congrArg Subtype.val (f.apply_symm_apply y)
  · have hout : barycentricCoordinate L v x < otherMaximum L v x := by
      by_contra hnot
      exact hin ((mem_dualVertex_iff_otherMaximum L v hv).mpr ⟨x.property, le_of_not_gt hnot⟩)
    let c := barycentricCoordinate L v x
    let M := otherMaximum L v x
    let d := 1 - c + M
    let y := v + d⁻¹ • ((x : E) - v)
    obtain ⟨hd, hyB, hyc⟩ := normalize_outside_factor L hv x.property hout
    change 0 < d at hd
    change barycentricCoordinate L v y = M / d at hyc
    let ydual : (dualCell L {v} hv).space :=
      ⟨y, ((mem_dualVertex_base_iff_tie L hv).mp hyB).1⟩
    let q := f.symm ydual
    have hq : ‖q.val‖ = 1 := (hboundary q).mp (by
      have hqy : (f q : E) = y := congrArg Subtype.val (f.apply_symm_apply ydual)
      rwa [hqy])
    let r := M / c
    have hc : 0 < c := x.property.2
    have hM : 0 < M := hc.trans hout
    have hr : 1 < r := (one_lt_div hc).mpr hout
    let u : N := r • q.val
    have hun : ‖u‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr), hq, mul_one]
    have hucl : unitClamp u = q := by
      apply Subtype.ext
      rw [unitClamp_val_of_ge (hun ▸ hr.le), hun]
      change r⁻¹ • (r • q.val) = q.val
      rw [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans hr).ne', one_smul]
    have hfy : (f (unitClamp u) : E) = y := by
      rw [hucl]
      exact congrArg Subtype.val (f.apply_symm_apply ydual)
    have ht : extendedFactorScale L hv f u = d := by
      dsimp only [extendedFactorScale]
      rw [hfy, max_eq_right (hun ▸ hr.le), hun, hyc]
      change (M / c) / (M / d + M / c * (1 - M / d)) = d
      have hden : M / d + M / c * (1 - M / d) = M / (c * d) := by
        field_simp [hc.ne', hd.ne']
        dsimp only [d]
        ring
      rw [hden]
      field_simp [hc.ne', hM.ne', hd.ne']
    refine ⟨u, Subtype.ext ?_⟩
    change v + extendedFactorScale L hv f u • ((f (unitClamp u) : E) - v) = x.val
    rw [ht, hfy]
    change v + d • (v + d⁻¹ • (x.val - v) - v) = x.val
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_sub_cancel]

theorem bijective_extendedFactor : Function.Bijective (extendedFactor L hv f) :=
  ⟨injective_extendedFactor L hv f hboundary, surjective_extendedFactor L hv f hboundary⟩

end EdwardsKirbyExpandedDerivedChart
