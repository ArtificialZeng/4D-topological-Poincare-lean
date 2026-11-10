import HoleTubeGauge

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

def tubeHom (t : ℝ) (x : TubeDomain) : Real.Angle × ℂ :=
  (x.val.1, (2 : ℂ) * collarNormal x.val.1 + (t : ℂ) * (x.val.2 - (2 : ℂ) * collarNormal x.val.1))

theorem tubeHom_parts {t : ℝ} {x y : TubeDomain} (hy : y.val = tubeHom t x) :
    y.val.1 = x.val.1 ∧
      (baseParam y).2.val = 2 + t * ((baseParam x).2.val - 2) ∧
        (y.val.2 / collarNormal y.val.1).im = t * (x.val.2 / collarNormal x.val.1).im := by
  have hu := congrArg (fun z : Real.Angle × ℂ => z.1) hy
  change y.val.1 = x.val.1 at hu
  have hw := congrArg (fun z : Real.Angle × ℂ => z.2) hy
  change y.val.2 = (2 : ℂ) * collarNormal x.val.1 + (t : ℂ) * (x.val.2 - (2 : ℂ) * collarNormal x.val.1) at hw
  have hz : y.val.2 / collarNormal y.val.1 = (2 : ℂ) + (t : ℂ) * (x.val.2 / collarNormal x.val.1 - 2) := by
    rw [hu, hw]
    field_simp [normal_ne_zero x.val.1] <;> ring
  refine ⟨hu, ?_, ?_⟩
  · simpa [baseParam] using congrArg Complex.re hz
  · simpa using congrArg Complex.im hz

theorem bundleFlow_tube {H : ℝ × ℝ → ℝ} {m : ℝ} (hH : ∀ p ∈ truncEdge 2, H p = m)
    (t : Nonneg) (x y : TubeDomain) (h : ℝ) (hy : y.val = tubeHom t.val x)
    (hr : (baseParam x).2.val ≤ 2)
    (ha : t.val * planarOutward (tubeBundle x h).1.val < 9 / 2) :
    bundleFlow H t (tubeBundle x h) = tubeBundle y (m + t.val * (h - m)) := by
  obtain ⟨hu, hrad, hnorm⟩ := tubeHom_parts hy
  let b := tubeBundle x h
  have hp : b.1.val = kappa (baseParam x) := tubeBundle_plane x h
  have hc : b.1.val ∈ range kappa := by rw [hp]; exact ⟨_, rfl⟩
  have hinv : kappaInv b.1.val = baseParam x := by rw [hp, kappaInv_kappa]
  have hA : planarOutward b.1.val = 2 - (baseParam x).2.val := outward_tubeBundle x h hr
  have hcut : t.val * (2 - (baseParam x).2.val) < 9 / 2 := by rw [← hA]; exact ha
  have hq : flowCollar (t, b.1) = baseParam y := by
    apply Prod.ext
    · change (kappaInv b.1.val).1 = y.val.1
      rw [hinv]
      exact hu.symm
    apply Subtype.ext
    change max (kappaInv b.1.val).2.val 2 - min (t.val * planarOutward b.1.val) (9 / 2) = (baseParam y).2.val
    rw [hinv, max_eq_right hr, hA, min_eq_left hcut.le, hrad]
    ring
  apply Prod.ext
  · apply Subtype.ext
    change planarFlowRaw (t, b.1) = (tubeBundle y (m + t.val * (h - m))).1.val
    rw [planarFlowRaw_on_collar hc, hq, tubeBundle_plane]
  apply Prod.ext
  · change anchorHeight H (tubeBundle x h) + t.val * (h - anchorHeight H (tubeBundle x h)) = m + t.val * (h - m)
    rw [anchorHeight_tubeBundle hH x h hr]
  · change t.val * (tubeBundle x h).2.2 = (tubeBundle y (m + t.val * (h - m))).2.2
    rw [tubeBundle_normal, tubeBundle_normal, hnorm, hu]
    ring

/-- On either face, radial ratio is exactly the cone radius. -/
theorem radius_tubeHom_face {H : ℝ × ℝ → ℝ} {m j : ℝ} (hj : 0 < j)
    (hH : ∀ p ∈ truncEdge 2, H p = m) (t : Nonneg) (ht : t.val < 9 / 8)
    (x y : TubeDomain) (h : ℝ) (hw : ‖x.val.2‖ ≤ 2) (hh : |h - m| = j)
    (hy : y.val = tubeHom t.val x) :
    bundleRadius H j (tubeBundle y (m + t.val * (h - m))) = t.val := by
  have hN := bundleRadius_face hj hH x h hw hh
  have ha := cutoff_inactive_of_radius H j t (tubeBundle x h) (by rw [hN, mul_one]; exact ht)
  have hr := (abs_le.mp (tube_parts_bound x hw).1).2
  rw [← bundleFlow_tube hH t x y h hy hr ha, bundleRadius_flow H j t _ ha, hN, mul_one]

end Poincare4D.IdealDesign.HoleParam
