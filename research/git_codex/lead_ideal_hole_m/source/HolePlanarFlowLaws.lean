import HolePlanarFlow

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
attribute [local instance] Classical.propDecidable

theorem anchor_kappa (v : CollarDomain) : planarAnchor (kappa v) = kappa (collarClamp v) := by
  rw [planarAnchor_on_collar (show kappa v ∈ range kappa from ⟨v, rfl⟩), kappaInv_kappa]

theorem outward_kappa (v : CollarDomain) : planarOutward (kappa v) = max (2 - v.2.val) 0 := by
  rw [planarOutward_on_collar (show kappa v ∈ range kappa from ⟨v, rfl⟩), kappaInv_kappa]

theorem flowCollar_le_two (q : FlowArgs) (hd : q.2.val ∉ truncDisk 2) : (flowCollar q).2.val ≤ 2 := by
  have hc := outside_in_collar q.2.property hd
  have hr : (kappaInv q.2.val).2.val < 2 := not_le.mp (mt (disk_iff_inv hc).mpr hd)
  have ha : 0 ≤ min (q.1.val * planarOutward q.2.val) (9 / 2 : ℝ) :=
    le_min (mul_nonneg q.1.property (planarOutward_nonneg q.2.property)) (by norm_num)
  change max (kappaInv q.2.val).2.val 2 - min (q.1.val * planarOutward q.2.val) (9 / 2) ≤ 2
  rw [max_eq_right hr.le]
  linarith

theorem anchor_planarFlowRaw (q : FlowArgs) : planarAnchor (planarFlowRaw q) = planarAnchor q.2.val := by
  by_cases hd : q.2.val ∈ truncDisk 2
  · rw [planarFlowRaw_of_disk hd]
  · have hcl : collarClamp (flowCollar q) = ((kappaInv q.2.val).1, ⟨2, by norm_num⟩) := by
      apply Prod.ext
      · rfl
      apply Subtype.ext
      exact max_eq_right (flowCollar_le_two q hd)
    rw [planarFlowRaw, ite_eq_right hd, anchor_kappa, hcl, planarAnchor, ite_eq_right hd]

theorem outward_planarFlowRaw (q : FlowArgs) :
    planarOutward (planarFlowRaw q) = min (q.1.val * planarOutward q.2.val) (9 / 2) := by
  by_cases hd : q.2.val ∈ truncDisk 2
  · rw [planarFlowRaw_of_disk hd, planarOutward_of_disk hd]
    norm_num
  · have hc := outside_in_collar q.2.property hd
    have hr : (kappaInv q.2.val).2.val < 2 := not_le.mp (mt (disk_iff_inv hc).mpr hd)
    have ha : 0 ≤ min (q.1.val * planarOutward q.2.val) (9 / 2 : ℝ) :=
      le_min (mul_nonneg q.1.property (planarOutward_nonneg q.2.property)) (by norm_num)
    rw [planarFlowRaw, ite_eq_right hd, outward_kappa]
    have he : 2 - (flowCollar q).2.val = min (q.1.val * planarOutward q.2.val) (9 / 2) := by
      change 2 - (max (kappaInv q.2.val).2.val 2 - min (q.1.val * planarOutward q.2.val) (9 / 2)) = _
      rw [max_eq_right hr.le]
      ring
    rw [he, max_eq_left ha]

/-- Exact semigroup law wherever the auxiliary cutoff is inactive. -/
theorem planarFlow_comp (s t : Set.Ici (0 : ℝ)) (p : PlaneRegion) (ht : 0 < t.val)
    (hfirst : t.val * planarOutward p.val < 9 / 2)
    (hfinal : (s.val * t.val) * planarOutward p.val < 9 / 2) :
    planarFlowRaw (s, planarFlow (t, p)) =
      planarFlowRaw (⟨s.val * t.val, by change (0 : ℝ) ≤ s.val * t.val; exact mul_nonneg s.property t.property⟩, p) := by
  by_cases hd : p.val ∈ truncDisk 2
  · have hp : planarFlow (t, p) = p := Subtype.ext (planarFlowRaw_of_disk hd)
    rw [hp, planarFlowRaw_of_disk hd, planarFlowRaw_of_disk hd]
  · let v := flowCollar (t, p)
    have hc := outside_in_collar p.property hd
    have hr : (kappaInv p.val).2.val < 2 := not_le.mp (mt (disk_iff_inv hc).mpr hd)
    have ha := planarOutward_pos_of_outside p.property hd
    have hv : v.2.val < 2 := by
      change max (kappaInv p.val).2.val 2 - min (t.val * planarOutward p.val) (9 / 2) < 2
      rw [max_eq_right hr.le, min_eq_left hfirst.le]
      nlinarith
    have hpoint : (planarFlow (t, p)).val = kappa v := by
      change planarFlowRaw (t, p) = _
      exact ite_eq_right hd
    have hout : (planarFlow (t, p)).val ∉ truncDisk 2 := by
      rw [hpoint]
      exact mt (kappa_mem_disk v).mp (not_le.mpr hv)
    have hinv : kappaInv (planarFlow (t, p)).val = v := by rw [hpoint, kappaInv_kappa]
    have hA : planarOutward (planarFlow (t, p)).val = t.val * planarOutward p.val := by
      change planarOutward (planarFlowRaw (t, p)) = _
      rw [outward_planarFlowRaw, min_eq_left hfirst.le]
    have hV : flowCollar (s, planarFlow (t, p)) =
        flowCollar (⟨s.val * t.val, by change (0 : ℝ) ≤ s.val * t.val; exact mul_nonneg s.property t.property⟩, p) := by
      apply Prod.ext
      · change (kappaInv (planarFlow (t, p)).val).1 = (kappaInv p.val).1
        rw [hinv]
        rfl
      apply Subtype.ext
      change max (kappaInv (planarFlow (t, p)).val).2.val 2 -
        min (s.val * planarOutward (planarFlow (t, p)).val) (9 / 2) =
          max (kappaInv p.val).2.val 2 - min ((s.val * t.val) * planarOutward p.val) (9 / 2)
      rw [hinv, max_eq_right hv.le, hA, max_eq_right hr.le,
        min_eq_left hfinal.le, min_eq_left (by nlinarith [hfinal] : s.val * (t.val * planarOutward p.val) ≤ 9 / 2)]
      ring
    rw [planarFlowRaw, ite_eq_right hout, planarFlowRaw, ite_eq_right hd, hV]

end Poincare4D.IdealDesign.HoleParam
