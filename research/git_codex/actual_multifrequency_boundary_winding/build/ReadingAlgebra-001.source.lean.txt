import MultifrequencyWindingTarget
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.ActualMultifrequencyBoundaryWinding

/-- Strict denominator margin on the actual unit circle. -/
theorem denominator_margin (s c n : ℝ) (hu : c^2+s^2=1)
    (hn : 0 ≤ n) (hns : n^2=1+s^2/4) :
    s^2/2 < n*(n-s/2) := by
  have hs2 : s^2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hs : s ≤ 1 := by nlinarith [sq_nonneg (s-1)]
  have hnlt : n < 3/2 := by nlinarith
  have hsn : n*s ≤ n := by nlinarith [mul_nonneg hn (sub_nonneg.mpr hs)]
  nlinarith

/-- The straight bridge from the literal reading to (-c,s/2) never hits zero. -/
theorem bridge_algebra (s c n t : ℝ) (hu : c^2+s^2=1)
    (hn : 0 ≤ n) (hns : n^2=1+s^2/4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ¬ ((1-t)*(-s*c/(n*(n-s/2))) + t*(-c) = 0 ∧
       (1-t)*(-1+s^2/(n*(n-s/2))) + t*(s/2) = 0) := by
  let d := n*(n-s/2)
  have hm : s^2/2 < d := denominator_margin s c n hu hn hns
  have hd : 0 < d := by nlinarith [sq_nonneg s]
  have hn1 : 1 ≤ n := by nlinarith [sq_nonneg s]
  intro hh
  change (1-t)*(-s*c/d)+t*(-c)=0 ∧ (1-t)*(-1+s^2/d)+t*(s/2)=0 at hh
  have hr : (1-t)*(-s*c)-t*c*d=0 := by
    have h := hh.1
    field_simp [ne_of_gt hd] at h
    nlinarith [h]
  have hi : (1-t)*(s^2-d)+t*s*d/2=0 := by
    have h := hh.2
    field_simp [ne_of_gt hd] at h
    nlinarith [h]
  by_cases ht : t=1
  · subst t
    have hc : c=0 := by nlinarith [mul_eq_zero.mp (by nlinarith [hr] : c*d=0)]
    have hs : s=0 := by
      have hz : s*d=0 := by nlinarith [hi]
      exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hd)
    nlinarith [hu]
  have htl : t<1 := lt_of_le_of_ne ht1 ht
  have hcprod : (1-t)*c*(d-s^2/2)=0 := by
    have h₁ := congrArg (fun a : ℝ => a*c) hi
    have h₂ := congrArg (fun a : ℝ => a*(s/2)) hr
    nlinarith [h₁,h₂]
  have hc : c=0 := by
    have h := (mul_eq_zero.mp hcprod).resolve_right (ne_of_gt (sub_pos.mpr hm))
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (sub_pos.mpr htl))
  have hs2 : s^2=1 := by rw [hc] at hu; nlinarith [hu]
  have hp : (s-1)*(s+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with hs | hs
  · have hs1 : s=1 := by linarith
    subst s
    have hdlt : d<1 := by dsimp [d]; nlinarith [hns,hn1]
    have hpos := mul_pos (sub_pos.mpr htl) (sub_pos.mpr hdlt)
    have htpos := mul_nonneg ht0 hd.le
    nlinarith [hi,hpos,htpos]
  · have hs1 : s= -1 := by linarith
    subst s
    have hdgt : 1<d := by dsimp [d]; nlinarith [hns,hn1]
    have hpos := mul_pos (sub_pos.mpr htl) (sub_pos.mpr hdgt)
    have htpos := mul_nonneg ht0 hd.le
    nlinarith [hi,hpos,htpos]

#print axioms bridge_algebra
end Poincare4D.ActualMultifrequencyBoundaryWinding
