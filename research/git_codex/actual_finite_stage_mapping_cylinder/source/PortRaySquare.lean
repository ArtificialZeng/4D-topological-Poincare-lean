import StageMappingCylinderGeometry

/-! The exact normal-radius/time change for adding an ORIGINAL attaching-circle
cylinder to a mapping-cylinder spine. Input u runs across the annulus r..R,
a=r/R; input t is new ray time. Output is (old normal radius/R,old ray time).
The inner annulus edge goes to the WHOLE negative disk, the outer edge retains
old time, and time zero is precisely the two old/new core faces. This local
lemma is not a claimed whole-Stage ray producer. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPortRaySquare
open Set Topology

abbrev Square := unitInterval × unitInterval

def ray (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1-p.2)*max (2*p.1-1) 0 + p.2*(a+(1-a)*p.1),
   (1-p.2)*max (1-2*p.1) 0 + p.2)

theorem continuous_ray (a : ℝ) : Continuous (ray a) := by
  unfold ray
  fun_prop

theorem left_formula (a u t : ℝ) (hu : u ≤ 1/2) :
    ray a (u,t) = (t*(a+(1-a)*u),1-2*u+2*u*t) := by
  unfold ray
  rw [max_eq_right (by linarith : 2*u-1 ≤ 0),max_eq_left (by linarith : 0 ≤ 1-2*u)]
  apply Prod.ext <;> dsimp <;> ring

theorem right_formula (a u t : ℝ) (hu : 1/2 ≤ u) :
    ray a (u,t) = ((2-(1+a)*t)*u+(1+a)*t-1,t) := by
  unfold ray
  rw [max_eq_left (by linarith : 0 ≤ 2*u-1),max_eq_right (by linarith : 1-2*u ≤ 0)]
  apply Prod.ext <;> dsimp <;> ring

theorem inner_edge (a t : ℝ) : ray a (0,t) = (a*t,1) := by
  rw [left_formula a 0 t (by norm_num)]
  apply Prod.ext <;> dsimp <;> ring

theorem outer_edge (a t : ℝ) : ray a (1,t) = (1,t) := by
  rw [right_formula a 1 t (by norm_num)]
  apply Prod.ext
  · dsimp; ring
  · rfl

theorem time_one (a u : ℝ) : ray a (u,1) = (a+(1-a)*u,1) := by
  simp [ray]

theorem time_zero (a u : ℝ) : ray a (u,0) = (max (2*u-1) 0,max (1-2*u) 0) := by
  simp [ray]

theorem maps_square (a : ℝ) (ha : 0<a) (ha1 : a<1) (u t : unitInterval) :
    ray a (u,t) ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
  have hu0 := u.property.1
  have hu1 := u.property.2
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hab : 0 ≤ a+(1-a)*(u:ℝ) := by nlinarith
  have hab1 : a+(1-a)*(u:ℝ) ≤ 1 := by nlinarith
  by_cases hu : (u:ℝ) ≤ 1/2
  · rw [left_formula _ _ _ hu]
    refine ⟨⟨mul_nonneg ht0 hab,?_⟩,⟨?_,?_⟩⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hab]
    · nlinarith [mul_nonneg hu0 ht0]
    · nlinarith [mul_nonneg hu0 (sub_nonneg.mpr ht1)]
  · rw [right_formula _ _ _ (le_of_not_ge hu)]
    have hcoef : 0 < 2-(1+a)*(t:ℝ) := by nlinarith
    refine ⟨⟨?_,?_⟩,t.property⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hu)) hcoef.le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu1) hcoef.le]

/-- At positive time the radius and old-time coordinates are both positive.
This is the local spine-avoidance condition, not merely a retraction identity. -/
theorem positive_coordinates (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (u t : unitInterval) (ht : (0:ℝ)<t) :
    0 < (ray a (u,t)).1 ∧ 0 < (ray a (u,t)).2 := by
  have hu0 := u.property.1
  have hu1 := u.property.2
  have ht1 := t.property.2
  have hb : 0 < a+(1-a)*(u:ℝ) := by nlinarith
  by_cases hu : (u:ℝ) ≤ 1/2
  · rw [left_formula _ _ _ hu]
    refine ⟨mul_pos ht hb,?_⟩
    dsimp
    by_cases hu' : (u:ℝ)=0
    · rw [hu']; norm_num
    · have hup : (0:ℝ)<u := lt_of_le_of_ne hu0 (Ne.symm hu')
      nlinarith [mul_pos hup ht]
  · rw [right_formula _ _ _ (le_of_not_ge hu)]
    have hcoef : 0 < 2-(1+a)*(t:ℝ) := by nlinarith
    refine ⟨?_,ht⟩
    dsimp
    have hap : 0 < (1+a)*(t:ℝ) := mul_pos (by linarith) ht
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hu)) hcoef.le]

theorem left_not_equal_of_lt (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (u v t s : unitInterval) (hu : (u:ℝ) ≤ 1/2) (hv : (v:ℝ) ≤ 1/2)
    (huv : (u:ℝ)<v) : ray a (u,t) ≠ ray a (v,s) := by
  intro he
  rw [left_formula _ _ _ hu,left_formula _ _ _ hv] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp at hx hy
  have hlin : a*((t:ℝ)-(s:ℝ))+(1-a)*((u:ℝ)-(v:ℝ))=0 := by nlinarith
  have hst : (s:ℝ)<t := by
    have hp := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr huv)
    by_contra h
    have hn := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (le_of_not_gt h))
    nlinarith
  have hv0 : (0:ℝ)<v := lt_of_le_of_lt u.property.1 huv
  have hp := mul_pos hv0 (sub_pos.mpr hst)
  have hq := mul_nonneg (sub_nonneg.mpr huv.le) (sub_nonneg.mpr t.property.2)
  nlinarith

theorem left_injective (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (u v t s : unitInterval) (hu : (u:ℝ) ≤ 1/2) (hv : (v:ℝ) ≤ 1/2)
    (he : ray a (u,t)=ray a (v,s)) : u=v ∧ t=s := by
  have huv : (u:ℝ)=(v:ℝ) := by
    rcases lt_trichotomy (u:ℝ) (v:ℝ) with h | h | h
    · exact False.elim (left_not_equal_of_lt a ha ha1 u v t s hu hv h he)
    · exact h
    · exact False.elim (left_not_equal_of_lt a ha ha1 v u s t hv hu h he.symm)
  have huv' : u=v := Subtype.ext huv
  subst v
  rw [left_formula a (u:ℝ) (t:ℝ) hu,left_formula a (u:ℝ) (s:ℝ) hu] at he
  have hx := congrArg Prod.fst he
  have hb : a+(1-a)*(u:ℝ) ≠ 0 := ne_of_gt (by nlinarith [u.property.1])
  exact ⟨rfl,Subtype.ext ((mul_right_cancel₀ hb) hx)⟩

theorem right_injective (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (u v t s : unitInterval) (hu : 1/2 ≤ (u:ℝ)) (hv : 1/2 ≤ (v:ℝ))
    (he : ray a (u,t)=ray a (v,s)) : u=v ∧ t=s := by
  rw [right_formula _ _ _ hu,right_formula _ _ _ hv] at he
  have ht : t=s := Subtype.ext (congrArg Prod.snd he)
  subst s
  have hx := congrArg Prod.fst he
  dsimp at hx
  have hc : 2-(1+a)*(t:ℝ) ≠ 0 := ne_of_gt (by nlinarith [t.property.1,t.property.2])
  have huv : (u:ℝ)=(v:ℝ) := mul_left_cancel₀ hc (by linarith [hx])
  exact ⟨Subtype.ext huv,rfl⟩

theorem diagonal_side (a : ℝ) (ha : 0<a) (ha1 : a<1) (u t : unitInterval) :
    2*(ray a (u,t)).1 ≤ (1+a)*(ray a (u,t)).2 ↔ (u:ℝ) ≤ 1/2 := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  by_cases hu : (u:ℝ) ≤ 1/2
  · rw [left_formula _ _ _ hu]
    have hc : 0 < 1+a-2*a*(t:ℝ) := by nlinarith
    have hp := mul_nonneg (show 0 ≤ 1-2*(u:ℝ) by linarith) hc.le
    exact ⟨fun _ => hu,fun _ => by dsimp; nlinarith⟩
  · rw [right_formula _ _ _ (le_of_not_ge hu)]
    have hc : 0 < 2-(1+a)*(t:ℝ) := by nlinarith
    have hp := mul_pos (show 0 < 2*(u:ℝ)-1 by linarith) hc
    constructor
    · intro h; dsimp at h; nlinarith
    · exact fun h => False.elim (hu h)

theorem injective_ray (a : ℝ) (ha : 0<a) (ha1 : a<1) :
    Function.Injective (fun p : Square => ray a ((p.1:ℝ),(p.2:ℝ))) := by
  rintro ⟨u,t⟩ ⟨v,s⟩ he
  change ray a ((u:ℝ),(t:ℝ)) = ray a ((v:ℝ),(s:ℝ)) at he
  by_cases hu : (u:ℝ) ≤ 1/2
  · have hv : (v:ℝ) ≤ 1/2 := (diagonal_side a ha ha1 v s).mp
      (by rw [←he]; exact (diagonal_side a ha ha1 u t).mpr hu)
    obtain ⟨h1,h2⟩ := left_injective a ha ha1 u v t s hu hv he
    exact Prod.ext h1 h2
  · have hv : ¬ (v:ℝ) ≤ 1/2 := by
      intro hv
      apply hu
      apply (diagonal_side a ha ha1 u t).mp
      rw [he]
      exact (diagonal_side a ha ha1 v s).mpr hv
    obtain ⟨h1,h2⟩ := right_injective a ha ha1 u v t s
      (le_of_not_ge hu) (le_of_not_ge hv) he
    exact Prod.ext h1 h2

end Poincare4D.ActualPortRaySquare
