import OGIBounds

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.OGI
open BoundaryPeriodicOutside GlobalSelfPlumbing

def pair (z : ℂ) (v w : ℝ) : ℝ := (-z.re+z.im/10)*v+(-z.re/10-z.im/6)*w

theorem quadratic_coercive {h x a b d : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x)
    (hid : 1 ≤ 4*(h+x)) (ha : 11*h+x/32 ≤ a) (hd : h/10+x/256 ≤ d)
    (hb : |b| ≤ 2*h+x/256) (v w : ℝ) :
    (v^2+w^2)/10000 ≤ a*v^2+b*v*w+d*w^2 := by
  have hav := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg v)
  have hdw := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg w)
  have hcross : -(2*h+x/256)*|v*w| ≤ b*v*w := by
    have h := neg_abs_le (b*(v*w))
    rw [abs_mul] at h
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hb) (abs_nonneg (v*w))]
  have habs : |v*w|=|v| * |w| := abs_mul _ _
  have hv : |v|^2=v^2 := sq_abs v
  have hw : |w|^2=w^2 := sq_abs w
  have hy : 0 ≤ (21/2:ℝ)*v^2+(2/21:ℝ)*w^2-2*|v*w| := by
    nlinarith only [sq_nonneg (21 * |v| - 2 * |w|), hv, hw, habs]
  have hy2 : 0 ≤ v^2+w^2-2*|v*w| := by
    nlinarith only [sq_nonneg (|v| - |w|), hv, hw, habs]
  have hm := mul_nonneg (show 0 ≤ 4*(h+x)-1 by linarith) (show 0 ≤ v^2+w^2 by positivity)
  nlinarith only [hav,hdw,hcross,mul_nonneg hh hy,mul_nonneg hx hy2,hm,
    mul_nonneg hh (sq_nonneg v),mul_nonneg hh (sq_nonneg w),
    mul_nonneg hx (sq_nonneg v),mul_nonneg hx (sq_nonneg w)]

theorem jacobian_coercive {t u : ℝ} (ht : t ∈ Icc 0 (1/2)) (hu : |u| ≤ 1/16)
    (v w : ℝ) : (v^2+w^2)/10000 ≤
      (- (j11 t u*v+j12 t u*w)+(j21 t u*v+j22 t u*w)/10)*v+
      (-(j11 t u*v+j12 t u*w)/10-(j21 t u*v+j22 t u*w)/6)*w := by
  obtain ⟨ha,hd,hb⟩ := coefficient_bounds ht hu
  have hh := hump_nonneg (show t ∈ Icc 0 1 from ⟨ht.1,by linarith [ht.2]⟩)
  have hx : 0 ≤ 1-2*t := by linarith [ht.2]
  have hsum : 1 ≤ 4*(hump t+(1-2*t)) := by unfold hump; nlinarith [ht.1,ht.2]
  convert quadratic_coercive hh hx hsum ha hd hb v w using 1 <;> ring

theorem line_deriv (t u v w s : ℝ) :
    HasDerivAt (fun r => pair (gamma (t+r*v) (u+r*w)) v w)
      ((-(j11 (t+s*v) (u+s*w)*v+j12 (t+s*v) (u+s*w)*w)+
        (j21 (t+s*v) (u+s*w)*v+j22 (t+s*v) (u+s*w)*w)/10)*v+
       (-(j11 (t+s*v) (u+s*w)*v+j12 (t+s*v) (u+s*w)*w)/10-
        (j21 (t+s*v) (u+s*w)*v+j22 (t+s*v) (u+s*w)*w)/6)*w) s := by
  have ht := ((hasDerivAt_id s).mul_const v).const_add t
  have hu := ((hasDerivAt_id s).mul_const w).const_add u
  have hh := ht.mul ((hasDerivAt_const s 1).sub ht)
  have hs := (Real.hasDerivAt_sin ((u+s*w)/2)).comp s (hu.div_const 2)
  have hc := (Real.hasDerivAt_cos ((u+s*w)/2)).comp s (hu.div_const 2)
  have hx := ((hasDerivAt_const s 1).sub (ht.const_mul 2)).mul
    (((hasDerivAt_const s 1).add (hh.const_mul 2)).sub
      (((hasDerivAt_const s portRadius).add (hh.const_mul (5*portRadius))).mul hs))
  have hy := (((hasDerivAt_const s portRadius).add (hh.const_mul (3*portRadius))).mul hc).sub
    ((hu.const_mul 4).mul (hh.pow 2))
  convert (((hx.neg.add (hy.div_const 10)).mul_const v).add
    (((hx.neg.div_const 10).sub (hy.div_const 6)).mul_const w)) using 1
  · funext r
    simp [pair,gammaX,gammaY,hump]
  · dsimp [j11,j12,j21,j22,hump,portRadius]
    ring

/-- Mean-value integration on the closed left rectangle. -/
theorem strong_mono {a b : ℝ × ℝ}
    (ha : a ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (-(1/16:ℝ)) (1/16))
    (hb : b ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (-(1/16:ℝ)) (1/16)) :
    ((a.1-b.1)^2+(a.2-b.2)^2)/10000 ≤
      pair (gamma a.1 a.2-gamma b.1 b.2) (a.1-b.1) (a.2-b.2) := by
  let v := a.1-b.1
  let w := a.2-b.2
  have hseg : ∀ s ∈ Icc (0:ℝ) 1,
      (b.1+s*v,b.2+s*w) ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (-(1/16:ℝ)) (1/16) := by
    intro s hs
    have hc : Convex ℝ (Icc (0:ℝ) (1/2) ×ˢ Icc (-(1/16:ℝ)) (1/16)) := (convex_Icc (0:ℝ) (1/2)).prod (convex_Icc (-(1/16:ℝ)) (1/16))
    have heq : (b.1+s*v,b.2+s*w)=(1-s) • b+s • a := by
      ext <;> simp [v,w] <;> ring
    rw [heq]
    exact hc hb ha (by linarith [hs.2]) hs.1 (by ring)
  let f := fun s => pair (gamma (b.1+s*v) (b.2+s*w)) v w
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f _ zero_lt_one
    (fun s _ => (line_deriv b.1 b.2 v w s).continuousAt.continuousWithinAt)
    (fun s _ => line_deriv b.1 b.2 v w s)
  have hmem := hseg s (Ioo_subset_Icc_self hs)
  have hbound := jacobian_coercive hmem.1 (abs_le.mpr hmem.2) v w
  rw [he] at hbound
  dsimp [f,v,w,pair] at hbound ⊢
  simp only [zero_mul,add_zero,one_mul,sub_zero,div_one,
    add_sub_cancel,BoundaryPeriodicOutside.gamma_re,BoundaryPeriodicOutside.gamma_im,
    Complex.sub_re,Complex.sub_im] at hbound ⊢
  nlinarith only [hbound]

theorem left_inj : InjOn (fun p : ℝ × ℝ => gamma p.1 p.2)
    (Icc (0:ℝ) (1/2) ×ˢ Icc (-(1/16:ℝ)) (1/16)) := by
  intro a ha b hb he
  change gamma a.1 a.2 = gamma b.1 b.2 at he
  have hm := strong_mono ha hb
  rw [he,sub_self] at hm
  simp [pair] at hm
  have h1 : a.1=b.1 := by nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
  have h2 : a.2=b.2 := by nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
  exact Prod.ext h1 h2

end Poincare4D.ParentCollarLead.OGI
