import ClaspFourIntersections

/-! Actual derivatives and exhaustive signed intersection data for the fixed
spanning disk map and frozen reflected parallel. This certificate is not
identified here with a class in knot-complement singular homology. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Poincare4D.ClaspSpanning
open Set Metric Topology IndependentSignedClasp StandardKirbyReference

abbrev Cyl := ℝ × ℝ × ℝ

def cylinder (v : Cyl) : ℂ × ℂ :=
  ((height (⟨v.2.1,v.2.2⟩:ℂ):ℂ)*(Circle.exp v.1:ℂ),⟨v.2.1,v.2.2⟩)

def diskLift (negative : Bool) (s t : ℝ) : Cyl :=
  (3*Real.pi/2*s,1/2+t/8,signedUnit negative*s*t/8)

def parallelLift (negative : Bool) (q : Circle) : Cyl :=
  (3*Real.pi/2*px q,1/2+py q/8,signedUnit negative*(px q*py q+extra q)/8)

theorem diskValue_eq_cylinder (negative : Bool) (p : UnitDisk) :
    diskValue negative p=cylinder (diskLift negative (p:ℂ).re (p:ℂ).im) := rfl

theorem parallelValue_eq_cylinder (negative : Bool) (q : Circle) :
    (parallel negative q).val=cylinder (parallelLift negative q) := by
  apply Prod.ext
  · rw [parallel_first,parallel_normal]; rfl
  · exact parallel_normal negative q

def diskDs (negative : Bool) (t : ℝ) : Cyl := (3*Real.pi/2,0,signedUnit negative*t/8)
def diskDt (negative : Bool) (s : ℝ) : Cyl := (0,1/8,signedUnit negative*s/8)

theorem diskLift_hasDerivAt_s (negative : Bool) (s t : ℝ) :
    HasDerivAt (fun u => diskLift negative u t) (diskDs negative t) s := by
  have h1 := (hasDerivAt_id s).const_mul (3*Real.pi/2)
  have h2 := hasDerivAt_const s (1/2+t/8)
  have h3 := (((hasDerivAt_id s).const_mul (signedUnit negative)).mul_const t).div_const 8
  convert h1.prodMk (h2.prodMk h3) using 1 <;> simp [diskLift,diskDs]

theorem diskLift_hasDerivAt_t (negative : Bool) (s t : ℝ) :
    HasDerivAt (fun u => diskLift negative s u) (diskDt negative s) t := by
  have h1 := hasDerivAt_const t (3*Real.pi/2*s)
  have h2 := ((hasDerivAt_id t).div_const 8).const_add (1/2)
  have h3 := ((hasDerivAt_id t).const_mul (signedUnit negative*s)).div_const 8
  convert h1.prodMk (h2.prodMk h3) using 1 <;> simp [diskLift,diskDt]

def drho (q : Circle) : ℝ := -(q:ℂ).re*(q:ℂ).im/50
def dpx (q : Circle) : ℝ := drho q*(q:ℂ).re-rho q*(q:ℂ).im
def dpy (q : Circle) : ℝ := drho q*(q:ℂ).im+rho q*(q:ℂ).re
def dextra (q : Circle) : ℝ := ((q:ℂ).re^2-(q:ℂ).im^2)/100

theorem rho_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u => rho (Circle.exp u)) (drho (Circle.exp t)) t := by
  convert (((((Real.hasDerivAt_cos t).pow 2).sub
    ((Real.hasDerivAt_sin t).pow 2)).div_const 200).const_add 1) using 1
  · funext u
    simp [rho,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  · simp [drho,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    ring

theorem px_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u => px (Circle.exp u)) (dpx (Circle.exp t)) t := by
  convert (rho_hasDerivAt t).mul (Real.hasDerivAt_cos t) using 1
  · funext u
    simp [px,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  · simp [dpx,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    ring

theorem py_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u => py (Circle.exp u)) (dpy (Circle.exp t)) t := by
  convert (rho_hasDerivAt t).mul (Real.hasDerivAt_sin t) using 1
  · funext u
    simp [py,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  · simp [dpy,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

theorem extra_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u => extra (Circle.exp u)) (dextra (Circle.exp t)) t := by
  convert ((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).div_const 100 using 1
  · funext u
    simp [extra,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  · simp [dextra,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    ring

def parallelTangent (negative : Bool) (q : Circle) : Cyl :=
  (3*Real.pi/2*dpx q,dpy q/8,
    signedUnit negative*(dpx q*py q+px q*dpy q+dextra q)/8)

theorem parallelLift_hasDerivAt (negative : Bool) (t : ℝ) :
    HasDerivAt (fun u => parallelLift negative (Circle.exp u))
      (parallelTangent negative (Circle.exp t)) t := by
  have h1 := (px_hasDerivAt t).const_mul (3*Real.pi/2)
  have h2 := ((py_hasDerivAt t).div_const 8).const_add (1/2)
  have h3 := (((((px_hasDerivAt t).mul (py_hasDerivAt t)).add
    (extra_hasDerivAt t)).const_mul (signedUnit negative)).div_const 8)
  convert h1.prodMk (h2.prodMk h3) using 1
  · rfl
  · dsimp [parallelTangent]

/-- Columns are derivatives of the actual disk lift, followed by the
actual positively parameterized parallel lift. -/
def intersectionMatrix (negative : Bool) (p : UnitDisk) (q : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![(diskDs negative (p:ℂ).im).1,(diskDt negative (p:ℂ).re).1,(parallelTangent negative q).1],
    ![(diskDs negative (p:ℂ).im).2.1,(diskDt negative (p:ℂ).re).2.1,(parallelTangent negative q).2.1],
    ![(diskDs negative (p:ℂ).im).2.2,(diskDt negative (p:ℂ).re).2.2,(parallelTangent negative q).2.2]]

theorem intersectionMatrix_det (negative : Bool) (p : UnitDisk) (q : Circle)
    (he : (spanningDisk negative p).val=(parallel negative q).val) :
    (intersectionMatrix negative p q).det=
      signedUnit negative*(3*Real.pi/128)*((px q-(p:ℂ).re)*dpy q+dextra q) := by
  have hy := ((intersection_iff negative p q).mp he).1
  rw [Matrix.det_fin_three]
  dsimp [intersectionMatrix,diskDs,diskDt,parallelTangent]
  simp [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rw [hy]
  ring

theorem axis_determinant (negative : Bool) (k : Fin 4) :
    (intersectionMatrix negative (axisP k) (axisQ k)).det=
      signedUnit negative*(if k.val<2 then 81*Real.pi/2560 else -(3*Real.pi/12800)) := by
  rw [intersectionMatrix_det negative _ _ (axis_intersection negative k)]
  fin_cases k <;> norm_num [axisP,axisQ,px,py,rho,dpy,drho,dextra] <;> ring

theorem axis_determinant_ne_zero (negative : Bool) (k : Fin 4) :
    (intersectionMatrix negative (axisP k) (axisQ k)).det≠0 := by
  rw [axis_determinant]
  apply mul_ne_zero
  · cases negative <;> norm_num [signedUnit]
  · split
    · positivity
    · exact neg_ne_zero.mpr (by positivity)

/-- An integer sign of the proved derivative determinant, not a definition
of linking number or of a singular homology class. -/
def intersectionSign (negative : Bool) (a : Intersections negative) : ℤ :=
  if 0<(intersectionMatrix negative a.val.1 a.val.2).det then 1 else -1

theorem axis_intersectionSign (negative : Bool) (k : Fin 4) :
    intersectionSign negative (intersectionPoint negative k)=
      (if negative then -1 else 1)*(if k.val<2 then 1 else -1) := by
  unfold intersectionSign intersectionPoint
  rw [axis_determinant]
  cases negative <;> fin_cases k <;> norm_num [signedUnit] <;> positivity

theorem exhaustive_signed_sum_zero (negative : Bool) :
    (∑ k : Fin 4, intersectionSign negative (intersectionEquiv negative k))=0 := by
  change (∑ k : Fin 4, intersectionSign negative (intersectionPoint negative k))=0
  simp only [axis_intersectionSign]
  cases negative <;> norm_num [Fin.sum_univ_succ]

theorem all_intersections_regular (negative : Bool) (a : Intersections negative) :
    (intersectionMatrix negative a.val.1 a.val.2).det≠0 := by
  obtain ⟨k,rfl⟩ := (intersectionEquiv negative).surjective a
  exact axis_determinant_ne_zero negative k

/-- Sum over ALL actual intersection parameter pairs, with the Fintype
provided by the proved exhaustive bijection. This is still intersection
data, not an asserted homological linking invariant. -/
theorem actual_intersection_sign_sum_zero (negative : Bool) :
    (∑ a : Intersections negative, intersectionSign negative a)=0 := by
  rw [←(intersectionEquiv negative).sum_comp (intersectionSign negative)]
  exact exhaustive_signed_sum_zero negative

end Poincare4D.ClaspSpanning
