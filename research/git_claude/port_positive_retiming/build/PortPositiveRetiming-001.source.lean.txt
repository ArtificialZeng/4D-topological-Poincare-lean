import PortPositiveRetimingTarget

/-!
# CL-PORT-POSITIVE-RETIMING: proof

1. `positiveSquare`: root's PROVED square homeomorphism `ActualPortRaySquare.homeomorph` (`f1a2c6b0b`), restricted to
   new time `t > 0` on one side and old radius `x > 0` and old time `s > 0` on the other.
   - Forward: root's `positive_coordinates`.
   - Reverse (`symm_time_pos`): PROVED here. If the inverse image had new time 0, then `time_zero` gives
     `(max (2u-1) 0, max (1-2u) 0)`, so one old coordinate would be 0.
2. `polar`: the explicit homeomorphism `Direction × (0,1] ≃ₜ PuncturedClosedDisk R`, `(θ,x) ↦ (R*x) • θ`, with inverse
   `w ↦ (‖w‖⁻¹ • w, ‖w‖/R)`.
3. `retiming`: product reassociation. `retiming_fst` and `retiming_snd` hold by `rfl`: they are the contract's exact
   forward formula at every point, endpoints `u = 0`, `u = 1`, `t = 1` included.

No bijectivity, continuity or homeomorphism input.
-/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.PortPositiveRetimingProof
open Set Topology
open Poincare4D.PortPositiveRetimingNext Poincare4D.ActualPortRaySquare

/-- The positive old-radius coordinate `(0,1]`. -/
abbrev PosX := Set.Ioc (0:ℝ) 1

def toUnit (t : PosTime) : unitInterval := ⟨t.val,t.property.1.le,t.property.2⟩

theorem continuous_toUnit : Continuous toUnit := continuous_subtype_val.subtype_mk _

section Square
variable (a : ℝ) (ha : 0 < a) (ha1 : a < 1)

/-- **Reverse positivity, proved**: the square inverse of a point with BOTH old coordinates positive has positive new
time, because at new time 0 (`time_zero`) one old coordinate vanishes. -/
theorem symm_time_pos (q : Square) (hx : 0 < (q.1:ℝ)) (hs : 0 < (q.2:ℝ)) :
    0 < (((homeomorph a ha ha1).symm q).2 : ℝ) := by
  set p := (homeomorph a ha ha1).symm q with hp
  have hq : homeomorph a ha ha1 p = q := (homeomorph a ha ha1).apply_symm_apply q
  have e1 : (q.1 : ℝ) = (ray a ((p.1:ℝ),(p.2:ℝ))).1 := by rw [← hq]; rfl
  have e2 : (q.2 : ℝ) = (ray a ((p.1:ℝ),(p.2:ℝ))).2 := by rw [← hq]; rfl
  by_contra h
  have h0 : (p.2 : ℝ) = 0 := le_antisymm (not_lt.mp h) p.2.property.1
  rw [h0,time_zero] at e1 e2
  dsimp at e1 e2
  by_cases hu : 2*(p.1:ℝ)-1 ≤ 0
  · rw [max_eq_right hu] at e1
    linarith
  · rw [max_eq_right (by linarith : 1-2*(p.1:ℝ) ≤ 0)] at e2
    linarith

def posFwd (p : unitInterval × PosTime) : PosX × PosTime :=
  (⟨(toSquare a ha ha1 (p.1,toUnit p.2)).1.val,
      (positive_coordinates a ha ha1 p.1 (toUnit p.2) p.2.property.1).1,
      (toSquare a ha ha1 (p.1,toUnit p.2)).1.property.2⟩,
   ⟨(toSquare a ha ha1 (p.1,toUnit p.2)).2.val,
      (positive_coordinates a ha ha1 p.1 (toUnit p.2) p.2.property.1).2,
      (toSquare a ha ha1 (p.1,toUnit p.2)).2.property.2⟩)

def posInv (q : PosX × PosTime) : unitInterval × PosTime :=
  (((homeomorph a ha ha1).symm (⟨q.1.val,q.1.property.1.le,q.1.property.2⟩,toUnit q.2)).1,
   ⟨(((homeomorph a ha ha1).symm (⟨q.1.val,q.1.property.1.le,q.1.property.2⟩,toUnit q.2)).2 : ℝ),
     symm_time_pos a ha ha1 _ q.1.property.1 q.2.property.1,
     ((homeomorph a ha ha1).symm (⟨q.1.val,q.1.property.1.le,q.1.property.2⟩,toUnit q.2)).2.property.2⟩)

/-- The PROVED square homeomorphism restricted to new time `> 0` ↔ old radius `> 0` and old time `> 0`. -/
def positiveSquare : (unitInterval × PosTime) ≃ₜ (PosX × PosTime) where
  toFun := posFwd a ha ha1
  invFun := posInv a ha ha1
  left_inv p := by
    have h := (homeomorph a ha ha1).symm_apply_apply (p.1,toUnit p.2)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun z : Square => (z.2 : ℝ)) h
    exact Prod.ext h1 (Subtype.ext h2)
  right_inv q := by
    have h := (homeomorph a ha ha1).apply_symm_apply (⟨q.1.val,q.1.property.1.le,q.1.property.2⟩,toUnit q.2)
    have h1 := congrArg (fun z : Square => (z.1 : ℝ)) h
    have h2 := congrArg (fun z : Square => (z.2 : ℝ)) h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  continuous_toFun := by
    have h := (continuous_toSquare a ha ha1).comp (continuous_fst.prodMk (continuous_toUnit.comp continuous_snd))
    exact ((continuous_subtype_val.comp h.fst).subtype_mk _).prodMk ((continuous_subtype_val.comp h.snd).subtype_mk _)
  continuous_invFun := by
    have hin : Continuous (fun q : PosX × PosTime =>
        ((⟨q.1.val,q.1.property.1.le,q.1.property.2⟩ : unitInterval),toUnit q.2)) :=
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk (continuous_toUnit.comp continuous_snd)
    have h := (homeomorph a ha ha1).symm.continuous.comp hin
    exact h.fst.prodMk ((continuous_subtype_val.comp h.snd).subtype_mk _)

end Square

section Polar
variable (R : ℝ) (hR : 0 < R)

def polarFwd (p : Direction × PosX) : PuncturedClosedDisk R :=
  ⟨(R * p.2.val) • (p.1 : Plane),by
    have hn : ‖(p.1 : Plane)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hR p.2.property.1),hn,mul_one]
    exact ⟨mul_pos hR p.2.property.1,mul_le_of_le_one_right hR.le p.2.property.2⟩⟩

def polarInv (w : PuncturedClosedDisk R) : Direction × PosX :=
  (⟨‖(w : Plane)‖⁻¹ • (w : Plane),by
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ w.property.1.ne']⟩,
   ⟨‖(w : Plane)‖ / R,div_pos w.property.1 hR,(div_le_one hR).mpr w.property.2⟩)

theorem polarFwd_norm (p : Direction × PosX) : ‖((polarFwd R hR p : PuncturedClosedDisk R) : Plane)‖ = R * p.2.val := by
  change ‖(R * p.2.val) • (p.1 : Plane)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hR p.2.property.1),
    mem_sphere_zero_iff_norm.mp p.1.property,mul_one]

/-- An explicit polar homeomorphism `Direction × (0,1] ≃ₜ PuncturedClosedDisk R`, `(θ,x) ↦ (R*x) • θ`. -/
def polar : (Direction × PosX) ≃ₜ PuncturedClosedDisk R where
  toFun := polarFwd R hR
  invFun := polarInv R hR
  left_inv p := by
    have hn := polarFwd_norm R hR p
    have hpos : 0 < R * p.2.val := mul_pos hR p.2.property.1
    apply Prod.ext
    · apply Subtype.ext
      change ‖((polarFwd R hR p : PuncturedClosedDisk R) : Plane)‖⁻¹ • ((R * p.2.val) • (p.1 : Plane)) = _
      rw [hn,inv_smul_smul₀ hpos.ne']
    · apply Subtype.ext
      change ‖((polarFwd R hR p : PuncturedClosedDisk R) : Plane)‖ / R = _
      rw [hn,mul_div_cancel_left₀ _ hR.ne']
  right_inv w := by
    apply Subtype.ext
    change (R * (‖(w : Plane)‖ / R)) • (‖(w : Plane)‖⁻¹ • (w : Plane)) = (w : Plane)
    rw [mul_div_cancel₀ _ hR.ne',smul_smul,mul_inv_cancel₀ w.property.1.ne',one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := by
    have hn : Continuous (fun w : PuncturedClosedDisk R => ‖(w : Plane)‖) := continuous_norm.comp continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · exact ((hn.inv₀ (fun w => w.property.1.ne')).smul continuous_subtype_val).subtype_mk _
    · exact (hn.div_const R).subtype_mk _

end Polar

/-- The retiming homeomorphism: `positiveSquare` on `(u,t)`, then `polar` on `(θ,x)`, keeping the old time `s`. -/
def retiming (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (Direction × (unitInterval × PosTime)) ≃ₜ (PuncturedClosedDisk R × PosTime) :=
  ((Homeomorph.refl Direction).prodCongr (positiveSquare a ha ha1)).trans
    ((Homeomorph.prodAssoc Direction PosX PosTime).symm.trans
      ((polar R hR).prodCongr (Homeomorph.refl PosTime)))

theorem retiming_fst (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (p : Direction × (unitInterval × PosTime)) :
    ((retiming R hR a ha ha1 p).1 : Plane) =
      (R * ((toSquare a ha ha1 (p.2.1,⟨p.2.2.val,p.2.2.property.1.le,p.2.2.property.2⟩)).1 : ℝ)) • (p.1 : Plane) :=
  rfl

theorem retiming_snd (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (p : Direction × (unitInterval × PosTime)) :
    ((retiming R hR a ha ha1 p).2 : ℝ) =
      ((toSquare a ha ha1 (p.2.1,⟨p.2.2.val,p.2.2.property.1.le,p.2.2.property.2⟩)).2 : ℝ) :=
  rfl

end Poincare4D.PortPositiveRetimingProof

namespace Poincare4D.PortPositiveRetimingProof
open Poincare4D.PortPositiveRetimingNext

/-- **The frozen target.** -/
theorem portPositiveRetimingTarget_holds : portPositiveRetimingTarget :=
  fun R hR a ha ha1 => ⟨retiming R hR a ha ha1,fun p => ⟨retiming_fst R hR a ha ha1 p,retiming_snd R hR a ha ha1 p⟩⟩

end Poincare4D.PortPositiveRetimingProof

#print axioms Poincare4D.PortPositiveRetimingProof.portPositiveRetimingTarget_holds
