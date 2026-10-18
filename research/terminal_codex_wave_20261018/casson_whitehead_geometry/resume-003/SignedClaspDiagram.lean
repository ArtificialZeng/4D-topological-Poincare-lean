import SignedClaspTube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Exact annular diagram data of the independently defined geometric curve.
The projection has precisely two double points. Their two branches have
different heights and transverse projected tangents. This is explicit
diagram data, not a theorem identifying a historical link or its framing.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Poincare4D.IndependentSignedClasp
open Set Metric Topology

def projection (q : Circle) : Circle × ℝ := (longitude q,(q:ℂ).im)

/-- Every nontrivial double point of the annular projection has the specified
two longitude lifts and one of the two heights `y² = 5/9`. -/
theorem doublePoint_classification (q q' : Circle) (hne : q ≠ q')
    (he : projection q=projection q') :
    (q:ℂ).im=(q':ℂ).im ∧ (q:ℂ).im^2=5/9 ∧
      (((q:ℂ).re=2/3 ∧ (q':ℂ).re= -(2/3)) ∨
       ((q:ℂ).re= -(2/3) ∧ (q':ℂ).re=2/3)) := by
  have hy : (q:ℂ).im=(q':ℂ).im := congrArg Prod.snd he
  have hp : longitude q=longitude q' := congrArg Prod.fst he
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp hp
  have hc : ((3/2:ℝ)*((q:ℂ).re-(q':ℂ).re)-2*m)*Real.pi=0 := by
    nlinarith [hm]
  have hc' := (mul_eq_zero.mp hc).resolve_right Real.pi_pos.ne'
  have hd : (q:ℂ).re-(q':ℂ).re=(4/3:ℝ)*m := by linarith
  have hb := abs_le.mp (re_bound q)
  have hb' := abs_le.mp (re_bound q')
  have hmlo : (-2:ℤ)<m := by exact_mod_cast (show (-2:ℝ)<m by linarith)
  have hmhi : m<(2:ℤ) := by exact_mod_cast (show (m:ℝ)<2 by linarith)
  have hm_cases : m= -1 ∨ m=0 ∨ m=1 := by omega
  have hq := circle_equation q
  have hq' := circle_equation q'
  rw [←hy] at hq'
  rcases hm_cases with hm0|hm0|hm0
  · subst m
    norm_num at hd
    have hx : (q':ℂ).re=(q:ℂ).re+4/3 := by linarith
    rw [hx] at hq'
    have hx0 : (q:ℂ).re= -(2/3:ℝ) := by nlinarith
    refine ⟨hy,?_,Or.inr ⟨hx0,?_⟩⟩ <;> nlinarith
  · subst m
    norm_num at hd
    exact False.elim (hne (Subtype.ext (Complex.ext (by linarith) hy)))
  · subst m
    norm_num at hd
    have hx : (q':ℂ).re=(q:ℂ).re-4/3 := by linarith
    rw [hx] at hq'
    have hx0 : (q:ℂ).re=(2/3:ℝ) := by nlinarith
    refine ⟨hy,?_,Or.inl ⟨hx0,?_⟩⟩ <;> nlinarith

def crossingY (upper : Bool) : ℝ := if upper then Real.sqrt 5/3 else -(Real.sqrt 5/3)

theorem crossingY_sq (upper : Bool) : crossingY upper^2=5/9 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  cases upper <;> dsimp [crossingY] <;> nlinarith

theorem crossingY_ne_zero (upper : Bool) : crossingY upper ≠ 0 := by
  have h := crossingY_sq upper
  intro hz
  rw [hz] at h
  norm_num at h

def crossingPoint (right upper : Bool) : Circle :=
  ⟨⟨if right then 2/3 else -(2/3),crossingY upper⟩,by
    change (⟨if right then 2/3 else -(2/3),crossingY upper⟩:ℂ) ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm]
    have h := crossingY_sq upper
    have hn := Complex.normSq_eq_norm_sq
      (⟨if right then 2/3 else -(2/3),crossingY upper⟩:ℂ)
    have hp := norm_nonneg (⟨if right then 2/3 else -(2/3),crossingY upper⟩:ℂ)
    cases right <;> dsimp [Complex.normSq_apply] at hn hp ⊢ <;> nlinarith⟩

theorem crossingPoint_ne (upper : Bool) :
    crossingPoint true upper ≠ crossingPoint false upper := by
  intro h
  have he := congrArg (fun q : Circle => (q:ℂ).re) h
  norm_num [crossingPoint] at he

theorem crossingPoint_projection (upper : Bool) :
    projection (crossingPoint true upper)=projection (crossingPoint false upper) := by
  change (longitude (crossingPoint true upper),crossingY upper)=
    (longitude (crossingPoint false upper),crossingY upper)
  refine Prod.ext ?_ rfl
  apply Circle.exp_eq_exp.mpr
  refine ⟨1,?_⟩
  dsimp [longitude,crossingPoint]
  ring

/-- Completeness with explicit points, not only necessary numerical tests. -/
theorem all_doublePoints (q q' : Circle) (hne : q ≠ q')
    (he : projection q=projection q') :
    ∃ upper : Bool,
      (q=crossingPoint true upper ∧ q'=crossingPoint false upper) ∨
      (q=crossingPoint false upper ∧ q'=crossingPoint true upper) := by
  obtain ⟨hy,hysq,hx⟩ := doublePoint_classification q q' hne he
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hfac : ((q:ℂ).im-Real.sqrt 5/3)*((q:ℂ).im+Real.sqrt 5/3)=0 := by nlinarith
  have hyr : (q:ℂ).im=crossingY true ∨ (q:ℂ).im=crossingY false := by
    rcases mul_eq_zero.mp hfac with h|h
    · left; dsimp [crossingY]; linarith
    · right; dsimp [crossingY]; linarith
  rcases hyr with hyr|hyr
  · refine ⟨true,?_⟩
    rcases hx with ⟨hx,hx'⟩|⟨hx,hx'⟩
    · exact Or.inl ⟨Subtype.ext (Complex.ext hx hyr),Subtype.ext (Complex.ext hx' (hy.symm.trans hyr))⟩
    · exact Or.inr ⟨Subtype.ext (Complex.ext hx hyr),Subtype.ext (Complex.ext hx' (hy.symm.trans hyr))⟩
  · refine ⟨false,?_⟩
    rcases hx with ⟨hx,hx'⟩|⟨hx,hx'⟩
    · exact Or.inl ⟨Subtype.ext (Complex.ext hx hyr),Subtype.ext (Complex.ext hx' (hy.symm.trans hyr))⟩
    · exact Or.inr ⟨Subtype.ext (Complex.ext hx hyr),Subtype.ext (Complex.ext hx' (hy.symm.trans hyr))⟩

/-- The actual height difference of the two branches, in original complex
normal coordinates in the sphere face. -/
theorem crossing_height_difference (negative upper : Bool) :
    (normal negative (crossingPoint true upper)).im -
      (normal negative (crossingPoint false upper)).im =
        (if negative then -1 else 1)*crossingY upper/6 := by
  cases negative <;> dsimp [normal,crossingHeight,crossingPoint] <;> ring

def projectionTangent (q : Circle) : ℝ × ℝ :=
  (-(3*Real.pi/2)*(q:ℂ).im,(q:ℂ).re)

/-- These are derivatives of the lifted angular and radial projection along
the original positive parameter `q = exp(i*t)`. -/
theorem projectionLift_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => (3*Real.pi/2*Real.cos s,Real.sin s))
      (projectionTangent (Circle.exp t)) t := by
  convert ((Real.hasDerivAt_cos t).const_mul (3*Real.pi/2)).prodMk
    (Real.hasDerivAt_sin t) using 1
  simp [projectionTangent,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]

def crossingDeterminant (upper : Bool) : ℝ :=
  (projectionTangent (crossingPoint true upper)).1 *
    (projectionTangent (crossingPoint false upper)).2 -
  (projectionTangent (crossingPoint true upper)).2 *
    (projectionTangent (crossingPoint false upper)).1

theorem crossingDeterminant_value (upper : Bool) :
    crossingDeterminant upper=2*Real.pi*crossingY upper := by
  dsimp [crossingDeterminant,projectionTangent,crossingPoint]
  ring

theorem crossingDeterminant_ne_zero (upper : Bool) : crossingDeterminant upper ≠ 0 := by
  rw [crossingDeterminant_value]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') (crossingY_ne_zero upper)

/-- The determinant times the signed branch-height difference is the same
nonzero number at BOTH double points. No linking theorem is inferred here. -/
theorem signed_crossing_product (negative upper : Bool) :
    crossingDeterminant upper *
      ((normal negative (crossingPoint true upper)).im -
       (normal negative (crossingPoint false upper)).im) =
      (if negative then -1 else 1)*(5*Real.pi/27) := by
  rw [crossingDeterminant_value,crossing_height_difference]
  calc
    _ = (if negative then -1 else 1)*Real.pi/3*crossingY upper^2 := by ring
    _ = _ := by rw [crossingY_sq]; ring

end Poincare4D.IndependentSignedClasp
