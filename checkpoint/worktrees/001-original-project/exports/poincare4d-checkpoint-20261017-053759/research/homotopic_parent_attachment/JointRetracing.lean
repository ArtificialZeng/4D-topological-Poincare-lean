import Poincare4D.DoubleCylinderHomotopyEquiv
import Mathlib.Topology.Order.ProjIcc

/-! Joint cancellation of a homotopy followed by its reverse. All formulas retain
an arbitrary parameter space A; no pointwise choice or local compactness is used. -/
noncomputable section
namespace Poincare4D.JointRetracing
open Set Topology ContinuousMap unitInterval

variable {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]

def clamp (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x

theorem continuous_clamp : Continuous clamp := continuous_projIcc (h := zero_le_one)

theorem clamp_eq {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : (clamp x : ℝ) = x := by
  simp [clamp, Set.projIcc, min_eq_right hy, max_eq_right hx]

theorem clamp_eq_one {x : ℝ} (hx : 1 ≤ x) : clamp x = 1 := by
  apply Subtype.ext
  simp [clamp, Set.projIcc, min_eq_left hx]

def quarterTime (t : I) : I := clamp (4 * t)
def loopTime (t : I) : I := min (clamp (4 * t - 1)) (clamp (2 - 2 * t))
def scaleTime (u t : I) : I := ⟨(1 - (u : ℝ)) * t,
  mul_nonneg (sub_nonneg.mpr u.2.2) t.2.1,
  by nlinarith [u.2.1, u.2.2, t.2.1, t.2.2]⟩
def interpolate (u t : I) : I := ⟨(1 - (u : ℝ)) * quarterTime t + u * t,
  by exact add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) (quarterTime t).2.1) (mul_nonneg u.2.1 t.2.1),
  by nlinarith [mul_nonneg (sub_nonneg.mpr u.2.2) (sub_nonneg.mpr (quarterTime t).2.2), mul_nonneg u.2.1 (sub_nonneg.mpr t.2.2)]⟩

theorem continuous_quarterTime : Continuous quarterTime := by unfold quarterTime; exact continuous_clamp.comp (by fun_prop)
theorem continuous_loopTime : Continuous loopTime := by unfold loopTime; exact (continuous_clamp.comp (by fun_prop)).min (continuous_clamp.comp (by fun_prop))
theorem continuous_scaleTime : Continuous (fun p : I × I => scaleTime p.1 p.2) := by
  unfold scaleTime; fun_prop
theorem continuous_interpolate : Continuous (fun p : I × I => interpolate p.1 p.2) := by
  unfold interpolate; exact Continuous.subtype_mk (by fun_prop) _

@[simp] theorem quarterTime_zero : quarterTime 0 = 0 := by ext; norm_num [quarterTime, clamp, Set.projIcc]
@[simp] theorem quarterTime_one : quarterTime 1 = 1 := clamp_eq_one (by norm_num)
@[simp] theorem loopTime_one : loopTime 1 = 0 := by ext; norm_num [loopTime, clamp, Set.projIcc]
@[simp] theorem scaleTime_zero (t : I) : scaleTime 0 t = t := by ext; simp [scaleTime]
@[simp] theorem scaleTime_one (t : I) : scaleTime 1 t = 0 := by ext; simp [scaleTime]
@[simp] theorem interpolate_zero (t : I) : interpolate 0 t = quarterTime t := by ext; simp [interpolate]
@[simp] theorem interpolate_one (t : I) : interpolate 1 t = t := by ext; simp [interpolate]
@[simp] theorem interpolate_at_zero (u : I) : interpolate u 0 = 0 := by ext; simp [interpolate]
@[simp] theorem interpolate_at_one (u : I) : interpolate u 1 = 1 := by ext; simp [interpolate]

theorem quarterTime_eq_one {t : I} (ht : (1 : ℝ) / 4 ≤ t) : quarterTime t = 1 :=
  clamp_eq_one (by linarith)

theorem loopTime_quarter {t : I} (ht : (t : ℝ) = 1 / 4) : loopTime t = 0 := by
  ext; norm_num [loopTime, clamp, Set.projIcc, ht]

def quarterMap {c d : C(A,Y)} (C : c.Homotopy d) : C(I × A,Y) :=
  ⟨fun p => C (quarterTime p.1,p.2), C.continuous.comp
    ((continuous_quarterTime.comp continuous_fst).prodMk continuous_snd)⟩

def shrinkFun {c d e : C(A,Y)} (C : c.Homotopy d) (K : d.Homotopy e)
    (p : I × (I × A)) : Y :=
  if (p.2.1 : ℝ) ≤ 1/4 then C (quarterTime p.2.1,p.2.2)
  else K (scaleTime p.1 (loopTime p.2.1),p.2.2)

theorem continuous_shrinkFun {c d e : C(A,Y)} (C : c.Homotopy d) (K : d.Homotopy e) :
    Continuous (shrinkFun C K) := by
  unfold shrinkFun
  apply continuous_if_le (by fun_prop) continuous_const
    (C.continuous.comp ((continuous_quarterTime.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))).continuousOn
    (K.continuous.comp ((continuous_scaleTime.comp
      (continuous_fst.prodMk (continuous_loopTime.comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd))).continuousOn
  intro p hp
  change C (quarterTime p.2.1,p.2.2) = K (scaleTime p.1 (loopTime p.2.1),p.2.2)
  rw [quarterTime_eq_one hp.ge, loopTime_quarter hp]
  have hs : scaleTime p.1 0 = 0 := by ext; simp [scaleTime]
  rw [hs, C.apply_one, K.apply_zero]

theorem shrinkFun_zero {c d e : C(A,Y)} (C : c.Homotopy d) (K : d.Homotopy e) (p : I × A) :
    shrinkFun C K (0,p) = ((C.trans K).trans K.symm) p := by
  by_cases hq : (p.1 : ℝ) ≤ 1/4
  · rw [Homotopy.trans_apply, dite_eq_left (show (p.1 : ℝ) ≤ 1/2 by linarith), Homotopy.trans_apply]
    rw [dite_eq_left (show 2 * (p.1 : ℝ) ≤ 1/2 by linarith)]
    simp only [shrinkFun, ite_eq_left hq]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      change (clamp (4 * (p.1 : ℝ)) : ℝ) = 2 * (2 * p.1)
      rw [clamp_eq (by nlinarith [p.1.2.1]) (by linarith)]
      ring
    · rfl
  · by_cases hh : (p.1 : ℝ) ≤ 1/2
    · rw [Homotopy.trans_apply, dite_eq_left hh, Homotopy.trans_apply]
      rw [dite_eq_right (show ¬2 * (p.1 : ℝ) ≤ 1/2 by linarith)]
      simp only [shrinkFun, ite_eq_right hq, scaleTime_zero]
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        change min (clamp (4 * (p.1 : ℝ) - 1) : ℝ) (clamp (2 - 2 * (p.1 : ℝ)) : ℝ) = _
        rw [clamp_eq (by linarith) (by linarith), clamp_eq_one (by linarith)]
        change min (4 * (p.1 : ℝ) - 1) 1 = _
        rw [min_eq_left (by linarith)]
        ring
      · rfl
    · rw [Homotopy.trans_apply, dite_eq_right hh, Homotopy.symm_apply]
      simp only [shrinkFun, ite_eq_right hq, scaleTime_zero]
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        change min (clamp (4 * (p.1 : ℝ) - 1) : ℝ) (clamp (2 - 2 * (p.1 : ℝ)) : ℝ) = _
        rw [clamp_eq_one (by linarith), clamp_eq (by linarith [p.1.2.2]) (by linarith)]
        change min 1 (2 - 2 * (p.1 : ℝ)) = _
        rw [min_eq_right (by linarith)]
        change 2 - 2 * (p.1 : ℝ) = 1 - (2 * p.1 - 1)
        ring
      · rfl

theorem shrinkFun_one {c d e : C(A,Y)} (C : c.Homotopy d) (K : d.Homotopy e) (p : I × A) :
    shrinkFun C K (1,p) = quarterMap C p := by
  unfold shrinkFun quarterMap
  split_ifs with ht
  · rfl
  · simp only [scaleTime_one, K.apply_zero, ContinuousMap.coe_mk]
    rw [quarterTime_eq_one (by linarith), C.apply_one]

def ends (A : Type*) : Set (I × A) := {p | p.1 = 0 ∨ p.1 = 1}

def shrinkHomotopy {c d e : C(A,Y)} (C : c.Homotopy d) (K : d.Homotopy e) :
    (((C.trans K).trans K.symm).toContinuousMap).HomotopyRel (quarterMap C) (ends A) where
  toFun := shrinkFun C K
  continuous_toFun := continuous_shrinkFun C K
  map_zero_left := shrinkFun_zero C K
  map_one_left := shrinkFun_one C K
  prop' u p hp := by
    change shrinkFun C K (u,p) = ((C.trans K).trans K.symm) p
    rw [← shrinkFun_zero C K]
    rcases hp with hp | hp
    · simp [shrinkFun, hp]
    · have hs : scaleTime u 0 = 0 := by ext; simp [scaleTime]
      simp [shrinkFun, hp, hs]

def expandHomotopy {c d : C(A,Y)} (C : c.Homotopy d) :
    (quarterMap C).HomotopyRel C.toContinuousMap (ends A) where
  toFun := fun p => C (interpolate p.1 p.2.1,p.2.2)
  continuous_toFun := C.continuous.comp ((continuous_interpolate.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  map_zero_left p := by simp [quarterMap]
  map_one_left p := by simp
  prop' u p hp := by
    rcases hp with hp | hp <;> simp [hp, quarterMap]

/-- Joint endpoint-fixed cancellation, valid for every parameter space A. -/
def cancellation {c d e : C(A,Y)} (C : c.Homotopy d) (K : d.Homotopy e) :
    (((C.trans K).trans K.symm).toContinuousMap).HomotopyRel C.toContinuousMap (ends A) :=
  (shrinkHomotopy C K).trans (expandHomotopy C)

theorem cancellation_zero {c d e : C(A,Y)} (C : c.Homotopy d) (K : d.Homotopy e) (u : I) (a : A) :
    cancellation C K (u,(0,a)) = c a := by
  rw [(cancellation C K).eq_fst u (by exact Or.inl rfl)]
  simp

theorem cancellation_one {c d e : C(A,Y)} (C : c.Homotopy d) (K : d.Homotopy e) (u : I) (a : A) :
    cancellation C K (u,(1,a)) = d a := by
  rw [(cancellation C K).eq_fst u (by exact Or.inr rfl)]
  simp

end Poincare4D.JointRetracing
