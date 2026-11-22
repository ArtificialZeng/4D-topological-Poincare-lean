import A9XJoinProfile5
import A9XNegativeSeamRead4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34.R2 (FourSpace)
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter)
open FiniteKinkPorts (Label center)

def joinGeneratorWidth (negative : Bool) : ℝ :=
  rightParameter negative - leftParameter negative

theorem joinGeneratorWidth_pos (negative : Bool) : 0 < joinGeneratorWidth negative :=
  sub_pos.mpr (generatorParameter_width negative)

def joinBandWidth (negative : Bool) : ℝ :=
  1 / (256*(1+joinGeneratorWidth negative))

theorem joinBandWidth_bounds (negative : Bool) :
    0 < joinBandWidth negative ∧ joinBandWidth negative ≤ 1/256 ∧
      joinGeneratorWidth negative * joinBandWidth negative ≤ 1/256 := by
  have h := joinGeneratorWidth_pos negative
  have hd : 0 < 256*(1+joinGeneratorWidth negative) := by positivity
  unfold joinBandWidth
  refine ⟨div_pos one_pos hd,(div_le_iff₀ hd).mpr ?_,?_⟩
  · nlinarith
  · rw [mul_one_div]
    exact (div_le_iff₀ hd).mpr (by nlinarith)

def joinTaperWidth (negative : Bool) (t : ℝ) : ℝ :=
  t*(1-t)*joinBandWidth negative

theorem joinTaperWidth_bounds (negative : Bool) (u : unitInterval) :
    0 ≤ joinTaperWidth negative u.val ∧ joinTaperWidth negative u.val ≤ joinBandWidth negative := by
  have h := joinBandWidth_bounds negative
  have h₀ := u.property.1
  have h₁ := u.property.2
  have ht : 0 ≤ u.val*(1-u.val) := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have ht' : u.val*(1-u.val) ≤ 1 := by
    nlinarith [sq_nonneg u.val]
  unfold joinTaperWidth
  exact ⟨mul_nonneg ht h.1.le,mul_le_of_le_one_left h.1.le ht'⟩

theorem joinTaperWidth_pos (negative : Bool) {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    0 < joinTaperWidth negative t :=
  mul_pos (mul_pos h₀ (sub_pos.mpr h₁)) (joinBandWidth_bounds negative).1

def joinHingeMove (negative : Bool) (m t s : ℝ) : ℝ :=
  (1-m)*max s 0 + m*joinHinge (joinTaperWidth negative t) s

theorem joinHingeMove_zero (b : Bool) (t s : ℝ) : joinHingeMove b 0 t s = max s 0 := by
  simp [joinHingeMove]

theorem joinHingeMove_one (b : Bool) (t s : ℝ) :
    joinHingeMove b 1 t s = joinHinge (joinTaperWidth b t) s := by
  simp [joinHingeMove]

theorem joinHingeMove_fixed (b : Bool) (m t s : ℝ) (hs : joinTaperWidth b t ≤ |s|) :
    joinHingeMove b m t s = max s 0 := by
  rw [joinHingeMove,joinHinge_fixed hs]
  ring

theorem joinHingeMove_bounds (b : Bool) (m u : unitInterval) {s : ℝ} (hs : |s| ≤ joinBandWidth b) :
    0 ≤ joinHingeMove b m.val u.val s ∧ joinHingeMove b m.val u.val s ≤ joinBandWidth b := by
  have hm : 0 ≤ 1-m.val := sub_nonneg.mpr m.property.2
  have hu := joinTaperWidth_bounds b u
  have hh : 0 ≤ max s 0 ∧ max s 0 ≤ joinBandWidth b :=
    ⟨le_max_right _ _,max_le ((le_abs_self s).trans hs) (joinBandWidth_bounds b).1.le⟩
  have hH : 0 ≤ joinHinge (joinTaperWidth b u.val) s ∧
      joinHinge (joinTaperWidth b u.val) s ≤ joinBandWidth b := by
    rcases le_total (joinTaperWidth b u.val) |s| with h | h
    · rwa [joinHinge_fixed h]
    · rcases eq_or_lt_of_le hu.1 with h0 | hp
      · rw [joinHinge_of_width_nonpos h0.ge]
        exact hh
      · have hec := joinHinge_middle hp h
        exact ⟨hh.1.trans hec.1,hec.2.trans hu.2⟩
  unfold joinHingeMove
  refine ⟨add_nonneg (mul_nonneg hm hh.1) (mul_nonneg m.property.1 hH.1),?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hh.2 hm
  have h₂ := mul_le_mul_of_nonneg_left hH.2 m.property.1
  linarith

def joinLongitudinal (w t s P : ℝ) : ℝ :=
  portRadius + (2-t)*(2*w)*(s-P) + 6*portRadius*P - 12*portRadius*P^2

def joinHorizontal (P : ℝ) : ℝ := 24*P^2 - 32*P^3

def ordinaryJoinRaw {n : ℕ} (a : Label n) (negative : Bool) (m t s : ℝ) : FourSpace :=
  let P := joinHingeMove negative m t s
  (center a + ((if a.2 then joinHorizontal P else -joinHorizontal P) : ℝ) +
      joinLongitudinal (joinGeneratorWidth negative) t s P • Complex.I,
   (t*normalRadius) • Complex.I)

theorem ordinaryJoinRaw_continuous {n : ℕ} (a : Label n) (b : Bool) :
    Continuous (fun q : ℝ × ℝ × ℝ => ordinaryJoinRaw a b q.1 q.2.1 q.2.2) := by
  have hW : Continuous (fun q : ℝ × ℝ × ℝ => (joinTaperWidth b q.2.1,q.2.2)) := by
    unfold joinTaperWidth
    fun_prop
  have hP : Continuous (fun q : ℝ × ℝ × ℝ => joinHingeMove b q.1 q.2.1 q.2.2) :=
    ((continuous_const.sub continuous_fst).mul
      ((continuous_snd.comp continuous_snd).max continuous_const)).add
      (continuous_fst.mul (joinHinge_continuous.comp hW))
  have hX : Continuous (fun q : ℝ × ℝ × ℝ => joinHorizontal (joinHingeMove b q.1 q.2.1 q.2.2)) := by
    unfold joinHorizontal
    exact (continuous_const.mul (hP.pow 2)).sub (continuous_const.mul (hP.pow 3))
  have hY : Continuous (fun q : ℝ × ℝ × ℝ =>
      joinLongitudinal (joinGeneratorWidth b) q.2.1 q.2.2 (joinHingeMove b q.1 q.2.1 q.2.2)) := by
    unfold joinLongitudinal
    fun_prop
  have hX' : Continuous (fun q : ℝ × ℝ × ℝ =>
      if a.2 then joinHorizontal (joinHingeMove b q.1 q.2.1 q.2.2)
      else -joinHorizontal (joinHingeMove b q.1 q.2.1 q.2.2)) := by
    split
    · exact hX
    · exact hX.neg
  exact ((continuous_const.add (Complex.continuous_ofReal.comp hX')).add
    (hY.smul continuous_const)).prodMk (((continuous_fst.comp continuous_snd).mul continuous_const).smul
      continuous_const)

theorem ordinaryJoinRaw_fixed {n : ℕ} (a : Label n) (b : Bool) (m t s : ℝ)
    (hs : joinTaperWidth b t ≤ |s|) : ordinaryJoinRaw a b m t s = ordinaryJoinRaw a b 0 t s := by
  simp only [ordinaryJoinRaw,joinHingeMove_fixed b m t s hs,joinHingeMove_zero]

end Poincare4D.A9X
