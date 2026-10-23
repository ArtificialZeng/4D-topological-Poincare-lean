import ConcaveParameters
import CornerPolarRank

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteConcaveCollarPS
open Set Metric Topology GlobalSelfPlumbing
open scoped ContDiff

def coordinate (c d : ℝ) (b : Bool) (p : E) : E :=
  (radii b p.1,(c+p.2.1,d+p.2.2))

def inverseTime (b : Bool) (q : E) : ℝ :=
  1-(if b then q.1.2 else q.1.1)/normalRadius

def coordinateInverse (c d : ℝ) (b : Bool) (q : E) : E :=
  (((q.1.1-q.1.2)/(1+inverseTime b q),inverseTime b q),(q.2.1-c,q.2.2-d))

theorem coordinate_contDiff (c d : ℝ) (b : Bool) : ContDiff ℝ ∞ (coordinate c d b) := by
  cases b <;> unfold coordinate radii <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem inverseTime_contDiff (b : Bool) : ContDiff ℝ ∞ (inverseTime b) := by
  cases b <;> unfold inverseTime <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem inverseTime_coordinate (c d : ℝ) (b : Bool) (p : E) :
    inverseTime b (coordinate c d b p) = p.1.2 := by
  cases b <;> dsimp [inverseTime,coordinate,radii,normalRadius] <;> ring

theorem radii_difference (b : Bool) (p : ℝ × ℝ) :
    (radii b p).1 - (radii b p).2 = (1+p.2)*p.1 := by
  cases b <;> dsimp [radii] <;> ring

theorem coordinateInverse_at (c d : ℝ) (b : Bool) (p : E) (hp : 1+p.1.2 ≠ 0) :
    coordinateInverse c d b (coordinate c d b p) = p := by
  unfold coordinateInverse
  rw [inverseTime_coordinate]
  change ((((radii b p.1).1-(radii b p.1).2)/(1+p.1.2),p.1.2),(c+p.2.1-c,d+p.2.2-d)) = p
  rw [radii_difference,mul_div_cancel_left₀ _ hp]
  simp only [add_sub_cancel_left]

theorem coordinateInverse_differentiableAt (c d : ℝ) (b : Bool) (q : E)
    (hq : 1+inverseTime b q ≠ 0) : DifferentiableAt ℝ (coordinateInverse c d b) q := by
  have ht := (inverseTime_contDiff b).differentiable (by simp) q
  have hn : DifferentiableAt ℝ (fun x : E => x.1.1-x.1.2) q := by fun_prop
  have hd : DifferentiableAt ℝ (fun x : E => (x.2.1-c,x.2.2-d)) q := by fun_prop
  have hden : DifferentiableAt ℝ (fun x : E => 1+inverseTime b x) q := by fun_prop
  unfold coordinateInverse
  simp only [div_eq_mul_inv]
  exact ((hn.mul (hden.inv hq)).prodMk ht).prodMk hd

theorem coordinate_derivative_injective (c d : ℝ) (b : Bool) (p : E) (hp : 1+p.1.2 ≠ 0) :
    Function.Injective (fderiv ℝ (coordinate c d b) p) := by
  have hq : 1+inverseTime b (coordinate c d b p) ≠ 0 := by rw [inverseTime_coordinate]; exact hp
  have hh : coordinateInverse c d b ∘ coordinate c d b =ᶠ[𝓝 p] id := by
    have hs : IsOpen {x : E | 1+x.1.2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    filter_upwards [hs.mem_nhds hp] with x hx
    exact coordinateInverse_at c d b x hx
  have he := fderiv_comp p (coordinateInverse_differentiableAt c d b _ hq)
    ((coordinate_contDiff c d b).differentiable (by simp) p)
  rw [hh.fderiv_eq,fderiv_id] at he
  apply Function.LeftInverse.injective (g := fderiv ℝ (coordinateInverse c d b) (coordinate c d b p))
  intro v
  exact congrArg (fun L : E →L[ℝ] E => L v) he.symm

end Poincare4D.ActualFiniteConcaveCollarPS
