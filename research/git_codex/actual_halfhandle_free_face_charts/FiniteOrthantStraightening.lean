import FiniteConcaveStraightening

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open Set Function Topology

namespace Poincare4D.ActualHalfhandleFreeFaceCharts.FiniteOrthant
open ActualFootCornerStraightening.FiniteConcave
variable {I : Type*} [Fintype I] [Nonempty I]

/-- Replace the reference entry by zero, retaining all differences elsewhere. -/
def zeroReference (a : I) (x : I→ℝ) : I→ℝ := by
  classical
  exact fun i=>if i=a then 0 else x i

def forward (a : I) (x : I→ℝ) : I→ℝ :=
  by
    classical
    exact fun i=>if i=a then maximum x else x i-x a

def inverse (a : I) (y : I→ℝ) : I→ℝ :=
  let d := zeroReference a y
  fun i=>d i+(y a-maximum d)

theorem zeroReference_forward (a : I) (x : I→ℝ) :
    zeroReference a (forward a x)=fun i=>x i-x a := by
  classical
  funext i
  by_cases hi : i=a <;> simp [zeroReference,forward,hi]

theorem inverse_forward (a : I) (x : I→ℝ) : inverse a (forward a x)=x := by
  classical
  unfold inverse
  rw [zeroReference_forward]
  dsimp only
  rw [maximum_sub]
  funext i
  simp only [forward,ite_true]
  ring

theorem forward_inverse (a : I) (y : I→ℝ) : forward a (inverse a y)=y := by
  classical
  have ha : zeroReference a y a=0 := by simp [zeroReference]
  have hm : maximum (inverse a y)=y a := by
    unfold inverse
    rw [maximum_add]
    ring
  funext i
  by_cases hi : i=a
  · subst i
    simp only [forward,ite_true,hm]
  · simp only [forward,hi,ite_false]
    unfold inverse
    rw [ha]
    simp only [zeroReference,hi,ite_false]
    ring

theorem continuous_forward (a : I) : Continuous (forward a : (I→ℝ)→(I→ℝ)) := by
  classical
  apply continuous_pi
  intro i
  change Continuous (fun x : I→ℝ=>forward a x i)
  by_cases hi : i=a
  · simp only [forward,hi,ite_true]
    exact continuous_maximum
  · simp only [forward,hi,ite_false]
    fun_prop

omit [Fintype I] [Nonempty I] in
theorem continuous_zeroReference (a : I) : Continuous (zeroReference a : (I→ℝ)→(I→ℝ)) := by
  classical
  apply continuous_pi
  intro i
  by_cases hi : i=a
  · simpa only [zeroReference,hi,ite_true] using (continuous_const : Continuous (fun _ : I→ℝ=>(0:ℝ)))
  · simpa only [zeroReference,hi,ite_false] using (continuous_apply i : Continuous (fun x : I→ℝ=>x i))

theorem continuous_inverse (a : I) : Continuous (inverse a : (I→ℝ)→(I→ℝ)) := by
  have hd := continuous_zeroReference a
  exact continuous_pi fun i=>((continuous_apply i).comp hd).add
    ((continuous_apply a).sub (continuous_maximum.comp hd))

/-- TRUE global convex-orthant straightening; the reference output is max x,
and all other active coordinates are differences from one reference. -/
def homeomorph (a : I) : (I→ℝ)≃ₜ(I→ℝ) where
  toFun := forward a
  invFun := inverse a
  left_inv := inverse_forward a
  right_inv := forward_inverse a
  continuous_toFun := continuous_forward a
  continuous_invFun := continuous_inverse a

theorem reference_apply (a : I) (x : I→ℝ) : homeomorph a x a=maximum x := by
  classical
  change (if a=a then maximum x else x a-x a)=maximum x
  simp only [ite_true]

theorem halfspace_iff (a : I) (x : I→ℝ) :
    homeomorph a x a≤0 ↔ ∀ i,x i≤0 := by
  rw [reference_apply,maximum_le_iff]

end Poincare4D.ActualHalfhandleFreeFaceCharts.FiniteOrthant
