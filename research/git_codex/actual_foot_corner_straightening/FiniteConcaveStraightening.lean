import ActualFootUnion
import Mathlib.Topology.Order.Lattice

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Set Function Topology

namespace Poincare4D.ActualFootCornerStraightening.FiniteConcave

variable {I : Type*} [Fintype I] [Nonempty I]

def maximum (x : I→ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

theorem le_maximum (x : I→ℝ) (i : I) : x i≤maximum x :=
  Finset.le_sup' x (Finset.mem_univ i)

theorem maximum_le_iff (x : I→ℝ) (b : ℝ) :
    maximum x≤b ↔ ∀ i,x i≤b := by
  simp only [maximum,Finset.sup'_le_iff,Finset.mem_univ,true_implies]

theorem maximum_add (x : I→ℝ) (t : ℝ) :
    maximum (fun i => x i+t)=maximum x+t := by
  apply le_antisymm
  · apply (maximum_le_iff _ _).mpr
    intro i
    simpa only [add_comm] using add_le_add_right (le_maximum x i) t
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    change maximum x=x i at hi
    rw [hi]
    exact le_maximum (fun i=>x i+t) i

theorem maximum_sub (x : I→ℝ) (t : ℝ) :
    maximum (fun i=>x i-t)=maximum x-t := by
  simpa only [sub_eq_add_neg] using maximum_add x (-t)

theorem continuous_maximum : Continuous (maximum : (I→ℝ)→ℝ) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => continuous_apply i)

theorem min_decomposition (t m : ℝ) : min t m=t+min 0 (m-t) := by
  by_cases h : t≤m
  · rw [min_eq_left h,min_eq_left (sub_nonneg.mpr h)]
    ring
  · have h' : m≤t := (lt_of_not_ge h).le
    rw [min_eq_right h',min_eq_right (sub_nonpos.mpr h')]
    ring

def forward (p : ℝ×(I→ℝ)) : ℝ×(I→ℝ) :=
  (min p.1 (maximum p.2),fun i=>p.2 i-p.1)

def inverse (p : ℝ×(I→ℝ)) : ℝ×(I→ℝ) :=
  let a := min 0 (maximum p.2)
  let t := p.1-a
  (t,fun i=>p.2 i+t)

theorem inverse_forward (p : ℝ×(I→ℝ)) : inverse (forward p)=p := by
  rcases p with ⟨t,x⟩
  change (min t (maximum x)-min 0 (maximum (fun i=>x i-t)),
    fun i=>x i-t+(min t (maximum x)-min 0 (maximum (fun j=>x j-t))))=(t,x)
  rw [maximum_sub,min_decomposition t (maximum x)]
  apply Prod.ext
  · ring
  · funext i
    ring

theorem forward_inverse (p : ℝ×(I→ℝ)) : forward (inverse p)=p := by
  rcases p with ⟨y,d⟩
  let a := min 0 (maximum d)
  let t := y-a
  have hm : maximum (fun i=>d i+t)=maximum d+t := maximum_add d t
  have ht : min t (maximum d+t)=y := by
    rw [min_decomposition t (maximum d+t)]
    rw [add_sub_cancel_right]
    dsimp [t,a]
    ring
  change (min t (maximum (fun i=>d i+t)),fun i=>d i+t-t)=(y,d)
  rw [hm,ht]
  exact Prod.ext rfl (funext fun i=>add_sub_cancel_right (d i) t)

theorem continuous_forward : Continuous (forward : (ℝ×(I→ℝ))→ℝ×(I→ℝ)) :=
  (continuous_fst.min (continuous_maximum.comp continuous_snd)).prodMk
    (continuous_pi fun i=>(continuous_apply i |>.comp continuous_snd).sub continuous_fst)

theorem continuous_inverse : Continuous (inverse : (ℝ×(I→ℝ))→ℝ×(I→ℝ)) := by
  have ht : Continuous (fun p : ℝ×(I→ℝ)=>p.1-min 0 (maximum p.2)) :=
    continuous_fst.sub (continuous_const.min (continuous_maximum.comp continuous_snd))
  exact ht.prodMk (continuous_pi fun i=>(continuous_apply i |>.comp continuous_snd).add ht)

/-- Explicit GLOBAL topological straightening of every nonempty finite concave
junction; no smoothness or rounding is asserted for this min/max map. -/
def homeomorph : (ℝ×(I→ℝ))≃ₜ(ℝ×(I→ℝ)) where
  toFun := forward
  invFun := inverse
  left_inv := inverse_forward
  right_inv := forward_inverse
  continuous_toFun := continuous_forward
  continuous_invFun := continuous_inverse

def junction : Set (ℝ×(I→ℝ)) := {p | p.1≤0 ∨ ∀ i,p.2 i≤0}

theorem halfspace_iff (p : ℝ×(I→ℝ)) :
    (homeomorph p).1≤0 ↔ p∈junction := by
  change min p.1 (maximum p.2)≤0 ↔ p.1≤0 ∨ ∀ i,p.2 i≤0
  rw [min_le_iff,maximum_le_iff]

theorem image_junction : homeomorph '' (junction : Set (ℝ×(I→ℝ)))={p | p.1≤0} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (halfspace_iff q).mpr hq
  · intro hp
    change p.1≤0 at hp
    refine ⟨homeomorph.symm p,?_,homeomorph.apply_symm_apply p⟩
    exact (halfspace_iff _).mp (by simpa only [Homeomorph.apply_symm_apply] using hp)

/-- Arbitrary inactive coordinates, including an original physical native
interval coordinate, are retained literally by identity. -/
def withInactive (Y : Type*) [TopologicalSpace Y] :
    ((ℝ×(I→ℝ))×Y)≃ₜ((ℝ×(I→ℝ))×Y) :=
  homeomorph.prodCongr (Homeomorph.refl Y)

theorem withInactive_label (Y : Type*) [TopologicalSpace Y]
    (p : (ℝ×(I→ℝ))×Y) : (withInactive Y p).2=p.2 := rfl

theorem withInactive_halfspace (Y : Type*) [TopologicalSpace Y]
    (p : (ℝ×(I→ℝ))×Y) :
    (withInactive Y p).1.1≤0 ↔ p.1∈junction := halfspace_iff p.1

end Poincare4D.ActualFootCornerStraightening.FiniteConcave
