import Submission.P4D.Port436
import Submission.P4D.FormalTotalOpen

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology
open scoped ContinuousMap

namespace LashofDisjointOpenPasting
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Actual pasting on an open disjoint cover, with both original formulas. -/
theorem exists_glue (U V : Set A) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hcover : ∀ x, x ∈ U ∨ x ∈ V)
    (f : C(U,B)) (g : C(V,B)) :
    ∃ F : C(A,B), (∀ x : U, F x = f x) ∧ (∀ x : V, F x = g x) := by
  let S : Bool → Set A := fun b => if b then V else U
  let φ : ∀ b, C(S b,B) := fun b => by cases b; exact f; exact g
  have hφ : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j),
      φ i ⟨x,hi⟩ = φ j ⟨x,hj⟩ := by
    intro i j x hi hj
    cases i <;> cases j
    · rfl
    · exact (Set.disjoint_left.mp hUV hi hj).elim
    · exact (Set.disjoint_left.mp hUV hj hi).elim
    · rfl
  have hS : ∀ x, ∃ b, S b ∈ nhds x := by
    intro x
    rcases hcover x with hx | hx
    · exact ⟨false,hU.mem_nhds hx⟩
    · exact ⟨true,hV.mem_nhds hx⟩
  refine ⟨ContinuousMap.liftCover S φ hφ hS,?_,?_⟩
  · intro x
    exact ContinuousMap.liftCover_coe (S := S) (φ := φ) (hφ := hφ) (hS := hS) (i := false) x
  · intro x
    exact ContinuousMap.liftCover_coe (S := S) (φ := φ) (hφ := hφ) (hS := hS) (i := true) x

end LashofDisjointOpenPasting
#print axioms LashofDisjointOpenPasting.exists_glue
