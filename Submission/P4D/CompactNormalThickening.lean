import Submission.P4D.Port436
import Submission.P4D.CofinalModelLift
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Algebra.ConstMulAction

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Metric

namespace LashofCompactNormalThickening
universe u
variable {N M : Type u} [TopologicalSpace N] [TopologicalSpace M]

/-- Compactness makes the SAME small positive thickness work for both actual
original neighborhoods. The maps at zero may be singular; only positive
parameters are asserted to be coordinate homeomorphisms. -/
theorem cofinal_of_compact_deformation
    {K₀ X₀ : Set N} {K X : Set M}
    (hK₀ : IsCompact K₀) (hX₀ : IsCompact X₀)
    (f : ℝ × N → M) (hf : Continuous f)
    (hzeroK : MapsTo (fun x => f (0,x)) K₀ K)
    (hzeroX : MapsTo (fun x => f (0,x)) X₀ X)
    (e : (t : ℝ) → 0 < t → OpenPartialHomeomorph N M)
    (he : ∀ t ht x, e t ht x = f (t,x))
    (hsource : ∀ t ht, K₀ ⊆ (e t ht).source)
    (hKimage : ∀ t ht, K ⊆ (e t ht) '' K₀)
    (hXimage : ∀ t ht, X ⊆ (e t ht) '' X₀) :
    LashofCofinalModelLift.CofinalPairModels K₀ X₀ K X := by
  intro V U hKV hXU
  have hpK : ({0} : Set ℝ) ×ˢ K₀ ⊆ f ⁻¹' V := by
    rintro ⟨t,x⟩ ⟨rfl,hx⟩
    exact hKV (hzeroK hx)
  have hpX : ({0} : Set ℝ) ×ˢ X₀ ⊆ f ⁻¹' U := by
    rintro ⟨t,x⟩ ⟨rfl,hx⟩
    exact hXU (hzeroX hx)
  obtain ⟨A,B,hA,_hB,h0A,hKB,hAB⟩ :=
    generalized_tube_lemma isCompact_singleton hK₀ (V.isOpen.preimage hf) hpK
  obtain ⟨C,D,hC,_hD,h0C,hXD,hCD⟩ :=
    generalized_tube_lemma isCompact_singleton hX₀ (U.isOpen.preimage hf) hpX
  obtain ⟨r,hr,hrball⟩ := Metric.mem_nhds_iff.mp
    ((hA.inter hC).mem_nhds ⟨h0A (mem_singleton 0),h0C (mem_singleton 0)⟩)
  have ht : 0 < r/2 := by positivity
  have htr : r/2 ∈ A ∩ C := hrball (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    linarith)
  refine ⟨e (r/2) ht,hsource _ _,hKimage _ _,hXimage _ _,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [he]
    exact hAB ⟨htr.1,hKB hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [he]
    exact hCD ⟨htr.2,hXD hx⟩

variable {E F : Type u} [TopologicalSpace E] [TopologicalSpace F]

def thick (A : Set E) (B : Set F) : Set (E × (ℝ × F)) :=
  A ×ˢ (Icc (-1 : ℝ) 1 ×ˢ B)

def thin (A : Set E) (B : Set F) : Set (E × (ℝ × F)) :=
  A ×ˢ (({0} : Set ℝ) ×ˢ B)

/-- Normal scaling changes only the one genuine ambient normal coordinate. -/
def normalScale (t : ℝ) (ht : t ≠ 0) : (E × (ℝ × F)) ≃ₜ (E × (ℝ × F)) :=
  (Homeomorph.refl E).prodCongr ((Homeomorph.mulLeft₀ t ht).prodCongr (Homeomorph.refl F))

@[simp] theorem normalScale_apply (t : ℝ) (ht : t ≠ 0) (x : E × (ℝ × F)) :
    normalScale t ht x = (x.1,(t*x.2.1,x.2.2)) := rfl

/-- The actual thin compact product pair has arbitrarily small thick model
neighborhoods. No smoothness, manifold structure, or lifting premise occurs. -/
theorem compact_product_pair_cofinal {A S : Set E} {B : Set F}
    (hA : IsCompact A) (hS : IsCompact S) (hB : IsCompact B) :
    LashofCofinalModelLift.CofinalPairModels (thick A B) (thick S B)
      (thin A B) (thin S B) := by
  apply cofinal_of_compact_deformation
    (hA.prod (isCompact_Icc.prod hB)) (hS.prod (isCompact_Icc.prod hB))
    (fun z : ℝ × (E × (ℝ × F)) => (z.2.1,(z.1*z.2.2.1,z.2.2.2)))
    (e := fun t ht => (normalScale (E:=E) (F:=F) t ht.ne').toOpenPartialHomeomorph)
  · fun_prop
  · intro x hx
    exact ⟨hx.1,by simp,hx.2.2⟩
  · intro x hx
    exact ⟨hx.1,by simp,hx.2.2⟩
  · intro t ht x
    rfl
  · intro t ht
    exact subset_univ _
  · intro t ht x hx
    have hn : x.2.1 = 0 := hx.2.1
    refine ⟨x,⟨hx.1,?_,hx.2.2⟩,?_⟩
    · rw [hn]; constructor <;> norm_num
    · change (x.1,(t*x.2.1,x.2.2)) = x
      rw [hn,mul_zero]
      exact Prod.ext rfl (Prod.ext hn.symm rfl)
  · intro t ht x hx
    have hn : x.2.1 = 0 := hx.2.1
    refine ⟨x,⟨hx.1,?_,hx.2.2⟩,?_⟩
    · rw [hn]; constructor <;> norm_num
    · change (x.1,(t*x.2.1,x.2.2)) = x
      rw [hn,mul_zero]
      exact Prod.ext rfl (Prod.ext hn.symm rfl)

#print axioms cofinal_of_compact_deformation
#print axioms normalScale
#print axioms compact_product_pair_cofinal
end LashofCompactNormalThickening
