import RegularFamilyTimePasting
import FlatSourceOpenTransport

/-! Bounded absolute-X mechanism: a real source regular isotopy recovers the
original whole front after a perforated-domain extension. No nonempty-X relative
same-g assertion is made; the extra initial collar changes the time parameter. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)

namespace LashofSpatialHornRecovery

variable {P M N Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace N] [TopologicalSpace Q]

private def compose (f : RegularFamily P N Q) (g : RegularFamily P M N) :
    RegularFamily P M Q where
  eval := ⟨fun z => f.eval (z.1,g.eval z),
    f.eval.continuous.comp (continuous_fst.prodMk g.eval.continuous)⟩
  regular := f.regular.comp g.regular

/-- Prepending the genuine source-isotopy collar restores the original front.
The partial filler F and source isotopy are explicit upstream obligations;
the resulting whole-source H and its total regularity are produced here. -/
theorem exists_original_front_after_omission
    (f : RegularFamily P M Q) (ψ : RegularFamily unitInterval M M)
    (hψ0 : ∀ x : M, ψ.eval (0,x) = x)
    (hψ1 : IsOpenEmbedding (fun x : M => ψ.eval (1,x)))
    (U : TopologicalSpace.Opens M) (hU : ∀ x : M, ψ.eval (1,x) ∈ U)
    (F : RegularFamily (P × unitInterval) U Q)
    (hfront : ∀ (p : P) (x : U), F.eval ((p,0),x) = f.eval (p,x.val)) :
    ∃ H : RegularFamily (P × unitInterval) M Q,
      (∀ p x, H.eval ((p,0),x) = f.eval (p,x)) ∧
      (∀ p x, H.eval ((p,1),x) = F.eval ((p,1),⟨ψ.eval (1,x),hU x⟩)) := by
  let a : RegularFamily (P × unitInterval) M Q :=
    compose (f.reparam ContinuousMap.fst) (ψ.reparam ContinuousMap.snd)
  let j : M → U := fun x => ⟨ψ.eval (1,x),hU x⟩
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal hψ1
  let b := LashofSourceTransport.precomposeOpen F j hj
  have hjoin : ∀ p x, a.eval ((p,1),x) = b.eval ((p,0),x) := by
    intro p x
    exact (hfront p (j x)).symm
  let H := a.concatAt b (1/2) (by norm_num) (by norm_num) hjoin
  refine ⟨H,?_,?_⟩
  · intro p x
    rw [RegularFamily.concatAt_zero]
    change f.eval (p,ψ.eval (0,x)) = f.eval (p,x)
    rw [hψ0]
  · intro p x
    rw [RegularFamily.concatAt_one]
    rfl

/-- Empty-X agreement imposes no remaining spatial condition. This does not
replace the nonempty-X common-germ requirement. -/
theorem agreeNear_empty {U V : TopologicalSpace.Opens M}
    (f : C(P × U,Q)) (g : C(P × V,Q)) : AgreeNear (∅ : Set M) f g := by
  refine ⟨⊥,empty_subset _,bot_le,bot_le,?_⟩
  intro p x
  exact x.property.elim

end LashofSpatialHornRecovery
