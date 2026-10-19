import RegularGermSSet
import RegularFamilyOperations

set_option autoImplicit false
open Set
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofRegularGerms

section ExistingProducer
variable {P M Q Q' : Type} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [TopologicalSpace Q'] (e : Q ≃ₜ Q')
  (F : RegularFamily P M Q) (z : P × M)
#check (LashofGoodPosition.postcompose F e e.isLocalHomeomorph : RegularFamily P M Q')
#check ((LashofGoodPosition.postcompose F e e.isLocalHomeomorph).eval z = e (F.eval z) : Prop)
#check ((Homeomorph.refl P).prodCongr e).isLocalHomeomorph.comp F.regular
end ExistingProducer

section ContractTypes
-- Local variables below only type-check the proposed interface. They are not
-- definitions, axioms, implementations, or proofs of the target operations.
variable {P P' M Q Q' : Type} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace Q'] {X K : Set M}
variable (targetGerm : ∀ {T Y Z : Type} [TopologicalSpace T]
  [TopologicalSpace Y] [TopologicalSpace Z] {S : Set M},
  (Y ≃ₜ Z) → Germ T M Y S → Germ T M Z S)
variable (e : Q ≃ₜ Q') (f : Germ P M Q X) (f' : Germ P M Q' X)
  (g : Germ P M Q K) (r : C(P',P)) (hXK : X ⊆ K)
#check (targetGerm e (reparam f r) = reparam (targetGerm e f) r : Prop)
#check (targetGerm e (LashofLocalGermRestriction.restrict hXK g) =
  LashofLocalGermRestriction.restrict hXK (targetGerm e g) : Prop)
#check (targetGerm e.symm (targetGerm e f) = f : Prop)
#check (targetGerm e (targetGerm e.symm f') = f' : Prop)
#check (targetGerm (Homeomorph.refl Q) f = f : Prop)
#check LashofRegularGerms.Representative
#check LashofRegularGerms.germ_eq_iff
#check LashofLocalGermRestriction.restrictRepresentative
#check LashofRegularGerms.reparam_germ
#check LashofLocalGermRestriction.restrict_germ
end ContractTypes
