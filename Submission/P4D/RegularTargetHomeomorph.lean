import Submission.P4D.Port436
import Submission.P4D.RegularGermSSet
import Submission.P4D.RegularFamilyOperations

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofRegularGerms

namespace DS051RegularTargetHomeomorph

variable {P P' M Q Q' : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace Q']

/-! ### 1. The target family -/

/-- The actual target family: the existing total postcomposition by `id_P × e`. -/
noncomputable def targetFamily (e : Q ≃ₜ Q') (F : RegularFamily P M Q) :
    RegularFamily P M Q' :=
  LashofGoodPosition.postcompose F e e.isLocalHomeomorph

theorem targetFamily_eval (e : Q ≃ₜ Q') (F : RegularFamily P M Q) (z : P × M) :
    (targetFamily e F).eval z = e (F.eval z) := rfl

/-! ### 2. The target representative: the original open domain is kept literally -/

noncomputable def targetRepresentative (e : Q ≃ₜ Q') {X : Set M}
    (f : Representative P M Q X) : Representative P M Q' X :=
  ⟨f.domain, f.contains, targetFamily e f.family⟩

@[simp] theorem targetRepresentative_domain (e : Q ≃ₜ Q') {X : Set M}
    (f : Representative P M Q X) : (targetRepresentative e f).domain = f.domain := rfl

theorem targetRepresentative_eval (e : Q ≃ₜ Q') {X : Set M}
    (f : Representative P M Q X) (z : P × f.domain) :
    (targetRepresentative e f).family.eval z = e (f.family.eval z) := rfl

@[simp] theorem targetRepresentative_reparam_domain (e : Q ≃ₜ Q') {X : Set M}
    (f : Representative P M Q X) (r : C(P',P)) :
    (targetRepresentative e (f.reparam r)).domain = f.domain := rfl

@[simp] theorem reparam_targetRepresentative_domain (e : Q ≃ₜ Q') {X : Set M}
    (f : Representative P M Q X) (r : C(P',P)) :
    ((targetRepresentative e f).reparam r).domain = f.domain := rfl

/-- The actual uniform relation is preserved: the same common neighbourhood, with
the equality composed with `e`. -/
theorem agreeNear_target (e : Q ≃ₜ Q') {X : Set M} {f g : Representative P M Q X}
    (h : AgreeNear X f.family.eval g.family.eval) :
    AgreeNear X (targetRepresentative e f).family.eval
      (targetRepresentative e g).family.eval := by
  obtain ⟨W, hX, hWf, hWg, he⟩ := h
  exact ⟨W, hX, hWf, hWg, fun p x => by
    show e (f.family.eval (p, ⟨x.val, hWf x.property⟩)) =
      e (g.family.eval (p, ⟨x.val, hWg x.property⟩))
    rw [he p x]⟩

/-! ### 3. The induced map of the original germ quotient -/

noncomputable def targetGerm (e : Q ≃ₜ Q') {X : Set M} (f : Germ P M Q X) :
    Germ P M Q' X :=
  Quotient.map (targetRepresentative e) (fun _ _ h => agreeNear_target e h) f

theorem targetGerm_germ (e : Q ≃ₜ Q') {X : Set M} (f : Representative P M Q X) :
    targetGerm e (germ f) = germ (targetRepresentative e f) := rfl

theorem targetGerm_reparam (e : Q ≃ₜ Q') {X : Set M} (f : Germ P M Q X) (r : C(P',P)) :
    targetGerm e (LashofRegularGerms.reparam f r) =
      LashofRegularGerms.reparam (targetGerm e f) r := by
  induction f using Quotient.inductionOn with
  | h f =>
    change targetGerm e (LashofRegularGerms.reparam (germ f) r) =
      LashofRegularGerms.reparam (targetGerm e (germ f)) r
    simp only [LashofRegularGerms.reparam_germ, targetGerm_germ]
    apply Quotient.sound
    refine ⟨f.domain, f.contains, le_of_eq rfl, le_of_eq rfl, fun p x => ?_⟩
    show e ((f.family.reparam r).eval (p, ⟨x.val, _⟩)) =
      ((targetFamily e f.family).reparam r).eval (p, ⟨x.val, _⟩)
    rw [LashofHandleContract.RegularFamily.reparam_eval,
      LashofHandleContract.RegularFamily.reparam_eval]
    exact (targetFamily_eval e f.family (r p, ⟨x.val, _⟩)).symm

/-! ### 4. Restriction and the two-sided inverse laws -/

theorem targetGerm_restrict (e : Q ≃ₜ Q') {X K : Set M} (hXK : X ⊆ K)
    (f : Germ P M Q K) :
    targetGerm e (LashofLocalGermRestriction.restrict hXK f) =
      LashofLocalGermRestriction.restrict hXK (targetGerm e f) := by
  induction f using Quotient.inductionOn with
  | h f =>
    change targetGerm e (LashofLocalGermRestriction.restrict hXK (germ f)) =
      LashofLocalGermRestriction.restrict hXK (targetGerm e (germ f))
    rw [LashofLocalGermRestriction.restrict_germ, targetGerm_germ]
    show germ (targetRepresentative e
        (LashofLocalGermRestriction.restrictRepresentative hXK f)) =
      germ (LashofLocalGermRestriction.restrictRepresentative hXK
        (targetRepresentative e f))
    apply Quotient.sound
    exact ⟨f.domain, hXK.trans f.contains, le_of_eq rfl, le_of_eq rfl, fun p x => rfl⟩

theorem targetGerm_symm (e : Q ≃ₜ Q') {X : Set M} (f : Germ P M Q X) :
    targetGerm e.symm (targetGerm e f) = f := by
  induction f using Quotient.inductionOn with
  | h f =>
    change targetGerm e.symm (targetGerm e (germ f)) = germ f
    rw [targetGerm_germ]
    show germ (targetRepresentative e.symm (targetRepresentative e f)) = germ f
    apply Quotient.sound
    refine ⟨f.domain, f.contains, le_of_eq rfl, le_of_eq rfl, fun p x => ?_⟩
    show e.symm (e (f.family.eval (p, ⟨x.val, _⟩))) = f.family.eval (p, ⟨x.val, _⟩)
    rw [Homeomorph.symm_apply_apply]

theorem targetGerm_symm_apply (e : Q ≃ₜ Q') {X : Set M} (f : Germ P M Q' X) :
    targetGerm e (targetGerm e.symm f) = f := by
  induction f using Quotient.inductionOn with
  | h f =>
    change targetGerm e (targetGerm e.symm (germ f)) = germ f
    rw [targetGerm_germ]
    show germ (targetRepresentative e (targetRepresentative e.symm f)) = germ f
    apply Quotient.sound
    refine ⟨f.domain, f.contains, le_of_eq rfl, le_of_eq rfl, fun p x => ?_⟩
    show e (e.symm (f.family.eval (p, ⟨x.val, _⟩))) = f.family.eval (p, ⟨x.val, _⟩)
    rw [Homeomorph.apply_symm_apply]

theorem targetGerm_refl {X : Set M} (f : Germ P M Q X) :
    targetGerm (Homeomorph.refl Q) f = f := by
  induction f using Quotient.inductionOn with
  | h f =>
    change targetGerm (Homeomorph.refl Q) (germ f) = germ f
    rw [targetGerm_germ]
    show germ (targetRepresentative (Homeomorph.refl Q) f) = germ f
    apply Quotient.sound
    exact ⟨f.domain, f.contains, le_of_eq rfl, le_of_eq rfl, fun p x => rfl⟩

end DS051RegularTargetHomeomorph
#print axioms DS051RegularTargetHomeomorph.targetFamily_eval
#print axioms DS051RegularTargetHomeomorph.targetRepresentative_domain
#print axioms DS051RegularTargetHomeomorph.targetRepresentative_eval
#print axioms DS051RegularTargetHomeomorph.agreeNear_target
#print axioms DS051RegularTargetHomeomorph.targetGerm_germ
#print axioms DS051RegularTargetHomeomorph.targetGerm_reparam
#print axioms DS051RegularTargetHomeomorph.targetGerm_restrict
#print axioms DS051RegularTargetHomeomorph.targetGerm_symm
#print axioms DS051RegularTargetHomeomorph.targetGerm_symm_apply
#print axioms DS051RegularTargetHomeomorph.targetGerm_refl
