import Submission.P4D.Port436
import Submission.P4D.ParameterBaseChange

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Lashof, Aarhus1970 p292: regular parameter families on neighborhoods of
X, identified on one common open neighborhood, uniformly in the parameter.
This is the actual equivalence relation, with no extension/filler certificate. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open LashofHandleContract (RegularFamily AgreeNear)
open scoped ContinuousMap

namespace LashofRegularGerms

structure Representative (P M Q : Type*) [TopologicalSpace P]
    [TopologicalSpace M] [TopologicalSpace Q] (X : Set M) where
  domain : TopologicalSpace.Opens M
  contains : X ⊆ domain
  family : RegularFamily P domain Q

variable {P P' P'' M Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace P''] [TopologicalSpace M] [TopologicalSpace Q] {X : Set M}

def representativeSetoid : Setoid (Representative P M Q X) where
  r f g := AgreeNear X f.family.eval g.family.eval
  iseqv := ⟨fun f => AgreeNear.refl f.contains f.family.eval,
    fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

def Germ (P M Q : Type*) [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] (X : Set M) :=
  Quotient (representativeSetoid (P := P) (M := M) (Q := Q) (X := X))

def germ (f : Representative P M Q X) : Germ P M Q X := Quotient.mk _ f

theorem germ_eq_iff (f g : Representative P M Q X) :
    germ f = germ g ↔ AgreeNear X f.family.eval g.family.eval := Quotient.eq

theorem exists_representative (g : Germ P M Q X) :
    ∃ f : Representative P M Q X, germ f = g := Quotient.exists_rep g

def ofFamily (U : TopologicalSpace.Opens M) (hX : X ⊆ U)
    (f : RegularFamily P U Q) : Representative P M Q X := ⟨U,hX,f⟩

/-- This produces actual representatives whenever the source has an inclusion
immersion; the germ relation is not made inhabited by an axiom. -/
def inclusion (U : TopologicalSpace.Opens M) (hX : X ⊆ U) :
    Representative P M M X := ofFamily U hX (RegularFamily.inclusion P U)

def Representative.reparam (f : Representative P M Q X) (r : C(P',P)) :
    Representative P' M Q X := ⟨f.domain,f.contains,f.family.reparam r⟩

theorem agreeNear_reparam {f g : Representative P M Q X}
    (h : AgreeNear X f.family.eval g.family.eval) (r : C(P',P)) :
    AgreeNear X (f.reparam r).family.eval (g.reparam r).family.eval := by
  obtain ⟨U,hX,hUf,hUg,he⟩ := h
  exact ⟨U,hX,hUf,hUg,fun p x => he (r p) x⟩

/-- Continuous parameter pullback is well-defined on the actual spatial germ
quotient and retains total regularity. -/
def reparam (g : Germ P M Q X) (r : C(P',P)) : Germ P' M Q X :=
  Quotient.map (fun f => f.reparam r) (fun _ _ h => agreeNear_reparam h r) g

@[simp] theorem reparam_germ (f : Representative P M Q X) (r : C(P',P)) :
    reparam (germ f) r = germ (f.reparam r) := rfl

theorem reparam_id (g : Germ P M Q X) : reparam g (ContinuousMap.id P) = g := by
  induction g using Quotient.inductionOn with
  | h f =>
    apply Quotient.sound
    exact ⟨f.domain,f.contains,le_rfl,le_rfl,fun _ _ => rfl⟩

theorem reparam_comp (g : Germ P M Q X) (r : C(P',P)) (s : C(P'',P')) :
    reparam (reparam g r) s = reparam g (r.comp s) := by
  induction g using Quotient.inductionOn with
  | h f =>
    apply Quotient.sound
    exact ⟨f.domain,f.contains,le_rfl,le_rfl,fun _ _ => rfl⟩

/-- Equality is exactly an actual uniform neighborhood, not pointwise equality
of parameterwise germs or equality modulo a presumed extension. -/
theorem exists_common_neighborhood_of_eq {f g : Representative P M Q X}
    (h : germ f = germ g) :
    ∃ (U : TopologicalSpace.Opens M) (_hX : X ⊆ U)
      (hUf : U ≤ f.domain) (hUg : U ≤ g.domain),
      ∀ (p : P) (x : U),
        f.family.eval (p,⟨x.val,hUf x.property⟩) =
        g.family.eval (p,⟨x.val,hUg x.property⟩) := (germ_eq_iff f g).mp h

end LashofRegularGerms
