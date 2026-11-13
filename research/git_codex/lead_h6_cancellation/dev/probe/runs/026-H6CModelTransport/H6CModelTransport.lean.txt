import H6CModelNormalize
import H6CModelCone
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism
open DifferentialGeometry.Topology (Disk)
open CompactTriadInterface (Handle sphereDisk zeroDisk)
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {U : Opens P} {V : Opens Q} {Z : RelTriad U} {Z' : RelTriad V}
variable (D : CancellingPresentation Z) (D' : CancellingPresentation Z')
  (k : Fin D.three) (l : Fin D'.three)

/-- Normalize the belt-sphere patch by coning its explicit tame change of coordinates. -/
def pairHandle2Change : Handle 2 ≃ₜ Handle 2 :=
  (Homeomorph.refl (Disk 2)).prodCongr
    (coneSphereHomeomorph ((D.alongPair k).change (D'.alongPair l)) (D.along k (zeroDisk 2)))

/-- Normalize the attaching-sphere patch by the same construction. -/
def pairHandle3Change : Handle 3 ≃ₜ Handle 3 :=
  (coneSphereHomeomorph ((D.acrossPair k).change (D'.acrossPair l))
    (D.across k (zeroDisk 2))).prodCongr (Homeomorph.refl (Disk 2))

theorem pairHandle2Change_cross (c a : Disk 2) :
    pairHandle2Change D D' k l (c,sphereDisk (D.along k a)) =
      (c,sphereDisk (D'.along l a)) := by
  apply Prod.ext
  · rfl
  · change coneSphereHomeomorph _ _ (sphereDisk (D.along k a)) = _
    rw [coneSphereHomeomorph_boundary]
    exact congrArg sphereDisk ((D.alongPair k).change_first (D'.alongPair l) a)

theorem pairHandle3Change_cross (c a : Disk 2) :
    pairHandle3Change D D' k l (sphereDisk (D.across k c),a) =
      (sphereDisk (D'.across l c),a) := by
  apply Prod.ext
  · change coneSphereHomeomorph _ _ (sphereDisk (D.across k c)) = _
    rw [coneSphereHomeomorph_boundary]
    exact congrArg sphereDisk ((D.acrossPair k).change_first (D'.acrossPair l) c)
  · rfl

def pairHandleChange : Handle 2 ⊕ Handle 3 ≃ₜ Handle 2 ⊕ Handle 3 :=
  (pairHandle2Change D D' k l).sumCongr (pairHandle3Change D D' k l)

theorem pairHandleChange_relation (x y : Handle 2 ⊕ Handle 3) :
    pairRelation D k x y ↔ pairRelation D' l (pairHandleChange D D' k l x)
      (pairHandleChange D D' k l y) := by
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      change p = q ↔ pairHandle2Change D D' k l p = pairHandle2Change D D' k l q
      exact (pairHandle2Change D D' k l).injective.eq_iff.symm
    | inr q =>
      change (∃ c a : Disk 2, p = (c,sphereDisk (D.along k a)) ∧
        q = (sphereDisk (D.across k c),a)) ↔
        ∃ c a : Disk 2, pairHandle2Change D D' k l p = (c,sphereDisk (D'.along l a)) ∧
          pairHandle3Change D D' k l q = (sphereDisk (D'.across l c),a)
      constructor
      · rintro ⟨c,a,rfl,rfl⟩
        exact ⟨c,a,pairHandle2Change_cross D D' k l c a,pairHandle3Change_cross D D' k l c a⟩
      · rintro ⟨c,a,hp,hq⟩
        exact ⟨c,a,(pairHandle2Change D D' k l).injective
          (hp.trans (pairHandle2Change_cross D D' k l c a).symm),
          (pairHandle3Change D D' k l).injective
          (hq.trans (pairHandle3Change_cross D D' k l c a).symm)⟩
  | inr q =>
    cases y with
    | inl p =>
      change (∃ c a : Disk 2, p = (c,sphereDisk (D.along k a)) ∧
        q = (sphereDisk (D.across k c),a)) ↔
        ∃ c a : Disk 2, pairHandle2Change D D' k l p = (c,sphereDisk (D'.along l a)) ∧
          pairHandle3Change D D' k l q = (sphereDisk (D'.across l c),a)
      constructor
      · rintro ⟨c,a,rfl,rfl⟩
        exact ⟨c,a,pairHandle2Change_cross D D' k l c a,pairHandle3Change_cross D D' k l c a⟩
      · rintro ⟨c,a,hp,hq⟩
        exact ⟨c,a,(pairHandle2Change D D' k l).injective
          (hp.trans (pairHandle2Change_cross D D' k l c a).symm),
          (pairHandle3Change D D' k l).injective
          (hq.trans (pairHandle3Change_cross D D' k l c a).symm)⟩
    | inr p =>
      change q = p ↔ pairHandle3Change D D' k l q = pairHandle3Change D D' k l p
      exact (pairHandle3Change D D' k l).injective.eq_iff.symm

/-- A homeomorphism respecting equivalence relations descends to the quotient topologies. -/
def quotientHomeomorphOfRelation {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : Setoid X) (s : Setoid Y) (e : X ≃ₜ Y)
    (he : ∀ x y, r x y ↔ s (e x) (e y)) : Quotient r ≃ₜ Quotient s where
  toFun := Quotient.lift (fun x => Quotient.mk s (e x))
    (fun x y h => Quotient.sound ((he x y).1 h))
  invFun := Quotient.lift (fun y => Quotient.mk r (e.symm y))
    (fun x y h => Quotient.sound ((he (e.symm x) (e.symm y)).2 (by simpa using h)))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with | h x =>
      change Quotient.mk r (e.symm (e x)) = Quotient.mk r x
      rw [e.symm_apply_apply]
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with | h y =>
      change Quotient.mk s (e (e.symm y)) = Quotient.mk s y
      rw [e.apply_symm_apply]
  continuous_toFun := (continuous_quotient_mk'.comp e.continuous).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp e.symm.continuous).quotient_lift _

/-- All explicitly tame presentations have homeomorphic crossing quotients. This does
not assert the missing relative lens model of the reference quotient. -/
def pairQuotientChange : Quotient (pairSetoid D k) ≃ₜ Quotient (pairSetoid D' l) :=
  quotientHomeomorphOfRelation (pairSetoid D k) (pairSetoid D' l)
    (pairHandleChange D D' k l) (pairHandleChange_relation D D' k l)

@[simp] theorem pairQuotientChange_mk (x : Handle 2 ⊕ Handle 3) :
    pairQuotientChange D D' k l (Quotient.mk _ x) =
      Quotient.mk _ (pairHandleChange D D' k l x) := rfl
end Poincare4D.Section10H6
