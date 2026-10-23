import TwoBlockCollapseTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTwoBlockRelativeCollapse.Generic
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy

universe u v w
variable {A : Type u} {B : Type v} {X : Type w}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
variable (i : C(A,B)) (f : C(A,X)) (K : Set B)

abbrev Q := AdjunctionSpace i f

def cell : C(B,Q i f) := ⟨adjunctionCell i f,continuous_adjunctionCell i f⟩
def lower : C(X,Q i f) := ⟨adjunctionLower (i := i) f,continuous_adjunctionLower i f⟩

def firstCore : Set (Q i f) := cell i f '' K ∪ ⋃ _ : Unit, range (lower i f)
def finalCore (P : Set X) : Set (Q i f) := cell i f '' K ∪ lower i f '' P

def firstRep (D : StrongDeformationRetract (K ∪ range i)) (s : I) : B ⊕ X → Q i f :=
  Sum.elim (fun b => cell i f (D.homotopy (s,b))) (lower i f)

theorem firstRep_rel (D : StrongDeformationRetract (K ∪ range i)) (s : I)
    (p q : B ⊕ X) (h : adjunctionRel i f p q) :
    firstRep i f K D s p = firstRep i f K D s q := by
  have hs (a : A) : firstRep i f K D s (Sum.inl (i a)) =
      firstRep i f K D s (Sum.inr (f a)) := by
    change cell i f (D.homotopy (s,i a)) = lower i f (f a)
    rw [D.homotopy_fixed_on s (Or.inr (mem_range_self a))]
    exact adjunction_coherence i f a
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hs a
  · exact (hs a).symm

def firstMotion (D : StrongDeformationRetract (K ∪ range i)) (p : I × Q i f) : Q i f :=
  Quot.lift (firstRep i f K D p.1) (firstRep_rel i f K D p.1) p.2

@[simp] theorem firstMotion_cell (D : StrongDeformationRetract (K ∪ range i))
    (s : I) (b : B) :
    firstMotion i f K D (s,cell i f b) = cell i f (D.homotopy (s,b)) := rfl
@[simp] theorem firstMotion_lower (D : StrongDeformationRetract (K ∪ range i))
    (s : I) (x : X) : firstMotion i f K D (s,lower i f x) = lower i f x := rfl

theorem continuous_firstMotion (D : StrongDeformationRetract (K ∪ range i)) :
    Continuous (firstMotion i f K D) := by
  apply (isQuotientMap_adjunctionMk i f).continuous_lift_prod_right
  have he : (fun p : I × (B ⊕ X) => firstMotion i f K D
      (p.1,adjunctionMk i f p.2)) =
      (Sum.elim (fun p : I × B => cell i f (D.homotopy p))
        (fun p : I × X => lower i f p.2)) ∘ Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨s,b | x⟩ <;> rfl
  rw [he]
  exact (((cell i f).continuous.comp D.homotopy.continuous).sumElim
    ((lower i f).continuous.comp continuous_snd)).comp Homeomorph.prodSumDistrib.continuous

theorem firstMotion_zero (D : StrongDeformationRetract (K ∪ range i)) (q : Q i f) :
    firstMotion i f K D (0,q) = q := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl b =>
      change cell i f (D.homotopy (0,b)) = cell i f b
      rw [D.homotopy.apply_zero]
      rfl
    | inr x => rfl

theorem firstMotion_fixed (D : StrongDeformationRetract (K ∪ range i))
    (s : I) (q : Q i f) (hq : q ∈ firstCore i f K) : firstMotion i f K D (s,q) = q := by
  rcases hq with ⟨b,hb,rfl⟩ | hx
  · rw [firstMotion_cell,D.homotopy_fixed_on s (Or.inl hb)]
  · obtain ⟨_,x,rfl⟩ := mem_iUnion.mp hx
    rfl

theorem firstMotion_one_mem (D : StrongDeformationRetract (K ∪ range i)) (q : Q i f) :
    firstMotion i f K D (1,q) ∈ firstCore i f K := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl b =>
      change cell i f (D.homotopy (1,b)) ∈ _
      rw [D.homotopy.apply_one]
      change cell i f (D.retraction b).val ∈ _
      rcases (D.retraction b).property with hK | ⟨a,ha⟩
      · exact Or.inl ⟨_,hK,rfl⟩
      · apply Or.inr
        exact mem_iUnion.mpr ⟨(),f a,by change lower i f (f a) = cell i f (D.retraction b).val; rw [←ha]; exact (adjunction_coherence i f a).symm⟩
    | inr x => exact Or.inr (mem_iUnion.mpr ⟨(),x,rfl⟩)

def firstRetraction (D : StrongDeformationRetract (K ∪ range i)) : C(Q i f,firstCore i f K) :=
  ⟨fun q => ⟨firstMotion i f K D (1,q),firstMotion_one_mem i f K D q⟩,
    ((continuous_firstMotion i f K D).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem finalCore_subset (P : Set X) : finalCore i f K P ⊆ firstCore i f K := by
  rintro q (hq | ⟨x,_,rfl⟩)
  · exact Or.inl hq
  · exact Or.inr (mem_iUnion.mpr ⟨(),x,rfl⟩)

end Poincare4D.ActualTwoBlockRelativeCollapse.Generic
