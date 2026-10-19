import Poincare4D.DoubleCylinderHomotopyEquiv

/-! Interval-parametric descent through an actual ordinary adjunction. -/
noncomputable section
namespace Poincare4D.ParametricAdjunction
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology

variable {A B P Y : Type*} [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace Y]

def rep (L : C(I × B,Y)) (R : C(I × P,Y)) (t : I) : B ⊕ P → Y :=
  Sum.elim (fun b => L (t,b)) (fun p => R (t,p))

theorem rep_rel (i : A → B) (f : A → P) (L : C(I × B,Y)) (R : C(I × P,Y))
    (hs : ∀ t a, L (t,i a) = R (t,f a)) (t : I) (p q : B ⊕ P)
    (h : adjunctionRel i f p q) : rep L R t p = rep L R t q := by
  rcases h with ⟨a, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hs t a
  · exact (hs t a).symm

def descFun (i : A → B) (f : A → P) (L : C(I × B,Y)) (R : C(I × P,Y))
    (hs : ∀ t a, L (t,i a) = R (t,f a)) (p : I × AdjunctionSpace i f) : Y :=
  Quot.lift (rep L R p.1) (rep_rel i f L R hs p.1) p.2

theorem continuous_descFun (i : A → B) (f : A → P) (L : C(I × B,Y)) (R : C(I × P,Y))
    (hs : ∀ t a, L (t,i a) = R (t,f a)) : Continuous (descFun i f L R hs) := by
  apply (isQuotientMap_adjunctionMk i f).continuous_lift_prod_right
  have he : (fun p : I × (B ⊕ P) => descFun i f L R hs (p.1,adjunctionMk i f p.2)) =
      (Sum.elim L R) ∘ Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨t,b | p⟩ <;> rfl
  rw [he]
  exact (L.continuous.sumElim R.continuous).comp Homeomorph.prodSumDistrib.continuous

def desc (i : A → B) (f : A → P) (L : C(I × B,Y)) (R : C(I × P,Y))
    (hs : ∀ t a, L (t,i a) = R (t,f a)) : C(I × AdjunctionSpace i f,Y) :=
  ⟨descFun i f L R hs,continuous_descFun i f L R hs⟩

theorem desc_cell (i : A → B) (f : A → P) (L : C(I × B,Y)) (R : C(I × P,Y))
    (hs : ∀ t a, L (t,i a) = R (t,f a)) (t : I) (b : B) :
    desc i f L R hs (t,adjunctionCell i f b) = L (t,b) := rfl

theorem desc_lower (i : A → B) (f : A → P) (L : C(I × B,Y)) (R : C(I × P,Y))
    (hs : ∀ t a, L (t,i a) = R (t,f a)) (t : I) (p : P) :
    desc i f L R hs (t,adjunctionLower f p) = R (t,p) := rfl

end Poincare4D.ParametricAdjunction
