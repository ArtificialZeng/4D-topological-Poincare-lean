import EdgeSlice
import Mathlib.Topology.CompactOpen

/-! An actual adjunction commutes with a locally compact product factor.
This proves, rather than assumes, the quotient/product topology needed for
the four-dimensional edge normal model. -/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.AttachmentManifoldRoute.AdjunctionProduct

open Set Topology ContinuousMap
open DifferentialGeometry.Topology

variable {A B X T : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace T]

abbrev ProductSpace (i : A → B) (f : A → X) (T : Type*) [TopologicalSpace T] :=
  AdjunctionSpace (Prod.map i (id : T → T)) (Prod.map f (id : T → T))

def forwardRep (i : A → B) (f : A → X) : (B × T) ⊕ (X × T) → AdjunctionSpace i f × T :=
  Sum.elim (fun p => (adjunctionCell i f p.1, p.2))
    (fun p => (adjunctionLower (i := i) f p.1, p.2))

omit [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace T] in
theorem forwardRep_rel (i : A → B) (f : A → X)
    (p q : (B × T) ⊕ (X × T))
    (h : adjunctionRel (Prod.map i id) (Prod.map f id) p q) :
    forwardRep i f p = forwardRep i f q := by
  rcases h with ⟨⟨a, t⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Prod.ext (adjunction_coherence i f a) rfl
  · symm
    exact Prod.ext (adjunction_coherence i f a) rfl

def forward (i : A → B) (f : A → X) : C(ProductSpace i f T, AdjunctionSpace i f × T) :=
  ⟨Quot.lift (forwardRep i f) (forwardRep_rel i f),
    continuous_adjunction_lift (Prod.map i id) (Prod.map f id) (forwardRep_rel i f)
      (((continuous_adjunctionCell i f).comp continuous_fst |>.prodMk continuous_snd).sumElim
        ((continuous_adjunctionLower i f).comp continuous_fst |>.prodMk continuous_snd))⟩

def backwardRep (i : A → B) (f : A → X) (t : T) : B ⊕ X → ProductSpace i f T :=
  Sum.elim (fun b => adjunctionCell (Prod.map i id) (Prod.map f id) (b, t))
    (fun x => adjunctionLower (i := Prod.map i id) (Prod.map f id) (x, t))

omit [TopologicalSpace B] [TopologicalSpace X] in
theorem backwardRep_rel (i : A → B) (f : A → X) (t : T) (p q : B ⊕ X)
    (h : adjunctionRel i f p q) : backwardRep i f t p = backwardRep i f t q := by
  rcases h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact adjunction_coherence (Prod.map i id) (Prod.map f id) (a, t)
  · exact (adjunction_coherence (Prod.map i id) (Prod.map f id) (a, t)).symm

def backwardFun (i : A → B) (f : A → X) (p : AdjunctionSpace i f × T) : ProductSpace i f T :=
  Quot.lift (backwardRep i f p.2) (backwardRep_rel i f p.2) p.1

theorem continuous_backwardFun [LocallyCompactSpace T] (i : A → B) (f : A → X) :
    Continuous (backwardFun (T := T) i f) := by
  apply (isQuotientMap_adjunctionMk i f).continuous_lift_prod_left
  have he : (fun p : (B ⊕ X) × T => backwardFun i f (adjunctionMk i f p.1, p.2)) =
      Sum.elim (adjunctionCell (Prod.map i id) (Prod.map f id))
        (adjunctionLower (i := Prod.map i id) (Prod.map f id)) ∘ Homeomorph.sumProdDistrib := by
    funext p
    rcases p with ⟨b | x, t⟩ <;> rfl
  rw [he]
  exact ((continuous_adjunctionCell (Prod.map i id) (Prod.map f id)).sumElim
    (continuous_adjunctionLower (Prod.map i id) (Prod.map f id))).comp
      Homeomorph.sumProdDistrib.continuous

def backward [LocallyCompactSpace T] (i : A → B) (f : A → X) :
    C(AdjunctionSpace i f × T, ProductSpace i f T) :=
  ⟨backwardFun i f, continuous_backwardFun i f⟩

theorem backward_forward [LocallyCompactSpace T] (i : A → B) (f : A → X)
    (p : ProductSpace i f T) : backward i f (forward i f p) = p := by
  induction p using Quot.ind with
  | mk p => cases p <;> rfl

theorem forward_backward [LocallyCompactSpace T] (i : A → B) (f : A → X)
    (p : AdjunctionSpace i f × T) : forward i f (backward i f p) = p := by
  rcases p with ⟨p, t⟩
  induction p using Quot.ind with
  | mk p => cases p <;> rfl

/-- This actual quotient-product homeomorphism needs local compactness of
the unchanged factor, not a gluing or manifold conclusion as a hypothesis. -/
def productHomeomorph [LocallyCompactSpace T] (i : A → B) (f : A → X) :
    ProductSpace i f T ≃ₜ (AdjunctionSpace i f × T) where
  toFun := forward i f
  invFun := backward i f
  left_inv := backward_forward i f
  right_inv := forward_backward i f
  continuous_toFun := (forward i f).continuous
  continuous_invFun := (backward i f).continuous

theorem productHomeomorph_cell [LocallyCompactSpace T] (i : A → B) (f : A → X)
    (b : B) (t : T) :
    productHomeomorph i f (adjunctionCell (Prod.map i id) (Prod.map f id) (b, t)) =
      (adjunctionCell i f b, t) := rfl

theorem productHomeomorph_lower [LocallyCompactSpace T] (i : A → B) (f : A → X)
    (x : X) (t : T) :
    productHomeomorph i f (adjunctionLower (i := Prod.map i id) (Prod.map f id) (x, t)) =
      (adjunctionLower (i := i) f x, t) := rfl

end Poincare4D.AttachmentManifoldRoute.AdjunctionProduct

namespace Poincare4D.AttachmentManifoldRoute

open PlumbingCorner
open DifferentialGeometry.Topology

abbrev EdgeFour := AdjunctionProduct.ProductSpace childRay parentRay (ℝ × ℝ)

/-- The genuine four-dimensional edge adjunction has an explicit half-space
model; its topology is the actual quotient topology on the four-dimensional pieces. -/
def edgeFourHomeomorph : EdgeFour ≃ₜ (HalfPlane × (ℝ × ℝ)) :=
  (AdjunctionProduct.productHomeomorph childRay parentRay).trans edgeProductHomeomorph

theorem edgeFourHomeomorph_child (p : Quadrant) (t : ℝ × ℝ) :
    edgeFourHomeomorph (adjunctionCell (Prod.map childRay id) (Prod.map parentRay id) (p, t)) =
      (childModel p, t) := rfl

theorem edgeFourHomeomorph_parent (p : HalfPlane) (t : ℝ × ℝ) :
    edgeFourHomeomorph (adjunctionLower (i := Prod.map childRay id) (Prod.map parentRay id) (p, t)) =
      (parentModel p, t) := rfl

end Poincare4D.AttachmentManifoldRoute

#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.ProductSpace
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.forwardRep
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.forwardRep_rel
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.forward
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.backwardRep
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.backwardRep_rel
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.backwardFun
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.continuous_backwardFun
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.backward
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.backward_forward
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.forward_backward
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.productHomeomorph
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.productHomeomorph_cell
#print axioms Poincare4D.AttachmentManifoldRoute.AdjunctionProduct.productHomeomorph_lower
#print axioms Poincare4D.AttachmentManifoldRoute.EdgeFour
#print axioms Poincare4D.AttachmentManifoldRoute.edgeFourHomeomorph
#print axioms Poincare4D.AttachmentManifoldRoute.edgeFourHomeomorph_child
#print axioms Poincare4D.AttachmentManifoldRoute.edgeFourHomeomorph_parent
