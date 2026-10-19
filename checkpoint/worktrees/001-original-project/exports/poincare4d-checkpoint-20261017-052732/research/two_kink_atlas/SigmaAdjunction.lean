import Poincare4D.OpenAdjunctionCoordinates

/-! Disjoint families of actual ordinary adjunctions. The homeomorphism is
constructed by quotient lifts in both directions, for arbitrary index type. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SigmaAdjunction
open Set Topology Function DifferentialGeometry.Topology
variable {ι : Type*} {A B X : ι → Type*}
  [∀ k, TopologicalSpace (B k)] [∀ k, TopologicalSpace (X k)]
variable (i : ∀ k, A k → B k) (f : ∀ k, A k → X k)

def cell : (Σ k, A k) → Σ k, B k := fun a => ⟨a.1, i a.1 a.2⟩
def lower : (Σ k, A k) → Σ k, X k := fun a => ⟨a.1, f a.1 a.2⟩

def toRep : (Σ k, B k) ⊕ (Σ k, X k) → Σ k, AdjunctionSpace (i k) (f k) :=
  Sum.elim (fun b => ⟨b.1, adjunctionCell (i b.1) (f b.1) b.2⟩)
    (fun x => ⟨x.1, adjunctionLower (i := i x.1) (f x.1) x.2⟩)

omit [∀ k, TopologicalSpace (B k)] [∀ k, TopologicalSpace (X k)] in
private theorem toRep_rel (a b) (h : adjunctionRel (cell i) (lower f) a b) :
    toRep i f a = toRep i f b := by
  rcases h with ⟨⟨k,a⟩, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact congrArg (Sigma.mk k) (adjunction_coherence (i k) (f k) a)
  · exact congrArg (Sigma.mk k) (adjunction_coherence (i k) (f k) a).symm

def forward : AdjunctionSpace (cell i) (lower f) → Σ k, AdjunctionSpace (i k) (f k) :=
  Quot.lift (toRep i f) (toRep_rel i f)

private def fromRep (k : ι) : B k ⊕ X k → AdjunctionSpace (cell i) (lower f) :=
  Sum.elim (fun b => adjunctionCell (cell i) (lower f) ⟨k,b⟩)
    (fun x => adjunctionLower (i := cell i) (lower f) ⟨k,x⟩)

omit [∀ k, TopologicalSpace (B k)] [∀ k, TopologicalSpace (X k)] in
private theorem fromRep_rel (k : ι) (a b) (h : adjunctionRel (i k) (f k) a b) :
    fromRep i f k a = fromRep i f k b := by
  rcases h with ⟨a, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact adjunction_coherence (cell i) (lower f) ⟨k,a⟩
  · exact (adjunction_coherence (cell i) (lower f) ⟨k,a⟩).symm

def backward : (Σ k, AdjunctionSpace (i k) (f k)) → AdjunctionSpace (cell i) (lower f) :=
  fun z => Quot.lift (fromRep i f z.1) (fromRep_rel i f z.1) z.2

omit [∀ k, TopologicalSpace (B k)] [∀ k, TopologicalSpace (X k)] in
theorem from_to (z : AdjunctionSpace (cell i) (lower f)) : backward i f (forward i f z) = z := by
  induction z using Quot.ind with
  | mk z => cases z <;> rfl

omit [∀ k, TopologicalSpace (B k)] [∀ k, TopologicalSpace (X k)] in
theorem to_from (z : Σ k, AdjunctionSpace (i k) (f k)) : forward i f (backward i f z) = z := by
  rcases z with ⟨k,z⟩
  induction z using Quot.ind with
  | mk z => cases z <;> rfl

theorem continuous_to : Continuous (forward i f) := by
  apply continuous_adjunction_lift
  apply Continuous.sumElim
  · apply continuous_sigma
    intro k
    exact continuous_sigmaMk.comp (continuous_adjunctionCell (i k) (f k))
  · apply continuous_sigma
    intro k
    exact continuous_sigmaMk.comp (continuous_adjunctionLower (i k) (f k))

theorem continuous_from : Continuous (backward i f) := by
  apply continuous_sigma
  intro k
  change Continuous (Quot.lift (fromRep i f k) (fromRep_rel i f k))
  apply continuous_adjunction_lift
  exact ((continuous_adjunctionCell (cell i) (lower f)).comp continuous_sigmaMk).sumElim
    ((continuous_adjunctionLower (cell i) (lower f)).comp continuous_sigmaMk)

def homeomorph : AdjunctionSpace (cell i) (lower f) ≃ₜ Σ k, AdjunctionSpace (i k) (f k) where
  toFun := forward i f
  invFun := backward i f
  left_inv := from_to i f
  right_inv := to_from i f
  continuous_toFun := continuous_to i f
  continuous_invFun := continuous_from i f
end Poincare4D.SigmaAdjunction
