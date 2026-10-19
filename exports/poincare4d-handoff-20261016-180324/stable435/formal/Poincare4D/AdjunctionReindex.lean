import Poincare4D.OpenAdjunctionCoordinates

/-! Changing the parameterization of a trace does not change the literal
ordinary adjunction. Both maps preserve every actual representative. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AdjunctionReindex
open DifferentialGeometry.Topology
variable {A A' B X :Type*} [TopologicalSpace B] [TopologicalSpace X]
variable (i:A→B) (f:A→X) (e:A'≃A)

omit [TopologicalSpace B] [TopologicalSpace X] in
private theorem rel_forward (u v:B⊕X) (h:adjunctionRel (i∘e) (f∘e) u v) :
    adjunctionMk i f u=adjunctionMk i f v := by
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact adjunction_coherence i f (e a)
  · exact (adjunction_coherence i f (e a)).symm

def forward :AdjunctionSpace (i∘e) (f∘e)→AdjunctionSpace i f :=
  Quot.lift (adjunctionMk i f) (rel_forward i f e)

omit [TopologicalSpace B] [TopologicalSpace X] in
private theorem rel_backward (u v:B⊕X) (h:adjunctionRel i f u v) :
    adjunctionMk (i∘e) (f∘e) u=adjunctionMk (i∘e) (f∘e) v := by
  have hc (a:A) : adjunctionCell (i∘e) (f∘e) (i a)=
      adjunctionLower (i:=i∘e) (f∘e) (f a) := by
    simpa using adjunction_coherence (i∘e) (f∘e) (e.symm a)
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hc a
  · exact (hc a).symm

def backward :AdjunctionSpace i f→AdjunctionSpace (i∘e) (f∘e) :=
  Quot.lift (adjunctionMk (i∘e) (f∘e)) (rel_backward i f e)

def homeomorph :AdjunctionSpace (i∘e) (f∘e)≃ₜAdjunctionSpace i f where
  toFun:=forward i f e
  invFun:=backward i f e
  left_inv:=by intro x; induction x using Quot.ind; rfl
  right_inv:=by intro x; induction x using Quot.ind; rfl
  continuous_toFun:=continuous_adjunction_lift _ _ _ (continuous_adjunctionMk i f)
  continuous_invFun:=continuous_adjunction_lift _ _ _ (continuous_adjunctionMk _ _)
end Poincare4D.AdjunctionReindex
