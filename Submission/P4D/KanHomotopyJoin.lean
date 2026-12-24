import Submission.P4D.Port436
import Submission.P4D.MappingParameters
import Submission.P4D.KanSingleEdge
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Genuine simplicial homotopies to a common endpoint can be joined when
only the target is Kan. The actual mapping-space outer and inner horns
produce the reversed edge and the composite edge. -/
noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

namespace LashofKanHomotopyJoin

variable {W X Y : SSet.{u}}

/-- Precompose a genuine interval homotopy, retaining its actual endpoints. -/
def whiskerLeft (a : W ⟶ X) {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Homotopy (a ≫ f) (a ≫ g) where
  h := a ▷ Δ[1] ≫ H.h
  h₀ := by
    ext n x
    exact congrArg (fun k : X ⟶ Y => k.app n (a.app n x)) H.h₀
  h₁ := by
    ext n x
    exact congrArg (fun k : X ⟶ Y => k.app n (a.app n x)) H.h₁
  rel := by
    ext n x
    exact (show False from x.1.property).elim

/-- Two actual homotopies to the same map produce an actual homotopy
between the original maps. No chosen inverse or composition is supplied. -/
theorem nonempty_homotopy_of_common_target [KanComplex Y]
    {f g h : X ⟶ Y} (Hf : SSet.Homotopy f h) (Hg : SSet.Homotopy g h) :
    Nonempty (SSet.Homotopy f g) := by
  obtain ⟨r,_⟩ := LashofKanRepresentatives.exists_right_inverse_triangle
    (LashofMappingParameters.homotopyEdge Hg)
  obtain ⟨c,_⟩ := LashofKanRepresentatives.exists_composite_triangle
    (LashofMappingParameters.homotopyEdge Hf) r
  exact ⟨LashofMappingParameters.edgeHomotopy c⟩

/-- Choose the actual interval homotopy obtained by the two Kan horn fills. -/
def join [KanComplex Y] {f g h : X ⟶ Y}
    (Hf : SSet.Homotopy f h) (Hg : SSet.Homotopy g h) :
    SSet.Homotopy f g :=
  (nonempty_homotopy_of_common_target Hf Hg).some

end LashofKanHomotopyJoin

#print axioms LashofKanHomotopyJoin.whiskerLeft
#print axioms LashofKanHomotopyJoin.nonempty_homotopy_of_common_target
#print axioms LashofKanHomotopyJoin.join
