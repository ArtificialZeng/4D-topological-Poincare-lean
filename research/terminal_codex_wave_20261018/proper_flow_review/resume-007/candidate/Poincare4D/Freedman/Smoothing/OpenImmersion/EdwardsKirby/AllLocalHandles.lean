import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ZeroHandleAdapter
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OneHandleAdapter
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.TwoHandleAdapter
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ThreeHandleAdapter
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.TopHandleAdapter

/-! The actual five index results produce one common contract. Neither a
wanted deformation nor a local standardness certificate is a caller input. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology
open scoped ContinuousMap

theorem exists_localDeformation (k : Index) : Nonempty (LocalDeformation k) := by
  fin_cases k
  · exact exists_zero_localDeformation
  · exact exists_one_localDeformation
  · exact exists_two_localDeformation
  · exact exists_three_localDeformation
  · exact exists_top_localDeformation

def actualLocalData (k : Index) : LocalDeformation k := Classical.choice (exists_localDeformation k)

/-- Every original four-dimensional handle index has the same genuine
neighborhood-controlled deformation, retaining its whole physical boundary. -/
theorem exists_uniform_local_deformation (k : Index) (Q : TopologicalSpace.Opens (Emb k))
    (hQ : inclusionEmbedding k ∈ Q) :
    ∃(P : TopologicalSpace.Opens (Emb k))(hi : inclusionEmbedding k ∈ P)
      (Ψ : C(P × unitInterval,Emb k)),
      (∀e,Ψ (e,0) = e.val) ∧
      (∀e x,x ∈ core k → (Ψ (e,1)).val x = inclusion k x) ∧
      (∀e t,EqOn (Ψ (e,t)).val e.val.val (sourceBoundary k)) ∧
      (∀t,Ψ (⟨inclusionEmbedding k,hi⟩,t) = inclusionEmbedding k) ∧
      (∀e t,Ψ (e,t) ∈ Q) :=
  (actualLocalData k).within Q hQ

end EdwardsKirbyUniformHandle
