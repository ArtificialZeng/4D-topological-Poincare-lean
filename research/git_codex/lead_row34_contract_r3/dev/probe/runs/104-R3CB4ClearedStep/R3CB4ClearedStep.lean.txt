import R3CB4WhitneyPassage
import R3CB4PatchMove

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree)
open Thm51Rows34
open CoreReembedding.FiniteWhitneyCancellation (BoundaryData)

namespace B4CancellingPair
variable {Q : LevelTree} {E : Row3Geometry Q} {S : B4Configuration E} (P : B4CancellingPair S)

/-- The part of a B4 step after geometric preparation. The moving sphere
passes across the supplied cleared disk. Any endpoint regularization which
preserves those incidence reads yields strict descent and the pasted tracks
of the actual cores. -/
theorem step_of_cleared_disk
    (K : ∀ b, B4PatchTrack (S.core b))
    (D : BoundaryData (⋃ b, range (K b).endpoint) (S.dual P.dualPort))
    (hi : P.intersections.first P.positive ∈ range D.patch)
    (hj : P.intersections.first P.negative ∈ range D.patch)
    (hpreserve : ∀ a b x z, (a ≠ P.dualPort ∨ x ∉ range D.patch) →
      S.dual a x = (K b).endpoint z → S.dual a x = S.core b z)
    (hregularize : ∀ (g : C(CylinderSphere,Complement Q)),
      (S.dual P.dualPort).Homotopic g →
      (∀ b x z, g x = (K b).endpoint z ↔
        x ∉ range D.patch ∧ S.dual P.dualPort x = (K b).endpoint z) →
      ∃ S' : B4Configuration E, (∀ b, S'.core b = (K b).endpoint) ∧
        (∀ a, a ≠ P.dualPort → S'.dual a = S.dual a) ∧
        ∀ b x z, S'.dual P.dualPort x = S'.core b z → g x = (K b).endpoint z) :
    ∃ S' : B4Configuration E, S'.weight + 2 ≤ S.weight ∧
      ∀ b, Nonempty (SupportedCoreHomotopy (S.core b) (S'.core b)) := by
  classical
  obtain ⟨g,H,_,_,_,_,hmove⟩ := weak_passage_exact_incidence D
  have hread b x z : g x = (K b).endpoint z ↔
      x ∉ range D.patch ∧ S.dual P.dualPort x = (K b).endpoint z :=
    hmove _ _ (mem_iUnion.mpr ⟨b,mem_range_self z⟩)
  obtain ⟨S',hcore,hother,hactive⟩ := hregularize g ⟨H⟩ hread
  have hold a b x z (e : S'.dual a x = S'.core b z) : S.dual a x = S.core b z := by
    by_cases ha : a = P.dualPort
    · subst a
      obtain ⟨hx,he⟩ := (hread b x z).mp (hactive b x z e)
      exact hpreserve P.dualPort b x z (Or.inr hx) he
    · exact hpreserve a b x z (Or.inl ha) (by simpa only [hother a ha,hcore b] using e)
  have removed (i : Fin P.intersections.count) (him : P.intersections.first i ∈ range D.patch) :
      S'.dual P.dualPort (P.intersections.first i) ≠
        S'.core P.corePort (P.intersections.second i) :=
    fun he => ((hread _ _ _).mp (hactive _ _ _ he)).1 him
  exact ⟨S',P.weight_add_two_le_of_incidence_deletion S' hold (removed _ hi) (removed _ hj),
    fun b => ⟨hcore b ▸ (K b).toSupportedCoreHomotopy⟩⟩

end B4CancellingPair
end Poincare4D.Row34R3
