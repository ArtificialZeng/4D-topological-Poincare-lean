import R3CB4SourceArcs

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree)
open Thm51Rows34
open Thm51Rows34.R2 (Plane)

namespace B4CancellingPair
variable {Q : LevelTree} {E : Row3Geometry Q} {S : B4Configuration E} (P : B4CancellingPair S)

/-- For distinct physical crossings, choose arcs whose open portions meet
none of the other family. Every protected sphere/core parameter comes from
the full incidence enumerations, including incidences between other ports. -/
theorem source_arcs_avoid_other_incidence
    (hphysical : S.dual P.dualPort (P.intersections.first P.positive) ≠
      S.dual P.dualPort (P.intersections.first P.negative)) :
    ∃ (α : P.dualJoinType) (β : P.coreJoinType),
      Function.Injective α ∧ Function.Injective β ∧
      (∀ t, t ≠ 0 → t ≠ 1 → ∀ b z, S.dual P.dualPort (α t) ≠ S.core b z) ∧
      (∀ t, t ≠ 0 → t ≠ 1 → ∀ a x, S.dual a x ≠ S.core P.corePort (β t)) ∧
      (P.selectedLoop α β).Homotopic (Path.refl _) := by
  let X := ⋃ b, range (S.intersections P.dualPort b).first
  let Y := ⋃ a, range (S.intersections a P.corePort).second
  let x₀ := P.intersections.first P.positive
  let x₁ := P.intersections.first P.negative
  let y₀ := P.intersections.second P.positive
  let y₁ := P.intersections.second P.negative
  let F := X \ {x₀,x₁}
  let G := Y \ {y₀,y₁}
  have hF : F.Finite := (finite_iUnion (fun _ => finite_range _)).sdiff
  have hG : G.Finite := (finite_iUnion (fun _ => finite_range _)).sdiff
  have hα : x₀ ≠ x₁ := fun h => hphysical (congrArg (S.dual P.dualPort) h)
  have hβ : y₀ ≠ y₁ := fun h => hphysical
    (P.positiveIncidence.trans ((congrArg (S.core P.corePort) h).trans P.negativeIncidence.symm))
  obtain ⟨α,β,hαinj,hαF,hβinj,hβG,hn⟩ := P.select_source_arcs hF hG hα hβ
    (by change x₀ ∉ F; simp [F]) (by change x₁ ∉ F; simp [F])
    (by change y₀ ∉ G; simp [G]) (by change y₁ ∉ G; simp [G])
  refine ⟨α,β,hαinj,hβinj,?_,?_,hn⟩
  · intro t ht₀ ht₁ b z he
    obtain ⟨i,hi,_⟩ := ((S.intersections P.dualPort b).complete _ _).mp he
    have hmem : α t ∈ X := mem_iUnion.mpr ⟨b,⟨i,hi.1⟩⟩
    have hx : α t ≠ x₀ := fun h => ht₀ (hαinj (h.trans α.source.symm))
    have hy : α t ≠ x₁ := fun h => ht₁ (hαinj (h.trans α.target.symm))
    exact hαF t ⟨hmem,by simp [hx,hy]⟩
  · intro t ht₀ ht₁ a x he
    obtain ⟨i,hi,_⟩ := ((S.intersections a P.corePort).complete _ _).mp he
    have hmem : β t ∈ Y := mem_iUnion.mpr ⟨a,⟨i,hi.2⟩⟩
    have hx : β t ≠ y₀ := fun h => ht₀ (hβinj (h.trans β.source.symm))
    have hy : β t ≠ y₁ := fun h => ht₁ (hβinj (h.trans β.target.symm))
    exact hβG t ⟨hmem,by simp [hx,hy]⟩

end B4CancellingPair
end Poincare4D.Row34R3
