import R10FPlacementFamily

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open PlacementContractR3 Thm51Rows34 ActualMitosis
open AdjunctionGroupGeneration (KillsPi1)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet)

theorem lowerSpine_monoR3 {Q : LevelTree} {m : ℕ} (D : Spines Q m)
    {i j : Fin (m+1)} (h : i.val ≤ j.val) : lowerSpine D i ⊆ lowerSpine D j := by
  intro x hx
  rcases hx with h1 | h2
  · obtain ⟨d, hd⟩ := mem_iUnion.mp h1
    exact Or.inl (mem_iUnion.mpr ⟨⟨d.val, by omega⟩, hd⟩)
  · obtain ⟨d, hd⟩ := mem_iUnion.mp h2
    exact Or.inr (mem_iUnion.mpr ⟨⟨d.val, by omega⟩, hd⟩)

abbrev ProtectedThree {Q : LevelTree} (G : GeometricTower Q 5) :=
  ↥(physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ

variable {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) (v : Vertex P.tree 6)

theorem branchTwelve_misses_three (x : Branch P.tree v 6) :
    P.into.into x.val ∉ lowerSpine G.spines ⟨2, by decide⟩ := by
  intro h
  have ha := P.agrees (2 : Fin 3)
  change P.into.into '' lowerSpine P.tower.spines ⟨2, by decide⟩ =
    lowerSpine G.spines ⟨2, by decide⟩ at ha
  rw [← ha] at h
  obtain ⟨a, ha, he⟩ := h
  have hax : a = x.val := P.into.embedding.injective he
  subst a
  have h4 : x.val ∈ lowerSpine P.tower.spines ⟨3, by decide⟩ :=
    lowerSpine_monoR3 P.tower.spines (by decide : (2 : ℕ) ≤ 3) ha
  exact lowerFourSpine_avoids_upperLevel P.tree P.tower.spines h4
    (mem_iUnion.mpr ⟨v, branch_subset_region P.tree v 6 x⟩)

def branchInProtectedThree : C(Branch P.tree v 6, ProtectedThree G) :=
  ⟨fun x => ⟨P.into.into x.val, fun h =>
    h.elim (branchTwelve_avoids_boundary P.into v x) (branchTwelve_misses_three P v x)⟩,
    (P.into.into.continuous.comp continuous_subtype_val).subtype_mk _⟩

def upperInProtectedThree : C(placedUpperSix P.into v, ProtectedThree G) :=
  (branchInProtectedThree P v).comp (placedUpperSixToBranch P.into v)

theorem upperInProtectedThree_val (x : placedUpperSix P.into v) :
    (upperInProtectedThree P v x).val = x.val := by
  exact (congrArg Subtype.val ((placedBranchHomeomorph P.into v).apply_symm_apply x))

theorem upperInProtectedThree_killsPi1 : KillsPi1 (upperInProtectedThree P v) :=
  (placedUpperSix_killsPi1_in_branch P.into v).postcomp (branchInProtectedThree P v)

/-- The conditional first relative component uses the printed three-stage agreement. -/
theorem placedUpperSix_has_protected_nullity :
    IsPathConnected (placedUpperSix P.into v) ∧ KillsPi1 (upperInProtectedThree P v) :=
  ⟨isPathConnected_placedUpperSix P.into v, upperInProtectedThree_killsPi1 P v⟩

end Poincare4D.R10F.R41
