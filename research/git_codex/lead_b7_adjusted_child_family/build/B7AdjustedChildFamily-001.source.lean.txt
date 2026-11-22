import B7AdjustedChild

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
namespace Poincare4D.B7BBranch

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead
open CassonDesignRealization.ArbitraryTree (region disjoint_regions)

/-- The original depth-zero seam whose child is selected by the port. -/
def theorem42RootSeam (Q : LevelTree) (a : PortIndex Q 0) : SeamIndex Q 3 :=
  ⟨0, by decide, (Q.children 0).symm a⟩

@[simp] theorem seamPort_theorem42RootSeam (Q : LevelTree) (a : PortIndex Q 0) :
    seamPort (theorem42RootSeam Q a) = a := by
  change Q.children 0 ((Q.children 0).symm a) = a
  exact (Q.children 0).apply_symm_apply a

/-- Distinct original branches lie in disjoint depth-one regions of the same host. -/
theorem branchSet_pairwise_disjoint (Q : LevelTree) (m : ℕ) :
    Pairwise (fun a b : PortIndex Q 0 => Disjoint (branchSet Q m a) (branchSet Q m b)) := by
  intro a b hab
  rw [← B7A.into_range Q a m, ← B7A.into_range Q b m, Set.disjoint_left]
  rintro z ⟨x, hx⟩ ⟨y, hy⟩
  have hne : (Q.children 0).symm a ≠ (Q.children 0).symm b :=
    fun h => hab ((Q.children 0).symm.injective h)
  have ha : z.val ∈ region Q 1 ((Q.children 0).symm a) :=
    hx ▸ B7A.into_mem_region Q a m x
  have hb : z.val ∈ region Q 1 ((Q.children 0).symm b) :=
    hy ▸ B7A.into_mem_region Q b m y
  exact Set.disjoint_left.mp (disjoint_regions Q 1 hne) ha hb

/-- Child target pieces for the stage-three host, indexed by the original Theorem 4.1 reembeddings. -/
structure Theorem42AdjustedChildFamily {Q : LevelTree} {G : GeometricTower Q 3} {pin : BlockPin G}
    {B : StageBase Q 3} (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
    (D : Theorem42ChildReembeddings (theorem42Branches G pin))
    (lam : PortIndex Q 0 → ℝ) (hpos : ∀ a, 0 < lam a) (hlt : ∀ a, lam a < 1) where
  child : ∀ a : PortIndex Q 0,
    AdjustedChild (C (theorem42RootSeam Q a)) (D.J a) (lam a) (hpos a) (hlt a)
  pairwise_disjoint : Pairwise (fun a b : PortIndex Q 0 =>
    Disjoint (range (child a).map) (range (child b).map))
  original_negligible : ∀ a, (D.J a).into.Negligible (theorem42Branches G pin a).tower.spines

/-- Select all child reembeddings from the actual Theorem 4.2 supplier and compress them in the same host. -/
def theorem42AdjustedChildFamily (h41 : theorem41Strong) {Q : LevelTree}
    (G : GeometricTower Q 3) (pin : BlockPin G)
    {B : StageBase Q 3} (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
    (lam : PortIndex Q 0 → ℝ) (hpos : ∀ a, 0 < lam a) (hlt : ∀ a, lam a < 1) :
    Theorem42AdjustedChildFamily C (theorem42ChildReembeddings h41 G pin) lam hpos hlt := by
  let D := theorem42ChildReembeddings h41 G pin
  let child (a : PortIndex Q 0) :
      AdjustedChild (C (theorem42RootSeam Q a)) (D.J a) (lam a) (hpos a) (hlt a) :=
    adjustChild G pin (C (theorem42RootSeam Q a)) rfl (seamPort_theorem42RootSeam Q a)
      (D.J a) (D.agrees a) (lam a) (hpos a) (hlt a)
  refine ⟨child, ?_, D.negligible⟩
  intro a b hab
  exact (branchSet_pairwise_disjoint Q 2 hab).mono (child a).range_subset (child b).range_subset

end Poincare4D.B7BBranch
