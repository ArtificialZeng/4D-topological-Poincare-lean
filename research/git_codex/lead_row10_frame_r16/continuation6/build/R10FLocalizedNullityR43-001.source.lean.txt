import R10FUpperNeighborhoodsR42

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualMitosis
open CassonDesignRealization.ArbitraryTree (disjoint_regions)
open R41 R42
open AdjunctionGroupGeneration (KillsPi1)

variable {Q : LevelTree} {G : GeometricTower Q 5} (P : PlacementThirteen G)

def placedBranchTwelve (v : Vertex P.tree 6) : Set (Stage Q 5) :=
  P.into.into '' branchSet P.tree v 6

theorem placedBranchTwelve_disjoint :
    Pairwise (fun v w => Disjoint (placedBranchTwelve P v) (placedBranchTwelve P w)) := by
  intro v w h
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hxy := P.into.embedding.injective he
  subst y
  exact disjoint_left.mp (disjoint_regions P.tree 6 h)
    (branch_subset_region P.tree v 6 ⟨x,hx⟩) (branch_subset_region P.tree w 6 ⟨x,hy⟩)

theorem placedBranchTwelve_protected (v : Vertex P.tree 6) :
    placedBranchTwelve P v ⊆
      (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ := by
  rintro _ ⟨x,hx,rfl⟩
  exact (branchInProtectedThree P v ⟨x,hx⟩).2

/-- The one-extra-layer null homotopies of distinct upper components run
inside pairwise disjoint protected open sets, chosen before any motion. -/
theorem exists_disjoint_protected_nullity_neighborhoods :
    ∃ U : Vertex P.tree 6 → Opens (Stage Q 5),
      (∀ v, placedBranchTwelve P v ⊆ U v) ∧
      (∀ v, (U v : Set (Stage Q 5)) ⊆
        (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ) ∧
      Pairwise (fun v w => Disjoint (U v : Set (Stage Q 5)) (U w)) ∧
      ∀ v, ∃ f : C(placedUpperSix P.into v, U v),
        (∀ x, (f x).val = x.val) ∧ KillsPi1 f := by
  have hc (v : Vertex P.tree 6) : IsCompact (placedBranchTwelve P v) :=
    (isCompact_branchSet P.tree v 6).image P.into.into.continuous
  obtain ⟨O,hO,hd⟩ := FiniteNormalTubeSeparation.exists_pairwise_disjoint_open_neighborhoods
    (placedBranchTwelve P) hc (placedBranchTwelve_disjoint P)
  let V := (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ
  have hopen : IsOpen V := ((physicalBoundary_closed G.smoothStage).union
    (lowerSpine_closed G.spines ⟨2,by decide⟩)).isOpen_compl
  let U (v : Vertex P.tree 6) : Opens (Stage Q 5) := ⟨O v ∩ V,(hO v).1.inter hopen⟩
  have hU (v : Vertex P.tree 6) : placedBranchTwelve P v ⊆ U v :=
    fun _ hx => ⟨(hO v).2 hx,placedBranchTwelve_protected P v hx⟩
  refine ⟨U,hU,fun _ => inter_subset_right,
    fun v w hvw => (hd hvw).mono inter_subset_left inter_subset_left,fun v => ?_⟩
  let g : C(Branch P.tree v 6,U v) :=
    ⟨fun x => ⟨P.into.into x.val,hU v ⟨x.val,x.2,rfl⟩⟩,
      (P.into.into.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨g.comp (placedUpperSixToBranch P.into v),
    fun x => upperInProtectedThree_val P v x,?_⟩
  exact (placedUpperSix_killsPi1_in_branch P.into v).postcomp g

end Poincare4D.R10F.R43
