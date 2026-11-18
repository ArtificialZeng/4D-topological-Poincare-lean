import ActualUpperBranchKill
import ActualMitosisUpperPaths

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage Spines physicalBoundary lowerSpine rootMark RootTorus)
open Thm51Rows34 (InternalTower castTorus)
open CassonDesignRealization.ArbitraryTree (region rootOuter)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet antitone_levelSet)
open AdjunctionGroupGeneration

variable {Q T : LevelTree}

abbrev ProtectedHost (S : Spines Q 5) :=
  ↥(physicalBoundary Q 5 ∪ lowerSpine S ⟨3,by decide⟩)ᶜ

variable (I : InternalTower Q 5 T 12) (S : Spines Q 5) (D : Spines T 12)
  (hA : I.Agreement S D 3 (by decide) (by decide)) (v : Vertex T 6)

/-- The entire selected descendant union, including depth twelve, misses the host boundary. -/
theorem branchTwelve_avoids_boundary (x : Branch T v 6) :
    I.into x.val ∉ physicalBoundary Q 5 := by
  intro hb
  have hr : I.into x.val ∈ range (rootMark Q 5) := by
    rw [← I.boundary_meet]
    exact ⟨mem_range_self x.val,hb⟩
  obtain ⟨b,hb⟩ := hr
  let a : RootTorus T := castTorus I.rootKinks_eq.symm b
  have hc : ∀ {i j : ℕ} (h : i = j) (u : FiniteKinkPorts.OuterTorus j),
      castTorus h (castTorus h.symm u) = u := by
    intro i j h u
    cases h
    rfl
  have hm : I.into (rootMark T 12 a) = rootMark Q 5 b :=
    (I.root_eq a).trans (congrArg (rootMark Q 5) (hc I.rootKinks_eq b))
  have hx : x.val = rootMark T 12 a := I.embedding.injective (hb.symm.trans hm.symm)
  have hv : x.val.val = rootOuter T a :=
    (congrArg (fun y : Stage T 12 => y.val) hx).trans (rootMark_val T 12 a)
  exact rootOuter_not_mem_firstLevel T a
    (hv ▸ antitone_levelSet T (by decide : 1 ≤ 6)
      (mem_iUnion.mpr ⟨v,branch_subset_region T v 6 x⟩))

include hA in
/-- The same original union misses the protected host spine by Agreement. -/
theorem branchTwelve_avoids_spine (x : Branch T v 6) :
    I.into x.val ∉ lowerSpine S ⟨3,by decide⟩ := by
  intro hs
  change I.into '' lowerSpine D ⟨3,by decide⟩ = lowerSpine S ⟨3,by decide⟩ at hA
  obtain ⟨y,hy,he⟩ := hA.symm ▸ hs
  have hxy : y = x.val := I.embedding.injective he
  exact lowerFourSpine_avoids_upperLevel T D hy
    (hxy.symm ▸ mem_iUnion.mpr ⟨v,branch_subset_region T v 6 x⟩)

def branchIntoProtected : C(Branch T v 6,ProtectedHost S) :=
  ⟨fun x => ⟨I.into x.val,fun hx => hx.elim (branchTwelve_avoids_boundary I v x)
      (branchTwelve_avoids_spine I S D hA v x)⟩,
    (I.into.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem branchIntoProtected_val (x : Branch T v 6) :
    (branchIntoProtected I S D hA v x).val = I.into x.val := rfl

/-- The literal inclusion of the reviewed original placed component in the protected host. -/
def placedUpperSixInclusion : C(placedUpperSix I v,ProtectedHost S) :=
  ⟨fun x => ⟨x.val,fun hx => hx.elim
      (fun h => disjoint_left.mp (placedUpperSix_avoids_boundary I v) x.property h)
      (fun h => disjoint_left.mp (placedUpperSix_avoids_protected_spines I S D hA v) x.property h)⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem placedUpperSixInclusion_val (x : placedUpperSix I v) :
    (placedUpperSixInclusion I S D hA v x).val = x.val := rfl

/-- Placing the original truncation gives exactly the unchanged upper-six component. -/
def placedBranchHomeomorph : Branch T v 5 ≃ₜ placedUpperSix I v := by
  let F : C(Branch T v 5,placedUpperSix I v) :=
    ⟨fun x => ⟨placedTruncation I x.val,⟨x.val,x.property,rfl⟩⟩,
      ((placedTruncation I).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hinj : Function.Injective F := fun _ _ h =>
    Subtype.ext ((isEmbedding_placedTruncation I).injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨y,hy,he⟩ := x.property
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  exact (Equiv.ofBijective F ⟨hinj,hsurj⟩).toHomeomorphOfContinuousClosed
    F.continuous F.continuous.isClosedMap

theorem placedBranchHomeomorph_val (x : Branch T v 5) :
    (placedBranchHomeomorph I v x).val = placedTruncation I x.val := rfl

/-- The placed component read in the actual branch through depth twelve. -/
def placedUpperSixToBranch : C(placedUpperSix I v,Branch T v 6) :=
  (branchStep T v 5).comp
    ((placedBranchHomeomorph I v).symm : C(placedUpperSix I v,Branch T v 5))

theorem placedUpperSixInclusion_factor :
    placedUpperSixInclusion I S D hA v =
      (branchIntoProtected I S D hA v).comp (placedUpperSixToBranch I v) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact (congrArg Subtype.val ((placedBranchHomeomorph I v).apply_symm_apply x)).symm

theorem placedUpperSix_killsPi1_in_branch : KillsPi1 (placedUpperSixToBranch I v) :=
  (branchStep_killsPi1 T v 5).precomp
    ((placedBranchHomeomorph I v).symm : C(placedUpperSix I v,Branch T v 5))

/-- All based loops in the original placed upper component die in the protected host. -/
theorem placedUpperSix_killsPi1 : KillsPi1 (placedUpperSixInclusion I S D hA v) := by
  rw [placedUpperSixInclusion_factor]
  exact (placedUpperSix_killsPi1_in_branch I v).postcomp (branchIntoProtected I S D hA v)

theorem placedUpperSix_mappedLoop_nullhomotopic (x : placedUpperSix I v) (p : Path x x) :
    (p.map (placedUpperSixInclusion I S D hA v).continuous).Homotopic
      (Path.refl (placedUpperSixInclusion I S D hA v x)) :=
  loop_null_of_killsPi1 (placedUpperSix_killsPi1 I S D hA v) p

end Poincare4D.ActualMitosis
