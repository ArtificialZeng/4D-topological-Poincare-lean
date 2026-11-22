import R10FUnaryAssociation
import R10FUnaryQuotient

/-! The first fork with the actual top branch fixed. The comparison reads the
same finite stage. The open lower chart must control its positive frontier
both at the top end and on the portion of the top normal rim outside Stage 5. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.Unary

open JointAssociation (unary branchWord eventuallyTrue CantorLE)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3
open PlacementContractR4 (SourcePlacementR4)
open ActualAlphaDesign (PrefixMatches)
open JointAssociationR4 (finiteInKR4)

abbrev bottomBranch := eventuallyTrue [false]

theorem first_fork_grounded :
    branchWord bottomBranch 0 = branchWord topBranch 0 ∧
      bottomBranch 0 ≠ topBranch 0 ∧ CantorLE bottomBranch topBranch :=
  ⟨rfl, by decide, Or.inr ⟨0, fun k hk => False.elim (Nat.not_lt_zero k hk), rfl, rfl⟩⟩

theorem limitImage_eq_singleton : data.q '' data.limitSet = {endPoint} := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact q_eq_of_limit ha geometry.endPoint.property
  · intro hx
    exact ⟨geometry.endPoint.val, geometry.endPoint.property, hx.symm⟩

abbrev unaryNormalRim : Set (FullHandle unary) :=
  {x | ‖(x.2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius}

theorem positiveFrontier_split :
    data.positiveFrontier =
      data.q '' unaryNormalRim ∪ {endPoint} := by
  change data.q '' (unaryNormalRim ∪ data.limitSet) = _
  rw [image_union, limitImage_eq_singleton]

section FirstComparison

variable {T : LevelTree} (D : SBDefiningData T) (into : C(D.K, data.K))
variable (compare : Stage T 5 ≃ₜ Stage unary 5)

/-- The literal common-stage condition for a single first fork. -/
def ReadsCommonStage : Prop :=
  ∀ x, into (finiteInKR4 D 5 x) = finitePrefix 5 (compare x)

theorem commonStage_range (h : ReadsCommonStage D into compare) :
    range (into.comp (finiteInKR4 D 5)) = range (finitePrefix 5) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨compare x, (h x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨compare.symm x, (h _).trans (congrArg _ (compare.apply_symm_apply x))⟩

/-- At this fork, the frozen overlap condition is exactly exclusion of the
top end and one normal-rim containment on the marked common stage. -/
theorem firstFork_overlap_iff (h : ReadsCommonStage D into compare) :
    (into '' D.positiveFrontier ∩ topInto '' data.positiveFrontier ⊆
      range (into.comp (finiteInKR4 D 5))) ↔
    endPoint ∉ into '' D.positiveFrontier ∧
      into '' D.positiveFrontier ∩ (data.q '' unaryNormalRim) ⊆
        range (finitePrefix 5) := by
  have htop : topInto '' data.positiveFrontier = data.positiveFrontier := image_id _
  rw [htop, commonStage_range D into compare h, positiveFrontier_split]
  constructor
  · intro hoverlap
    refine ⟨fun hend => endPoint_not_mem_prefix 5 (hoverlap ⟨hend, Or.inr rfl⟩), ?_⟩
    exact fun _ h => hoverlap ⟨h.1, Or.inl h.2⟩
  · rintro ⟨hend, hrim⟩ _ ⟨hx, hr | hr⟩
    · exact hrim ⟨hx, hr⟩
    · have he : _ = endPoint := hr
      cases he
      exact (hend hx).elim

end FirstComparison

theorem firstFork_commonStage_input :
    ReadsCommonStage data topInto (Homeomorph.refl (Stage unary 5)) := fun _ => rfl

/-- Unproved producer at the first ordered position. The source is canonical
R4, with actual defining data and the additional pointwise sibling marking. -/
structure FirstMarkedSibling where
  source : SourcePlacementR4 host
  actual : R10F.DefinesActual source.defining
  root : PlacementContract.RootCoordinates unary source.tree
  marking : ∀ a, source.intoTower (source.defining.closedAttaching (root.full a)) =
    rootMark unary 5 a
  tail : ∀ k, range (IdealAdapter.vertexPath source.tree (6*(k+1))) =
    range (IdealAdapter.vertexPath unary (6*(k+1)))

/-- Unproved successor at the first fork, specialized to the chosen top
data. It asks for one compact lower chart and the selected sibling in it. -/
structure FirstForkExtension (S : FirstMarkedSibling) where
  tree : LevelTree
  defining : SBDefiningData tree
  actual : R10F.DefinesActual defining
  branch_prefix : ∀ n, PrefixMatches tree unary (ActualAlphaDesign.blockDepth (branchWord bottomBranch n))
  into : C(defining.K, data.K)
  embedding : IsEmbedding into
  root : PlacementContract.RootCoordinates unary tree
  negative : ∀ a, into (defining.closedAttaching (root.full a)) = data.closedAttaching a
  compare : Stage tree 5 ≃ₜ Stage unary 5
  common_stage : ReadsCommonStage defining into compare
  sibling_into : C(S.source.defining.K, defining.K)
  sibling_embedding : IsEmbedding sibling_into
  sibling_commutes : ∀ x, firstSiblingImage S.source x = into (sibling_into x)
  avoids_top_end : endPoint ∉ into '' defining.positiveFrontier
  rim_overlap : into '' defining.positiveFrontier ∩ (data.q '' unaryNormalRim) ⊆
    range (finitePrefix 5)

theorem FirstForkExtension.overlap {S : FirstMarkedSibling} (E : FirstForkExtension S) :
    E.into '' E.defining.positiveFrontier ∩ topInto '' data.positiveFrontier ⊆
      range (E.into.comp (finiteInKR4 E.defining 5)) :=
  (firstFork_overlap_iff E.defining E.into E.compare E.common_stage).mpr
    ⟨E.avoids_top_end, E.rim_overlap⟩

end Poincare4D.R10F.Unary
