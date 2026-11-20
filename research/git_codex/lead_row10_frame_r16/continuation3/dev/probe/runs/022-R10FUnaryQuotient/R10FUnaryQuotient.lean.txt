import R10FUnaryTail

/-! The iterated actual unary cap descends to the canonical compact quotient.
Its surviving end point is an obstruction to the obvious proposed branch map. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.Unary

open JointAssociation (unary)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree (nodeEmbedding isClosedEmbedding_nodeEmbedding)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet antitone_levelSet)

abbrev shiftFull (d : ℕ) : C(FullHandle unary, FullHandle unary) :=
  nodeEmbedding unary d (vertex d)

theorem levelSet_eq_unary (n : ℕ) : levelSet unary n = range (shiftFull n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := mem_iUnion.mp hx
    rwa [vertex_unique n v] at hv
  · intro hx
    exact mem_iUnion.mpr ⟨vertex n, hx⟩

theorem limit_iff_levels (x : FullHandle unary) :
    x ∈ data.limitSet ↔ ∀ n : ℕ, x ∈ range (shiftFull (n+1)) := by
  constructor
  · intro hx n
    obtain ⟨v, hv⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
    rwa [vertex_unique (n+1) v] at hv
  · intro hx
    exact mem_iInter.mpr (fun n => mem_iUnion.mpr ⟨vertex (n+1), hx n⟩)

theorem shiftFull_mem_level_iff (d n : ℕ) (x : FullHandle unary) :
    shiftFull d x ∈ range (shiftFull (d+n)) ↔ x ∈ range (shiftFull n) := by
  change shiftFull d x ∈ range (nodeEmbedding unary (d+n) (vertex (d+n))) ↔ _
  rw [nodeEmbedding_add]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (isClosedEmbedding_nodeEmbedding unary d (vertex d)).injective hy⟩
  · rintro ⟨y, rfl⟩
    exact mem_range_self y

theorem shiftFull_mem_limit_iff (d : ℕ) (x : FullHandle unary) :
    shiftFull d x ∈ data.limitSet ↔ x ∈ data.limitSet := by
  rw [limit_iff_levels, limit_iff_levels]
  constructor
  · intro hx n
    exact (shiftFull_mem_level_iff d (n+1) x).mp (hx (d+n))
  · intro hx n
    have hdeep := (shiftFull_mem_level_iff d (n+1) x).mpr (hx n)
    rw [← levelSet_eq_unary] at hdeep ⊢
    exact antitone_levelSet unary (by omega : n+1 ≤ d+(n+1)) hdeep

theorem q_eq_of_limit {x y : FullHandle unary} (hx : x ∈ data.limitSet)
    (hy : y ∈ data.limitSet) : data.q x = data.q y := by
  apply Quot.sound
  refine Or.inr fun n => ⟨vertex (n+1), ?_, ?_⟩
  · exact (limit_iff_levels x).mp hx n
  · exact (limit_iff_levels y).mp hy n

theorem shiftFull_respects_quotient (d : ℕ) {x y : FullHandle unary}
    (h : data.relation x y) : data.q (shiftFull d x) = data.q (shiftFull d y) := by
  rcases h with rfl | h
  · rfl
  · apply q_eq_of_limit
    · exact (shiftFull_mem_limit_iff d x).mpr
        (mem_iInter.mpr (fun n => mem_iUnion.mpr ⟨(h n).choose, (h n).choose_spec.1⟩))
    · exact (shiftFull_mem_limit_iff d y).mpr
        (mem_iInter.mpr (fun n => mem_iUnion.mpr ⟨(h n).choose, (h n).choose_spec.2⟩))

def shiftK (d : ℕ) : C(data.K, data.K) :=
  ⟨Quot.lift (fun x => data.q (shiftFull d x)) (fun _ _ h => shiftFull_respects_quotient d h),
    continuous_quot_lift _ (data.q.continuous.comp (shiftFull d).continuous)⟩

theorem shiftK_embedding (d : ℕ) : IsClosedEmbedding (shiftK d) := by
  let : T2Space data.K := geometry.hausdorff
  apply Continuous.isClosedEmbedding (shiftK d).continuous
  intro a b h
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      change data.q (shiftFull d x) = data.q (shiftFull d y) at h
      change data.q x = data.q y
      by_cases hx : x ∈ data.limitSet
      · by_cases hy : y ∈ data.limitSet
        · exact q_eq_of_limit hx hy
        · have hxy := (CorrectedPresentation.quotient_singleton_off_limit data rfl
            (fun h => hy ((shiftFull_mem_limit_iff d y).mp h)) (shiftFull d x)).mp h
          exact congrArg data.q ((isClosedEmbedding_nodeEmbedding unary d (vertex d)).injective hxy)
      · have hyx := (CorrectedPresentation.quotient_singleton_off_limit data rfl
          (fun h => hx ((shiftFull_mem_limit_iff d x).mp h)) (shiftFull d y)).mp h.symm
        exact congrArg data.q ((isClosedEmbedding_nodeEmbedding unary d (vertex d)).injective hyx).symm

theorem shiftK_finite (d n : ℕ) (x : Stage unary n) :
    shiftK d (finitePrefix n x) = finitePrefix (d+n) (shiftStage d n x) := rfl

theorem shiftK_endPoint (d : ℕ) : shiftK d endPoint = endPoint := by
  apply q_eq_of_limit
  · exact (shiftFull_mem_limit_iff d geometry.endPoint.val).mpr geometry.endPoint.property
  · exact geometry.endPoint.property

/-- Even the genuine compact six-stage cap shift has a common positive end
with the top branch, outside the common Stage 5. -/
theorem no_shift_fork_overlap (d : ℕ) :
    ¬ ((shiftK d '' data.positiveFrontier) ∩ data.positiveFrontier ⊆ range (finitePrefix 5)) := by
  intro h
  exact endPoint_not_mem_prefix 5 (h ⟨⟨endPoint, endPoint_mem_frontier, shiftK_endPoint d⟩,
    endPoint_mem_frontier⟩)

end Poincare4D.R10F.Unary
