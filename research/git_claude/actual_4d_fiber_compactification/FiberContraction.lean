import FiberBoundaryTrace

/-!
# CL-ACTUAL-4D-FIBER-COMPACTIFICATION, CP3: explicit ambient-neighborhood nullhomotopies of the actual fibers

Root dispatch `eefee34ab`, CP3. This does not depend on any controlled embedding. `S = ArbitraryTree.actualRegions T`
is the FULL 4D regions.

* `contractMap k` is the straight-line contraction `(t, p) ↦ (1 - t) • p` of the ORIGINAL compact handle
  `CompactHandle k`, a product of two closed disks centred at `0`. It is explicit.
* `nodeCoordinates T n v` gives the original node coordinates of a whole region `region T n v`, through the closed
  embedding `isClosedEmbedding_nodeEmbedding` and Mathlib `IsEmbedding.toHomeomorph`.
* **`regionContraction`** is an explicit homotopy, INSIDE an ambient open set `U ⊇ region T n v`, from the inclusion
  of ANY subset of the region into `U` to a constant. It is the node contraction carried by `nodeEmbedding`.
  `region_inclusion_nullhomotopic` is the whole-region case.
* **`branchFiber_inclusion_nullhomotopic`**: for every branch `b` and every open `U ⊇ S.branchFiber b`, the existing
  `exists_region_subset_of_open` gives a WHOLE region `region T n (b n) ⊆ U`. The inclusion of the whole branch fiber
  into `U` is then nullhomotopic by that explicit homotopy.
* `quotientFiber_classification`: every quotient fiber `{x | q x = z}` is a singleton off the limit set (old
  `singleton_off_limit`), or a whole branch fiber (`exists_unique_branch`, `quotient_branch_fiber`).
  **`quotientFiber_inclusion_nullhomotopic`**: its inclusion into every ambient open set containing it is nullhomotopic.

**Strength.** These are EXPLICIT inclusion nullhomotopies inside each GIVEN ambient open set. They are not stated as an
intrinsic property. NOT asserted:
- `ContractibleSpace (S.branchFiber b)`, ambient cellularity, or a neighborhood contraction without the neighborhood;
- target-manifold recognition, or the cell-like approximation theorem.

No `CellLike` predicate exists in Mathlib or the project, so none is defined or advertised here.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFiberCompactification

open Set Topology Function unitInterval
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Poincare4D.CassonDesignRealization.ArbitraryTree (RootHandle NodeHandle nodeEmbedding region)
open Poincare4D.ActualResidualQuotient (TreeBranch)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-! ### The straight-line contraction of the original compact handle -/

/-- The centre of the original compact handle. -/
def handleCenter (k : ℕ) : CompactHandle k :=
  (⟨0, Metric.mem_closedBall_self (FiniteKinkPorts.outerRadius_pos k).le⟩,
    ⟨0, Metric.mem_closedBall_self (by norm_num [GlobalSelfPlumbing.normalRadius])⟩)

theorem scale_mem {r : ℝ} (t : I) (z : Metric.closedBall (0 : ℂ) r) :
    (1 - (t : ℝ)) • (z : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
  calc (1 - (t : ℝ)) * ‖(z : ℂ)‖ ≤ 1 * ‖(z : ℂ)‖ :=
        mul_le_mul_of_nonneg_right (by linarith [t.2.1]) (norm_nonneg _)
    _ = ‖(z : ℂ)‖ := one_mul _
    _ ≤ r := mem_closedBall_zero_iff.1 z.2

/-- **The straight-line contraction** `(t, p) ↦ (1 - t) • p` of the original compact handle. -/
def contractMap (k : ℕ) (p : I × CompactHandle k) : CompactHandle k :=
  (⟨(1 - (p.1 : ℝ)) • (p.2.1 : ℂ), scale_mem p.1 p.2.1⟩, ⟨(1 - (p.1 : ℝ)) • (p.2.2 : ℂ), scale_mem p.1 p.2.2⟩)

theorem continuous_contractMap (k : ℕ) : Continuous (contractMap k) := by
  have h1 : Continuous (fun p : I × CompactHandle k => (1 - (p.1 : ℝ))) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  refine Continuous.prodMk ?_ ?_
  · exact (h1.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).subtype_mk _
  · exact (h1.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _

theorem contractMap_zero (k : ℕ) (x : CompactHandle k) : contractMap k (0, x) = x := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [contractMap]

theorem contractMap_one (k : ℕ) (x : CompactHandle k) : contractMap k (1, x) = handleCenter k := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [contractMap, handleCenter]

/-! ### The inclusion into an ambient open set -/

/-- The inclusion of a set `A ⊆ U` into an ambient open set `U`. -/
def setInclusion {X : Type*} [TopologicalSpace X] {A : Set X} (U : TopologicalSpace.Opens X) (hA : A ⊆ U) :
    C(A, U) :=
  ⟨fun x => ⟨x.1, hA x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-! ### Explicit contraction of a whole original region inside an ambient open set -/

variable (T : LevelTree)

/-- The original node coordinates of the points of a whole region (inverse of the closed embedding `nodeEmbedding`). -/
def nodeCoordinates (n : ℕ) (v : Vertex T n) : region T n v ≃ₜ NodeHandle T n v :=
  (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeEmbedding T n v).isEmbedding.toHomeomorph.symm

theorem nodeEmbedding_nodeCoordinates (n : ℕ) (v : Vertex T n) (y : region T n v) :
    nodeEmbedding T n v (nodeCoordinates T n v y) = y.val :=
  congrArg Subtype.val
    ((CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeEmbedding T n v).isEmbedding.toHomeomorph.apply_symm_apply y)

/-- **The explicit contraction, inside an ambient open set `U ⊇ region T n v`, of any subset `A` of that whole
original region**: the node contraction, carried by `nodeEmbedding`. -/
def regionContraction (n : ℕ) (v : Vertex T n) (U : TopologicalSpace.Opens (RootHandle T))
    (hreg : region T n v ⊆ U) (A : Set (RootHandle T)) (hA : A ⊆ region T n v) :
    ContinuousMap.Homotopy (setInclusion U (hA.trans hreg))
      (ContinuousMap.const A ⟨nodeEmbedding T n v (handleCenter _), hreg ⟨_, rfl⟩⟩) where
  toFun p := ⟨nodeEmbedding T n v (contractMap _ (p.1, nodeCoordinates T n v ⟨p.2.1, hA p.2.2⟩)), hreg ⟨_, rfl⟩⟩
  continuous_toFun := by
    have h1 : Continuous (fun p : I × A => (⟨p.2.1, hA p.2.2⟩ : region T n v)) :=
      (continuous_subtype_val.comp continuous_snd).subtype_mk _
    have h2 : Continuous (fun p : I × A => contractMap _ (p.1, nodeCoordinates T n v ⟨p.2.1, hA p.2.2⟩)) :=
      (continuous_contractMap _).comp (continuous_fst.prodMk ((nodeCoordinates T n v).continuous.comp h1))
    exact ((nodeEmbedding T n v).continuous.comp h2).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    change nodeEmbedding T n v (contractMap _ (0, nodeCoordinates T n v ⟨x.1, hA x.2⟩)) = x.1
    rw [contractMap_zero, nodeEmbedding_nodeCoordinates]
  map_one_left x := by
    apply Subtype.ext
    change nodeEmbedding T n v (contractMap _ (1, nodeCoordinates T n v ⟨x.1, hA x.2⟩)) =
      nodeEmbedding T n v (handleCenter _)
    rw [contractMap_one]

/-- The inclusion of a WHOLE original region into any ambient open set containing it is nullhomotopic, by the explicit
`regionContraction`. -/
theorem region_inclusion_nullhomotopic (n : ℕ) (v : Vertex T n) (U : TopologicalSpace.Opens (RootHandle T))
    (hreg : region T n v ⊆ U) : (setInclusion U hreg).Nullhomotopic :=
  ⟨_, ⟨regionContraction T n v U hreg (region T n v) subset_rfl⟩⟩

/-- **Ambient-neighborhood nullhomotopy of a WHOLE branch fiber.** For every branch `b` and every open `U` containing
the whole branch fiber, there is a WHOLE original region `region T n (b n) ⊆ U`. The inclusion of the branch fiber into
`U` is nullhomotopic, explicitly through that region. -/
theorem branchFiber_inclusion_nullhomotopic (b : TreeBranch T) (U : TopologicalSpace.Opens (RootHandle T))
    (hU : (CassonDesignRealization.ArbitraryTree.actualRegions T).branchFiber b ⊆ U) :
    ∃ n, region T n (b.val n) ⊆ U ∧ (setInclusion U hU).Nullhomotopic := by
  obtain ⟨n, hn⟩ := (CassonDesignRealization.ArbitraryTree.actualRegions T).exists_region_subset_of_open b U.isOpen hU
  have hA : (CassonDesignRealization.ArbitraryTree.actualRegions T).branchFiber b ⊆ region T n (b.val n) :=
    fun x hx => mem_iInter.1 hx n
  exact ⟨n, hn, _, ⟨regionContraction T n (b.val n) U hn _ hA⟩⟩

/-! ### Every quotient fiber -/

/-- The quotient fiber over `z`. -/
def quotientFiber (z : (CassonDesignRealization.ArbitraryTree.actualRegions T).Space) : Set (RootHandle T) :=
  {x | (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap x = z}

/-- **Classification of the quotient fibers**: a singleton off the limit set, or a whole branch fiber. -/
theorem quotientFiber_classification (z : (CassonDesignRealization.ArbitraryTree.actualRegions T).Space) :
    (∃ x, x ∉ (CassonDesignRealization.ArbitraryTree.actualRegions T).limitSet ∧ quotientFiber T z = {x}) ∨
      ∃ b : TreeBranch T, quotientFiber T z = (CassonDesignRealization.ArbitraryTree.actualRegions T).branchFiber b := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  by_cases hx : x ∈ (CassonDesignRealization.ArbitraryTree.actualRegions T).limitSet
  · right
    obtain ⟨b, hb, -⟩ := (CassonDesignRealization.ArbitraryTree.actualRegions T).exists_unique_branch hx
    refine ⟨b, ?_⟩
    have he : (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap x =
        (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap
          ((CassonDesignRealization.ArbitraryTree.actualRegions T).branchPoint b) :=
      ((CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap_eq_iff _ _).2
        ((CassonDesignRealization.ArbitraryTree.actualRegions T).related_symm
          (((CassonDesignRealization.ArbitraryTree.actualRegions T).related_branchPoint_iff b x).2 hb))
    rw [← (CassonDesignRealization.ArbitraryTree.actualRegions T).quotient_branch_fiber b, ← he]
    rfl
  · left
    refine ⟨x, hx, ?_⟩
    ext y
    exact (CassonDesignRealization.ArbitraryTree.actualRegions T).singleton_off_limit hx y

/-- **Ambient-neighborhood nullhomotopy of EVERY quotient fiber**: its inclusion into every ambient open set containing
it is nullhomotopic, explicitly. -/
theorem quotientFiber_inclusion_nullhomotopic (z : (CassonDesignRealization.ArbitraryTree.actualRegions T).Space)
    (U : TopologicalSpace.Opens (RootHandle T)) (hU : quotientFiber T z ⊆ U) :
    (setInclusion U hU).Nullhomotopic := by
  rcases quotientFiber_classification T z with ⟨x, -, hfib⟩ | ⟨b, hfib⟩
  · have hxU : x ∈ U := hU ((Set.ext_iff.1 hfib x).2 (mem_singleton x))
    have heq : setInclusion U hU = ContinuousMap.const _ ⟨x, hxU⟩ :=
      ContinuousMap.ext fun y => Subtype.ext (mem_singleton_iff.1 ((Set.ext_iff.1 hfib y.val).1 y.2))
    rw [heq]
    exact ContinuousMap.nullhomotopic_of_constant _
  · have hU' : (CassonDesignRealization.ArbitraryTree.actualRegions T).branchFiber b ⊆ U := hfib ▸ hU
    obtain ⟨n, hn⟩ :=
      (CassonDesignRealization.ArbitraryTree.actualRegions T).exists_region_subset_of_open b U.isOpen hU'
    have hA : quotientFiber T z ⊆ region T n (b.val n) := by
      intro x hx
      rw [hfib] at hx
      exact mem_iInter.1 hx n
    exact ⟨_, ⟨regionContraction T n (b.val n) U hn (quotientFiber T z) hA⟩⟩

end Poincare4D.ActualFiberCompactification
