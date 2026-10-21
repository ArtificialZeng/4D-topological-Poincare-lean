import CapBoundaryTrace

/-!
# CL-ACTUAL-4D-BOUNDARY-TRACE, CP1: the all-depth original boundary trace and the coface slices

Root dispatch `c1a237c59`, CP1. For every original `LevelTree T`, every depth `d ≥ 1` and every vertex `v`:

* **`nodeEmbedding_mem_boundary_iff`**:
  `nodeEmbedding T d v x ∈ boundarySet (rootN T) ↔ x ∈ range (cofaceParam (T.kinkCount d v))`.
  It is proved by induction along the ORIGINAL recursion `nodeEmbedding T (d+1) w = nodeEmbedding T d p ∘ cap …`,
  using CP0 at the first cap and the coface form `cap_mem_coface_iff` at every deeper cap.
* **`region_inter_boundary`**: the exact original coface slice,
  `ArbitraryTree.region T d v ∩ boundarySet (rootN T) = Subtype.val '' range (actualPoint T d v)`.
* **Depth zero is kept separate.**
  - `region_zero_inter_boundary`: the full root region meets the boundary in the WHOLE root boundary.
  - `depth_zero_differs`: the depth-zero root coface region of `rootActualRegions` does NOT contain the whole root
    boundary. An attaching-torus point with zero normal is a witness.
* **`forall_level_iff`**: for boundary points, sharing a 4D node region at EVERY depth is equivalent to sharing an
  original coface region at every depth. The depth-zero condition is automatic on both sides once depth one holds:
  through the full root region on the 4D side, and through nesting into the root coface on the 3D side. Empty levels
  and finite leaves are allowed.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryTrace

open Set Metric Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign (rootN actualPoint nodeEmbedding_coface_mem)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Poincare4D.CassonDesignRealization.ArbitraryTree (cap nodeEmbedding region)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)

/-- At depth zero, the node embedding is the identity of the root handle. -/
theorem nodeEmbedding_zero_mem_iff (T : LevelTree) (v : Vertex T 0) (y : CompactHandle (T.kinkCount 0 v)) :
    nodeEmbedding T 0 v y ∈ boundarySet (rootN T) ↔ y ∈ boundarySet (T.kinkCount 0 v) := by
  have hv := rootVertex_unique T v
  subst hv
  exact Iff.rfl

/-- **The all-depth original boundary trace**, for every depth `d + 1 ≥ 1`. -/
theorem nodeEmbedding_mem_boundary_iff (T : LevelTree) : ∀ (d : ℕ) (w : Vertex T (d + 1))
    (x : CompactHandle (T.kinkCount (d + 1) w)),
    nodeEmbedding T (d + 1) w x ∈ boundarySet (rootN T) ↔ x ∈ range (cofaceParam (T.kinkCount (d + 1) w))
  | 0, w, x => by
    change nodeEmbedding T 0 (T.children 0 w).1
        (cap (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 (T.kinkCount 1 w) x) ∈ _ ↔ _
    rw [nodeEmbedding_zero_mem_iff, cap_mem_boundary_iff]
  | d + 1, w, x => by
    change nodeEmbedding T (d + 1) (T.children (d + 1) w).1
        (cap (T.sign (d + 1) (T.children (d + 1) w).1) (T.children (d + 1) w).2 (T.kinkCount (d + 1 + 1) w) x) ∈ _
        ↔ _
    rw [nodeEmbedding_mem_boundary_iff T d, cap_mem_coface_iff]

/-- The same, in the BRIEF's form with `0 < d`. -/
theorem nodeEmbedding_mem_boundary_iff_of_pos (T : LevelTree) (d : ℕ) (hd : 0 < d) (w : Vertex T d)
    (x : CompactHandle (T.kinkCount d w)) :
    nodeEmbedding T d w x ∈ boundarySet (rootN T) ↔ x ∈ range (cofaceParam (T.kinkCount d w)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact nodeEmbedding_mem_boundary_iff T d' w x

/-- **The exact original coface slice**: for `d ≥ 1`, a node region meets the root boundary exactly in its original
coface points. -/
theorem region_inter_boundary (T : LevelTree) (d : ℕ) (w : Vertex T (d + 1)) :
    region T (d + 1) w ∩ boundarySet (rootN T) = Subtype.val '' range (actualPoint T (d + 1) w) := by
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, hb⟩
    obtain ⟨a, rfl⟩ := (nodeEmbedding_mem_boundary_iff T d w x).1 hb
    exact ⟨actualPoint T (d + 1) w a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨⟨cofaceParam _ a, rfl⟩, nodeEmbedding_coface_mem T (d + 1) w a⟩

theorem region_zero_eq_univ (T : LevelTree) (v : Vertex T 0) : region T 0 v = univ := by
  have hv := rootVertex_unique T v
  subst hv
  exact eq_univ_of_forall fun y => ⟨y, rfl⟩

/-- **Depth zero**: the full root region meets the boundary in the WHOLE root boundary. -/
theorem region_zero_inter_boundary (T : LevelTree) (v : Vertex T 0) :
    region T 0 v ∩ boundarySet (rootN T) = boundarySet (rootN T) := by
  rw [region_zero_eq_univ, univ_inter]

/-- The original depth-zero coface points have their normal on the normal circle. -/
theorem actualPoint_zero_normal (T : LevelTree) (v : Vertex T 0) (a : Parameters) :
    ‖(((actualPoint T 0 v a).1 : CompactHandle (rootN T)).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius := by
  have hv := rootVertex_unique T v
  subst hv
  exact cofaceParam_normal _ a

/-- **Depth zero differs**: the depth-zero root coface region does NOT contain the whole root boundary. The witness is
the attaching-torus point with base `outerRadius` and normal `0`. -/
theorem depth_zero_differs (T : LevelTree) (v : Vertex T 0) :
    ∃ y ∈ boundarySet (rootN T), y ∉ Subtype.val '' range (actualPoint T 0 v) := by
  have hR := FiniteKinkPorts.outerRadius_pos (rootN T)
  let y : CompactHandle (rootN T) :=
    (⟨((FiniteKinkPorts.outerRadius (rootN T) : ℝ) : ℂ), by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR.le]⟩,
      ⟨0, mem_closedBall_self (by norm_num [GlobalSelfPlumbing.normalRadius])⟩)
  refine ⟨y, Or.inl ?_, ?_⟩
  · change ‖((FiniteKinkPorts.outerRadius (rootN T) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  · rintro ⟨_, ⟨a, rfl⟩, hy⟩
    have hn := actualPoint_zero_normal T v a
    rw [hy] at hn
    change ‖(0 : ℂ)‖ = _ at hn
    rw [norm_zero] at hn
    exact absurd hn.symm (by norm_num [GlobalSelfPlumbing.normalRadius])

/-- A boundary point of a node region of depth `d + 1` is an original coface point of that node. -/
theorem mem_range_actualPoint_of_region (T : LevelTree) (d : ℕ) (w : Vertex T (d + 1))
    (x : BoundarySphere (rootN T)) (hx : x.val ∈ region T (d + 1) w) : x ∈ range (actualPoint T (d + 1) w) := by
  obtain ⟨_, ⟨a, rfl⟩, he⟩ := (region_inter_boundary T d w).subset ⟨hx, x.2⟩
  exact ⟨a, Subtype.ext he⟩

/-- **The every-level condition is unchanged by discarding depth zero.** For boundary points, sharing a 4D node
region at EVERY depth is the same as sharing an original coface region at every depth. -/
theorem forall_level_iff (T : LevelTree) (x y : BoundarySphere (rootN T)) :
    (∀ n, ∃ v, x.val ∈ region T n v ∧ y.val ∈ region T n v) ↔
      (∀ n, ∃ v, x ∈ range (actualPoint T n v) ∧ y ∈ range (actualPoint T n v)) := by
  constructor
  · intro h n
    cases n with
    | zero =>
      obtain ⟨v, hxv, hyv⟩ := h 1
      have hx := mem_range_actualPoint_of_region T 0 v x hxv
      have hy := mem_range_actualPoint_of_region T 0 v y hyv
      exact ⟨(T.children 0 v).1, (Poincare4D.ActualResidualQuotient.rootActualRegions T).nested 0 v hx,
        (Poincare4D.ActualResidualQuotient.rootActualRegions T).nested 0 v hy⟩
    | succ n =>
      obtain ⟨v, hxv, hyv⟩ := h (n + 1)
      exact ⟨v, mem_range_actualPoint_of_region T n v x hxv, mem_range_actualPoint_of_region T n v y hyv⟩
  · intro h n
    cases n with
    | zero =>
      refine ⟨rootVertex T, ?_, ?_⟩ <;> rw [region_zero_eq_univ] <;> trivial
    | succ n =>
      obtain ⟨v, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h (n + 1)
      exact ⟨v, ⟨cofaceParam _ a, rfl⟩, ⟨cofaceParam _ b, rfl⟩⟩

end Poincare4D.ActualBoundaryTrace
