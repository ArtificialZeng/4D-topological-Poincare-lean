import DesignComplement
import Poincare4D.Freedman.Casson.TreeRealization.QuotientEnds

/-!
# CL-ACTUAL-RESIDUAL-QUOTIENT, CP0: the EXISTING nonshrinking `Regions` for the original design

Root dispatch `8b41c350a`, CP0. The library `CassonDecompositionEnds.Regions` (`NestedDecomposition.lean`, with no
shrinking or recognition field) is instantiated for the SAME original `LevelTree T`:
- the parent map is `treeParent T n w = (T.children n w).1`, with the original level widths;
- the ACTUAL regions `actualRegions T` are `range (actPath T D w)`;
- the STANDARD regions `standardRegions T` are `range (stdPath T D w)`.

Every field is proved from the actual finite data:
- compactness and nonemptiness;
- nesting along the original ports;
- same-level disjointness. For the ACTUAL regions it is derived through the actual image law of `designMap`
  (`disjoint_actPath`).

Identifications:
- `(actualRegions T).limitSet = actualEnds T` and `(standardRegions T).limitSet = standardEnds T` hold by definition;
- the branch fibers are the nested actual pattern tubes along the branch. In the root boundary sphere
  (`rootCoface_branchFiber`) they are EXACTLY the intersections of the ORIGINAL nested coface regions
  `range (actualPoint T n (b n))`, where `actualPoint` is literally `nodeEmbedding`.

**Strict nesting** is proved for both:
- for the standard regions, from pattern interiority (CP1 `stdPattern_interior`) and the CP1 3D invariance of domain;
- for the actual regions, by transporting the standard statement through the homeomorphism `designMap T (n+1)`,
  which carries both depths of tubes onto their standard tubes.

No new certificate is assumed. Empty later levels and finite leaves are allowed.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualResidualQuotient

open Set Metric Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualDesignComplement
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)

/-- The original parent map of the level tree. -/
def treeParent (T : LevelTree) : ∀ n, Fin (T.width (n + 1)) → Fin (T.width n) :=
  fun n w => (T.children n w).1

/-- The original infinite branches of the tree. -/
abbrev TreeBranch (T : LevelTree) := CassonDecompositionEnds.Branch (treeParent T)

/-- A point of the coface parameters. -/
def basePoint : Parameters := (0, ⟨0, mem_closedBall_self (by norm_num)⟩)

/-- Same-level disjointness of the ACTUAL tubes, derived through the actual image law of `designMap`. -/
theorem disjoint_actPath (T : LevelTree) (D : ℕ) {v w : Vertex T D} (h : v ≠ w) :
    Disjoint (range (actPath T D v)) (range (actPath T D w)) := by
  rw [disjoint_left]
  intro x hv hw
  have h1 : designMap T D x ∈ range (stdPath T D v) := by
    rw [← (designMap_design T D).setwise D le_rfl v]
    exact mem_image_of_mem _ hv
  have h2 : designMap T D x ∈ range (stdPath T D w) := by
    rw [← (designMap_design T D).setwise D le_rfl w]
    exact mem_image_of_mem _ hw
  exact disjoint_left.mp (disjoint_stdPath T D h) h1 h2

/-- **The actual regions** of the original design, as EXISTING nonshrinking `Regions`. -/
def actualRegions (T : LevelTree) : CassonDecompositionEnds.Regions (treeParent T) Parameters where
  region D w := range (actPath T D w)
  compact D w := isCompact_range (continuous_actPath T D w)
  nonempty D w := ⟨_, basePoint, rfl⟩
  nested D w := by
    rintro _ ⟨a, rfl⟩
    exact ⟨patternAct (T.sign D (T.children D w).1) (T.children D w).2 a, rfl⟩
  disjoint D := fun _ _ h => disjoint_actPath T D h

/-- **The standard regions**, as EXISTING nonshrinking `Regions`. -/
def standardRegions (T : LevelTree) : CassonDecompositionEnds.Regions (treeParent T) Parameters where
  region D w := range (stdPath T D w)
  compact D w := isCompact_range (continuous_stdPath T D w)
  nonempty D w := ⟨_, basePoint, rfl⟩
  nested D w := by
    rintro _ ⟨a, rfl⟩
    exact ⟨stdPattern (T.sign D (T.children D w).1) (T.children D w).2 a, rfl⟩
  disjoint D := fun _ _ h => disjoint_stdPath T D h

theorem actualRegions_region (T : LevelTree) (D : ℕ) (w : Vertex T D) :
    (actualRegions T).region D w = range (actPath T D w) := rfl

theorem standardRegions_region (T : LevelTree) (D : ℕ) (w : Vertex T D) :
    (standardRegions T).region D w = range (stdPath T D w) := rfl

/-- The library limit set of the actual regions is the actual residual set. -/
theorem actualRegions_limitSet (T : LevelTree) : (actualRegions T).limitSet = actualEnds T := rfl

/-- The library limit set of the standard regions is the standard residual set. -/
theorem standardRegions_limitSet (T : LevelTree) : (standardRegions T).limitSet = standardEnds T := rfl

theorem actualRegions_branchFiber (T : LevelTree) (b : TreeBranch T) :
    (actualRegions T).branchFiber b = ⋂ n, range (actPath T n (b.val n)) := rfl

theorem standardRegions_branchFiber (T : LevelTree) (b : TreeBranch T) :
    (standardRegions T).branchFiber b = ⋂ n, range (stdPath T n (b.val n)) := rfl

/-- **The actual branch fiber, read in the root boundary sphere, is the intersection of the ORIGINAL nested coface
regions** `range (actualPoint T n (b n))` along the branch. Here `actualPoint` is literally `nodeEmbedding`. -/
theorem rootCoface_branchFiber (T : LevelTree) (b : TreeBranch T) :
    rootCoface T '' (actualRegions T).branchFiber b = ⋂ n, range (actualPoint T n (b.val n)) := by
  rw [actualRegions_branchFiber, Set.InjOn.image_iInter_eq (injective_rootCoface T).injOn]
  refine iInter_congr fun n => ?_
  rw [← range_comp]
  exact (congrArg range (funext (actualPoint_eq T n (b.val n)))).symm

/-! ### Strict nesting -/

theorem stdTube_succ_subset_image (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) :
    range (stdPath T (D + 1) w) ⊆ stdPath T D (T.children D w).1 '' interiorP := by
  rintro _ ⟨a, rfl⟩
  exact ⟨stdPattern (T.sign D (T.children D w).1) (T.children D w).2 a, stdPattern_interior _ _ a, rfl⟩

theorem isOpen_stdPath_interiorP (T : LevelTree) (D : ℕ) (w : Vertex T D) : IsOpen (stdPath T D w '' interiorP) :=
  isOpen_image_interiorP (continuous_stdPath T D w) (injective_stdPath T D w) (stdPath_interior T D w)

/-- **Strict nesting of the standard regions**, from pattern interiority and 3D invariance of domain. -/
theorem standardRegions_strict (T : LevelTree) (n : ℕ) (v : Fin (T.width (n + 1))) :
    (standardRegions T).region (n + 1) v ⊆ interior ((standardRegions T).region n (treeParent T n v)) :=
  (stdTube_succ_subset_image T n v).trans
    (interior_maximal (image_subset_range _ _) (isOpen_stdPath_interiorP T n _))

/-- **Strict nesting of the actual regions**, transported from the standard one by the homeomorphism
`designMap T (n+1)`, which carries both depths of actual tubes onto their standard tubes. -/
theorem actualRegions_strict (T : LevelTree) (n : ℕ) (v : Fin (T.width (n + 1))) :
    (actualRegions T).region (n + 1) v ⊆ interior ((actualRegions T).region n (treeParent T n v)) := by
  intro x hx
  have h1 : designMap T (n + 1) '' range (actPath T (n + 1) v) = range (stdPath T (n + 1) v) :=
    (designMap_design T (n + 1)).setwise (n + 1) le_rfl v
  have h2 : designMap T (n + 1) '' range (actPath T n (treeParent T n v)) =
      range (stdPath T n (treeParent T n v)) :=
    (designMap_design T (n + 1)).setwise n (Nat.le_succ n) _
  have hGx : designMap T (n + 1) x ∈ interior (range (stdPath T n (treeParent T n v))) := by
    apply standardRegions_strict T n v
    change designMap T (n + 1) x ∈ range (stdPath T (n + 1) v)
    rw [← h1]
    exact mem_image_of_mem _ hx
  rw [← h2, ← (designMap T (n + 1)).image_interior] at hGx
  obtain ⟨y, hy, hyx⟩ := hGx
  rw [(designMap T (n + 1)).injective hyx] at hy
  exact hy

end Poincare4D.ActualResidualQuotient
