import NodeBoundaryTrace
import QuotientEmbedding

/-!
# CL-ACTUAL-4D-BOUNDARY-TRACE, CP2: the root boundary quotient as a closed subspace of the canonical 4D quotient

Root dispatch `c1a237c59`, CP2. Two PRE-EXISTING quotients of nonshrinking `Regions` are compared. The source is the 3D
root boundary-sphere quotient `rootActualRegions T` (residual-quotient CP2). The target is the canonical COMPLETE 4D
node quotient `ArbitraryTree.actualRegions T`.

* **`related_iff`**: the EXISTING 4D relation, restricted to the root boundary sphere, is EXACTLY the existing 3D
  relation. It follows from CP1 `forall_level_iff`, which handles depth zero correctly, together with
  `Subtype.ext_iff`.
* `boundaryQuotientMap T` is DS168's `QuotientEmbedding.descend` (`b487701d3`) applied to the boundary inclusion and
  `related_iff`. It is the literal `Quotient.lift`, and no generic helper is re-implemented. Its laws:
  - `boundaryQuotientMap_mk`: on EVERY root boundary representative `y`, the value is the 4D class of `y.val`;
  - **`isClosedEmbedding_boundaryQuotientMap`**: it is a closed embedding (DS168 `isClosedEmbedding_descend`);
  - `range_boundaryQuotientMap`: its range is the 4D quotient image of the WHOLE root boundary (DS168
    `range_descend`);
  - **`boundaryQuotientMap_endPoint`**: EVERY original branch end goes to the SAME branch end of the 4D quotient;
  - `boundaryQuotientMap_parentOuter`: the whole original parent outer marking goes to the 4D class of `rootOuter`.
* `boundaryQuotientHomeomorph T` (via Mathlib `IsEmbedding.toHomeomorph`) is the root boundary quotient
  ≃ₜ the 4D image of the root boundary. `standardBoundaryQuotientHomeomorph T`, its composite with the residual
  comparison, is the STANDARD root quotient ≃ₜ that image, with exact branch ends and parent outer marks.

Not claimed:
- a recognition of the whole 4D quotient or its frontier, zero-framing of the old raw tower, or a completed design;
- six-stage control, shrinkability, Casson standardness, DET, a proper product, or Poincaré.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryTrace

open Set Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed (parentOuterN)
open Poincare4D.ActualDepthDesign (rootN actualPoint)
open Poincare4D.ActualResidualQuotient
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Poincare4D.CassonDesignRealization.ArbitraryTree (region rootOuter RootHandle)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

variable (T : LevelTree)

/-- **The exact restriction of the EXISTING 4D relation to the root boundary sphere is the EXISTING 3D relation.** -/
theorem related_iff (x y : BoundarySphere (rootN T)) :
    (CassonDesignRealization.ArbitraryTree.actualRegions T).Related x.val y.val ↔ (rootActualRegions T).Related x y := by
  show (x.val = y.val ∨ ∀ n, ∃ v, x.val ∈ region T n v ∧ y.val ∈ region T n v) ↔
    (x = y ∨ ∀ n, ∃ v, x ∈ range (actualPoint T n v) ∧ y ∈ range (actualPoint T n v))
  exact or_congr Subtype.ext_iff.symm (forall_level_iff T x y)

/-- The inclusion of the root boundary sphere into the root handle. -/
def boundaryInclusion : C(BoundarySphere (rootN T), RootHandle T) := ⟨Subtype.val, continuous_subtype_val⟩

/-- **The boundary quotient map** into the canonical 4D quotient: DS168 `descend` of the boundary inclusion. -/
def boundaryQuotientMap : C((rootActualRegions T).Space, (CassonDesignRealization.ArbitraryTree.actualRegions T).Space) :=
  QuotientEmbedding.descend (boundaryInclusion T) (fun x y => related_iff T x y)

/-- On EVERY root boundary representative, the value is the 4D class of the same point. -/
theorem boundaryQuotientMap_mk (y : BoundarySphere (rootN T)) :
    boundaryQuotientMap T ((rootActualRegions T).quotientMap y) = (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap y.val := rfl

/-- **The root boundary quotient is a closed subspace of the canonical 4D quotient.** -/
theorem isClosedEmbedding_boundaryQuotientMap : IsClosedEmbedding (boundaryQuotientMap T) :=
  QuotientEmbedding.isClosedEmbedding_descend _ _

/-- The range is the 4D quotient image of the WHOLE root boundary. -/
theorem range_boundaryQuotientMap :
    range (boundaryQuotientMap T) = (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T) := by
  have h := QuotientEmbedding.range_descend (sA := (rootActualRegions T).setoid)
    (sB := (CassonDesignRealization.ArbitraryTree.actualRegions T).setoid) (boundaryInclusion T)
    (fun x y => related_iff T x y)
  refine h.trans ?_
  congr 1
  exact Subtype.range_coe

/-- **Every original branch end goes to the SAME branch end of the canonical 4D quotient.** -/
theorem boundaryQuotientMap_endPoint (b : TreeBranch T) :
    boundaryQuotientMap T ((rootActualRegions T).endPoint b) = (CassonDesignRealization.ArbitraryTree.actualRegions T).endPoint b := by
  change (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap ((rootActualRegions T).branchPoint b).val =
    (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap ((CassonDesignRealization.ArbitraryTree.actualRegions T).branchPoint b)
  apply ((CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap_eq_iff _ _).2
  apply (CassonDesignRealization.ArbitraryTree.actualRegions T).related_symm
  apply ((CassonDesignRealization.ArbitraryTree.actualRegions T).related_branchPoint_iff b _).2
  apply mem_iInter.2
  intro n
  obtain ⟨a, ha⟩ := mem_iInter.1 ((rootActualRegions T).branchPoint_mem b) n
  rw [← ha]
  exact ⟨cofaceParam _ a, rfl⟩

/-- **The whole original parent outer marking is exact.** -/
theorem boundaryQuotientMap_parentOuter (p : FiniteKinkPorts.OuterTorus (rootN T)) :
    boundaryQuotientMap T ((rootActualRegions T).quotientMap (parentOuterN p)) =
      (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap (rootOuter T p) := rfl

/-- The root boundary quotient is homeomorphic to the canonical 4D quotient image of the whole root boundary. -/
def boundaryQuotientHomeomorph :
    (rootActualRegions T).Space ≃ₜ ((CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T)) :=
  (isClosedEmbedding_boundaryQuotientMap T).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_boundaryQuotientMap T))

theorem boundaryQuotientHomeomorph_mk (y : BoundarySphere (rootN T)) :
    (boundaryQuotientHomeomorph T ((rootActualRegions T).quotientMap y)).val = (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap y.val :=
  rfl

/-- **The STANDARD root boundary quotient is homeomorphic to the literal 4D quotient image of the whole root
boundary**: the residual comparison followed by the closed embedding. -/
def standardBoundaryQuotientHomeomorph :
    (rootStdRegions T).Space ≃ₜ ((CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T)) :=
  (rootQuotientHomeomorph T).symm.trans (boundaryQuotientHomeomorph T)

/-- The standard branch ends go to the SAME 4D branch ends. -/
theorem standardBoundary_endPoint (b : TreeBranch T) :
    (standardBoundaryQuotientHomeomorph T ((rootStdRegions T).endPoint b)).val = (CassonDesignRealization.ArbitraryTree.actualRegions T).endPoint b := by
  show (boundaryQuotientHomeomorph T ((rootQuotientHomeomorph T).symm ((rootStdRegions T).endPoint b))).val = _
  rw [rootQuotient_symm_endPoint]
  exact boundaryQuotientMap_endPoint T b

/-- The standard parent outer marks go to the 4D classes of the original `rootOuter`. -/
theorem standardBoundary_parentOuter (p : FiniteKinkPorts.OuterTorus (rootN T)) :
    (standardBoundaryQuotientHomeomorph T ((rootStdRegions T).quotientMap (parentOuterN p))).val =
      (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap (rootOuter T p) := by
  show (boundaryQuotientHomeomorph T ((rootQuotientHomeomorph T).symm
    ((rootStdRegions T).quotientMap (parentOuterN p)))).val = _
  rw [(Homeomorph.symm_apply_eq _).2 (rootQuotient_parentOuter T p).symm]
  rfl

end Poincare4D.ActualBoundaryTrace
