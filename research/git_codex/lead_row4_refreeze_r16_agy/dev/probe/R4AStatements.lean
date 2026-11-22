import R4DStatements

/-!
# LEAD-R16-AGY-ROW4-REFREEZE, module 1 (FROZEN, R2): repaired intermediate statements of row 4

Revision R2 of `R4DStatements.lean` implementing lead decisions D1 and D2 (2026-11-21):
- **D1 (`SubTower`, `subTowerTarget`)**: drop the refuted ambient `smooth` field (`B7A.not_subTowerTarget`);
  the child retains its own `tower.smoothStage` (block-interior smoothness holds separately).
- **D2 (`Graft`, `graftTarget`, `graftPi1Target`, `addendumSevenTarget`)**: replace the refuted rigid
  `Graft.upper_eq` (`Row4Design.not_nonempty_graft_of_root_seam`) by upper containment through
  collar-compressed child embeddings `collar a ∘ (J a).into.into`.

STATEMENTS ONLY. Every other Row 4 leaf and strong form is re-exported verbatim (`rfl`) from `R4DStatements`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.Row4Design.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.Row4Design (Reembedding rootPortOf branchSet)

/-! ## Unchanged Row 4 leaves, strong forms, and terminal targets (verbatim from `R4DStatements`) -/

abbrev a9Target : Prop := Row4Design.a9Target
abbrev lemma31MovesTarget : Prop := Row4Design.lemma31MovesTarget
abbrev geometricDualNegligibleTarget : Prop := Row4Design.geometricDualNegligibleTarget
abbrev lemma31Target : Prop := Row4Design.lemma31Target
abbrev theorem41Strong : Prop := Row4Design.theorem41Strong
abbrev theorem42Strong : Prop := Row4Design.theorem42Strong
abbrev theorem43Strong : Prop := Row4Design.theorem43Strong
abbrev theorem44Strong : Prop := Row4Design.theorem44Strong
abbrev towerNeighbourhoodTarget : Prop := Row4Design.towerNeighbourhoodTarget
abbrev restrictTowerTarget : Prop := Row4Design.restrictTowerTarget
abbrev embeddedShadowStrong : Prop := Row4Design.embeddedShadowStrong
abbrev collarCorrectionTarget : Prop := Row4Design.collarCorrectionTarget
abbrev cleanCollarStrong : Prop := Row4Design.cleanCollarStrong
abbrev collarChainStepTarget : Prop := Row4Design.collarChainStepTarget
abbrev collarChainTarget : Prop := Row4Design.collarChainTarget
abbrev triangularStageTarget : Prop := Row4Design.triangularStageTarget
abbrev addendumFiveTarget : Prop := Row4Design.addendumFiveTarget
abbrev theorem41Terminal : Prop := Row4Design.theorem41Terminal
abbrev theorem42Terminal : Prop := Row4Design.theorem42Terminal
abbrev theorem43Terminal : Prop := Row4Design.theorem43Terminal
abbrev theorem44Terminal : Prop := Row4Design.theorem44Terminal
abbrev terminalRow4Reduction : Prop := Row4Design.terminalRow4Reduction

/-! ## B7 (R2): sub-towers above the root ports and collar-compressed grafting (D1, D2) -/

/-- The tower above the root port `a`, as a pinned geometric tower with its topological inclusion.
The child keeps its own smooth structure `tower.smoothStage`; the refuted ambient `smooth` field
is dropped (lead decision D1). -/
structure SubTower {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1)) (a : PortIndex Q 0) where
  tree : LevelTree
  tower : GeometricTower tree m
  pin : BlockPin tower
  into : C(Stage tree m,Stage Q (m+1))
  embedding : IsEmbedding into
  range_eq : range into = branchSet Q m a
  spine_eq : ∀ j : Fin (m+1),
    into '' lowerSpine tower.spines j = range into ∩ lowerSpine G.spines ⟨j.val+1,by omega⟩
  root_eq : into '' range (rootMark tree m) =
    range ((blockIn Q (m+1) 0 (Nat.zero_le _) a.1).comp
      (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1) (fun k => childCount Q 0 ⟨a.1,k⟩) a.2))

/-- **B7a (R2).** -/
def subTowerTarget : Prop :=
  ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G →
    ∀ a : PortIndex Q 0, Nonempty (SubTower G a)

/-- A reembedding of `G` whose upper part is the union of collar-compressed child reembeddings:
each branch collar embedding `collar a` stays inside `range (P a).into`, fixes the child lower
spines pointwise, and moves the child image off the host physical boundary (lead decision D2). -/
structure Graft {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1))
    (P : ∀ a : PortIndex Q 0, SubTower G a) (J : ∀ a, Reembedding (P a).tower m) where
  whole : Reembedding G (m+1)
  collar : ∀ a, C(Stage (P a).tree m,Stage Q (m+1))
  collar_embedding : ∀ a, IsEmbedding (collar a)
  collar_range_sub : ∀ a, range (collar a) ⊆ range (P a).into
  collar_spine : ∀ a (j : Fin (m+1)) (x : Stage (P a).tree m),
    x ∈ lowerSpine (P a).tower.spines j → collar a x = (P a).into x
  collar_avoids_boundary : ∀ a,
    Disjoint (collar a '' range (J a).into.into) (physicalBoundary Q (m+1))
  upper_eq : whole.into.into '' upperPart whole.tree (m+1) =
    ⋃ a, collar a '' range (J a).into.into

/-- **B7b (R2).** "Set `T₁¹ = T₁⁰`" (F:1329), with the root block thinned and child collars compressed. -/
def graftTarget : Prop :=
  ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G →
    ∀ (P : ∀ a : PortIndex Q 0, SubTower G a) (J : ∀ a, Reembedding (P a).tower m)
      (j : ℕ) (hj : j ≤ m), (∀ a, (J a).AgreesUpTo j hj hj) →
      ∃ W : Graft G P J, W.whole.AgreesUpTo (j+1) (by omega) (by omega)

/-- **B7c (R2).** Conclusions 2 and 3 of Theorem 4.2 for a graft of negligible three-stage reembeddings. -/
def graftPi1Target : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∀ (P : ∀ a : PortIndex Q 0, SubTower (m := 2) G a) (J : ∀ a, Reembedding (P a).tower 2),
      (∀ a, (J a).AgreesUpTo 1 (by norm_num) (by norm_num)) →
      (∀ a, (J a).into.Negligible (P a).tower.spines) →
      ∀ W : Graft G P J, W.whole.AgreesUpTo 2 (by norm_num) (by norm_num) →
        W.whole.into.Negligible G.spines ∧ BasedImageContainment W.whole.into G.spines

/-- **B10 (seven stages, R2).** Addendum to Theorem 3.2 with `M = T₆⁰ − nbd C₁₋₂` (F:1472–1482). -/
def addendumSevenTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), BlockPin G →
    ∀ (P : ∀ a : PortIndex Q 0, SubTower (m := 4) G a) (J : ∀ a, Reembedding (P a).tower 4),
      (∀ a, (J a).AgreesUpTo 2 (by norm_num) (by norm_num)) →
      (∀ a, (J a).into.Negligible (P a).tower.spines) → (∀ a, (J a).into.Nullity) →
      ∀ W : Graft G P J, W.whole.AgreesUpTo 3 (by norm_num) (by norm_num) →
        ∃ R : Reembedding G 6, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧
          R.into.Negligible G.spines

end Poincare4D.Row4Design.R2
