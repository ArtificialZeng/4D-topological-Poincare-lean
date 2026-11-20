import B7TopologicalSubTower
import B7BPastedBranch

/-! Revision 2 of the Row 4 leaves (lead decisions D1 and D2).
The unchanged statements are re-exports of the frozen declarations. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row4Revision2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Thm51Rows34 Thm51Rows34.R2
open SmoothStageLead

export Row4Design (complInclusion diffInclusion WhitneyPaired NormalCrossings coreAmbient Row3WhitneyDual
  a9Target MovedCores lemma31MovesTarget geometricDualNegligibleTarget lemma31Target
  Reembedding theorem41Strong theorem42Strong theorem43Strong theorem44Strong towerNeighbourhoodTarget
  rootPortOf branchSet RestrictedTower restrictTowerTarget embeddedShadowStrong collarCorrectionTarget
  cleanCollarStrong PortCollar CollarChain collarChainStepTarget collarChainTarget collarCount
  TriangularStage triangularStageTarget addendumFiveTarget TerminalTower toTerminal TerminalReembedding
  theorem41Terminal theorem42Terminal theorem43Terminal theorem44Terminal terminalRow4Reduction)

/-- D1. The ambient branch inclusion is topological. The branch still has its own smooth stage. -/
abbrev SubTower {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1)) (a : PortIndex Q 0) :=
  Row4Design.TopologicalSubTower G a

/-- **B7a.** -/
def subTowerTarget : Prop :=
  ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G →
    ∀ a : PortIndex Q 0, Nonempty (SubTower G a)

/-- A genuine closed collar compression at the depth-zero seam of the selected port. -/
structure ChildCollar {Q : LevelTree} {m : ℕ} (a : PortIndex Q 0) where
  base : StageBase Q (m+1)
  seam : SeamIndex Q (m+1)
  collar : SeamCollar base seam
  depth_zero : seam.d = 0
  port_eq : B7BBranch.seamPort seam = a
  height : ℝ
  height_pos : 0 < height
  height_lt : height < collar.ε
  scale : ℝ
  scale_pos : 0 < scale
  scale_lt : scale < 1

/-- The original child reembedding, followed by the actual closed-strip compression of its branch. -/
def ChildCollar.childMap {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)} {a : PortIndex Q 0}
    (K : ChildCollar (m := m) a) (P : SubTower G a) (J : Reembedding P.tower m) :
    C(Stage J.tree m, Stage Q (m+1)) :=
  let lift : C(Stage J.tree m, ↥(branchSet Q m (B7BBranch.seamPort K.seam))) :=
    ⟨fun x => ⟨P.into (J.into.into x), by
      rw [K.port_eq, ← P.range_eq]
      exact mem_range_self _⟩,
      (P.into.continuous.comp J.into.into.continuous).subtype_mk _⟩
  let compress := B7BBranch.pasted K.collar K.height_pos K.height_lt K.scale_pos K.scale_lt K.depth_zero
  ⟨fun x => (compress (lift x)).val,
    continuous_subtype_val.comp (compress.continuous.comp lift.continuous)⟩

/-- The D2 upper-part clause, phrased for the internal tower underlying a graft. -/
structure CompressedUpper {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)} {T : LevelTree}
    (P : ∀ a : PortIndex Q 0, SubTower G a) (J : ∀ a, Reembedding (P a).tower m)
    (I : InternalTower Q (m+1) T (m+1)) where
  collars : ∀ a : PortIndex Q 0, ChildCollar (m := m) a
  upper_subset : I.into '' upperPart T (m+1) ⊆ ⋃ a, range ((collars a).childMap (P a) (J a))

/-- D2. A smooth reembedding with upper containment through the collar-compressed children. -/
structure Graft {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1))
    (P : ∀ a : PortIndex Q 0, SubTower G a) (J : ∀ a, Reembedding (P a).tower m) where
  whole : Reembedding G (m+1)
  upper : CompressedUpper P J whole.into

/-- **B7b.** "Set `T₁¹ = T₁⁰`" (F:1329), with the root block thinned (SPEC finding 4). -/
def graftTarget : Prop :=
  ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G →
    ∀ (P : ∀ a : PortIndex Q 0, SubTower G a) (J : ∀ a, Reembedding (P a).tower m)
      (j : ℕ) (hj : j ≤ m), (∀ a, (J a).AgreesUpTo j hj hj) →
      ∃ W : Graft G P J, W.whole.AgreesUpTo (j+1) (by omega) (by omega)

/-- **B7c.** Conclusions 2 and 3 of Theorem 4.2 for a graft of negligible three-stage reembeddings. -/
def graftPi1Target : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∀ (P : ∀ a : PortIndex Q 0, SubTower (m := 2) G a) (J : ∀ a, Reembedding (P a).tower 2),
      (∀ a, (J a).AgreesUpTo 1 (by norm_num) (by norm_num)) →
      (∀ a, (J a).into.Negligible (P a).tower.spines) →
      ∀ W : Graft G P J, W.whole.AgreesUpTo 2 (by norm_num) (by norm_num) →
        W.whole.into.Negligible G.spines ∧ BasedImageContainment W.whole.into G.spines

/-- **B10 (seven stages).** Addendum to Theorem 3.2 with `M = T₆⁰ − nbd C₁₋₂` (F:1472–1482). -/
def addendumSevenTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), BlockPin G →
    ∀ (P : ∀ a : PortIndex Q 0, SubTower (m := 4) G a) (J : ∀ a, Reembedding (P a).tower 4),
      (∀ a, (J a).AgreesUpTo 2 (by norm_num) (by norm_num)) →
      (∀ a, (J a).into.Negligible (P a).tower.spines) → (∀ a, (J a).into.Nullity) →
      ∀ W : Graft G P J, W.whole.AgreesUpTo 3 (by norm_num) (by norm_num) →
        ∃ R : Reembedding G 6, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧
          R.into.Negligible G.spines

end Poincare4D.Row4Revision2
