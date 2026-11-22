import R4AStatements
import R4DAssembly

/-!
# LEAD-R16-AGY-ROW4-REFREEZE, module 2: re-proved Row 4 assembly against R2 statements

Re-proves `theorem42Strong_of`, `theorem42Target_of`, `theorem44Strong_of`, `theorem44Target_of`,
and `row4_of_leaves` against the repaired `R2.SubTower` and `R2.Graft` with the EXACT same
conclusions as `R4DAssembly`.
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

/-! ## Helper projections on repaired `Graft` -/

namespace Graft
variable {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)}
variable {P : ∀ a : PortIndex Q 0, SubTower G a} {J : ∀ a, Reembedding (P a).tower m}

/-- The collar-compressed child embedding for port `a`. -/
def compressed (W : Graft G P J) (a : PortIndex Q 0) : C(Stage (J a).tree m,Stage Q (m+1)) :=
  (W.collar a).comp (J a).into.into

theorem compressed_embedding (W : Graft G P J) (a : PortIndex Q 0) :
    IsEmbedding (W.compressed a) :=
  (W.collar_embedding a).comp (J a).into.embedding

theorem compressed_range (W : Graft G P J) (a : PortIndex Q 0) :
    range (W.compressed a) = W.collar a '' range (J a).into.into :=
  range_comp (W.collar a) (J a).into.into

theorem compressed_range_sub (W : Graft G P J) (a : PortIndex Q 0) :
    range (W.compressed a) ⊆ branchSet Q m a := by
  rw [compressed_range, ← (P a).range_eq]
  exact (image_subset_range _ _).trans (W.collar_range_sub a)

/-- Upper containment: the grafted upper part lies inside the union of the original branches. -/
theorem upper_sub (W : Graft G P J) :
    W.whole.into.into '' upperPart W.whole.tree (m+1) ⊆ ⋃ a, branchSet Q m a := by
  rw [W.upper_eq]
  exact iUnion_mono fun a => by
    rw [← (P a).range_eq]
    exact (image_subset_range _ _).trans (W.collar_range_sub a)

theorem upper_eq_compressed (W : Graft G P J) :
    W.whole.into.into '' upperPart W.whole.tree (m+1) = ⋃ a, range (W.compressed a) := by
  rw [W.upper_eq]
  exact iUnion_congr fun a => (W.compressed_range a).symm

end Graft

/-! ## B7 (R2): Theorem 4.2 with the exact same strong and R2 conclusions -/

theorem theorem42Strong_of (h41 : theorem41Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hpi : graftPi1Target) : Row4Design.theorem42Strong := by
  intro Q G pin
  let P : ∀ a : PortIndex Q 0, SubTower (m := 2) G a := fun a => (hsub Q 2 G pin a).some
  have hJ : ∀ a, ∃ R : Reembedding (P a).tower 2,
      R.AgreesUpTo 1 (by norm_num) (by norm_num) ∧ R.into.Negligible (P a).tower.spines :=
    fun a => h41 _ (P a).tower (P a).pin
  choose J hJa hJn using hJ
  obtain ⟨W,hW⟩ := hgraft Q 2 G pin P J 1 (by norm_num) hJa
  obtain ⟨hn,hb⟩ := hpi Q G pin P J hJa hJn W hW
  exact ⟨W.whole,hW,hn,hb⟩

theorem theorem42Target_of (h41 : theorem41Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hpi : graftPi1Target) : Thm51Rows34.R2.theorem42Target :=
  Row4Design.theorem42Target_of_strong (theorem42Strong_of h41 hsub hgraft hpi)

/-! ## B12 (R2): Theorem 4.4 with the exact same strong and R2 conclusions -/

theorem theorem44Strong_of (h43 : theorem43Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hadd : addendumSevenTarget) : Row4Design.theorem44Strong := by
  intro Q G pin
  let P : ∀ a : PortIndex Q 0, SubTower (m := 4) G a := fun a => (hsub Q 4 G pin a).some
  have hJ : ∀ a, ∃ R : Reembedding (P a).tower 4,
      R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧ R.into.Negligible (P a).tower.spines ∧
        R.into.Nullity :=
    fun a => h43 _ (P a).tower (P a).pin
  choose J hJa hJn hJz using hJ
  obtain ⟨W,hW⟩ := hgraft Q 4 G pin P J 2 (by norm_num) hJa
  exact hadd Q G pin P J hJa hJn hJz W hW

theorem theorem44Target_of (h43 : theorem43Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hadd : addendumSevenTarget) : Thm51Rows34.R2.theorem44Target :=
  Row4Design.theorem44Target_of_strong (theorem44Strong_of h43 hsub hgraft hadd)

/-! ## The whole of Row 4 from the repaired leaves (exact same six R2 conclusions) -/

theorem row4_of_leaves
    (hA9 : a9Target) (hB4a : lemma31MovesTarget) (hB4b : geometricDualNegligibleTarget)
    (hB5 : towerNeighbourhoodTarget) (hB7a : subTowerTarget) (hB7b : graftTarget)
    (hB7c : graftPi1Target) (hB8a : restrictTowerTarget) (hB8s : embeddedShadowStrong)
    (hB8c : collarCorrectionTarget) (hB8 : collarChainStepTarget) (hB9 : triangularStageTarget)
    (hB10 : addendumFiveTarget) (hB10' : addendumSevenTarget) :
    Thm51Rows34.R2.theorem41Target ∧ Thm51Rows34.R2.theorem42Target ∧
      Thm51Rows34.R2.theorem43Target ∧ Thm51Rows34.R2.theorem44Target ∧
      Thm51Rows34.R2.embeddedShadowTarget ∧ Thm51Rows34.R2.cleanCollarTarget := by
  have h41 := Row4Design.theorem41Strong_of hA9 (Row4Design.lemma31_of_parts hB4a hB4b) hB5
  have hcc := Row4Design.cleanCollarStrong_of hB8s hB8c
  have h43 := Row4Design.theorem43Strong_of hB8a (Row4Design.collarChainTarget_of hcc hB8) hB9 hB10
  exact ⟨Row4Design.theorem41Target_of_strong h41, theorem42Target_of h41 hB7a hB7b hB7c,
    Row4Design.theorem43Target_of_strong h43, theorem44Target_of h43 hB7a hB7b hB10',
    Row4Design.embeddedShadowTarget_of_strong hB8s, Row4Design.cleanCollarTarget_of_strong hcc⟩

end Poincare4D.Row4Design.R2
