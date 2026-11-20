import R4XStatements
import B7Theorem42ActualPlacement

/-! D1 is supplied universally. D2 is supplied on the exact Theorem 4.2 topological paste. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
namespace Poincare4D.Row4Revision2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower physicalBoundary)
open Thm51Rows34 (upperPart)
open Thm51Rows34.R2 (BlockPin)
open SmoothStageLead B7BBranch
open Row4Design (theorem42Branches theorem42ChildReembeddings)
open B7Theorem42Actual

theorem subTowerTarget_holds : subTowerTarget :=
  fun Q m G pin a => ⟨B7A.topologicalSubTower Q m G pin a⟩

/-- The compressed map in the D2 contract is an embedding for every original child. -/
theorem ChildCollar.childMap_embedding {Q : LevelTree} {m : ℕ}
    {G : GeometricTower Q (m+1)} {a : PortIndex Q 0}
    (K : ChildCollar (m := m) a) (P : SubTower G a) (J : Reembedding P.tower m) :
    IsEmbedding (K.childMap P J) := by
  unfold ChildCollar.childMap
  refine IsEmbedding.subtypeVal.comp
    ((isEmbedding_pasted K.collar K.height_pos K.height_lt K.scale_pos K.scale_lt K.depth_zero).comp ?_)
  exact IsEmbedding.of_comp (ContinuousMap.continuous _) continuous_subtype_val
    (P.embedding.comp J.into.embedding)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

abbrev actualP (a : PortIndex Q 0) : SubTower (m := 2) G a :=
  theorem42Branches G pin a

abbrev actualJ (a : PortIndex Q 0) : Reembedding (actualP G pin a).tower 2 :=
  (theorem42ChildReembeddings h41 G pin).J a

private def collarOfAdjust {B : StageBase Q 3} {s : SeamIndex Q 3} {a : PortIndex Q 0}
    (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (actualP G pin a).tower 2)
    (agree : J.AgreesUpTo 1 (by decide) (by decide))
    (lam : ℝ) (hp : 0 < lam) (hl : lam < 1) : ChildCollar (m := 2) a :=
  let D := adjustChild G pin C hs ha J agree lam hp hl
  ⟨B, s, C, hs, ha, D.height, D.height_pos, D.height_lt, lam, hp, hl⟩

private theorem collarOfAdjust_map {B : StageBase Q 3} {s : SeamIndex Q 3}
    {a : PortIndex Q 0} (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (actualP G pin a).tower 2)
    (agree : J.AgreesUpTo 1 (by decide) (by decide))
    (lam : ℝ) (hp : 0 < lam) (hl : lam < 1) :
    (collarOfAdjust G pin C hs ha J agree lam hp hl).childMap (actualP G pin a) J =
      (adjustChild G pin C hs ha J agree lam hp hl).map := by
  subst a
  exact ContinuousMap.ext fun _ => rfl

/-- The same closed strips and half-scale maps used in the supplied actual placement. -/
def actualChildCollar (a : PortIndex Q 0) : ChildCollar (m := 2) a :=
  collarOfAdjust G pin ((certifiedCollars Q).seam (theorem42RootSeam Q a))
    rfl (seamPort_theorem42RootSeam Q a) (actualJ h41 G pin a)
    ((theorem42ChildReembeddings h41 G pin).agrees a) (half Q a) (half_pos Q a) (half_lt_one Q a)

theorem actualChildCollar_map (a : PortIndex Q 0) :
    (actualChildCollar h41 G pin a).childMap (actualP G pin a) (actualJ h41 G pin a) =
      childMap h41 G pin (certifiedCollars Q) a :=
  collarOfAdjust_map G pin _ _ _ _ _ _ _ _

/-- The supplied placement realizes the revised upper clause, even with equality. -/
theorem actualUpper_image :
    (actualPlacement h41 G pin).I.into '' upperPart (B7GraftSource.theorem42Tree h41 G pin) 3 =
      ⋃ a, range ((actualChildCollar h41 G pin a).childMap (actualP G pin a) (actualJ h41 G pin a)) := by
  simpa only [actualChildCollar_map] using (actualPlacement h41 G pin).upper_image

def actualUpper :
    CompressedUpper (actualP G pin) (actualJ h41 G pin) (actualPlacement h41 G pin).I :=
  ⟨actualChildCollar h41 G pin, (actualUpper_image h41 G pin).subset⟩

/-- The compressed children avoid the physical boundary, including the original seam rim. -/
theorem actualChildCollar_disjoint_boundary (a : PortIndex Q 0) :
    Disjoint (range ((actualChildCollar h41 G pin a).childMap (actualP G pin a) (actualJ h41 G pin a)))
      (physicalBoundary Q 3) := by
  rw [actualChildCollar_map]
  exact ((adjustedFamily h41 G pin (certifiedCollars Q)).child a).avoids_boundary

theorem actualUpper_disjoint_boundary :
    Disjoint ((actualPlacement h41 G pin).I.into ''
      upperPart (B7GraftSource.theorem42Tree h41 G pin) 3) (physicalBoundary Q 3) := by
  rw [actualUpper_image, Set.disjoint_left]
  intro x hx hb
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  exact (Set.disjoint_left.mp (actualChildCollar_disjoint_boundary h41 G pin a)) ha hb

/-- The remaining smoothness obligation for the exact placed map and its supplied source atlas. -/
def actualPlacementSmooth : Prop :=
  (actualPlacement h41 G pin).I.IsSmooth G.smoothStage
    (B7GraftSource.theorem42Tower h41 G pin).smoothStage

/-- Package the very same placement as a smooth graft when its smoothness is supplied. -/
def actualGraft (hSmooth : actualPlacementSmooth h41 G pin) :
    Graft G (actualP G pin) (actualJ h41 G pin) :=
  ⟨⟨B7GraftSource.theorem42Tree h41 G pin, B7GraftSource.theorem42Tower h41 G pin,
      (actualPlacement h41 G pin).sourcePin, (actualPlacement h41 G pin).I, hSmooth⟩,
    actualUpper h41 G pin⟩

theorem actualGraft_agrees (hSmooth : actualPlacementSmooth h41 G pin) :
    (actualGraft h41 G pin hSmooth).whole.AgreesUpTo 2 (by decide) (by decide) :=
  (actualPlacement h41 G pin).agreement

end Poincare4D.Row4Revision2
