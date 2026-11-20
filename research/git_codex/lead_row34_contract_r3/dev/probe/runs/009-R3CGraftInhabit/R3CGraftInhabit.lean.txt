import R3CStatements
import R4XInhabit
import R4AInhabit
import B7Theorem42ActualPlacement

/-! D1 is supplied universally. D2 is supplied on the exact Theorem 4.2 topological paste. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)
open PlacementContractR3 (GeometricTower physicalBoundary Stage blockIn lowerSpine)
open scoped Manifold ContDiff
open Thm51Rows34 (upperPart)
open Thm51Rows34.R2 (BlockPin)
open SmoothStageLead B7BBranch
open Row4Design (theorem42Branches theorem42ChildReembeddings)
open B7Theorem42Actual

theorem subTowerTarget_holds : subTowerTarget :=
  fun Q m G pin a => ⟨B7A.topologicalSubTower Q m G pin a⟩

/-- The actual branch map is smooth on each block interior. -/
theorem actualSubTower_block_interior_smooth (Q : LevelTree) (m : ℕ)
    (G : GeometricTower Q (m+1)) (pin : BlockPin G) (a : PortIndex Q 0)
    (d : ℕ) (hd : d ≤ m) (v : Vertex (B7A.topologicalSubTower Q m G pin a).tree d)
    (i : Option (FiniteKinkPorts.Label ((B7A.topologicalSubTower Q m G pin a).tree.kinkCount d v)))
    (p : GlobalSelfPlumbing.Ambient) (hp : p ∈ ThreeStageSmoothAtlas.blockSrc i) :
    let P := B7A.topologicalSubTower Q m G pin a
    letI := P.tower.smoothStage.charts
    letI := G.smoothStage.charts
    let x := blockIn P.tree m d hd v
      (ThreeStageSmoothAtlas.blockMap (P.tree.sign d v) i ⟨p, hp⟩).val
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ P.into x ∧
      Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) P.into x) :=
  B7A.into_block_interior_smooth Q a m G (B7A.topologicalSubTower Q m G pin a).tower.smoothStage
    d hd v i p hp

theorem oldSubTower_and_repaired_on_unary :
    ¬ Nonempty (Row4Design.SubTower (m := 0) B7A.unaryCanonicalTower
        (B7A.seamRootPort SmoothStageLead.unarySeam)) ∧
    Nonempty (SubTower (m := 0) B7A.unaryCanonicalTower
        (B7A.seamRootPort SmoothStageLead.unarySeam)) :=
  ⟨B7A.not_nonempty_subTower_unaryCanonicalTower,
    subTowerTarget_holds _ _ _ B7A.unaryCanonicalTower_blockPin _⟩

theorem ChildCollar.childMap_embedding {Q : LevelTree} {m : ℕ}
    {G : GeometricTower Q (m+1)} {a : PortIndex Q 0} {P : SubTower G a}
    (K : ChildCollar P) (J : Reembedding P.tower m) : IsEmbedding (K.childMap J) :=
  Row4Revision2.ChildCollar.childMap_embedding K.toChildCollar P J

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

abbrev actualP (a : PortIndex Q 0) : SubTower (m := 2) G a :=
  theorem42Branches G pin a

abbrev actualJ (a : PortIndex Q 0) : Reembedding (actualP G pin a).tower 2 :=
  (theorem42ChildReembeddings h41 G pin).J a

private def collarOfAdjust {B : StageBase Q 3} {s : SeamIndex Q 3} {a : PortIndex Q 0}
    (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (actualP G pin a).tower 2)
    (agree : J.AgreesUpTo 1 (by decide) (by decide))
    (lam : ℝ) (hp : 0 < lam) (hl : lam < 1) : ChildCollar (actualP G pin a) := by
  subst a
  let D := adjustChild G pin C hs rfl J agree lam hp hl
  refine ⟨⟨B, s, C, hs, rfl, D.height, D.height_pos, D.height_lt, lam, hp, hl⟩, ?_⟩
  let H := B7A.exists_strip_protects_branch_spines G pin C hs
  intro j q hq hx
  change q ∈ SeamCompression.strip s.delta H.choose at hq
  have h := (Set.ext_iff.mp (B7A.spine_eq G pin (seamPort s) j) (C.Γ q)).1 hx
  exact (H.choose_spec.choose_spec.choose_spec j q hq h).1

private theorem collarOfAdjust_map {B : StageBase Q 3} {s : SeamIndex Q 3}
    {a : PortIndex Q 0} (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (actualP G pin a).tower 2)
    (agree : J.AgreesUpTo 1 (by decide) (by decide))
    (lam : ℝ) (hp : 0 < lam) (hl : lam < 1) :
    (collarOfAdjust G pin C hs ha J agree lam hp hl).childMap J =
      (adjustChild G pin C hs ha J agree lam hp hl).map := by
  subst a
  exact ContinuousMap.ext fun _ => rfl

/-- The same closed strips and half-scale maps used in the supplied actual placement. -/
def actualChildCollar (a : PortIndex Q 0) : ChildCollar (actualP G pin a) :=
  collarOfAdjust G pin ((certifiedCollars Q).seam (theorem42RootSeam Q a))
    rfl (seamPort_theorem42RootSeam Q a) (actualJ h41 G pin a)
    ((theorem42ChildReembeddings h41 G pin).agrees a) (half Q a) (half_pos Q a) (half_lt_one Q a)

theorem actualChildCollar_map (a : PortIndex Q 0) :
    (actualChildCollar h41 G pin a).childMap (actualJ h41 G pin a) =
      childMap h41 G pin (certifiedCollars Q) a :=
  collarOfAdjust_map G pin _ _ _ _ _ _ _ _

/-- The supplied placement realizes the revised upper clause, even with equality. -/
theorem actualUpper_image :
    (actualPlacement h41 G pin).I.into '' upperPart (B7GraftSource.theorem42Tree h41 G pin) 3 =
      ⋃ a, range ((actualChildCollar h41 G pin a).childMap (actualJ h41 G pin a)) := by
  simpa only [actualChildCollar_map] using (actualPlacement h41 G pin).upper_image

def actualUpper :
    CompressedUpper (actualP G pin) (actualJ h41 G pin) (actualPlacement h41 G pin).I :=
  ⟨actualChildCollar h41 G pin, actualUpper_image h41 G pin⟩

/-- The compressed children avoid the physical boundary, including the original seam rim. -/
theorem actualChildCollar_disjoint_boundary (a : PortIndex Q 0) :
    Disjoint (range ((actualChildCollar h41 G pin a).childMap (actualJ h41 G pin a)))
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

end Poincare4D.Row34R3
