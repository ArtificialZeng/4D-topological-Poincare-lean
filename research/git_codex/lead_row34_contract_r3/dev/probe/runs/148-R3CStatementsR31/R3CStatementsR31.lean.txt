import R3CGraftInhabit
import R3CAssembly

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.Row34R31
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex rootVertex)
open PlacementContractR3
open Thm51Rows34
open Thm51Rows34.R2 (BlockPin BasedImageContainment)
open Row4Design (Reembedding theorem41Strong theorem42Strong theorem43Strong theorem44Strong)

structure SubTower {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)}
    (a : PortIndex Q 0) extends Row34R3.SubTower G a where
  block_interior_smooth : ∀ (d : ℕ) (hd : d ≤ m) (v : Vertex tree d)
    (i : Option (FiniteKinkPorts.Label (tree.kinkCount d v)))
    (p : GlobalSelfPlumbing.Ambient) (hp : p ∈ ThreeStageSmoothAtlas.blockSrc i),
    letI := tower.smoothStage.charts
    letI := G.smoothStage.charts
    let x := blockIn tree m d hd v
      (ThreeStageSmoothAtlas.blockMap (tree.sign d v) i ⟨p,hp⟩).val
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ into x ∧
      Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) into x)

def subTowerTarget : Prop :=
  ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G →
    ∀ a : PortIndex Q 0, Nonempty (SubTower (m := m) (G := G) a)

def actualSubTower (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1))
    (pin : BlockPin G) (a : PortIndex Q 0) : SubTower (m := m) (G := G) a where
  toTopologicalSubTower := B7A.topologicalSubTower Q m G pin a
  block_interior_smooth := Row34R3.actualSubTower_block_interior_smooth Q m G pin a

theorem subTowerTarget_holds : subTowerTarget :=
  fun Q m G pin a => ⟨actualSubTower Q m G pin a⟩

/-- The four-stage graft is the selected placement of the actual branches.
Its root and child equations are those of the certified half compression. -/
abbrev Graft {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) :=
  B7Theorem42Actual.Placement h41 G pin (B7Theorem42Actual.certifiedCollars Q)

def actualGraft {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) : Graft h41 G pin :=
  B7Theorem42Actual.actualPlacement h41 G pin

/-- The topological graft already has an exact producer. Smoothness refers
to that same placed map and to the source atlas chosen by the accepted paste. -/
def graftTarget (h41 : theorem41Strong) : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3) (pin : BlockPin G),
    Row34R3.actualPlacementSmooth h41 G pin

def actualGraftExteriorTarget (h41 : theorem41Strong) : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3) (pin : BlockPin G),
    (actualGraft h41 G pin).I.Negligible G.spines

def actualGraftBasedTarget (h41 : theorem41Strong) : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3) (pin : BlockPin G),
    BasedImageContainment (actualGraft h41 G pin).I G.spines

/-- Both π₁ reads concern the identical thinned-root paste. The consumers
can use the roof and the matched component access of that paste. -/
def graftPi1Target (h41 : theorem41Strong) : Prop :=
  actualGraftExteriorTarget h41 ∧ actualGraftBasedTarget h41

abbrev sevenBranches {Q : LevelTree} (G : GeometricTower Q 5) (pin : BlockPin G)
    (a : PortIndex Q 0) : Row34R3.SubTower (m := 4) G a :=
  (actualSubTower Q 4 G pin a).toTopologicalSubTower

/-- The higher graft also fixes the host branches, with the exact three
protected spine agreement that Theorem 4.4 consumes. -/
def graftSevenTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5) (pin : BlockPin G)
    (J : ∀ a, Reembedding (sevenBranches G pin a).tower 4),
    (∀ a, (J a).AgreesUpTo 2 (by decide) (by decide)) →
    ∃ W : Row34R3.Graft G (sevenBranches G pin) J,
      W.whole.AgreesUpTo 3 (by decide) (by decide)

/-- The exact higher addendum on the selected host branches. -/
def addendumSevenTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5) (pin : BlockPin G)
    (J : ∀ a, Reembedding (sevenBranches G pin a).tower 4),
    (∀ a, (J a).AgreesUpTo 2 (by decide) (by decide)) →
    (∀ a, (J a).into.Negligible (sevenBranches G pin a).tower.spines) →
    (∀ a, (J a).into.Nullity) →
    ∀ W : Row34R3.Graft G (sevenBranches G pin) J,
      W.whole.AgreesUpTo 3 (by decide) (by decide) →
      ∃ R : Reembedding G 6, R.AgreesUpTo 2 (by decide) (by decide) ∧
        R.into.Negligible G.spines

end Poincare4D.Row34R31
