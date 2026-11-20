import R3CRow3
import R4XStatements
import B7ExteriorSelectedHeight

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3
open Thm51Rows34

open SmoothStageLead
open Thm51Rows34.R2 (BasedImageContainment)

abbrev SubTower := @Row4Revision2.SubTower
abbrev subTowerTarget := Row4Revision2.subTowerTarget

/-- The same collar compression as D2, with its support certified to meet the child spines
only on the fixed normal axis. The condition uses the chosen height and the actual branch. -/
structure ChildCollar {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)}
    {a : PortIndex Q 0} (P : SubTower G a) extends Row4Revision2.ChildCollar (m := m) a where
  spine_axis : ∀ j : Fin (m+1),
    B7Exterior.CoreAxis collar height (P.into '' lowerSpine P.tower.spines j)

def ChildCollar.childMap {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)}
    {a : PortIndex Q 0} {P : SubTower G a} (K : ChildCollar P) (J : Reembedding P.tower m) :
    C(Stage J.tree m, Stage Q (m+1)) :=
  K.toChildCollar.childMap P J

/-- The D2 upper-part clause, phrased for the internal tower underlying a graft. -/
structure CompressedUpper {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)} {T : LevelTree}
    (P : ∀ a : PortIndex Q 0, SubTower G a) (J : ∀ a, Reembedding (P a).tower m)
    (I : InternalTower Q (m+1) T (m+1)) where
  collars : ∀ a : PortIndex Q 0, ChildCollar (P a)
  upper_eq : I.into '' upperPart T (m+1) = ⋃ a, range ((collars a).childMap (J a))

/-- D2. A smooth reembedding with exact upper image through the collar-compressed children. -/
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

end Poincare4D.Row34R3
