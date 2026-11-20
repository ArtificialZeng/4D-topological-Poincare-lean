import A9AGlobalWindows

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

open Thm51Rows34.R2 (Plane ImmersedSurface TransverseSingle RootChartsCompatible)

export Thm51Rows34.R2 (BlockPin Complement extendedCoreSet secondMeridianNullTarget
  lowSpinePi1Target torusOffTarget row3OutputTarget visibleInfiniteBridgeTarget)
export Row4Design (complInclusion diffInclusion WhitneyPaired NormalCrossings Reembedding
  theorem41Strong theorem42Strong theorem43Strong theorem44Strong rootPortOf branchSet
  TerminalTower toTerminal TerminalReembedding theorem41Terminal theorem42Terminal
  theorem43Terminal theorem44Terminal terminalRow4Reduction)

/-- The inward torus is the literal radial push in the original corrected carrier. -/
abbrev Row3Geometry := A9A.Row3GeometryInward
abbrev inwardTorus := A9A.inwardTorus
abbrev coreAmbient {Q : LevelTree} (E : Row3Geometry Q) := A9A.coreAmbientInward E
abbrev torusTransverseOnceTarget := A9A.torusTransverseOnceTargetInward
abbrev Row3AlgebraicDualOutput := @A9A.Row3AlgebraicDualOutputInward
abbrev Row3WhitneyDual := @A9A.Row3WhitneyDualInward
abbrev torusCompressionBridgeTarget := A9A.torusCompressionBridgeTargetInward
abbrev a9Target := A9A.a9TargetInward
export A9A (CompatibleInwardGeometryTarget CapInteriorSmoothingTarget ParallelCapWhitneyPairingTarget)

def row3AlgebraicDualTarget : Prop :=
  ∀ T : LevelTree, LowNonterminal T 2 →
    ∃ (R : Row3Output (SpinesR3Assembly.finiteSpines T 2)) (E : Row3Geometry T),
      Nonempty (Row3AlgebraicDualOutput R E)

def terminalReductionTarget : Prop :=
  (secondMeridianNullTarget ∧ lowSpinePi1Target ∧ row3OutputTarget ∧
    torusTransverseOnceTarget ∧ row3AlgebraicDualTarget) →
  ∀ T : LevelTree,
    (∀ v : Vertex T 1, Nonempty (CircleFilling (SpinesR3Assembly.finiteSpines T 2) 1
      (linkingCircle T 2 1 one_le_two v))) ∧
    ((lowerSpine (SpinesR3Assembly.finiteSpines T 2) 1)ᶜ.Nonempty ∧
      ∀ x : Complement T, Function.Bijective (FundamentalGroup.map
        (spineInclusion (SpinesR3Assembly.finiteSpines T 2) (j := 0) (k := 1) (by decide)) x)) ∧
    ∃ (R : Row3Output (SpinesR3Assembly.finiteSpines T 2)) (E : Row3Geometry T),
      Nonempty (Row3AlgebraicDualOutput R E)

/-- The third-stage extended cores after the Casson moves, with a diagonal family of geometric duals. -/
structure MovedCores {Q : LevelTree} (E : Row3Geometry Q) where
  core : PortIndex Q 1 → C(Plane,Complement Q)
  core_proper : ∀ a, IsProperMap (core a)
  off_boundary : ∀ a z, (core a z).val ∉ physicalBoundary Q 2
  support : PortIndex Q 1 → Set Plane
  support_compact : ∀ a, IsCompact (support a)
  track : PortIndex Q 1 → C(unitInterval × Plane,Complement Q)
  track_zero : ∀ a z, track a (0,z) = E.core a z
  track_one : ∀ a z, track a (1,z) = core a z
  track_fixed : ∀ a t, ∀ z ∉ support a, track a (t,z) = E.core a z
  immersion : ∀ a, ImmersedSurface (coreAmbient E) (core a)
  regular : ∀ a, (immersion a).source.regular = univ
  crossings : ∀ a, NormalCrossings (immersion a)
  disjoint : ∀ a b, a ≠ b → Disjoint (range (core a)) (range (core b))
  dual : PortIndex Q 1 → C(CylinderSphere,Complement Q)
  dual_immersion : ∀ a, ImmersedSurface (coreAmbient E) (dual a)
  dual_regular : ∀ a, (dual_immersion a).source.regular = univ
  geometric : ∀ a, TransverseSingle (dual_immersion a) (immersion a)
  dual_other : ∀ a b, a ≠ b → Disjoint (range (dual a)) (range (core b))

namespace MovedCores
variable {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)

/-- `C₁₋₂ ∪ C₃¹` with the connecting cylinders. -/
def spine : Set (Stage Q 2) :=
  lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 ∪ ⋃ a, Subtype.val '' range (M.core a)

theorem spine_sub : lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 ⊆ M.spine := subset_union_left

/-- Conclusion of Lemma 3.1: `π₁(T₃ − C₁₋₂ ∪ C₃¹) → π₁(T₃ − C₁₋₂)` is an isomorphism. -/
def Negligible : Prop :=
  PathConnectedSpace ↥M.spineᶜ ∧
    ∀ x : ↥M.spineᶜ, Function.Bijective (FundamentalGroup.map (complInclusion M.spine_sub) x)

end MovedCores

/-- **B4a.** Casson moves and the weak Whitney trick: algebraic duals become geometric. -/
def lemma31MovesTarget : Prop :=
  ∀ Q : LevelTree, LowNonterminal Q 2 →
    ∀ (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
      (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) →
      Row3AlgebraicDualOutput R E → Nonempty (MovedCores E)

/-- **B4b.** Geometric duals make the union of the moved cores `π₁`-negligible. -/
def geometricDualNegligibleTarget : Prop :=
  ∀ Q : LevelTree, LowNonterminal Q 2 → ∀ (E : Row3Geometry Q) (M : MovedCores E), M.Negligible

/-- **B4.** Lemma 3.1 applied to `M = T₃⁰ − nbd C₁₋₂` (F:1324–1326). -/
def lemma31Target : Prop :=
  ∀ Q : LevelTree, LowNonterminal Q 2 →
    ∀ (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
      (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) →
      Row3AlgebraicDualOutput R E → ∃ M : MovedCores E, M.Negligible

/-- **B5.** No `π₁` hypothesis: the statement about regular neighbourhoods only. -/
def towerNeighbourhoodTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G →
    ∀ E : Row3Geometry Q, RootChartsCompatible G.smoothStage E.charts → ∀ M : MovedCores E,
      ∃ R : Reembedding G 2, R.AgreesUpTo 1 (by norm_num) (by norm_num) ∧
        R.into.into '' lowerSpine R.tower.spines 2 = M.spine ∧
        PathConnectedSpace R.into.Outside ∧
        ∃ h : M.spine ⊆ range R.into.into,
          ∀ x : R.into.Outside, Function.Bijective (FundamentalGroup.map (complInclusion h) x)

end Poincare4D.Row34R3
