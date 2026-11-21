import R10FStatementsR41
import R10FUnaryMitosis
import R10FUnaryPin

/-! The thirteen-layer local output uses the three-stage R3 agreement.
The Row 8 assembly is tracked by name. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3
open Thm51Rows34 (InternalTower)
open Thm51Rows34.R2 (BlockPin)
open ActualMitosis (placedUpperSix)

structure PlacementThirteen {Q : LevelTree} (G : GeometricTower Q 5) where
  tree : LevelTree
  tower : GeometricTower tree 12
  pin : BlockPin tower
  into : InternalTower Q 5 tree 12
  smooth : into.IsSmooth G.smoothStage tower.smoothStage
  agrees : ∀ j : Fin 3, into.Agreement G.spines tower.spines j.val (by omega) (by omega)
  negligible : into.Negligible G.spines

/-- Row 8 output, available at every local pinned six-layer host in the recursion. -/
def PlacementFamilyLeaf : Type :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), BlockPin G → PlacementThirteen G

theorem placementFamilyLeaf_nonempty_iff :
    Nonempty PlacementFamilyLeaf ↔
      ∀ (Q : LevelTree) (G : GeometricTower Q 5), BlockPin G → Nonempty (PlacementThirteen G) := by
  constructor
  · rintro ⟨P⟩ Q G pin
    exact ⟨P Q G pin⟩
  · intro P
    exact ⟨fun Q G pin => (P Q G pin).some⟩

def placed (P : PlacementFamilyLeaf) {Q : LevelTree} (G : GeometricTower Q 5)
    (pin : BlockPin G) : PlacementThirteen G := P Q G pin

abbrev FourBall := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

structure ClosedFourBall (Y : Type) [TopologicalSpace Y] where
  chart : C(FourBall,Y)
  embedding : IsClosedEmbedding chart

theorem ClosedFourBall.carrier_compact {Y : Type} [TopologicalSpace Y]
    (B : ClosedFourBall Y) : IsCompact (range B.chart) := by
  let : CompactSpace FourBall := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_range B.chart.continuous

theorem ClosedFourBall.carrier_nonempty {Y : Type} [TopologicalSpace Y]
    (B : ClosedFourBall Y) : (range B.chart).Nonempty := by
  let z : FourBall := ⟨0, mem_closedBall_self (by norm_num)⟩
  exact ⟨B.chart z, mem_range_self z⟩

structure Engulfed {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) (ε : ℝ) where
  move : Stage Q 5 ≃ₜ Stage Q 5
  smooth : letI := G.smoothStage.charts; ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ move
  inverse_smooth : letI := G.smoothStage.charts; ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ move.symm
  fixes_boundary : ∀ x ∈ physicalBoundary Q 5, move x = x
  fixes_spines : ∀ (j : Fin 3) x, x ∈ lowerSpine G.spines ⟨j.val, by omega⟩ → move x = x
  ball : ∀ v : Vertex P.tree 6, ClosedFourBall (Stage Q 5)
  disjoint_ball : Pairwise (fun v w => Disjoint (range (ball v).chart) (range (ball w).chart))
  small_ball : ∀ v y z, y ∈ range (ball v).chart → z ∈ range (ball v).chart → dist y z < ε
  carries_upper : ∀ v, move '' placedUpperSix P.into v ⊆ range (ball v).chart

/-- Relative engulfing of the selected Row 8 placements, at every local host. -/
def RelativeEngulfingLeaf (P : PlacementFamilyLeaf) : Type :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5) (pin : BlockPin G) (ε : ℝ),
    0 < ε → Engulfed (placed P G pin) ε

def engulf (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    {Q : LevelTree} (G : GeometricTower Q 5) (pin : BlockPin G) (ε : ℝ)
    (hε : 0 < ε) : Engulfed (placed P G pin) ε := E Q G pin ε hε

/-- One recorded upper component from an actual placement and its prescribed
ball transported by the local host embedding. -/
structure BallOccurrence (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    (Q : LevelTree) where
  localTree : LevelTree
  localHost : GeometricTower localTree 5
  pin : BlockPin localHost
  into : C(Stage localTree 5, Stage Q 5)
  embedding : IsEmbedding into
  ε : ℝ
  positive : 0 < ε
  vertex : Vertex (placed P localHost pin).tree 6

namespace BallOccurrence

variable {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} {Q : LevelTree}
  (B : BallOccurrence P E Q)

def ballImage : Set (Stage Q 5) :=
  B.into '' range ((engulf P E B.localHost B.pin B.ε B.positive).ball B.vertex).chart

def upperImage : Set (Stage Q 5) :=
  B.into '' ((engulf P E B.localHost B.pin B.ε B.positive).move ''
    placedUpperSix (placed P B.localHost B.pin).into B.vertex)

theorem ballImage_compact : IsCompact B.ballImage :=
  ((engulf P E B.localHost B.pin B.ε B.positive).ball B.vertex).carrier_compact.image B.into.continuous

theorem ballImage_nonempty : B.ballImage.Nonempty :=
  ((engulf P E B.localHost B.pin B.ε B.positive).ball B.vertex).carrier_nonempty.image B.into

theorem upperImage_subset_ball : B.upperImage ⊆ B.ballImage :=
  image_mono ((engulf P E B.localHost B.pin B.ε B.positive).carries_upper B.vertex)

end BallOccurrence
end Poincare4D.R10F.R41
