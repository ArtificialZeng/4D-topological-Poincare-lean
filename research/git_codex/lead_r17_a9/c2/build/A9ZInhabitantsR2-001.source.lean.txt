import A9ZCollarTorus
import A9YPinsR2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Topology
namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open A9X

/-! ### Unified assembly of `Row3GeometryR32 Q S joinSupportR2` on any unary pin with `SeamRead S` -/

def unaryCollarGeometryR2 {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a₀ : PortIndex Q 1) (hport : ∀ a : PortIndex Q 1, a = a₀)
    (k₀ : Fin (childCount Q 1 a₀)) (hk : ∀ j, j = k₀)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular) :
    Row3GeometryR32 Q S joinSupportR2 where
  charts := C
  compatible := hC
  interior_covered := hcover
  base := (collarPortParams S hSeam a₀).collarCore 0
  core a := (collarPortParams S hSeam a).collarCore
  core_proper a := (collarPortParams S hSeam a).collarCore_proper
  core_off_boundary a z := (collarPortParams S hSeam a).collarCore_off_boundary z
  core_disjoint a b hab := (hab ((hport a).trans (hport b).symm)).elim
  core_track a := (collarPortParams S hSeam a).collarTrack
  core_track_proper a := (collarPortParams S hSeam a).collarTrack_proper
  core_track_zero a z := (collarPortParams S hSeam a).collarTrack_zero z
  core_track_one a z := (collarPortParams S hSeam a).collarTrack_one z
  bend_closed := joinSupportR2_closed
  core_track_fixed a m z hz := (collarPortParams S hSeam a).collarTrack_fixed m z hz
  core_immersion a := (collarPortParams S hSeam a).collarCoreImmersion C hC hcover
  core_regular _ := rfl
  crossings a := by
    rw [hport a]
    exact (collarPortParams S hSeam a₀).collarCore_normalCrossings C hC hcover k₀ hk
  core_based a := by
    rw [hport a]
    exact ⟨0, Path.refl _, fun z => Path.segment (0 : ℂ) z⟩
  torus_radius := Row34R3.witnessedRadius
  torus_radius_mem := Row34R3.witnessedRadius_mem
  torus := joinedTorus
  torus_eq _ _ := rfl
  torus_immersion := joinedTorusImmersion S C hC hcover
  torus_regular _ := rfl
  single a := (collarPortParams S hSeam a).collarCore_transverseSingle C hC hcover
  other_core a b hab := (hab ((hport a).trans (hport b).symm)).elim

/-! ### T1 & T2 Gate Roots: Closed-term inhabitants on BOTH canonical R2 pins -/

/-- **T1 gate root (CLOSED TERM)**: first actual inhabitant of the frozen geometry record
`Row3GeometryR32` on the canonical negative R2 pin `negativePinnedR2` with derived support `joinSupportR2`. -/
def negativePinnedGeometryR2 :
    Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupportR2 :=
  unaryCollarGeometryR2 negativePinnedR2.smoothStage negativePinnedR2_seamRead
    negativeUnaryPort negativeUnaryPort_unique negativeChildKink negativeChildKink_unique
    negativePinnedAtlasR2 negativePinnedAtlasR2_compatible negativePinnedAtlasR2_cover

/-- **T2 gate root (CLOSED TERM)**: first actual inhabitant of the frozen geometry record
`Row3GeometryR32` on the canonical positive R2 pin `positivePinnedR2` with derived support `joinSupportR2`. -/
def positivePinnedGeometryR2 :
    Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupportR2 :=
  unaryCollarGeometryR2 positivePinnedR2.smoothStage positivePinnedR2_seamRead
    unaryPort unaryPort_unique positiveChildKink positiveChildKink_unique
    positivePinnedAtlasR2 positivePinnedAtlasR2_compatible positivePinnedAtlasR2_cover

end Poincare4D.A9Y
