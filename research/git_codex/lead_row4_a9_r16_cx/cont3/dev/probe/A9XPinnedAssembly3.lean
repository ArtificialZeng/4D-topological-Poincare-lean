import A9XPositiveIncidence3

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private abbrev pinnedTorus (a : PortIndex unaryTower 1) :=
  A9A.inwardTorus unaryTower Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds a

def PinnedTorusChartAgreement (C : OrientedCharts FourSpace (Handle unaryTower)) : Prop :=
  ∀ a (p : S1 × S1), C.chart (pinnedTorus a p).val.val = (strictNativeChart a).symm

private theorem pinnedTorus_sheet_eq (C : OrientedCharts FourSpace (Handle unaryTower))
    (hC : PinnedTorusChartAgreement C) (a : PortIndex unaryTower 1) (p : S1 × S1) :
    sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines unaryTower 2) 1 C)
      inwardTorusSource (pinnedTorus a) p (pinnedTorus a p) =
    sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines unaryTower 2) 1 (nativePortAtlas unaryPort))
      inwardTorusSource (pinnedTorus a) p (pinnedTorus a p) := by
  have hp := Row34R3.inwardTorus_in_nativeChart unaryTower a Row34R3.witnessedRadius
    Row34R3.witnessedRadius_bounds p
  unfold sheetCoordinates
  change C.chart (pinnedTorus a p).val.val ∘ _ = (nativePortAtlas unaryPort).chart
    (pinnedTorus a p).val.val ∘ _
  rw [hC a p,nativePortAtlas_chart unaryPort hp]
  rfl

def pinnedTorusImmersionOfAgreement (C : OrientedCharts FourSpace (Handle unaryTower))
    (hC : PinnedTorusChartAgreement C) (a : PortIndex unaryTower 1) :
    ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines unaryTower 2) 1 C)
      (pinnedTorus a) where
  source := inwardTorusSource
  image_regular p _ := by
    have hp := Row34R3.inwardTorus_in_nativeChart unaryTower a Row34R3.witnessedRadius
      Row34R3.witnessedRadius_bounds p
    apply C.source_subset (pinnedTorus a p).val.val
    rw [hC a p]
    exact hp
  smooth p hp := by
    rw [pinnedTorus_sheet_eq C hC a p]
    exact (actualInwardTorusImmersion unaryTower unaryPort a _ _).smooth p hp
  rank_two p hp := by
    rw [pinnedTorus_sheet_eq C hC a p]
    exact (actualInwardTorusImmersion unaryTower unaryPort a _ _).rank_two p hp

/-- On the positive pinned tower, a common core atlas extending the explicit
torus charts and one parameter-level transverse incidence finish the record. -/
def pinnedGeometry_from_coreWindow
    (C : OrientedCharts FourSpace (Handle unaryTower)) (hC : PinnedTorusChartAgreement C)
    (I : ∀ a, ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines unaryTower 2) 1 C)
      (actualExtendedCore unaryTower a))
    (hI : ∀ a, (I a).source.regular = univ)
    (hMeet : TransverseSingle (pinnedTorusImmersionOfAgreement C hC unaryPort) (I unaryPort)) :
    Row34R3.Row3Geometry unaryTower where
  charts := C
  base := unaryCoreBase
  core := actualExtendedCore unaryTower
  core_proper := actualExtendedCore_proper unaryTower
  core_image := actualExtendedCore_image unaryTower
  core_immersion := I
  core_regular := hI
  core_based := unaryCoreBased
  torus_radius := Row34R3.witnessedRadius
  torus_radius_mem := Row34R3.witnessedRadius_mem
  torus := pinnedTorus
  torus_eq _ _ := rfl
  torus_immersion := pinnedTorusImmersionOfAgreement C hC
  torus_regular _ := rfl
  single a := by
    rw [unaryPort_unique a]
    exact hMeet
  other_core a b hab := (hab ((unaryPort_unique a).trans (unaryPort_unique b).symm)).elim

end Poincare4D.A9X
