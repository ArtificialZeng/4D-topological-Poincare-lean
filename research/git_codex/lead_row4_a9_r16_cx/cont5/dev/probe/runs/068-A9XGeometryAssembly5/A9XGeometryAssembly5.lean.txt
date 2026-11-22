import A9XOrdinaryRoot5
import A9XCommonTorus5
import A9XRightArmContact5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design (NormalCrossings)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

abbrev joinedTorus {Q : LevelTree} (a : PortIndex Q 1) :
    C(S1 × S1,Complement Q) :=
  A9A.inwardTorus Q Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds a

/-- Once a compatible interior atlas and the core immersion are supplied,
the only remaining incidence test is the determinant of the actual meeting. -/
def joinedSingleOfLocal {Q : LevelTree} {a : PortIndex Q 1}
    {C : OrientedCharts FourSpace (Handle Q)}
    {I : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) (joinedTorus a)}
    {J : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) (joinedCore a)}
    {p : S1 × S1} {z : Plane} (h : TransverseAt I J p z) : TransverseSingle I J where
  first := p
  second := z
  transverse := h
  unique q w := ⟨fun he => joinedCoreContact_unique a _ _ q p w z he.symm h.incidence.symm,
    fun ⟨hq,hw⟩ => hq.symm ▸ hw.symm ▸ h.incidence⟩

section Assembly
variable {Q : LevelTree} (S : SmoothStage Q 2)
  (a₀ : PortIndex Q 1) (hport : ∀ a : PortIndex Q 1, a = a₀)
  (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
  (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)

abbrev JoinedCoreImmersions :=
  ∀ a : PortIndex Q 1,
    ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) (joinedCore a)

def joinedCoreBase : Complement Q := joinedCore a₀ 0

def joinedCoreBased (a : PortIndex Q 1) : BasedSurface (joinedCore a) (joinedCoreBase a₀) := by
  rw [hport a]
  exact ⟨0,Path.refl _,fun z => Path.segment (0 : ℂ) z⟩

abbrev joinedTorusImmersion (a : PortIndex Q 1) :=
  compatibleInwardTorusImmersion S C hC hcover a
    Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds

/-- The remaining geometry hypotheses on a unary pin are exactly the
covering compatible atlas, full core immersion, crossings and one local
determinant. All incidence uniqueness and proper-track fields use the
specified maps on the fixed support. -/
def unaryGeometryR32OfParts
    (I : JoinedCoreImmersions C) (hI : ∀ a, (I a).source.regular = univ)
    (hcross : ∀ a, NormalCrossings (I a))
    (p : S1 × S1) (z : Plane)
    (hmeet : TransverseAt (joinedTorusImmersion S C hC hcover a₀) (I a₀) p z) :
    Row3GeometryR32 Q S joinSupport where
  charts := C
  compatible := hC
  interior_covered := hcover
  base := joinedCoreBase a₀
  core := joinedCore
  core_proper := joinedCore_proper
  core_off_boundary a z := joinTrack_off_physicalBoundary S a 1 z
  core_disjoint a b hab := (hab ((hport a).trans (hport b).symm)).elim
  core_track := joinTrack
  core_track_proper := joinTrack_proper
  core_track_zero := joinTrack_zero
  core_track_one := joinTrack_one
  bend_closed := joinSupport_closed
  core_track_fixed := joinTrack_fixed
  core_immersion := I
  core_regular := hI
  crossings := hcross
  core_based := joinedCoreBased a₀ hport
  torus_radius := Row34R3.witnessedRadius
  torus_radius_mem := Row34R3.witnessedRadius_mem
  torus := joinedTorus
  torus_eq _ _ := rfl
  torus_immersion := joinedTorusImmersion S C hC hcover
  torus_regular _ := rfl
  single a := by
    rw [hport a]
    exact joinedSingleOfLocal hmeet
  other_core a b hab := (hab ((hport a).trans (hport b).symm)).elim

end Assembly
end Poincare4D.A9X
