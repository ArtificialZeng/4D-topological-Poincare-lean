import A9YSupplierR2
import A9XGeometryResidues6
import A9XNegativeJoinObstruction4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Topology
namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open A9X

/-- R2 pinned tower: identical to `VAX.pinnedTower` except `smoothStage` is selected
from the R2 supplier `smoothStageWithSeamRead` carrying `SeamRead`. -/
def pinnedTowerR2 (Q : LevelTree) (m : ℕ) (h : LowNonterminal Q m) : GeometricTower Q m where
  nonterminal d v := h d (Nat.lt_succ_iff.mp d.isLt) v
  calibration := correctedCalibration
  spines := SpinesR3Assembly.finiteSpines Q m
  smoothStage := (smoothStageWithSeamRead Q m).choose

theorem pinnedTowerR2_pin (Q : LevelTree) (m : ℕ) (h : LowNonterminal Q m) :
    BlockPin (pinnedTowerR2 Q m h) := fun d v =>
  SpinesR3Assembly.finiteSpines_block Q m d v

theorem pinnedTowerR2_seamRead (Q : LevelTree) (m : ℕ) (h : LowNonterminal Q m) :
    SeamRead (pinnedTowerR2 Q m h).smoothStage :=
  (smoothStageWithSeamRead Q m).choose_spec

def positivePinnedR2 : GeometricTower unaryTower 2 :=
  pinnedTowerR2 unaryTower 2 (Row34R3.unary_low 2)

def negativePinnedR2 : GeometricTower negativeUnaryTower 2 :=
  pinnedTowerR2 negativeUnaryTower 2 negativeUnary_low

theorem positivePinnedR2_pin : BlockPin positivePinnedR2 :=
  pinnedTowerR2_pin unaryTower 2 (Row34R3.unary_low 2)

theorem negativePinnedR2_pin : BlockPin negativePinnedR2 :=
  pinnedTowerR2_pin negativeUnaryTower 2 negativeUnary_low

theorem positivePinnedR2_seamRead : SeamRead positivePinnedR2.smoothStage :=
  pinnedTowerR2_seamRead unaryTower 2 (Row34R3.unary_low 2)

theorem negativePinnedR2_seamRead : SeamRead negativePinnedR2.smoothStage :=
  pinnedTowerR2_seamRead negativeUnaryTower 2 negativeUnary_low

/-! ### Oriented atlases and regular inward tori re-proved on the R2 pins (rule 3.5) -/

def positivePinnedAtlasR2 : OrientedCharts FourSpace (Handle unaryTower) :=
  orientedStageInteriorAtlas positivePinnedR2.smoothStage
    (stageInteriorReference_actual positivePinnedR2.smoothStage unaryPort)

def negativePinnedAtlasR2 : OrientedCharts FourSpace (Handle negativeUnaryTower) :=
  orientedStageInteriorAtlas negativePinnedR2.smoothStage
    (stageInteriorReference_actual negativePinnedR2.smoothStage negativeUnaryPort)

theorem positivePinnedAtlasR2_compatible :
    RootChartsCompatible positivePinnedR2.smoothStage positivePinnedAtlasR2 :=
  orientedStageInteriorAtlas_compatible _ _

theorem negativePinnedAtlasR2_compatible :
    RootChartsCompatible negativePinnedR2.smoothStage negativePinnedAtlasR2 :=
  orientedStageInteriorAtlas_compatible _ _

theorem positivePinnedAtlasR2_cover (x : Stage unaryTower 2) (hx : x ∉ physicalBoundary unaryTower 2) :
    x.val ∈ positivePinnedAtlasR2.regular :=
  orientedStageInteriorAtlas_cover _ _ x hx

theorem negativePinnedAtlasR2_cover (x : Stage negativeUnaryTower 2)
    (hx : x ∉ physicalBoundary negativeUnaryTower 2) :
    x.val ∈ negativePinnedAtlasR2.regular :=
  orientedStageInteriorAtlas_cover _ _ x hx

def positivePinnedTorusImmersionR2 (a : PortIndex unaryTower 1) :
    ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines unaryTower 2) 1 positivePinnedAtlasR2)
      (joinedTorus a) :=
  joinedTorusImmersion positivePinnedR2.smoothStage positivePinnedAtlasR2
    positivePinnedAtlasR2_compatible positivePinnedAtlasR2_cover a

def negativePinnedTorusImmersionR2 (a : PortIndex negativeUnaryTower 1) :
    ImmersedSurface
      (complementAmbient (SpinesR3Assembly.finiteSpines negativeUnaryTower 2) 1 negativePinnedAtlasR2)
      (joinedTorus a) :=
  joinedTorusImmersion negativePinnedR2.smoothStage negativePinnedAtlasR2
    negativePinnedAtlasR2_compatible negativePinnedAtlasR2_cover a

theorem positivePinnedTorusR2_regular (a : PortIndex unaryTower 1) :
    (positivePinnedTorusImmersionR2 a).source.regular = univ := rfl

theorem negativePinnedTorusR2_regular (a : PortIndex negativeUnaryTower 1) :
    (negativePinnedTorusImmersionR2 a).source.regular = univ := rfl

/-! ### Prior `cont4`–`cont6` obstructions and reductions re-proved on the R2 pins -/

theorem positivePinnedR2_empty_bend_R32 :
    IsEmpty (Row3GeometryR32 unaryTower positivePinnedR2.smoothStage (fun _ => ∅)) :=
  positivePort_empty_bend_R32 positivePinnedR2.smoothStage _ unaryPort rfl rfl

theorem negativePinnedR2_bend_only_R32_empty :
    IsEmpty (Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage negativeBendNeighborhood) :=
  negativePort_join_outside_R32 negativePinnedR2.smoothStage negativeBendNeighborhood negativeUnaryPort
    rfl (negativeJoinSource_off_bend_neighborhood negativeUnaryPort)

theorem positivePinnedR2_not_joinedCoreStageRegular :
    ¬ JoinedCoreStageRegular positivePinnedR2.smoothStage unaryPort := by
  intro h
  let I := joinedCoreImmersionOfStage positivePinnedR2.smoothStage positivePinnedAtlasR2
    positivePinnedAtlasR2_compatible positivePinnedAtlasR2_cover unaryPort h
  exact positiveCore_fixed_no_standard_immersion positivePinnedR2.smoothStage positivePinnedAtlasR2
    positivePinnedAtlasR2_compatible unaryPort rfl (joinedCore unaryPort)
    (fun z hz => joinTrack_fixed unaryPort 1 z hz) I rfl

theorem positivePinnedR2_standardSource_geometry_empty :
    IsEmpty {E : Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupport //
      (E.core_immersion unaryPort).source = standardCharts Plane} := by
  refine ⟨fun ⟨E, hE⟩ => ?_⟩
  apply positiveCore_fixed_no_standard_immersion positivePinnedR2.smoothStage E.charts E.compatible
    unaryPort rfl (E.core unaryPort) _ (E.core_immersion unaryPort) hE
  intro z hz
  rw [← E.core_track_one unaryPort z]
  exact E.core_track_fixed unaryPort 1 z hz

def positivePinnedGeometryR2OfRechartedCore
    (I : JoinedCoreImmersions positivePinnedAtlasR2)
    (hI : ∀ a, (I a).source.regular = univ)
    (hL : CoreSourceStandardAt (I unaryPort).source (FiniteKinkPorts.center (positiveChildKink, false)))
    (hR : CoreSourceStandardAt (I unaryPort).source (FiniteKinkPorts.center (positiveChildKink, true)))
    (hT : CoreSourceStandardAt (I unaryPort).source (rightArmSource unaryPort rightArmContactParam))
    (hE : JoinedCoreNoExteriorDoublePoints unaryPort) :
    Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupport := by
  let S := positivePinnedR2.smoothStage
  let C := positivePinnedAtlasR2
  have hX : ∀ a, Row4Design.NormalCrossings (I a) := by
    intro a
    rw [unaryPort_unique a]
    exact joinedCoreNormalCrossingsOfNoExterior S C positivePinnedAtlasR2_compatible
      positivePinnedAtlasR2_cover unaryPort positiveChildKink positiveChildKink_unique
      (I unaryPort) (hI unaryPort) hL hR hE
  let M := joinedSingleOfStandardAtContact S C positivePinnedAtlasR2_compatible
    positivePinnedAtlasR2_cover unaryPort (I unaryPort) (hI unaryPort) hT
  exact unaryGeometryR32OfParts S unaryPort unaryPort_unique C positivePinnedAtlasR2_compatible
    positivePinnedAtlasR2_cover I hI hX M.first M.second M.transverse

def negativePinnedGeometryR2OfResidues
    (hA : JoinedCoreAttachingRegular negativePinnedR2.smoothStage negativeUnaryPort)
    (hR : JoinedCoreStrictExteriorRegular negativePinnedR2.smoothStage negativeUnaryPort)
    (hE : JoinedCoreNoExteriorDoublePoints negativeUnaryPort) :
    Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupport := by
  let S := negativePinnedR2.smoothStage
  let C := negativePinnedAtlasR2
  have hI : ∀ a : PortIndex negativeUnaryTower 1, JoinedCoreStageRegular S a := by
    intro a
    rw [negativeUnaryPort_unique a]
    exact (joinedCoreStageRegular_iff_residues S negativeUnaryPort).mpr ⟨hA, hR⟩
  let I := fun a => joinedCoreImmersionOfStage S C negativePinnedAtlasR2_compatible
    negativePinnedAtlasR2_cover a (hI a)
  have hX : ∀ a, Row4Design.NormalCrossings (I a) := by
    intro a
    rw [negativeUnaryPort_unique a]
    exact joinedCoreNormalCrossingsOfNoExterior S C negativePinnedAtlasR2_compatible
      negativePinnedAtlasR2_cover negativeUnaryPort negativeChildKink negativeChildKink_unique
      (I negativeUnaryPort) rfl (coreSourceStandardAt_standard _) (coreSourceStandardAt_standard _) hE
  let M := joinedSingleOfStage S C negativePinnedAtlasR2_compatible negativePinnedAtlasR2_cover
    negativeUnaryPort (hI negativeUnaryPort)
  exact unaryGeometryR32OfParts S negativeUnaryPort negativeUnaryPort_unique C
    negativePinnedAtlasR2_compatible negativePinnedAtlasR2_cover I (fun _ => rfl) hX
    M.first M.second M.transverse

end Poincare4D.A9Y
