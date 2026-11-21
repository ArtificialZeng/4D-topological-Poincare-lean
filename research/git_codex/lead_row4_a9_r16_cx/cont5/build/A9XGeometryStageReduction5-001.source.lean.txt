import A9XContactCommonDet5
import A9XInteriorAtlas5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design (NormalCrossings)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def joinedSingleOfStage {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) (h : JoinedCoreStageRegular S a) :
    TransverseSingle (joinedTorusImmersion S C hC hcover a)
      (joinedCoreImmersionOfStage S C hC hcover a h) := by
  apply joinedSingleOfLocal (p := rightArmTorusParam a)
    (z := rightArmSource a rightArmContactParam)
  refine ⟨mem_univ _,mem_univ _,(rightArmContact_actual a).symm,?_⟩
  exact joinedCore_rootContact_determinant S C hC hcover a

abbrev joinedCoreOrientedImmersion {Q : LevelTree} (S : SmoothStage Q 2)
    (hC : interiorOrientationTarget S) (a : PortIndex Q 1) (h : JoinedCoreStageRegular S a) :=
  joinedCoreImmersionOfStage S (interiorOrientedChartsOfSigns S hC)
    (interiorOrientedCharts_compatible S hC) (interiorOrientedCharts_cover S hC) a h

/-- Exact remaining inputs for a unary tower on the fixed join support.
The sole same-port determinant and global uniqueness come from the
actual right-arm formula and do not require separate hypotheses. -/
def unaryGeometryR32OfStage {Q : LevelTree} (S : SmoothStage Q 2)
    (a₀ : PortIndex Q 1) (hport : ∀ a : PortIndex Q 1, a = a₀)
    (hC : interiorOrientationTarget S) (hI : ∀ a, JoinedCoreStageRegular S a)
    (hcross : ∀ a, NormalCrossings (joinedCoreOrientedImmersion S hC a (hI a))) :
    Row3GeometryR32 Q S joinSupport :=
  unaryGeometryR32OfParts S a₀ hport (interiorOrientedChartsOfSigns S hC)
    (interiorOrientedCharts_compatible S hC) (interiorOrientedCharts_cover S hC)
    (fun a => joinedCoreOrientedImmersion S hC a (hI a)) (fun _ => rfl)
    hcross (rightArmTorusParam a₀) (rightArmSource a₀ rightArmContactParam)
    (joinedSingleOfStage S _ (interiorOrientedCharts_compatible S hC)
      (interiorOrientedCharts_cover S hC) a₀ (hI a₀)).transverse

def positivePinnedGeometryR32OfStage
    (hC : interiorOrientationTarget positivePinnedR32.smoothStage)
    (hI : ∀ a, JoinedCoreStageRegular positivePinnedR32.smoothStage a)
    (hcross : ∀ a, NormalCrossings (joinedCoreOrientedImmersion
      positivePinnedR32.smoothStage hC a (hI a))) :
    Row3GeometryR32 unaryTower positivePinnedR32.smoothStage joinSupport :=
  unaryGeometryR32OfStage positivePinnedR32.smoothStage unaryPort unaryPort_unique hC hI hcross

def negativePinnedGeometryR32OfStage
    (hC : interiorOrientationTarget negativePinnedR32.smoothStage)
    (hI : ∀ a, JoinedCoreStageRegular negativePinnedR32.smoothStage a)
    (hcross : ∀ a, NormalCrossings (joinedCoreOrientedImmersion
      negativePinnedR32.smoothStage hC a (hI a))) :
    Row3GeometryR32 negativeUnaryTower negativePinnedR32.smoothStage joinSupport :=
  unaryGeometryR32OfStage negativePinnedR32.smoothStage negativeUnaryPort negativeUnaryPort_unique hC hI hcross

end Poincare4D.A9X
