import A9XAtlasCompatible6
import A9XGeometryStageReduction5

noncomputable section
set_option autoImplicit false
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def positivePinnedAtlas : OrientedCharts FourSpace (Handle unaryTower) :=
  orientedStageInteriorAtlas positivePinnedR32.smoothStage
    (stageInteriorReference_actual positivePinnedR32.smoothStage unaryPort)

def negativePinnedAtlas : OrientedCharts FourSpace (Handle negativeUnaryTower) :=
  orientedStageInteriorAtlas negativePinnedR32.smoothStage
    (stageInteriorReference_actual negativePinnedR32.smoothStage negativeUnaryPort)

theorem positivePinnedAtlas_compatible : RootChartsCompatible positivePinnedR32.smoothStage positivePinnedAtlas :=
  orientedStageInteriorAtlas_compatible _ _

theorem negativePinnedAtlas_compatible : RootChartsCompatible negativePinnedR32.smoothStage negativePinnedAtlas :=
  orientedStageInteriorAtlas_compatible _ _

theorem positivePinnedAtlas_cover (x : Stage unaryTower 2) (hx : x ∉ physicalBoundary unaryTower 2) :
    x.val ∈ positivePinnedAtlas.regular :=
  orientedStageInteriorAtlas_cover _ _ x hx

theorem negativePinnedAtlas_cover (x : Stage negativeUnaryTower 2) (hx : x ∉ physicalBoundary negativeUnaryTower 2) :
    x.val ∈ negativePinnedAtlas.regular :=
  orientedStageInteriorAtlas_cover _ _ x hx

end Poincare4D.A9X
