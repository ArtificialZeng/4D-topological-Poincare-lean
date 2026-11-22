import A9XPinnedAtlas6
import A9XContactCommonDet5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def positivePinnedTorusImmersion (a : PortIndex unaryTower 1) :
    ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines unaryTower 2) 1 positivePinnedAtlas)
      (joinedTorus a) :=
  joinedTorusImmersion positivePinnedR32.smoothStage positivePinnedAtlas positivePinnedAtlas_compatible
    positivePinnedAtlas_cover a

def negativePinnedTorusImmersion (a : PortIndex negativeUnaryTower 1) :
    ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines negativeUnaryTower 2) 1 negativePinnedAtlas)
      (joinedTorus a) :=
  joinedTorusImmersion negativePinnedR32.smoothStage negativePinnedAtlas negativePinnedAtlas_compatible
    negativePinnedAtlas_cover a

theorem positivePinnedTorus_regular (a : PortIndex unaryTower 1) :
    (positivePinnedTorusImmersion a).source.regular = univ := rfl
theorem negativePinnedTorus_regular (a : PortIndex negativeUnaryTower 1) :
    (negativePinnedTorusImmersion a).source.regular = univ := rfl

/-- To retain the existing local determinant when changing the core's
source atlas, only the source chart at the meeting needs to be standard. -/
def CoreSourceStandardAt (D : OrientedCharts Plane Plane) (z : Plane) : Prop :=
  D.chart z z = z ∧ ((D.chart z).symm : Plane → Plane) =ᶠ[𝓝 z] id

theorem coreSourceStandardAt_standard (z : Plane) :
    CoreSourceStandardAt (standardCharts Plane) z := ⟨rfl,Filter.EventuallyEq.rfl⟩

theorem coreSheet_deriv_of_standardAt {Q : LevelTree}
    (C : OrientedCharts FourSpace (Handle Q)) (a : PortIndex Q 1)
    (D : OrientedCharts Plane Plane) (z : Plane) (p : Complement Q)
    (h : CoreSourceStandardAt D z) :
    fderiv ℝ (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
      D (joinedCore a) z p) (D.chart z z) =
      fderiv ℝ (fun w : Plane => C.chart p.val.val (joinedCore a w).val.val) z := by
  rw [h.1]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [h.2] with w hw
  change C.chart p.val.val (joinedCore a ((D.chart z).symm w)).val.val =
    C.chart p.val.val (joinedCore a w).val.val
  rw [hw,id_eq]

def joinedSingleOfStandardAtContact {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1)
    (I : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) (joinedCore a))
    (hI : I.source.regular = univ)
    (h : CoreSourceStandardAt I.source (rightArmSource a rightArmContactParam)) :
    TransverseSingle (joinedTorusImmersion S C hC hcover a) I := by
  let p := rightArmTorusParam a
  let z := rightArmSource a rightArmContactParam
  apply joinedSingleOfLocal (p := p) (z := z)
  refine ⟨mem_univ _,hI.symm ▸ mem_univ z,(rightArmContact_actual a).symm,?_⟩
  unfold intersectionDerivative
  rw [coreSheet_deriv_of_standardAt C a I.source z (joinedTorus a p) h]
  exact joinedCore_rootContact_determinant S C hC hcover a

end Poincare4D.A9X
