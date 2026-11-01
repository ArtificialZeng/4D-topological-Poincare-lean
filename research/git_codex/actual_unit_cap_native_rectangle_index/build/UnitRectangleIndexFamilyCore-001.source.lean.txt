import UnitRectangleIndexCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleIndex
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitCapPrescribedSection ActualUnitCapNativeBottomCoordinates
open ActualUnitCapRelativeNormalMatching ActualUnitCapNativeRectangleCoordinates
open ActualUnitCapCommonOrientation ActualIntegerFramingObstruction ActualFramingCoordinateNaturality

theorem unitRectangleIndexFamilyTarget_holds : unitRectangleIndexFamilyTarget := by
  intro X _ _ _ _ cap hc C0 c theta0 beta a U E caller F tau h0 h1
  let R : ∀ m,UnitCapRectangleCoordinatesData (F.L m) (F.Sec m) := fun m=>Classical.choice
    (actual_chosen_unit_cap_rectangle_coordinates X cap c theta0 beta a U E m caller (F.L m) (F.Sec m))
  let I : ∀ m,UnitRectangleIndexData (F.L m) (F.Sec m) (R m) (F.Match m) tau := fun m=>Classical.choice
    (unitRectangleIndexChosenTarget_holds X cap hc C0 c theta0 beta a U E m caller
      (F.L m) (F.Sec m) (R m) (F.Match m) tau h0 h1)
  have hb : ∀ m u,(I m).T (bottomRect u)=F.common.T m u := by
    intro m u
    apply ContinuousLinearEquiv.ext
    funext w
    have h := congrArg (fun A : ℂ ≃L[ℝ]ℂ=>A w) ((I m).bottom_compat (F.Bot m) u)
    exact h.trans ((unitTransition_value (F.L m) (F.Sec m) (F.Bot m) (F.Match m) u w).trans
      (F.common.value m u w).symm)
  refine ⟨{ R:=R,I:=I,common_bottom:=hb,winding_common:=?_ }⟩
  intro m
  have hc : (I m).T rectCorner=F.common.T m (0 : Arc) := hb m (0 : Arc)
  rw [(I m).winding,hc,F.common.common_sign]

theorem unitRectangleIndexPrimitiveTarget_holds : unitRectangleIndexPrimitiveTarget := by
  intro X _ _ _ _ cap hc himm oldHint C0 c theta0 beta a U hU E caller hcaller ha hcol hsource
  obtain ⟨F⟩ := actual_unit_common_orientation_family X cap hc himm oldHint C0 c theta0 beta a U hU
    E caller hcaller ha hcol hsource
  exact ⟨F,fun tau h0 h1=>unitRectangleIndexFamilyTarget_holds X cap hc C0 c theta0 beta a U E caller F tau h0 h1⟩
end Poincare4D.ActualUnitCapNativeRectangleIndex
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexFamilyTarget_holds
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexPrimitiveTarget_holds
