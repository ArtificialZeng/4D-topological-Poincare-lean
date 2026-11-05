import NullMeridianLabelLiteral

noncomputable section
set_option autoImplicit false
open Topology

namespace Poincare4D.ActualOriginalResidualGroupLabels
open WhiskeredWhitney
universe u v w

/-- Append the actual meridian to the left approach, use its mapped based
nullity, then compare with the caller's upper approach by source choice. -/
theorem actual_null_meridian_label : nullMeridianLabelTarget.{u,v,w} := by
  intro X Y V _ _ _ _ _ f g W aL aU b hL hU P hP pL pU q
  let e : f aL=f aU := hL.trans hU.symm
  let leftL := leftApproach W pL
  let leftU := leftApproach W (pL.trans P)
  let rightL := rightApproach W hL q
  let rightU := rightApproach W hU q
  have hAssoc : ((leftL.trans (P.map f.continuous)).cast rfl e).Homotopic
      (leftU.cast rfl e) := by
    simpa only [leftL,leftU,leftApproach,Path.map_trans] using
      (Path.Homotopic.trans_assoc W.left (pL.map f.continuous)
        (P.map f.continuous)).pathCast rfl e
  have hCollapse : ((leftL.trans (P.map f.continuous)).cast rfl e).Homotopic leftL := by
    rw [Path.cast_trans leftL (P.map f.continuous) rfl rfl e, Path.cast_rfl_rfl]
    exact ((Path.Homotopic.refl leftL).hcomp hP).trans (Path.Homotopic.trans_refl leftL)
  have hLeft : (leftU.cast rfl e).Homotopic leftL := hAssoc.symm.trans hCollapse
  have hRight : rightU.cast rfl e=rightL := rfl
  have hLoopEq : (leftU.cast rfl e).trans rightL.symm = leftU.trans rightU.symm := by
    calc
      _ = (leftU.cast rfl e).trans (rightU.symm.cast e rfl) := by
        rw [Path.cast_symm,hRight]
      _ = leftU.trans rightU.symm := (Path.cast_trans leftU rightU.symm rfl e rfl).symm
  have hLoop : (leftU.trans rightU.symm).Homotopic (leftL.trans rightL.symm) := by
    rw [←hLoopEq]
    exact hLeft.hcomp (Path.Homotopic.refl rightL.symm)
  have hSame : whiskeredIntersectionLabel W hU (pL.trans P) q =
      whiskeredIntersectionLabel W hL pL q :=
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hLoop)
  exact hSame.symm.trans (whiskered_label_source_choice W hU (pL.trans P) pU q q)

theorem actual_null_meridian_label_literal :
  ∀ (X : Type u) (Y : Type v) (V : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X,V)) (g : C(Y,V)) (W : SheetWhiskers f g)
    (aL aU : X) (b : Y) (hL : f aL=g b) (hU : f aU=g b) (P : Path aL aU),
    ((P.map f.continuous).cast rfl (hL.trans hU.symm)).Homotopic (Path.refl (f aL)) →
    ∀ (pL : Path W.leftAnchor aL) (pU : Path W.leftAnchor aU)
      (q : Path W.rightAnchor b),
      whiskeredIntersectionLabel W hL pL q = whiskeredIntersectionLabel W hU pU q :=
  nullMeridianLabel_contract_iff.mp actual_null_meridian_label

end Poincare4D.ActualOriginalResidualGroupLabels
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.actual_null_meridian_label
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.actual_null_meridian_label_literal
