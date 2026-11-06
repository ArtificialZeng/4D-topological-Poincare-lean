import NativeWhitneyTwistWindingAtRoomTarget
import NativeWhitneyTwistCircleRatioCore
import NativeWhitneyTwistWindingExcisionCore

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric Bundle
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistWindingAtRoom
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistBaseline lowerTwistSheetVector)
open ActualNativeWhitneyLowerTwistFit
  (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitLinear lowerTwistFitCut)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase lowerFrontier)
open ActualNormalQuotientBundle (NormalTotal)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction
  (diskTrivialization diskTrivialization_baseSet diskTrivialization_linear)
open ActualIntegerFrequencyTwistPatch (multiPatch)
open ActualNativeWhitneyTwistCircleRatio
  (lowerTwistCircleFitTime nativeWhitneyTwistCircleRatioTarget_holds)
open ActualNativeWhitneyTwistWindingExcision
  (fittedRectangleInclusion fittedRectangleRatio nativeWhitneyTwistWindingExcisionTarget_holds)
open RectangleRadialExcision (rectangle)
open ClosedBoundaryTwistPatch (straightBaseline e1)
open ActualTwistWholeBoundaryIndex (planeOf)

private theorem actual_disk_read_smul {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {d : ℂ → X} {hd : ContMDiff IPlane JFour ∞ d}
    (B : SmoothNormalCoordinateData d hd complexLens)
    (z : complexLens) (w : TangentSpace JFour (d z)) (a : ℝ) :
    (diskTrivialization B ⟨z,Submodule.Quotient.mk (a • w)⟩).2 =
      a • (diskTrivialization B ⟨z,Submodule.Quotient.mk w⟩).2 := by
  let τ := diskTrivialization B
  have hτ : τ.baseSet = univ := diskTrivialization_baseSet B
  let _ : τ.IsLinear ℝ := diskTrivialization_linear B
  have hz : z ∈ τ.baseSet := by rw [hτ]; trivial
  let E := τ.linearEquivAt ℝ z hz
  have he (u : TangentSpace JFour (d z)) :
      E (Submodule.Quotient.mk u) = (τ ⟨z,Submodule.Quotient.mk u⟩).2 :=
    Trivialization.linearEquivAt_apply (R:=ℝ) τ z hz _
  change (τ ⟨z,Submodule.Quotient.mk (a • w)⟩).2 =
    a • (τ ⟨z,Submodule.Quotient.mk w⟩).2
  rw [← he (a • w),← he w]
  change E ((mfderiv IPlane JFour d z).range.mkQ (a • w)) =
    a • E ((mfderiv IPlane JFour d z).range.mkQ w)
  rw [map_smul,map_smul]

private theorem affine_baseline_bottom (δ u : ℝ) :
    lowerTwistFitAffine δ (straightBaseline (u,0)) =
      lowerTwistBaseline (1/2+δ*(u-1/2)) 0 := by
  simp [lowerTwistFitAffine,straightBaseline,lowerTwistBaseline]

private theorem fitted_sheet_vector (δ : ℝ) :
    (δ • lowerTwistFitLinear) e1 = δ • lowerTwistSheetVector := by
  change δ • lowerTwistFitLinear e1 = δ • lowerTwistSheetVector
  rfl

private theorem chart_sheet_smul {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (x : LowerTwistSource) (y : X) (a : ℝ) :
    tangentSpaceCast JFour (Ψ x) y
      (mfderiv LowerTwistModel JFour Ψ x ((a • lowerTwistFitLinear) e1)) =
      a • tangentSpaceCast JFour (Ψ x) y
        (mfderiv LowerTwistModel JFour Ψ x lowerTwistSheetVector) := by
  let M : LowerTwistSource →L[ℝ] TangentSpace JFour (Ψ x) :=
    mfderiv LowerTwistModel JFour Ψ x
  let T := (tangentSpaceCast JFour (Ψ x) y).toContinuousLinearMap
  change T (M ((a • lowerTwistFitLinear) e1)) = a • T (M lowerTwistSheetVector)
  rw [fitted_sheet_vector]
  exact (T.comp M).map_smul a lowerTwistSheetVector

theorem nativeWhitneyTwistWindingAtRoomTarget_holds : nativeWhitneyTwistWindingAtRoomTarget := by
  intro X ι _ _ _ _ S g R E i j D Ψ r δ V m sign G hr
  dsimp only
  intro B' hMatch hQ hNonzero hWhole b hb oldRead newRead zOld zNew
    hOldSrc hNewSrc hOldRead hNewRead hSides hIndex
  obtain ⟨newLoop,ell,hLoop,hEll,hEll0,hEll1,hUpper,hLower⟩ :=
    nativeWhitneyTwistCircleRatioTarget_holds X ι S g R E i j D Ψ r δ V m G hr B'
      hMatch hQ hNonzero
  refine ⟨newLoop,hLoop,?_⟩
  refine nativeWhitneyTwistWindingExcisionTarget_holds δ m sign G.fit.pos
    (G.fit.scale_le_room.trans hr) b hb oldRead newRead D.loop newLoop ell hIndex
    hEll0 hEll1 ?_ hSides hUpper hLower
  intro q hq hBottom
  let u : unitInterval := ⟨q.val.re,hq⟩
  obtain ⟨a,ha,hBase,hOldLift,hNewLift⟩ := hWhole (u : ℝ) u.property
  obtain ⟨a',ha',_hBase',hEllVal⟩ := hEll u
  have hA : a' = a := Subtype.ext (ha'.trans ha.symm)
  subst a'
  let p := lowerFrontier a
  let t := 1/2+δ*((u : ℝ)-1/2)
  let x := lowerTwistBaseline t 0
  let d := lowerTwistActualDisk D.β Ψ δ m
  let v (p : Frontier) : TangentSpace JFour (d (frontierBase p)) :=
    tangentSpaceCast JFour (D.β (frontierBase p)) (d (frontierBase p)) (D.lift p)
  have hModel : planeOf q.val = ((u : ℝ),0) := Prod.ext rfl hBottom
  have hOldModel : planeOf (fittedRectangleInclusion q).val = ((u : ℝ),0) := hModel
  have hOldBase : zOld (fittedRectangleInclusion q) = frontierBase p := by
    apply Subtype.ext
    rw [hOldSrc,hOldModel]
    exact hBase.symm
  have hNewBase : zNew q = frontierBase p := by
    apply Subtype.ext
    rw [hNewSrc,hModel]
    exact hBase.symm
  have hPatch : multiPatch m ((u : ℝ),0) = straightBaseline ((u : ℝ),0) :=
    (G.fit.cut_eq_patch ((u : ℝ),0) (by norm_num)).symm.trans (G.fit.cut_bottom u)
  have hxOld : lowerTwistFitAffine δ (straightBaseline (planeOf (fittedRectangleInclusion q).val)) = x := by
    rw [hOldModel]
    exact affine_baseline_bottom δ u
  have hxNew : lowerTwistFitAffine δ (multiPatch m (planeOf q.val)) = x := by
    rw [hModel,hPatch]
    exact affine_baseline_bottom δ u
  have hOldVector :
      tangentSpaceCast JFour (Ψ x) (D.β (frontierBase p))
        (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) e1)) =
        δ • D.lift p := by
    rw [chart_sheet_smul]
    apply congrArg (fun w : TangentSpace JFour (D.β (frontierBase p)) => δ • w)
    exact hOldLift.symm
  have hNewVector :
      tangentSpaceCast JFour (Ψ x) (d (frontierBase p))
        (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) e1)) =
        δ • v p := by
    rw [chart_sheet_smul]
    apply congrArg (fun w : TangentSpace JFour (d (frontierBase p)) => δ • w)
    exact hNewLift.symm
  have hOldVal : (oldRead (fittedRectangleInclusion q)).val =
      δ • (diskTrivialization D.B ⟨frontierBase p,Submodule.Quotient.mk (D.lift p)⟩).2 := by
    have h := hOldRead (fittedRectangleInclusion q)
    rw [hxOld,hOldBase,hOldVector] at h
    exact h.trans (actual_disk_read_smul D.B (frontierBase p) (D.lift p) δ)
  have hNewVal : (newRead q).val =
      δ • (diskTrivialization B' ⟨frontierBase p,Submodule.Quotient.mk (v p)⟩).2 := by
    have h := hNewRead q
    rw [hxNew,hNewBase,hNewVector] at h
    exact h.trans (actual_disk_read_smul B' (frontierBase p) (v p) δ)
  apply Subtype.ext
  change (newRead q).val / (oldRead (fittedRectangleInclusion q)).val = (ell u).val
  rw [hNewVal,hOldVal,hEllVal]
  simp only [Algebra.smul_def]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr G.fit.pos.ne')

end Poincare4D.ActualNativeWhitneyTwistWindingAtRoom
#print axioms Poincare4D.ActualNativeWhitneyTwistWindingAtRoom.nativeWhitneyTwistWindingAtRoomTarget_holds
