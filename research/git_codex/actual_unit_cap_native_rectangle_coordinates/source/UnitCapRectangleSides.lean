import UnitCapRectangleTarget
import UnitComplementCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualUnitCapNativeBottomCoordinates ActualGlobalBoundaryTwistInsertion
open ActualIntegerFrequencyQuotient ActualIntegerFrequencyTwistPatch

lemma side_model_germ (m : ℤ) (q : Rect) (hs : threeSides q) :
    multiPatch m=ᶠ[𝓝 q.val] multiPatch 0 := by
  let W : Set ActualUnitCapNativeBottomCoordinates.Plane := {x | x.1<1/4 ∨ 3/4<x.1 ∨ 1<x.2}
  have hW : IsOpen W := (isOpen_lt continuous_fst continuous_const).union
    ((isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_const continuous_snd))
  have hq : q.val∈W := by
    rcases hs with hs|hs|hs
    · left;rw [hs];norm_num
    · right;left;rw [hs];norm_num
    · right;right;rw [hs];norm_num
  have hm : multiPatch m=ᶠ[𝓝 q.val] ClosedBoundaryTwistPatch.straightBaseline :=
    Filter.eventuallyEq_of_mem (hW.mem_nhds hq) (fun x hx=>multi_fixed_germs m hx)
  have hz : multiPatch 0=ᶠ[𝓝 q.val] ClosedBoundaryTwistPatch.straightBaseline :=
    Filter.eventuallyEq_of_mem (hW.mem_nhds hq) (fun x hx=>multi_fixed_germs 0 hx)
  exact hm.trans hz.symm

/-- EVERY-vector operator equality, via real model fixed germs and true
fderiv equality, not just the e1 reading. -/
lemma side_model_reading (m : ℤ) (q : Rect) (hs : threeSides q) :
    multiReading m q.val=multiReading 0 q.val := by
  have hD : fderiv ℝ (multiPatch m) q.val=fderiv ℝ (multiPatch 0) q.val :=
    (side_model_germ m q hs).fderiv_eq
  have hu : uColumn m q.val=uColumn 0 q.val :=
    congrArg (fun D : ActualUnitCapNativeBottomCoordinates.Plane →L[ℝ] ActualUnitCapNativeBottomCoordinates.Four=>D (1,0)) hD
  have hv : vColumn m q.val=vColumn 0 q.val :=
    congrArg (fun D : ActualUnitCapNativeBottomCoordinates.Plane →L[ℝ] ActualUnitCapNativeBottomCoordinates.Four=>D (0,1)) hD
  have ha : aCoeff m q.val=aCoeff 0 q.val := congrArg (fun v : ActualUnitCapNativeBottomCoordinates.Four=>v 1) hv
  have hb : bCoeff m q.val=bCoeff 0 q.val := congrArg (fun v : ActualUnitCapNativeBottomCoordinates.Four=>v 2) hv
  have hd : dCoeff m q.val=dCoeff 0 q.val := congrArg (fun v : ActualUnitCapNativeBottomCoordinates.Four=>v 3) hv
  simp only [multiReading,normalReflect,shear,lengthV,ha,hb,hd,hu]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma side_outside (L : UnitCapIntegerInsertionData E m caller) (q : Rect) (hs : threeSides q) :
    rectSource L q∉L.sourceChart '' ActualUnitSourceComplementRetraction.patchInterior := by
  rintro ⟨x,hx,hval⟩
  have hxR : x∈ClosedBoundaryTwistPatch.rectangle := ActualUnitSourceComplementRetraction.patch_in_rectangle hx
  have he : x=q.val := L.sourceChart.injOn (L.V_source (L.rectangle_in hxR))
    (L.V_source (L.rectangle_in q.property)) (hval.trans (L.source_formula q.val).symm)
  have hq : q.val∈ActualUnitSourceComplementRetraction.patchInterior := he ▸ hx
  rcases hs with hs|hs|hs
  · linarith [hq.1]
  · linarith [hq.2.1]
  · linarith [hq.2.2.2]

lemma side_outside_compact (L : UnitCapIntegerInsertionData E m caller) (q : Rect) (hs : threeSides q) :
    rectSource L q∉L.sourceChart '' sourceSupport L.eta := by
  rintro ⟨x,hx,hval⟩
  have he : x=q.val := L.sourceChart.injOn (L.V_source (L.support_in hx))
    (L.V_source (L.rectangle_in q.property)) (hval.trans (L.source_formula q.val).symm)
  have hq : q.val∈sourceSupport L.eta := he ▸ hx
  rcases hs with hs|hs|hs
  · linarith [hq.1.1]
  · linarith [hq.1.2]
  · linarith [hq.2.2]

lemma side_germ (L : UnitCapIntegerInsertionData E m caller) (q : Rect) (hs : threeSides q) :
    L.capNew=ᶠ[𝓝 (rectSource L q)] cap := L.outside_germ _ (side_outside_compact L q hs)

lemma side_value (L : UnitCapIntegerInsertionData E m caller) (q : Rect) (hs : threeSides q) :
    L.capNew (rectSource L q)=cap (rectSource L q) := (side_germ L q hs).eq_of_nhds
end Poincare4D.ActualUnitCapNativeRectangleCoordinates
#print axioms Poincare4D.ActualUnitCapNativeRectangleCoordinates.side_model_reading
#print axioms Poincare4D.ActualUnitCapNativeRectangleCoordinates.side_germ
