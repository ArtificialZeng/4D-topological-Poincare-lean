import SameTauModel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativePatchBoundaryIndex
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}




open ActualNativeQuotientTransition ActualTwistWholeBoundaryIndex ActualIntegerFramingObstruction

open unitInterval
/-- The literal original complex-frontier parameter lifted to the model rectangle. -/
def boundaryBase (b : Circle ≃ₜ frontier RectangleRadialExcision.rectangle) : C(Circle,rectangle) :=
  ⟨fun z=>⟨planeOf (b z).val,(planeOf_mem _).mpr
      (RectangleExcisionTakeover.rectangle_closed.closure_subset (frontier_subset_closure (b z).property))⟩,
    ((Complex.continuous_re.prodMk Complex.continuous_im).comp
      (continuous_subtype_val.comp b.continuous)).subtype_mk _⟩

def rectangleContraction (q0 : rectangle) (b : C(Circle,rectangle)) : C(I×Circle,rectangle) :=
  ⟨fun p=>⟨(1-(p.1:ℝ)) • (b p.2).val+(p.1:ℝ) • q0.val,by
      have hv : Convex ℝ rectangle := (convex_Icc (0:ℝ) 1 : Convex ℝ (Icc (0:ℝ) 1)).prod
        (convex_Icc (0:ℝ) 2 : Convex ℝ (Icc (0:ℝ) 2))
      exact hv (b p.2).property q0.property
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)⟩,
    ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (b.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const))).subtype_mk _⟩

@[simp] theorem rectangleContraction_zero (q0 : rectangle) (b : C(Circle,rectangle)) (z : Circle) :
    rectangleContraction q0 b (0,z)=b z := by
  apply Subtype.ext
  simp [rectangleContraction]

@[simp] theorem rectangleContraction_one (q0 : rectangle) (b : C(Circle,rectangle)) (z : Circle) :
    rectangleContraction q0 b (1,z)=q0 := by
  apply Subtype.ext
  simp [rectangleContraction]

/-- The moving transition applied to the fixed nonzero boundary-model loop. -/
def varyingLinearLoop (L : rectangle→(ℂ ≃L[ℝ]ℂ))
    (hc : Continuous (fun p : rectangle × ℂ => L p.1 p.2))
    (b : C(Circle,rectangle)) (c : C(Circle,Punctured)) : C(Circle,Punctured) :=
  ⟨fun z=>⟨L (b z) (c z).val,fun h=>(c z).property
    ((L (b z)).injective (h.trans (map_zero _).symm))⟩,
    (hc.comp (b.continuous.prodMk (continuous_subtype_val.comp c.continuous))).subtype_mk _⟩

/-- A genuine homotopy through invertible L along the rectangle contraction. -/
def rectangleTransitionHomotopy (L : rectangle→(ℂ ≃L[ℝ]ℂ))
    (hc : Continuous (fun p : rectangle × ℂ => L p.1 p.2))
    (q0 : rectangle) (b : C(Circle,rectangle)) (c : C(Circle,Punctured)) :
    (varyingLinearLoop L hc b c).Homotopy (linearLoop (L q0) c) where
  toFun p:=⟨L (rectangleContraction q0 b p) (c p.2).val,fun h=>(c p.2).property
    ((L (rectangleContraction q0 b p)).injective (h.trans (map_zero _).symm))⟩
  continuous_toFun:=(hc.comp ((rectangleContraction q0 b).continuous.prodMk
    (continuous_subtype_val.comp (c.continuous.comp continuous_snd)))).subtype_mk _
  map_zero_left:=by
    intro z
    apply Subtype.ext
    change L (rectangleContraction q0 b (0,z)) (c z).val=_
    rw [rectangleContraction_zero]
    rfl
  map_one_left:=by
    intro z
    apply Subtype.ext
    change L (rectangleContraction q0 b (1,z)) (c z).val=_
    rw [rectangleContraction_one]
    rfl

theorem varyingLinearLoop_winding (L : rectangle→(ℂ ≃L[ℝ]ℂ))
    (hc : Continuous (fun p : rectangle × ℂ => L p.1 p.2))
    (q0 : rectangle) (b : C(Circle,rectangle)) (c : C(Circle,Punctured)) :
    integerWinding (varyingLinearLoop L hc b c)=orientationSign (L q0)*integerWinding c :=
  (integerWinding_homotopy ⟨rectangleTransitionHomotopy L hc q0 b c⟩).trans
    (linearWindingNaturalityTarget_holds (L q0) c)
end Poincare4D.ActualNativePatchBoundaryIndex
