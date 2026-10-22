import RelativeMatrixCorrection
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeNormalCoordinates
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



/-- Actual native tangent-bundle smoothness of fibrewise linear combinations.
The proof uses genuine tangent trivializations and their fibrewise linearity. -/
theorem native_combination_smoothAt (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (v w : ∀ z,TangentSpace JFour (d z)) (a c : ℂ→ℝ) (z : ℂ)
    (hv : ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨d y,v y⟩ : TangentBundle JFour X)) z)
    (hw : ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨d y,w y⟩ : TangentBundle JFour X)) z)
    (ha : ContMDiffAt IPlane 𝓘(ℝ,ℝ) ∞ a z)
    (hc : ContMDiffAt IPlane 𝓘(ℝ,ℝ) ∞ c z) :
    ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨d y,a y • v y+c y • w y⟩ : TangentBundle JFour X)) z := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour) (d z)
  have he : d z∈e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hv' := (e.contMDiffAt_iff (e.mem_source.mpr he)).mp hv
  have hw' := (e.contMDiffAt_iff (e.mem_source.mpr he)).mp hw
  apply (e.contMDiffAt_iff (e.mem_source.mpr he)).mpr
  refine ⟨hd.contMDiffAt,?_⟩
  apply ((ha.smul hv'.2).add (hc.smul hw'.2)).congr_of_eventuallyEq
  filter_upwards [hd.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
  exact ((e.linear ℝ hy).map_add _ _).trans
    (congrArg₂ (· + ·) ((e.linear ℝ hy).map_smul (a y) (v y))
      ((e.linear ℝ hy).map_smul (c y) (w y)))

variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S0 : Set ℂ}

/-- Genuine ambient lifts for a changed normal-coordinate basis, not an
arbitrary new quotient field. Coefficients are the inverse REAL matrix. -/
def correctedNativeFrame (C : SmoothNormalCoordinateData d hd S0)
    (M : ℂ→NormalMatrix) (i : Fin 2) (z : ℂ) : TangentSpace JFour (d z) :=
  (ContinuousLinearMap.inverse (M z) (Complex.basisOneI i)).re • C.frame 0 z+
  (ContinuousLinearMap.inverse (M z) (Complex.basisOneI i)).im • C.frame 1 z

theorem correctedNativeFrame_smooth (C : SmoothNormalCoordinateData d hd S0)
    (M : ℂ→NormalMatrix) (W : Set ℂ) (hW : IsOpen W)
    (hInv : ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞
      (fun z=>ContinuousLinearMap.inverse (M z)) W) :
    ∀ i,ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,correctedNativeFrame C M i z⟩ : TangentBundle JFour X))
      ((C.room.omega:Set ℂ)∩W) := by
  intro i z hz
  have hcol : ContMDiffAt IPlane IPlane ∞
      (fun y=>ContinuousLinearMap.inverse (M y) (Complex.basisOneI i)) z :=
    (hInv.contMDiffAt (hW.mem_nhds hz.2)).clm_apply contMDiffAt_const
  apply (native_combination_smoothAt d hd (C.frame 0) (C.frame 1) _ _ z
    ((C.frame_smooth 0).contMDiffAt (C.room.omega.isOpen.mem_nhds hz.1))
    ((C.frame_smooth 1).contMDiffAt (C.room.omega.isOpen.mem_nhds hz.1))
    (Complex.reCLM.contMDiff.contMDiffAt.comp_of_eq hcol rfl)
    (Complex.imCLM.contMDiff.contMDiffAt.comp_of_eq hcol rfl)).contMDiffWithinAt

end Poincare4D.ActualRelativeNormalCoordinates
