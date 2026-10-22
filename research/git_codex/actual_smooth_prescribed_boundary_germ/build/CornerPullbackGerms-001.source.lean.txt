import AnchorSupportGerms

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec


open ActualZeroFramingNextSpec

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}

theorem native_cast_germ_smoothAt (f g : ℂ→X) (v : ∀ z,TangentSpace JFour (f z))
    (z : ℂ) (he : g =ᶠ[𝓝 z] f)
    (hv : ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨f y,v y⟩ : TangentBundle JFour X)) z) :
    ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨g y,tangentSpaceCast JFour (f y) (g y) (v y)⟩ : TangentBundle JFour X)) z := by
  apply hv.congr_of_eventuallyEq
  filter_upwards [he] with y hy
  apply Bundle.TotalSpace.ext hy
  rfl

def zeroSourceField (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (d : ℂ→X)
    (z : ℂ) : TangentSpace JFour (d z) :=
  tangentSpaceCast JFour (E.edges.F.C₀.map (sourceCornerHomeoZero.symm (planeCoordinates z))) (d z)
    (originalZeroField E (sourceCornerHomeoZero.symm (planeCoordinates z)))

def oneSourceField (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (d : ℂ→X)
    (z : ℂ) : TangentSpace JFour (d z) :=
  tangentSpaceCast JFour (E.edges.F.C₁.map (sourceCornerHomeoOne.symm (planeCoordinates z))) (d z)
    (originalOneField E (sourceCornerHomeoOne.symm (planeCoordinates z)))

theorem old_zero_source_germ (z : ℂ) (hK : planeCoordinates z∈interior B.K)
    (hP : planeCoordinates z∈zeroPatch E.edges.F.width) :
    B.beta =ᶠ[𝓝 z] (fun y=>E.edges.F.C₀.map (sourceCornerHomeoZero.symm (planeCoordinates y))) := by
  have hko := planeCoordinates.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hK)
  have hpo := planeCoordinates.continuous.continuousAt.preimage_mem_nhds
    ((corner_patches_open E.edges.F.width_small).1.mem_nhds hP)
  filter_upwards [hko,hpo] with y hyK hyP
  have hh := B.eq_open hyK
  change B.beta (planeCoordinates.symm (planeCoordinates y))=W.collar.map (planeCoordinates y) at hh
  simpa only [planeCoordinates.symm_apply_apply,Function.comp_apply] using hh.trans (W.zero hyP)

theorem zeroSourceField_smoothAt
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V) (z : ℂ)
    (hz : z∈ActualWholeWhitneyBoundarySection.complexLens)
    (hK : planeCoordinates z∈interior B.K) (hP : planeCoordinates z∈zeroPatch E.edges.F.width) :
    ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨B'.beta y,zeroSourceField E B'.beta y⟩ : TangentBundle JFour X)) z := by
  have hδ : E.edges.F.width/16≤(1/8:ℝ) := by linarith [E.edges.F.width_small]
  have him : planeCoordinates z∈sourceCornerHomeoZero '' openSquare (E.edges.F.width/16) := by
    obtain ⟨q,hq,hqz⟩ := hP
    exact ⟨q,hq,(sourceCornerHomeoZero_eq hδ hq).trans hqz⟩
  have hsq : sourceCornerHomeoZero.symm (planeCoordinates z)∈openSquare (E.edges.F.width/16) := by
    obtain ⟨q,hq,hqz⟩ := him
    simpa only [←hqz,sourceCornerHomeoZero.symm_apply_apply] using hq
  have hrad : E.edges.F.width/16≤E.edges.F.C₀.radius := by
    linarith [E.edges.F.width_zero,E.edges.F.C₀.width_le_radius,E.edges.F.C₀.width_pos]
  have hsq' : sourceCornerHomeoZero.symm (planeCoordinates z)∈openSquare E.edges.F.C₀.radius := by
    constructor <;> constructor <;> linarith [hsq.1.1,hsq.1.2,hsq.2.1,hsq.2.2]
  have hi := ((zero_source_smooth hδ).2.contDiffAt
    ((sourceCornerHomeoZero.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds him)).comp z
      planeCoordinates.contDiff.contDiffAt
  have hv := ((originalZeroField_smooth E).contMDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsq')).comp z hi.contMDiffAt
  apply native_cast_germ_smoothAt _ B'.beta _ z ?_ hv
  apply (G.outside_germ z hz ?_).trans (old_zero_source_germ z hK hP)
  intro hm
  have hh := patchInterior_horizontal G z hm
  have hp := zero_patch_bound hP
  linarith [(abs_lt.mp hp).2,E.edges.F.width_pos]

theorem old_one_source_germ (z : ℂ) (hK : planeCoordinates z∈interior B.K)
    (hP : planeCoordinates z∈onePatch E.edges.F.width) :
    B.beta =ᶠ[𝓝 z] (fun y=>E.edges.F.C₁.map (sourceCornerHomeoOne.symm (planeCoordinates y))) := by
  have hko := planeCoordinates.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hK)
  have hpo := planeCoordinates.continuous.continuousAt.preimage_mem_nhds
    ((corner_patches_open E.edges.F.width_small).2.mem_nhds hP)
  filter_upwards [hko,hpo] with y hyK hyP
  have hh := B.eq_open hyK
  change B.beta (planeCoordinates.symm (planeCoordinates y))=W.collar.map (planeCoordinates y) at hh
  simpa only [planeCoordinates.symm_apply_apply,Function.comp_apply] using hh.trans (W.one hyP)

theorem oneSourceField_smoothAt
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V) (z : ℂ)
    (hz : z∈ActualWholeWhitneyBoundarySection.complexLens)
    (hK : planeCoordinates z∈interior B.K) (hP : planeCoordinates z∈onePatch E.edges.F.width) :
    ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨B'.beta y,oneSourceField E B'.beta y⟩ : TangentBundle JFour X)) z := by
  have hδ : E.edges.F.width/16≤(1/8:ℝ) := by linarith [E.edges.F.width_small]
  have him : planeCoordinates z∈sourceCornerHomeoOne '' openSquare (E.edges.F.width/16) := by
    obtain ⟨q,hq,hqz⟩ := hP
    exact ⟨q,hq,(sourceCornerHomeoOne_eq hδ hq).trans hqz⟩
  have hsq : sourceCornerHomeoOne.symm (planeCoordinates z)∈openSquare (E.edges.F.width/16) := by
    obtain ⟨q,hq,hqz⟩ := him
    simpa only [←hqz,sourceCornerHomeoOne.symm_apply_apply] using hq
  have hrad : E.edges.F.width/16≤E.edges.F.C₁.radius := by
    linarith [E.edges.F.width_one,E.edges.F.C₁.width_le_radius,E.edges.F.C₁.width_pos]
  have hsq' : sourceCornerHomeoOne.symm (planeCoordinates z)∈openSquare E.edges.F.C₁.radius := by
    constructor <;> constructor <;> linarith [hsq.1.1,hsq.1.2,hsq.2.1,hsq.2.2]
  have hi := ((one_source_smooth hδ).2.contDiffAt
    ((sourceCornerHomeoOne.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds him)).comp z
      planeCoordinates.contDiff.contDiffAt
  have hv := ((originalOneField_smooth E).contMDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsq')).comp z hi.contMDiffAt
  apply native_cast_germ_smoothAt _ B'.beta _ z ?_ hv
  apply (G.outside_germ z hz ?_).trans (old_one_source_germ z hK hP)
  intro hm
  have hh := patchInterior_horizontal G z hm
  have hp := one_patch_bound hP
  linarith [(abs_lt.mp hp).2,E.edges.F.width_pos]
end Poincare4D.ActualSmoothPrescribedBoundaryGerm
