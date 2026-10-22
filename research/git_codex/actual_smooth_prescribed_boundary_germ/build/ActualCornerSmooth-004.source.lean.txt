import SmoothPrescribedGermTarget
import RelativeSmoothApproximation
import GluingGerms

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

/-- Genuine smoothness upgrade for the original surviving coordinate derivative. -/
theorem firstCoordinateVelocity_smoothOn {p : X}
    (C : ActualCornerChart O T Q S a b p) (α : ℝ→X)
    (hα : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ α)
    {J : Set ℝ} (hJ : IsOpen J) (hsrc : ∀ t∈J,α t∈C.chart.source) :
    ContDiffOn ℝ ∞ (firstCoordinateVelocity O T Q S a b C α) J := by
  have ha : ContDiffOn ℝ ∞ (fun t : ℝ=>(C.chart (α t)).2) J := by
    intro t ht
    have hc := (C.smooth (α t) (hsrc t ht)).contMDiffAt
      (C.chart.open_source.mem_nhds (hsrc t ht))
    have hs : ContMDiffAt 𝓘(ℝ,E2×E2) 𝓘(ℝ,E2) ∞
        (fun x : E2×E2=>x.2) (C.chart (α t)) :=
      (ContinuousLinearMap.contMDiff (ContinuousLinearMap.snd ℝ E2 E2)).contMDiffAt
    exact ((hs.comp t (hc.comp t (hα t))).contDiffAt).contDiffWithinAt
  exact (ha.fderiv_of_isOpen hJ (by simp)).clm_apply contDiffOn_const

theorem secondCoordinateVelocity_smoothOn {p : X}
    (C : ActualCornerChart O T Q S a b p) (β : ℝ→X)
    (hβ : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ β)
    {J : Set ℝ} (hJ : IsOpen J) (hsrc : ∀ t∈J,β t∈C.chart.source) :
    ContDiffOn ℝ ∞ (secondCoordinateVelocity O T Q S a b C β) J := by
  have hb : ContDiffOn ℝ ∞ (fun t : ℝ=>(C.chart (β t)).1) J := by
    intro t ht
    have hc := (C.smooth (β t) (hsrc t ht)).contMDiffAt
      (C.chart.open_source.mem_nhds (hsrc t ht))
    have hs : ContMDiffAt 𝓘(ℝ,E2×E2) 𝓘(ℝ,E2) ∞
        (fun x : E2×E2=>x.1) (C.chart (β t)) :=
      (ContinuousLinearMap.contMDiff (ContinuousLinearMap.fst ℝ E2 E2)).contMDiffAt
    exact ((hs.comp t (hc.comp t (hβ t))).contDiffAt).contDiffWithinAt
  exact (hb.fderiv_of_isOpen hJ (by simp)).clm_apply contDiffOn_const

/-- Both quarter-turn coordinate columns are smooth on the whole ORIGINAL
2-variable corner square, not merely separately continuous on its two axes. -/
theorem coordinateNormalVector_smoothOn {p : X}
    (C : ActualCornerChart O T Q S a b p) (α β : ℝ→X)
    (hα : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ α) (hβ : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ β)
    {δ : ℝ} (f : (ℝ×ℝ)→X)
    (hf : PrescribedPatchData O T Q S a b C α β δ f) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z=>coordinateNormalVector O T Q S a b C α β z i) (openSquare δ) := by
  have ha : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ=>firstCoordinateVelocity O T Q S a b C α z.1) (openSquare δ) :=
    (firstCoordinateVelocity_smoothOn C α hα isOpen_Ioo
    (fun t ht=>(hf.curves_source t ht).1)).comp contDiffOn_fst
      (fun (z : ℝ×ℝ) hz=>hz.1)
  have hb : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ=>secondCoordinateVelocity O T Q S a b C β z.2) (openSquare δ) :=
    (secondCoordinateVelocity_smoothOn C β hβ isOpen_Ioo
    (fun t ht=>(hf.curves_source t ht).2)).comp contDiffOn_snd
      (fun (z : ℝ×ℝ) hz=>hz.2)
  by_cases hi : i=0
  · simp only [coordinateNormalVector,ite_eq_left hi]
    convert! ((MixedCornerFrame.quarterTurn.contDiff.comp_contDiffOn hb).prodMk
      (contDiffOn_const (c:=(0:E2)))) using 1
  · simp only [coordinateNormalVector,ite_eq_right hi]
    convert! ((contDiffOn_const (c:=(0:E2))).prodMk
      (MixedCornerFrame.quarterTurn.contDiff.comp_contDiffOn ha)) using 1

/-- Actual original native corner section, with zero junk off its real square. -/
def cornerSection {p : X} (C : ActualCornerChart O T Q S a b p) (α β : ℝ→X)
    {δ : ℝ} (f : (ℝ×ℝ)→X) (hf : PrescribedPatchData O T Q S a b C α β δ f)
    (i : Fin 2) (z : ℝ×ℝ) : TangentSpace JFour (f z) :=
  if hz : z∈openSquare δ then actualNormalVector O T Q S a b C α β f hf ⟨z,hz⟩ i else 0

@[simp] theorem cornerSection_value {p : X} (C : ActualCornerChart O T Q S a b p) (α β : ℝ→X)
    {δ : ℝ} (f : (ℝ×ℝ)→X) (hf : PrescribedPatchData O T Q S a b C α β δ f)
    (i : Fin 2) (z : ℝ×ℝ) (hz : z∈openSquare δ) :
    cornerSection C α β f hf i z=actualNormalVector O T Q S a b C α β f hf ⟨z,hz⟩ i :=
  dite_eq_left hz

/-- Smoothness through the actual inverse-chart tangent map, with genuine base
identification f(z)=chart.symm(chart(f(z))) on the SAME old square. -/
theorem cornerSection_smoothOn {p : X}
    (C : ActualCornerChart O T Q S a b p) (α β : ℝ→X)
    (hα : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ α) (hβ : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ β)
    {δ : ℝ} (f : (ℝ×ℝ)→X)
    (hf : PrescribedPatchData O T Q S a b C α β δ f) (i : Fin 2) :
    ContMDiffOn planeModel JFour.tangent ∞
      (fun z=>(⟨f z,cornerSection C α β f hf i z⟩ : TangentBundle JFour X)) (openSquare δ) := by
  intro z hz
  have ho : IsOpen (openSquare δ) := isOpen_Ioo.prod isOpen_Ioo
  have hs := hf.image_source z hz
  have hfs := (hf.smooth_open z hz).contMDiffAt (ho.mem_nhds hz)
  have hcs := (C.smooth _ hs).contMDiffAt (C.chart.open_source.mem_nhds hs)
  have hbase := hcs.comp z hfs
  have hv := ((coordinateNormalVector_smoothOn C α β hα hβ f hf i z hz).contDiffAt
    (ho.mem_nhds hz)).contMDiffAt
  let secMap : (ℝ×ℝ)→TangentBundle 𝓘(ℝ,E2×E2) (E2×E2) := fun w=>
    ⟨C.chart (f w),(NormedSpace.fromTangentSpace (C.chart (f w))).symm
      (coordinateNormalVector O T Q S a b C α β w i)⟩
  have hsecMap : ContMDiffAt planeModel (𝓘(ℝ,E2×E2)).tangent ∞ secMap z := by
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hbase,?_⟩
    convert! hv using 1
    funext w
    simp only [trivializationAt_model_space_apply]
    rfl
  have ht := (C.inverse_smooth _ (C.chart.map_source hs)).contMDiffAt
    (C.chart.open_target.mem_nhds (C.chart.map_source hs))
  have hmap := (ht.contMDiffAt_tangentMap (by simp)).comp z hsecMap
  apply (hmap.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [ho.mem_nhds hz] with w hw
  change (⟨f w,cornerSection C α β f hf i w⟩ : TangentBundle JFour X)=_
  rw [cornerSection_value C α β f hf i w hw]
  apply Bundle.TotalSpace.ext (C.chart.left_inv (hf.image_source w hw)).symm
  rfl
end Poincare4D.ActualSmoothPrescribedBoundaryGerm
