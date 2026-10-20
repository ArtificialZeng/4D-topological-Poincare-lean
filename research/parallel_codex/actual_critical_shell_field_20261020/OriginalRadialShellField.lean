import SameChartRadialShellField
import ActualComplementDiffeomorph
import ActualComplementResidents
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalShellField
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ProperCobordism NativeComparisonTransport
open CountableMorseSupplier ActualSmoothMorseNormalProducts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c : ℝ}

/-- Genuine SAME-Dq open model shell, away from both split axes. -/
def modelShell (Dq : MorseChart 5 2 two_le_five c fiveModel g) : Set (MorseModel 5) :=
  {y | morseNorm 5 y^2 < (chartComplementRadius Dq)^2 ∧
    splitCoordinates two_le_five y ∈ splitRegular}

def actualShell (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    Set (CappedCylinder (U:Set P)) := Dq.χ '' modelShell Dq

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem isOpen_modelShell (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    IsOpen (modelShell Dq) := by
  have hC : Continuous (fun y : MorseModel 5 => morseNorm 5 y^2) := by
    simp_rw [morseNorm_sq_eq_negPart_add_posPart two_le_five]
    exact ((continuous_negPart two_le_five).norm.pow 2).add
      ((continuous_posPart two_le_five).norm.pow 2)
  exact (isOpen_lt hC continuous_const).inter
    (isOpen_splitRegular.preimage (continuous_splitCoordinates two_le_five))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem modelShell_subset_source (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    modelShell Dq ⊆ Dq.χ.source :=
  fun _ hy => Dq.closedBall_subset_source _ (norm_le_chartRadius_of_sq_lt Dq hy.1)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem isOpen_actualShell (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    IsOpen (actualShell Dq) :=
  (Dq.χ.isOpen_image_iff_of_subset_source (modelShell_subset_source Dq)).mpr
    (isOpen_modelShell Dq)

/-- Actual native tangent field, using the SAME original inverse chart and
native derivative of its original forward chart. Smoothness is claimed only
on its genuine open shell, never across the excluded axes. -/
def chartRadialField (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    (x : CappedCylinder (U:Set P)) : TangentSpace nativeModel x :=
  mfderiv 𝓘(ℝ,MorseModel 5) nativeModel Dq.χ (Dq.χ.symm x)
    (modelRadialField two_le_five (Dq.χ.symm x))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem chartRadialField_apply_chart (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {y : MorseModel 5} (hy : y ∈ modelShell Dq) :
    chartRadialField Dq (Dq.χ y) =
      mfderiv 𝓘(ℝ,MorseModel 5) nativeModel Dq.χ y (modelRadialField two_le_five y) := by
  unfold chartRadialField
  rw [Dq.χ.left_inv (modelShell_subset_source Dq hy)]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem native_contMDiffAt_chart (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {y : MorseModel 5} (hy : y ∈ modelShell Dq) :
    ContMDiffAt 𝓘(ℝ,MorseModel 5) nativeModel ∞ Dq.χ y := by
  have hχ := (fiveCoordinates.contMDiffOn_transContinuousLinearEquiv_right
    (I:=nativeModel)).mp Dq.contMDiffOn
  exact hχ.contMDiffAt (Metric.isOpen_ball.mem_nhds
    (by simpa only [Metric.mem_ball,dist_zero_right] using norm_lt_smoothRadius Dq hy.1))

/-- The pushed section is genuinely smooth as a native tangent-bundle map. -/
theorem contMDiffAt_chartRadialSection (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {y : MorseModel 5} (hy : y ∈ modelShell Dq) :
    ContMDiffAt 𝓘(ℝ,MorseModel 5) nativeModel.tangent ∞
      (fun z => (⟨Dq.χ z,chartRadialField Dq (Dq.χ z)⟩ : TangentBundle nativeModel _)) y := by
  let v : MorseModel 5 → ModelProd (MorseModel 5) (MorseModel 5) :=
    fun z => (z,modelRadialField two_le_five z)
  have hPair : ContMDiffAt 𝓘(ℝ,MorseModel 5) 𝓘(ℝ,MorseModel 5).tangent ∞ v y := by
    unfold v ModelProd
    rw [←chartedSpaceSelf_prod]
    exact contMDiffAt_id.prodMk (contDiffAt_modelRadialField two_le_five hy.2).contMDiffAt
  have hS := (contMDiff_tangentBundleModelSpaceHomeomorph_symm
    (I:=𝓘(ℝ,MorseModel 5)) (n:=∞)).contMDiffAt.comp y hPair
  have hT := (native_contMDiffAt_chart Dq hy).contMDiffAt_tangentMap (m:=∞)
    (X:= (⟨y,modelRadialField two_le_five y⟩ : TangentBundle 𝓘(ℝ,MorseModel 5) _)) (by simp)
  refine (hT.comp y hS).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_modelShell Dq).mem_nhds hy] with z hz
  change (⟨Dq.χ z,chartRadialField Dq (Dq.χ z)⟩ : TangentBundle nativeModel _) =
    ⟨Dq.χ z,mfderiv 𝓘(ℝ,MorseModel 5) nativeModel Dq.χ z (modelRadialField two_le_five z)⟩
  rw [chartRadialField_apply_chart Dq hz]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Original g, original q chart, genuine chart chain rule. -/
theorem original_dg_chartRadialField (D₀ : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {y : MorseModel 5} (hy : y ∈ modelShell Dq) :
    (mfderiv nativeModel 𝓘(ℝ,ℝ) g (Dq.χ y)
      (chartRadialField Dq (Dq.χ y)) : ℝ) = 1 := by
  rw [chartRadialField_apply_chart Dq hy]
  have hcomp := mfderiv_comp y ((D₀.smooth _).mdifferentiableAt (by simp))
    ((native_contMDiffAt_chart Dq hy).mdifferentiableAt (by simp))
  have hnf : (g ∘ Dq.χ) =ᶠ[𝓝 y] morseNormalForm two_le_five c := by
    filter_upwards [(isOpen_modelShell Dq).mem_nhds hy] with z hz
    exact Dq.normalForm_on z (norm_le_chartRadius_of_sq_lt Dq hz.1)
  have h1 : mfderiv 𝓘(ℝ,MorseModel 5) 𝓘(ℝ,ℝ) (g ∘ Dq.χ) y =
      fderiv ℝ (g ∘ Dq.χ) y := mfderiv_eq_fderiv
  have heval := DFunLike.congr_fun
    ((hcomp.symm.trans h1).trans hnf.fderiv_eq) (modelRadialField two_le_five y)
  exact heval.trans (fderiv_morseNormalForm_modelRadialField two_le_five c hy.2)

end Poincare4D.ActualCriticalShellField
