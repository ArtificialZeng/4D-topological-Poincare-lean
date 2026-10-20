import SplitRadialShellField

noncomputable section
set_option autoImplicit false
open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalShellField
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualCriticalSurgeryComplement

variable {n k : ℕ} (hk : k ≤ n)

def modelRadialField (y : MorseModel n) : MorseModel n :=
  splitRecombine hk (radialField (splitCoordinates hk y))

theorem hasFDerivAt_splitCoordinates (y : MorseModel n) :
    HasFDerivAt (splitCoordinates hk) ((negPartCLM hk).prod (posPartCLM hk)) y :=
  (negPartCLM hk).hasFDerivAt.prodMk (posPartCLM hk).hasFDerivAt

theorem fderiv_splitCoordinates_apply (y z : MorseModel n) :
    fderiv ℝ (splitCoordinates hk) y z = splitCoordinates hk z := by
  rw [(hasFDerivAt_splitCoordinates hk y).fderiv]
  rfl

theorem contDiffAt_modelRadialField {y : MorseModel n}
    (hy : splitCoordinates hk y ∈ splitRegular) :
    ContDiffAt ℝ ∞ (modelRadialField hk) y :=
  (contDiff_splitRecombine hk).contDiffAt.comp y
    ((contDiffAt_radialField hy).comp y (contDiff_splitCoordinates hk).contDiffAt)

theorem morseNormalForm_eq_splitHeight (c : ℝ) :
    morseNormalForm hk c = splitHeight c ∘ splitCoordinates hk := by
  funext y
  rw [morseNormalForm_split]
  simp only [Function.comp_apply,splitHeight,splitCoordinates]
  ring

theorem fderiv_morseNormalForm_modelRadialField (c : ℝ) {y : MorseModel n}
    (hy : splitCoordinates hk y ∈ splitRegular) :
    fderiv ℝ (morseNormalForm hk c) y (modelRadialField hk y) = 1 := by
  rw [morseNormalForm_eq_splitHeight hk c,
    fderiv_comp y (hasFDerivAt_splitHeight c _).differentiableAt
      (hasFDerivAt_splitCoordinates hk y).differentiableAt,
    ContinuousLinearMap.comp_apply,fderiv_splitCoordinates_apply]
  simp only [modelRadialField,splitCoordinates_recombine]
  exact fderiv_splitHeight_radialField c hy

theorem fderiv_morseNorm_sq_modelRadialField {y : MorseModel n}
    (hy : splitCoordinates hk y ∈ splitRegular) :
    fderiv ℝ (fun z => morseNorm n z^2) y (modelRadialField hk y) = 0 := by
  have h : (fun z => morseNorm n z^2) = splitTotal ∘ splitCoordinates hk := by
    funext z
    exact morseNorm_sq_eq_negPart_add_posPart hk z
  rw [h,fderiv_comp y (hasFDerivAt_splitTotal _).differentiableAt
      (hasFDerivAt_splitCoordinates hk y).differentiableAt,
    ContinuousLinearMap.comp_apply,fderiv_splitCoordinates_apply]
  simp only [modelRadialField,splitCoordinates_recombine]
  exact fderiv_splitTotal_radialField hy

end Poincare4D.ActualCriticalShellField
