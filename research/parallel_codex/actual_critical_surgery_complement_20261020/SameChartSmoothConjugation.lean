import ActualComplementOpenRegions
import SplitCriticalComplementSmooth

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalSurgeryComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

theorem contDiff_splitCoordinates (hk : k ≤ n) : ContDiff ℝ ∞ (splitCoordinates hk) :=
  (negPartCLM hk).contDiff.prodMk (posPartCLM hk).contDiff

theorem contDiff_splitRecombine (hk : k ≤ n) : ContDiff ℝ ∞ (splitRecombine hk) :=
  recombine_pair_contDiff hk

theorem morseNorm_lt_complementRadius (D : MorseChart n k hk c I f) {y : MorseModel n}
    (hy : morseNorm n y^2 < (chartComplementRadius D)^2) :
    morseNorm n y < chartComplementRadius D := by
  have hn : 0 ≤ morseNorm n y := norm_nonneg _
  have hpos := chartComplementRadius_pos D
  nlinarith

theorem norm_lt_smoothRadius (D : MorseChart n k hk c I f) {y : MorseModel n}
    (hy : morseNorm n y^2 < (chartComplementRadius D)^2) : ‖y‖ < D.smoothRadius := by
  have hle : chartComplementRadius D ≤ D.smoothRadius :=
    (half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_right _ _)
  exact (supNorm_le_morseNorm y).trans_lt ((morseNorm_lt_complementRadius D hy).trans_le hle)

variable {A : Type*} {HA EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [TopologicalSpace HA] [TopologicalSpace A] [ChartedSpace HA A]
  {J : ModelWithCorners ℝ EA HA}

/-- Local smooth conjugation uses SAME actual chart and actual smooth-radius
bounds. This is an intermediate calculus lemma, not a global crossing oracle. -/
theorem sameChart_conjugate_smooth (D : MorseChart n k hk c I f)
    {S S' : Set (SplitModel hk)} (m : SplitModel hk → SplitModel hk)
    (hmaps : MapsTo m S S') (hm : ∀p ∈ S,ContDiffAt ℝ ∞ m p)
    (hS : ∀p ∈ S,‖p.1‖^2+‖p.2‖^2 < (chartComplementRadius D)^2)
    (hS' : ∀p ∈ S',‖p.1‖^2+‖p.2‖^2 < (chartComplementRadius D)^2)
    (j : A → X) (hj : ContMDiff J I ∞ j)
    (hregion : ∀x,j x ∈ D.χ.target ∧ splitCoordinates hk (D.χ.symm (j x)) ∈ S) :
    ContMDiff J I ∞ (fun x => D.χ (splitRecombine hk
      (m (splitCoordinates hk (D.χ.symm (j x)))))) := by
  have hchi : ContMDiff J 𝓘(ℝ,MorseModel n) ∞ (fun x => D.χ.symm (j x)) := by
    apply contMDiffOn_univ.mp
    apply D.symm_contMDiffOn.comp hj.contMDiffOn
    intro x _
    refine ⟨D.χ.symm (j x),?_,D.χ.right_inv (hregion x).1⟩
    rw [mem_ball,dist_zero_right]
    apply norm_lt_smoothRadius D
    rw [morseNorm_sq_eq_negPart_add_posPart hk]
    have hsx := hS (splitCoordinates hk (D.χ.symm (j x))) (hregion x).2
    simpa only [splitCoordinates] using hsx
  have hcoord : ContMDiff J 𝓘(ℝ,SplitModel hk) ∞
      (fun x => splitCoordinates hk (D.χ.symm (j x))) :=
    (contDiff_splitCoordinates hk).contMDiff.comp hchi
  have hmodel : ContMDiff J 𝓘(ℝ,MorseModel n) ∞
      (fun x => splitRecombine hk (m (splitCoordinates hk (D.χ.symm (j x))))) := by
    intro x
    exact (contDiff_splitRecombine hk).contMDiff.contMDiffAt.comp x
      ((hm _ (hregion x).2).contMDiffAt.comp x (hcoord x))
  apply contMDiffOn_univ.mp
  apply D.contMDiffOn.comp hmodel.contMDiffOn
  intro x _
  change splitRecombine hk (m (splitCoordinates hk (D.χ.symm (j x)))) ∈ ball 0 D.smoothRadius
  rw [mem_ball,dist_zero_right]
  apply norm_lt_smoothRadius D
  rw [morseNorm_splitRecombine_sq]
  exact hS' _ (hmaps (hregion x).2)

end Poincare4D.ActualCriticalSurgeryComplement
