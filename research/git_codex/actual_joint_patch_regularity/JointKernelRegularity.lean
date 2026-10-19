import ActualJointPatch
import NativeInteriorRegularity
import TopCorrectionRegularity

/-! Regularity of the ORIGINAL finite three-stratum patch on its actual compact
kernels.  The finite sum, original charts and all same-value critical points are
kept. No global regularity of the patch or disjointness certificate is assumed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointPatchRegularity

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch ActualInteriorMorseCorrection ActualInteriorModelOnCore
open ActualInteriorCorrectionRegularity ActualCappedLocalCorrection ActualCappedCorrectionRegularity
open ActualEndRoundingPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- Every actual individual compact kernel is regular at the common moving
narrow band. The interior argument uses the original family-model germ; the
two end arguments use their actual native-Icc regularity producers. -/
theorem jointFunction_noncritical_on_kernel (A : JointRoundings F c η)
    (i : Index F c) (x : CappedCylinder (U : Set P)) (hx : x ∈ kernel A i)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hband : |jointFunction A (x, s) - c + (A.b / 4) * (1 - 2 * s)| ≤ 2 * (A.b / 200)) :
    ¬ IsCriticalPointAt ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1))
      (fun z => jointFunction A (z, s)) x := by
  have hold : x ∈ range (oldMap F c i) := kernel_subset_oldMap A i hx
  have hselected : jointFunction A (x, s) = g x + correction A i (x, s) :=
    (jointFunction_eventually_selected_on_oldMap A i x hold).self_of_nhds s
  change mfderiv ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
    (fun z => jointFunction A (z, s)) x ≠ 0
  rw [jointFunction_mfderiv_on_oldMap A i x hold s]
  rcases i with p | (p | p)
  · change x ∈ correctionBall (D := A.DI p) (q := A.qI p) at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hycore : morseNorm 5 y < (A.qI p).R₂ := hy.trans_lt (A.qI p).R₁_R₂
    obtain ⟨heps, _, _, _, htau⟩ := A.ratiosI p
    have hlocal := congrFun (function_add_interiorCorrection_eq (D := A.DI p) (q := A.qI p) s)
      ((A.DI p).χ y)
    rw [original_family_on_core (D := A.DI p) (q := A.qI p) s hycore] at hlocal
    have hshift : (A.qI p).ε * (1 - 2 * s) = (A.b / 4) * (1 - 2 * s) := by rw [heps]
    have hvalue : jointFunction A ((A.DI p).χ y, s) - c + (A.b / 4) * (1 - 2 * s) =
        modelSublevelFamily (F.interior.hk p.val) (g p.val.val)
          (A.qI p).ε (A.qI p).r (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁ s y := by
      rw [hselected]
      change g ((A.DI p).χ y) + interiorCorrection (D := A.DI p) (q := A.qI p)
        ((A.DI p).χ y, s) - c + (A.b / 4) * (1 - 2 * s) = _
      rw [hlocal]
      linarith [p.property]
    have hmodel : |modelSublevelFamily (F.interior.hk p.val) (g p.val.val)
        (A.qI p).ε (A.qI p).r (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁ s y| ≤
        2 * (A.qI p).τ := by
      rw [hvalue] at hband
      simpa only [htau] using hband
    exact actual_interior_corrected_noncritical A p hycore s hs hmodel
  · have hpos : 0 ≤ (A.qB p).R₁ := (A.qB p).R₀_nonneg.trans (A.qB p).R₀_R₁.le
    have hrad := (A.qB p).R₁_R₂.trans (A.boundB p).1
    have htime : (A.qB p).R₁ ^ 2 < (F.bottom.e p.val : ℝ) := by
      nlinarith [(A.qB p).R₁_R₂, (A.boundB p).2.1]
    have hcore := bottomKernel_subset_core U (F.bottom.D p.val) (F.bottom.e p.val)
      (A.qB p).R₁ hpos hrad htime hx
    exact bottom_corrected_noncritical U F.bottom p.val _ _ _ _ _ s
      (A.qB p).δ_pos (A.qB p).transition hs x hcore
  · have hpos : 0 ≤ (A.qT p).R₁ := (A.qT p).R₀_nonneg.trans (A.qT p).R₀_R₁.le
    have hrad := (A.qT p).R₁_R₂.trans (A.boundT p).1
    have htime : (A.qT p).R₁ ^ 2 < (F.top.e p.val : ℝ) := by
      nlinarith [(A.qT p).R₁_R₂, (A.boundT p).2.1]
    have hcore := topKernel_subset_core U (F.top.D p.val) (F.top.e p.val)
      (A.qT p).R₁ hpos hrad htime hx
    exact top_corrected_noncritical U F.top p.val _ _ _ _ _ s
      (A.qT p).δ_pos (A.qT p).transition hs x hcore

/-- On the union of all actual compact kernels, the same original joint
function is regular on the common moving band, including empty strata. -/
theorem jointFunction_noncritical_on_allKernels (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) (hx : x ∈ allKernels A)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hband : |jointFunction A (x, s) - c + (A.b / 4) * (1 - 2 * s)| ≤ 2 * (A.b / 200)) :
    ¬ IsCriticalPointAt ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1))
      (fun z => jointFunction A (z, s)) x := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact jointFunction_noncritical_on_kernel A i x hi s hs hband

end Poincare4D.ActualJointPatchRegularity

#print axioms Poincare4D.ActualJointPatchRegularity.jointFunction_noncritical_on_kernel
#print axioms Poincare4D.ActualJointPatchRegularity.jointFunction_noncritical_on_allKernels
