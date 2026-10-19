import OriginalEndKernels
import FinitePatchLocality

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCappedLocalCorrection
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseSlabCrossing ProperCobordism ProperJointHandles
open CappedEndRounding EndLocalRounding ActualEndRoundingPatch FiniteJointCorrectionPatch

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {g : CappedCylinder (U : Set P) → ℝ} {f₀ : P → ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U : Set P))}

/-- Zero extension of the actual original bottom profile. Its baseline shift
is exactly the outside value of the already proved physical family. -/
def bottomCorrection (B : BottomFamily U g f₀ a b N)
    (p : {x | f₀ x∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x})
    (ε r δ R₀ R₁ : ℝ) (w : CappedCylinder (U : Set P) × ℝ) : ℝ :=
  if w.1 ∈ bottomBoxCore U (B.D p) (B.e p) then
    bottomEndFamily U (B.D p) ε r δ R₀ R₁ w.2 w.1 -
      (g w.1 - f₀ p.val + ε * (1 - 2*w.2))
  else 0

theorem bottomCorrection_on_core (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (z : CappedCylinder (U : Set P))
    (hz : z ∈ bottomBoxCore U (B.D p) (B.e p)) (s : ℝ) :
    bottomCorrection U B p ε r δ R₀ R₁ (z,s) =
      bottomEndFamily U (B.D p) ε r δ R₀ R₁ s z -
        (g z - f₀ p.val + ε * (1-2*s)) := by
  simp only [bottomCorrection, hz, ite_eq_left]

/-- Outside the actual original parameter-kernel image, the correction
vanishes uniformly for every real parameter. -/
theorem bottomCorrection_off_kernel (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (hR : R₀ < R₁) (hR₀ : 0 ≤ R₀)
    (z : CappedCylinder (U : Set P)) (hz : z ∉ bottomKernel U (B.D p) (B.e p) R₁)
    (s : ℝ) : bottomCorrection U B p ε r δ R₀ R₁ (z,s) = 0 := by
  by_cases hc : z ∈ bottomBoxCore U (B.D p) (B.e p)
  · rw [bottomCorrection_on_core U B p ε r δ R₀ R₁ z hc s]
    obtain ⟨q,rfl⟩ := bottomBoxCore_subset_original_box U (B.D p) (B.e p) (B.positive p) hc
    have hq : q ∉ parameterKernel (B.D p) (B.e p) R₁ := fun h => hz ⟨q,h,rfl⟩
    have hout : R₁^2 ≤ morseNorm 4 (modelHandleMap (B.hk p)
        (handleHeight (B.D p)) (handleRadius (B.D p)) q.1)^2 +
          (B.e p : ℝ) * (q.2 : ℝ) := le_of_lt (lt_of_not_ge hq)
    rw [bottom_native_box_value, boxFamily_outside (B.D p) (B.e p) ε r δ R₀ R₁ s hR hR₀ q hout,
      B.value]
    exact sub_self _
  · simp [bottomCorrection, hc]

theorem bottomCorrection_one (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (z : CappedCylinder (U : Set P)) :
    bottomCorrection U B p ε r δ R₀ R₁ (z,1) = 0 := by
  by_cases hc : z ∈ bottomBoxCore U (B.D p) (B.e p)
  · rw [bottomCorrection_on_core U B p ε r δ R₀ R₁ z hc 1]
    obtain ⟨q,rfl⟩ := bottomBoxCore_subset_original_box U (B.D p) (B.e p) (B.positive p) hc
    rw [bottom_native_box_one]
    ring
  · simp [bottomCorrection, hc]

theorem bottomCorrection_joint_smoothOn (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ : ℝ)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiffOn (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (bottomCorrection U B p ε r δ R₀ R₁)
      (bottomBoxCore U (B.D p) (B.e p) ×ˢ univ) := by
  have hsub : bottomBoxCore U (B.D p) (B.e p) ⊆ bottomNeighborhood U (B.D p) :=
    (bottomBoxCore_subset_original_box U (B.D p) (B.e p) (B.positive p)).trans
      (bottom_box_subset_neighborhood U (B.D p) (B.e p))
  have hb := (bottom_joint_smoothOn_neighborhood U (B.D p) ε r δ R₀ R₁).mono
    (Set.prod_mono hsub (Subset.refl univ))
  have hshift : ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun w : CappedCylinder (U : Set P) × ℝ => g w.1-f₀ p.val+ε*(1-2*w.2)) :=
    ((hg.comp contMDiff_fst).sub contMDiff_const).add
      (contMDiff_const.mul (contMDiff_const.sub (contMDiff_const.mul contMDiff_snd)))
  apply (hb.sub hshift.contMDiffOn).congr
  intro w hw
  exact bottomCorrection_on_core U B p ε r δ R₀ R₁ w.1 hw.1 w.2

theorem bottomCorrection_joint_smooth [T2Space P]
    (B : BottomFamily U g f₀ a b N) (p) (ε r δ R₀ R₁ : ℝ)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hR : R₀ < R₁) (hR₀ : 0 ≤ R₀) (hsmall : R₁ < handleRadius (B.D p))
    (htime : R₁^2 < (B.e p : ℝ)) :
    ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (bottomCorrection U B p ε r δ R₀ R₁) :=
  joint_contMDiff_of_compact_spatial_support ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
    _ _ _ (bottomBoxCore_isOpen U (B.D p) (B.e p))
    (bottomKernel_isCompact U (B.D p) (B.e p) R₁ (B.embedding p).continuous)
    (bottomKernel_subset_core U (B.D p) (B.e p) R₁ (hR₀.trans hR.le) hsmall htime)
    (bottomCorrection_joint_smoothOn U B p ε r δ R₀ R₁ hg)
    (bottomCorrection_off_kernel U B p ε r δ R₀ R₁ hR hR₀)

theorem bottomCorrection_tsupport_subset [T2Space P]
    (B : BottomFamily U g f₀ a b N) (p) (ε r δ R₀ R₁ : ℝ)
    (hR : R₀ < R₁) (hR₀ : 0 ≤ R₀) :
    tsupport (bottomCorrection U B p ε r δ R₀ R₁) ⊆
      bottomKernel U (B.D p) (B.e p) R₁ ×ˢ (univ : Set ℝ) :=
  joint_tsupport_subset _ _
    (bottomKernel_isCompact U (B.D p) (B.e p) R₁ (B.embedding p).continuous).isClosed
    (bottomCorrection_off_kernel U B p ε r δ R₀ R₁ hR hR₀)

theorem bottomCorrection_hasCompactSupport [T2Space P]
    (B : BottomFamily U g f₀ a b N) (p) (ε r δ R₀ R₁ : ℝ)
    (hR : R₀ < R₁) (hR₀ : 0 ≤ R₀) (s : ℝ) :
    HasCompactSupport (fun z => bottomCorrection U B p ε r δ R₀ R₁ (z,s)) := by
  apply (bottomKernel_isCompact U (B.D p) (B.e p) R₁ (B.embedding p).continuous).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _
    (bottomKernel_isCompact U (B.D p) (B.e p) R₁ (B.embedding p).continuous).isClosed
  intro z hz
  by_contra hn
  exact hz (bottomCorrection_off_kernel U B p ε r δ R₀ R₁ hR hR₀ z hn s)

end Poincare4D.ActualCappedLocalCorrection
