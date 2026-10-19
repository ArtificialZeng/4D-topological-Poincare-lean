import BottomCorrection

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
variable {g : CappedCylinder (U : Set P) → ℝ} {f₁ : U → ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U : Set P))}

/-- Zero extension of the actual original top profile. Its baseline shift
is exactly the outside value of the already proved physical family. -/
def topCorrection (T : TopFamily U g f₁ a b N)
    (p : {x | f₁ x∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x})
    (ε r δ R₀ R₁ : ℝ) (w : CappedCylinder (U : Set P) × ℝ) : ℝ :=
  if w.1 ∈ topBoxCore U (T.D p) (T.e p) then
    topEndFamily U (T.D p) ε r δ R₀ R₁ w.2 w.1 -
      (g w.1 - f₁ p.val + ε * (1 - 2*w.2))
  else 0

theorem topCorrection_on_core (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (z : CappedCylinder (U : Set P))
    (hz : z ∈ topBoxCore U (T.D p) (T.e p)) (s : ℝ) :
    topCorrection U T p ε r δ R₀ R₁ (z,s) =
      topEndFamily U (T.D p) ε r δ R₀ R₁ s z -
        (g z - f₁ p.val + ε * (1-2*s)) := by
  simp only [topCorrection, hz, ite_eq_left]

/-- Outside the actual original parameter-kernel image, the correction
vanishes uniformly for every real parameter. -/
theorem topCorrection_off_kernel (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (hR : R₀ < R₁) (hR₀ : 0 ≤ R₀)
    (z : CappedCylinder (U : Set P)) (hz : z ∉ topKernel U (T.D p) (T.e p) R₁)
    (s : ℝ) : topCorrection U T p ε r δ R₀ R₁ (z,s) = 0 := by
  by_cases hc : z ∈ topBoxCore U (T.D p) (T.e p)
  · rw [topCorrection_on_core U T p ε r δ R₀ R₁ z hc s]
    obtain ⟨q,rfl⟩ := topBoxCore_subset_original_box U (T.D p) (T.e p) (T.positive p) hc
    have hq : q ∉ parameterKernel (T.D p) (T.e p) R₁ := fun h => hz ⟨q,h,rfl⟩
    have hout : R₁^2 ≤ morseNorm 4 (modelHandleMap (T.hk p)
        (handleHeight (T.D p)) (handleRadius (T.D p)) q.1)^2 +
          (T.e p : ℝ) * (q.2 : ℝ) := le_of_lt (lt_of_not_ge hq)
    rw [top_native_box_value, boxFamily_outside (T.D p) (T.e p) ε r δ R₀ R₁ s hR hR₀ q hout,
      T.value]
    exact sub_self _
  · simp [topCorrection, hc]

theorem topCorrection_one (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (z : CappedCylinder (U : Set P)) :
    topCorrection U T p ε r δ R₀ R₁ (z,1) = 0 := by
  by_cases hc : z ∈ topBoxCore U (T.D p) (T.e p)
  · rw [topCorrection_on_core U T p ε r δ R₀ R₁ z hc 1]
    obtain ⟨q,rfl⟩ := topBoxCore_subset_original_box U (T.D p) (T.e p) (T.positive p) hc
    rw [top_native_box_one]
    ring
  · simp [topCorrection, hc]

theorem topCorrection_joint_smoothOn (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ : ℝ)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiffOn (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (topCorrection U T p ε r δ R₀ R₁)
      (topBoxCore U (T.D p) (T.e p) ×ˢ univ) := by
  have hsub : topBoxCore U (T.D p) (T.e p) ⊆ topNeighborhood U (T.D p) :=
    (topBoxCore_subset_original_box U (T.D p) (T.e p) (T.positive p)).trans
      (top_box_subset_neighborhood U (T.D p) (T.e p))
  have hb := (top_joint_smoothOn_neighborhood U (T.D p) ε r δ R₀ R₁).mono
    (Set.prod_mono hsub (Subset.refl univ))
  have hshift : ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun w : CappedCylinder (U : Set P) × ℝ => g w.1-f₁ p.val+ε*(1-2*w.2)) :=
    ((hg.comp contMDiff_fst).sub contMDiff_const).add
      (contMDiff_const.mul (contMDiff_const.sub (contMDiff_const.mul contMDiff_snd)))
  apply (hb.sub hshift.contMDiffOn).congr
  intro w hw
  exact topCorrection_on_core U T p ε r δ R₀ R₁ w.1 hw.1 w.2

theorem topCorrection_joint_smooth [T2Space P]
    (T : TopFamily U g f₁ a b N) (p) (ε r δ R₀ R₁ : ℝ)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hR : R₀ < R₁) (hR₀ : 0 ≤ R₀) (hsmall : R₁ < handleRadius (T.D p))
    (htime : R₁^2 < (T.e p : ℝ)) :
    ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (topCorrection U T p ε r δ R₀ R₁) :=
  joint_contMDiff_of_compact_spatial_support ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
    _ _ _ (topBoxCore_isOpen U (T.D p) (T.e p))
    (topKernel_isCompact U (T.D p) (T.e p) R₁ (T.embedding p).continuous)
    (topKernel_subset_core U (T.D p) (T.e p) R₁ (hR₀.trans hR.le) hsmall htime)
    (topCorrection_joint_smoothOn U T p ε r δ R₀ R₁ hg)
    (topCorrection_off_kernel U T p ε r δ R₀ R₁ hR hR₀)

theorem topCorrection_tsupport_subset [T2Space P]
    (T : TopFamily U g f₁ a b N) (p) (ε r δ R₀ R₁ : ℝ)
    (hR : R₀ < R₁) (hR₀ : 0 ≤ R₀) :
    tsupport (topCorrection U T p ε r δ R₀ R₁) ⊆
      topKernel U (T.D p) (T.e p) R₁ ×ˢ (univ : Set ℝ) :=
  joint_tsupport_subset _ _
    (topKernel_isCompact U (T.D p) (T.e p) R₁ (T.embedding p).continuous).isClosed
    (topCorrection_off_kernel U T p ε r δ R₀ R₁ hR hR₀)

theorem topCorrection_hasCompactSupport [T2Space P]
    (T : TopFamily U g f₁ a b N) (p) (ε r δ R₀ R₁ : ℝ)
    (hR : R₀ < R₁) (hR₀ : 0 ≤ R₀) (s : ℝ) :
    HasCompactSupport (fun z => topCorrection U T p ε r δ R₀ R₁ (z,s)) := by
  apply (topKernel_isCompact U (T.D p) (T.e p) R₁ (T.embedding p).continuous).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _
    (topKernel_isCompact U (T.D p) (T.e p) R₁ (T.embedding p).continuous).isClosed
  intro z hz
  by_contra hn
  exact hz (topCorrection_off_kernel U T p ε r δ R₀ R₁ hR hR₀ z hn s)

end Poincare4D.ActualCappedLocalCorrection
