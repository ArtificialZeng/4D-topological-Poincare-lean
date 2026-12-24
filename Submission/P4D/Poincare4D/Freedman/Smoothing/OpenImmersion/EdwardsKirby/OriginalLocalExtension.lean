import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OriginalTorusFamily
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.SmallTorusLift
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricRadialCompactification

noncomputable section

/-! A genuine local supported extension operator on an open neighborhood of
the original four-cube inclusion. All lifts and support modifications are
constructed from the original embedding. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization
open Set Topology Function
open scoped ContinuousMap

local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩
local instance : CompactSpace (alphaCube 4) :=
  isCompact_iff_compactSpace.mp (isCompact_alphaCube 4)
local instance : CompactSpace (alphaCube 2) :=
  isCompact_iff_compactSpace.mp (isCompact_alphaCube 2)

private def originalTorusFinFamily := SmallTorusLift.reindexFamily originalTorusHomeomorph

private theorem originalTorusFin_continuous : Continuous
    (fun p : alphaEmbeddingNeighborhood × SmallTorusLift.T4 =>
      originalTorusFinFamily p.1 p.2) :=
  SmallTorusLift.continuous_reindexFamily _ continuous_originalTorusHomeomorph

private theorem originalTorusFin_inverse_continuous : Continuous
    (fun p : alphaEmbeddingNeighborhood × SmallTorusLift.T4 =>
      (originalTorusFinFamily p.1).symm p.2) :=
  SmallTorusLift.continuous_reindexFamily_symm _ continuous_originalTorusHomeomorph_symm

private theorem originalTorusFin_inclusion :
    originalTorusFinFamily alphaInclusionParameter = Homeomorph.refl SmallTorusLift.T4 :=
  SmallTorusLift.reindexFamily_base _ _ originalTorusHomeomorph_inclusion

private def originalEmbeddingError :
    C(alphaEmbeddingNeighborhood × alphaCube 2, AlphaFourSpace) :=
  ⟨fun p => p.1.1.1 (alphaCubeTwoInFour p.2) - p.2.1,
    (continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (alphaCubeTwoInFour.continuous.comp continuous_snd))).sub
      (continuous_subtype_val.comp continuous_snd)⟩

/-- Independent smallness of the original embedding, uniform on its two-cube. -/
private def originalDisplacementNeighborhood : TopologicalSpace.Opens alphaEmbeddingNeighborhood :=
  ⟨{h | MapsTo (originalEmbeddingError.curry h) univ (Metric.ball 0 (1 / 4))},
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Metric.isOpen_ball).preimage
      originalEmbeddingError.curry.continuous⟩

/-- Both smallness conditions are open and are produced from the actual maps. -/
def originalExtensionParameters : TopologicalSpace.Opens alphaEmbeddingNeighborhood :=
  ⟨SmallTorusLift.parameterSet originalTorusFinFamily ∩ originalDisplacementNeighborhood,
    (SmallTorusLift.isOpen_parameterSet _ originalTorusFin_continuous).inter
      originalDisplacementNeighborhood.isOpen⟩

theorem originalInclusion_mem_extensionParameters :
    alphaInclusionParameter ∈ originalExtensionParameters := by
  refine ⟨SmallTorusLift.base_mem_parameterSet _ _ originalTorusFin_inclusion, ?_⟩
  intro x _
  change (x.1 - x.1) ∈ Metric.ball (0 : AlphaFourSpace) (1 / 4)
  simp

private def originalSmallParameter : originalExtensionParameters :=
  ⟨alphaInclusionParameter, originalInclusion_mem_extensionParameters⟩

private def originalToLiftParameter :
    C(originalExtensionParameters, SmallTorusLift.parameterSet originalTorusFinFamily) :=
  ⟨fun p => ⟨p.1, p.property.1⟩,
    continuous_subtype_val.subtype_mk (fun p => p.property.1)⟩

/-- The actual bounded Euclidean lift constructed from the original embedding. -/
def originalEuclideanLift (p : originalExtensionParameters) : AlphaFourSpace ≃ₜ AlphaFourSpace :=
  SmallTorusLift.lift originalTorusFinFamily originalTorusFin_continuous
    originalTorusFin_inverse_continuous (originalToLiftParameter p)

theorem continuous_originalEuclideanLift : Continuous
    (fun q : originalExtensionParameters × AlphaFourSpace => originalEuclideanLift q.1 q.2) :=
  (SmallTorusLift.continuous_forward _ originalTorusFin_continuous).comp
    ((originalToLiftParameter.continuous.comp continuous_fst).prodMk continuous_snd)

theorem continuous_originalEuclideanLift_symm : Continuous
    (fun q : originalExtensionParameters × AlphaFourSpace => (originalEuclideanLift q.1).symm q.2) :=
  (SmallTorusLift.continuous_backward _ originalTorusFin_continuous
    originalTorusFin_inverse_continuous).comp
    ((originalToLiftParameter.continuous.comp continuous_fst).prodMk continuous_snd)

theorem originalEuclideanLift_bound (p : originalExtensionParameters) (x : AlphaFourSpace) :
    ‖originalEuclideanLift p x - x‖ ≤ 1 :=
  (SmallTorusLift.norm_forward_sub_lt _ (originalToLiftParameter p) x).le

private theorem originalEmbeddingError_small (p : originalExtensionParameters)
    (x : alphaCube 2) : ‖p.1.1.1 (alphaCubeTwoInFour x) - x.1‖ < 1 / 4 := by
  have h := p.property.2 (mem_univ x)
  rw [Metric.mem_ball, dist_zero_right] at h
  exact h

/-- The actual lift agrees literally with the original embedding, since both
representatives have the same native covering and a separately proved small error. -/
theorem originalEuclideanLift_central (p : originalExtensionParameters) (x : alphaCube 2) :
    originalEuclideanLift p x.1 = p.1.1.1 (alphaCubeTwoInFour x) := by
  apply SmallTorusLift.forward_eq_of_small_representative
  · apply SmallTorusLift.torusSplit.injective
    change originalProductCover (p.1.1.1 (alphaCubeTwoInFour x)) =
      SmallTorusLift.torusSplit (SmallTorusLift.torusSplit.symm
        (originalTorusHomeomorph p.1 (originalProductCover x.1)))
    rw [Homeomorph.apply_symm_apply]
    exact (originalTorusHomeomorph_central p.1 x).symm
  · intro i
    have hi := norm_le_pi_norm (p.1.1.1 (alphaCubeTwoInFour x) - x.1) i
    have he := originalEmbeddingError_small p x
    change ‖p.1.1.1 (alphaCubeTwoInFour x) i - x.1 i‖ ≤ _ at hi
    rw [Real.norm_eq_abs] at hi
    linarith

theorem originalEuclideanLift_inclusion :
    originalEuclideanLift originalSmallParameter = Homeomorph.refl AlphaFourSpace :=
  SmallTorusLift.lift_base _ originalTorusFin_continuous
    originalTorusFin_inverse_continuous _ originalTorusFin_inclusion

private def originalRescaledLift (p : originalExtensionParameters) :=
  (originalEuclideanLift p).rescale (2 / 3 : ℝ)

private theorem originalRescaledLift_bound (p : originalExtensionParameters) (x : AlphaFourSpace) :
    ‖originalRescaledLift p x - x‖ ≤ |(2 / 3 : ℝ)| * 1 :=
  (originalEuclideanLift p).norm_rescale_sub_le (originalEuclideanLift_bound p) (2 / 3) x

/-- A canonical supported extension, using the actual rescaled radial compactification. -/
def originalSupportedExtension (p : originalExtensionParameters) :
    AlphaFourSpace ≃ₜ AlphaFourSpace :=
  ((originalRescaledLift p).radialCompactification (originalRescaledLift_bound p)).rescale (3 / 2 : ℝ)

private theorem originalSupportedExtension_spec :
    Continuous (fun q : originalExtensionParameters × AlphaFourSpace => originalSupportedExtension q.1 q.2) ∧
    Continuous (fun q : originalExtensionParameters × AlphaFourSpace => (originalSupportedExtension q.1).symm q.2) ∧
    (∀ p, originalEuclideanLift p = Homeomorph.refl AlphaFourSpace →
      originalSupportedExtension p = Homeomorph.refl AlphaFourSpace) ∧
    (∀ p, EqOn (originalSupportedExtension p) id {x | ∀ i, |x i| < 3}ᶜ ∧
      EqOn (originalSupportedExtension p).symm id {x | ∀ i, |x i| < 3}ᶜ) ∧
    (∀ p x, ‖x‖ ≤ 3 / 2 → ‖originalEuclideanLift p x‖ ≤ 3 / 2 →
      originalSupportedExtension p x = originalEuclideanLift p x) :=
  Homeomorph.parametric_radialCompactification_scale_three_halves_E4
    originalEuclideanLift continuous_originalEuclideanLift continuous_originalEuclideanLift_symm
    originalEuclideanLift_bound

theorem continuous_originalSupportedExtension : Continuous
    (fun q : originalExtensionParameters × AlphaFourSpace => originalSupportedExtension q.1 q.2) :=
  originalSupportedExtension_spec.1

theorem continuous_originalSupportedExtension_symm : Continuous
    (fun q : originalExtensionParameters × AlphaFourSpace => (originalSupportedExtension q.1).symm q.2) :=
  originalSupportedExtension_spec.2.1

theorem originalSupportedExtension_outside (p : originalExtensionParameters) :
    EqOn (originalSupportedExtension p) id {x | ∀ i, |x i| < 3}ᶜ ∧
      EqOn (originalSupportedExtension p).symm id {x | ∀ i, |x i| < 3}ᶜ :=
  originalSupportedExtension_spec.2.2.2.1 p

theorem originalSupportedExtension_inclusion :
    originalSupportedExtension originalSmallParameter = Homeomorph.refl AlphaFourSpace :=
  originalSupportedExtension_spec.2.2.1 _ originalEuclideanLift_inclusion

/-- Exact extension on the whole closed unit cube, retaining both norm
hypotheses required by the actual radial construction. -/
theorem originalSupportedExtension_central (p : originalExtensionParameters)
    (x : alphaCube 1) :
    originalSupportedExtension p x.1 =
      p.1.1.1 ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩ := by
  let x₂ : alphaCube 2 := ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩
  have hx : ‖x.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    (fun i => by simpa only [Real.norm_eq_abs] using x.property i)
  have he := originalEuclideanLift_central p x₂
  have hsmall := originalEmbeddingError_small p x₂
  have hnorm := norm_le_norm_sub_add (p.1.1.1 (alphaCubeTwoInFour x₂)) x.1
  have hfx : ‖originalEuclideanLift p x.1‖ ≤ 3 / 2 := by
    rw [he]
    change ‖p.1.1.1 (alphaCubeTwoInFour x₂) - x.1‖ < 1 / 4 at hsmall
    linarith
  rw [originalSupportedExtension_spec.2.2.2.2 p x.1 (by linarith) hfx, he]
  rfl

/-- Forgetting the two successive open restrictions retains the original embedding. -/
private def originalParameterEmbedding : C(originalExtensionParameters, Emb4) :=
  ⟨fun p => p.1.1, continuous_subtype_val.comp continuous_subtype_val⟩

private theorem originalParameterEmbedding_open : IsOpenEmbedding originalParameterEmbedding :=
  alphaEmbeddingNeighborhood.isOpenEmbedding'.comp originalExtensionParameters.isOpenEmbedding'

/-- An actual open neighborhood in the original embedding space itself. -/
def originalExtensionNeighborhood : TopologicalSpace.Opens Emb4 :=
  ⟨range originalParameterEmbedding, originalParameterEmbedding_open.isOpen_range⟩

private def originalExtensionParameterEquiv :
    originalExtensionParameters ≃ₜ originalExtensionNeighborhood :=
  originalParameterEmbedding_open.isEmbedding.toHomeomorph

theorem originalInclusion_mem_extensionNeighborhood :
    alphaEmbeddingInclusion ∈ originalExtensionNeighborhood :=
  ⟨originalSmallParameter, rfl⟩

/-- The supported extension operator with its original, unnested embedding parameter. -/
def originalLocalExtension (h : originalExtensionNeighborhood) :
    AlphaFourSpace ≃ₜ AlphaFourSpace :=
  originalSupportedExtension (originalExtensionParameterEquiv.symm h)

theorem continuous_originalLocalExtension : Continuous
    (fun p : originalExtensionNeighborhood × AlphaFourSpace => originalLocalExtension p.1 p.2) := by
  change Continuous (fun p : originalExtensionNeighborhood × AlphaFourSpace =>
    originalSupportedExtension (originalExtensionParameterEquiv.symm p.1) p.2)
  have hc : Continuous (fun p : originalExtensionNeighborhood × AlphaFourSpace =>
      (originalExtensionParameterEquiv.symm p.1, p.2)) :=
    (originalExtensionParameterEquiv.symm.continuous.comp continuous_fst).prodMk continuous_snd
  have hcomp := continuous_originalSupportedExtension.comp hc
  apply hcomp.congr
  intro p
  rfl

theorem continuous_originalLocalExtension_symm : Continuous
    (fun p : originalExtensionNeighborhood × AlphaFourSpace => (originalLocalExtension p.1).symm p.2) := by
  change Continuous (fun p : originalExtensionNeighborhood × AlphaFourSpace =>
    (originalSupportedExtension (originalExtensionParameterEquiv.symm p.1)).symm p.2)
  have hc : Continuous (fun p : originalExtensionNeighborhood × AlphaFourSpace =>
      (originalExtensionParameterEquiv.symm p.1, p.2)) :=
    (originalExtensionParameterEquiv.symm.continuous.comp continuous_fst).prodMk continuous_snd
  have hcomp := continuous_originalSupportedExtension_symm.comp hc
  apply hcomp.congr
  intro p
  rfl

theorem originalLocalExtension_outside (h : originalExtensionNeighborhood) :
    EqOn (originalLocalExtension h) id {x | ∀ i, |x i| < 3}ᶜ ∧
      EqOn (originalLocalExtension h).symm id {x | ∀ i, |x i| < 3}ᶜ :=
  originalSupportedExtension_outside _

theorem originalLocalExtension_inclusion :
    originalLocalExtension
      ⟨alphaEmbeddingInclusion, originalInclusion_mem_extensionNeighborhood⟩ =
        Homeomorph.refl AlphaFourSpace := by
  change originalSupportedExtension
    (originalExtensionParameterEquiv.symm (originalExtensionParameterEquiv originalSmallParameter)) = _
  rw [Homeomorph.symm_apply_apply]
  exact originalSupportedExtension_inclusion

theorem originalLocalExtension_central (h : originalExtensionNeighborhood) (x : alphaCube 1) :
    originalLocalExtension h x.1 =
      h.1.1 ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩ := by
  have hp : originalParameterEmbedding (originalExtensionParameterEquiv.symm h) = h.1 :=
    congrArg Subtype.val (originalExtensionParameterEquiv.apply_symm_apply h)
  calc
    _ = (originalExtensionParameterEquiv.symm h).1.1.1
        ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩ :=
      originalSupportedExtension_central _ x
    _ = _ := congrArg
      (fun k : Emb4 => k.1 ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩) hp

/-- A complete local extension producer on a genuine open neighborhood of
the original inclusion. Every homeomorphism and every bound is constructed. -/
theorem exists_original_local_extension :
    ∃ (U : TopologicalSpace.Opens Emb4) (hi : alphaEmbeddingInclusion ∈ U)
      (G : U → (AlphaFourSpace ≃ₜ AlphaFourSpace)),
      Continuous (fun p : U × AlphaFourSpace => G p.1 p.2) ∧
      Continuous (fun p : U × AlphaFourSpace => (G p.1).symm p.2) ∧
      G ⟨alphaEmbeddingInclusion, hi⟩ = Homeomorph.refl AlphaFourSpace ∧
      (∀ h, EqOn (G h) id {x | ∀ i, |x i| < 3}ᶜ ∧
        EqOn (G h).symm id {x | ∀ i, |x i| < 3}ᶜ) ∧
      (∀ (h : U) (x : alphaCube 1), G h x.1 =
        h.1.1 ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩) :=
  ⟨originalExtensionNeighborhood, originalInclusion_mem_extensionNeighborhood,
    originalLocalExtension, continuous_originalLocalExtension,
    continuous_originalLocalExtension_symm, originalLocalExtension_inclusion,
    originalLocalExtension_outside, originalLocalExtension_central⟩

end EdwardsKirbyPeriodization
