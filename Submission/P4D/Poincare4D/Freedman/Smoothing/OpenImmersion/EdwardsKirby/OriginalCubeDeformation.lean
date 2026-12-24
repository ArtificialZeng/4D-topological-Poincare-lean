import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OriginalLocalExtensionAlexander
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.CompactOpen

noncomputable section

/-! The actual k=0 deformation of embeddings of the original closed four-cube.
The original embedding parameter and its entire source are retained. The
boundary margin is derived from a uniform compact-open neighbourhood. -/

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace EdwardsKirbyPeriodization

local instance : CompactSpace (alphaCube 4) :=
  isCompact_iff_compactSpace.mp (isCompact_alphaCube 4)

/-- The ambient closed cube is exactly the native sup-norm closed ball. -/
theorem alphaCube_four_eq_closedBall :
    alphaCube 4 = Metric.closedBall (0 : AlphaFourSpace) 4 := by
  ext x
  simp only [alphaCube, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), Real.norm_eq_abs]

/-- The source boundary means the full ambient frontier, not the relative
frontier of the cube in itself. -/
def cubeFourSourceBoundary : Set (alphaCube 4) :=
  {x | x.1 ∈ frontier (alphaCube 4)}

theorem mem_cubeFourSourceBoundary_iff_norm (x : alphaCube 4) :
    x ∈ cubeFourSourceBoundary ↔ ‖x.1‖ = 4 := by
  change x.1 ∈ frontier (alphaCube 4) ↔ _
  have he : frontier (alphaCube 4) = Metric.sphere (0 : AlphaFourSpace) 4 := by
    rw [alphaCube_four_eq_closedBall,
      frontier_closedBall (0 : AlphaFourSpace) (by norm_num : (4 : ℝ) ≠ 0)]
  rw [he]
  simp only [Metric.mem_sphere, dist_zero_right]

/-- Equivalent coordinate description of the actual ambient source boundary. -/
theorem mem_cubeFourSourceBoundary_iff_coordinate (x : alphaCube 4) :
    x ∈ cubeFourSourceBoundary ↔ ∃ i : Fin 4, |x.1 i| = 4 := by
  rw [mem_cubeFourSourceBoundary_iff_norm]
  have hx : ‖x.1‖ ≤ 4 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr
      (fun i => by simpa only [Real.norm_eq_abs] using x.property i)
  constructor
  · intro he
    by_contra hn
    have hs : ∀ i : Fin 4, ‖x.1 i‖ < 4 := by
      intro i
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_ne (x.property i) (fun hi => hn ⟨i, hi⟩)
    have hl := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 4)).mpr hs
    linarith
  · rintro ⟨i, hi⟩
    have hl := norm_le_pi_norm x.1 i
    rw [Real.norm_eq_abs, hi] at hl
    exact le_antisymm hx hl

/-- The actual inverse-Alexander composition on the entire original source. -/
def cubeDeformationMap (h : originalExtensionNeighborhood) (t : unitInterval) :
    C(alphaCube 4, AlphaFourSpace) :=
  ⟨fun x => (originalLocalExtensionAlexander h (t : ℝ)).symm (h.1.1 x),
    (originalLocalExtensionAlexander h (t : ℝ)).symm.continuous.comp h.1.1.continuous⟩

theorem continuous_cubeDeformationMap : Continuous
    (fun q : originalExtensionNeighborhood × unitInterval => cubeDeformationMap q.1 q.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (originalExtensionNeighborhood × unitInterval) × alphaCube 4 =>
    (originalLocalExtensionAlexander q.1.1 (q.1.2 : ℝ)).symm (q.1.1.1.1 q.2))
  have hp : Continuous
      (fun q : (originalExtensionNeighborhood × unitInterval) × alphaCube 4 => q.1.1) :=
    continuous_fst.comp continuous_fst
  have ht : Continuous
      (fun q : (originalExtensionNeighborhood × unitInterval) × alphaCube 4 => (q.1.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have he : Continuous (fun q : (originalExtensionNeighborhood × unitInterval) × alphaCube 4 =>
      q.1.1.1.1 q.2) :=
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp hp)).prodMk continuous_snd)
  have hc := continuous_originalLocalExtensionAlexander_symm.comp (hp.prodMk (ht.prodMk he))
  apply hc.congr
  intro q
  rfl

/-- Homeomorphism composition preserves injection of the original embedding. -/
theorem injective_cubeDeformationMap (h : originalExtensionNeighborhood) (t : unitInterval) :
    Injective (cubeDeformationMap h t) :=
  (originalLocalExtensionAlexander h (t : ℝ)).symm.injective.comp h.1.2

/-- The unshrunk deformation is genuinely continuous in the original
compact-open subtype of whole-cube embeddings. -/
def cubeDeformationRaw : C(originalExtensionNeighborhood × unitInterval, Emb4) :=
  ⟨fun q => ⟨cubeDeformationMap q.1 q.2, injective_cubeDeformationMap q.1 q.2⟩,
    continuous_cubeDeformationMap.subtype_mk _⟩

@[simp] theorem cubeDeformationRaw_zero (h : originalExtensionNeighborhood) :
    cubeDeformationRaw (h, 0) = h.1 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  simp [cubeDeformationRaw, cubeDeformationMap]

@[simp] theorem cubeDeformationRaw_inclusion (t : unitInterval) :
    cubeDeformationRaw
      (⟨alphaEmbeddingInclusion, originalInclusion_mem_extensionNeighborhood⟩, t) =
        alphaEmbeddingInclusion := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change (originalLocalExtensionAlexander
    ⟨alphaEmbeddingInclusion, originalInclusion_mem_extensionNeighborhood⟩ (t : ℝ)).symm x.1 = x.1
  rw [originalLocalExtensionAlexander_inclusion]
  rfl

theorem cubeDeformationRaw_one_central (h : originalExtensionNeighborhood)
    (x : alphaCube 1) :
    (cubeDeformationRaw (h, 1)).1 ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩ = x.1 := by
  change (originalLocalExtensionAlexander h (1 : ℝ)).symm
    (h.1.1 ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩) = x.1
  rw [originalLocalExtensionAlexander_one, ← originalLocalExtension_central h x]
  exact (originalLocalExtension h).symm_apply_apply x.1

/-- Jointly continuous error of the actual original embedding on all of cube4. -/
def cubeOriginalError : C(Emb4 × alphaCube 4, AlphaFourSpace) :=
  ⟨fun q => q.1.1 q.2 - q.2.1,
    (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_subtype_val.comp continuous_snd)⟩

/-- This open neighbourhood imposes actual uniform closeness, not an assumed
boundary-avoidance certificate. -/
def cubeHalfCloseNeighborhood : TopologicalSpace.Opens Emb4 :=
  ⟨{h | MapsTo (cubeOriginalError.curry h) univ (Metric.ball 0 (1 / 2))},
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Metric.isOpen_ball).preimage
      cubeOriginalError.curry.continuous⟩

theorem inclusion_mem_cubeHalfCloseNeighborhood :
    alphaEmbeddingInclusion ∈ cubeHalfCloseNeighborhood := by
  intro x _
  change x.1 - x.1 ∈ Metric.ball (0 : AlphaFourSpace) (1 / 2)
  simp

/-- An actual open neighbourhood in the original Emb4, inside the already
constructed extension neighbourhood. -/
def cubeDeformationNeighborhood : TopologicalSpace.Opens Emb4 :=
  originalExtensionNeighborhood ⊓ cubeHalfCloseNeighborhood

theorem inclusion_mem_cubeDeformationNeighborhood :
    alphaEmbeddingInclusion ∈ cubeDeformationNeighborhood :=
  ⟨originalInclusion_mem_extensionNeighborhood, inclusion_mem_cubeHalfCloseNeighborhood⟩

theorem cubeDeformationNeighborhood_subset :
    (cubeDeformationNeighborhood : Set Emb4) ⊆ originalExtensionNeighborhood :=
  fun _ h => h.1

/-- Forget only the additional closeness restriction, retaining the exact h. -/
def cubeDeformationToExtension : C(cubeDeformationNeighborhood, originalExtensionNeighborhood) :=
  ⟨fun h => ⟨h.1, h.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- The requested whole-source k=0 deformation on the actual open neighbourhood. -/
def originalCubeDeformation : C(cubeDeformationNeighborhood × unitInterval, Emb4) :=
  cubeDeformationRaw.comp
    ⟨fun q => (cubeDeformationToExtension q.1, q.2),
      (cubeDeformationToExtension.continuous.comp continuous_fst).prodMk continuous_snd⟩

@[simp] theorem originalCubeDeformation_apply (h : cubeDeformationNeighborhood)
    (t : unitInterval) (x : alphaCube 4) :
    (originalCubeDeformation (h, t)).1 x =
      (originalLocalExtensionAlexander (cubeDeformationToExtension h) (t : ℝ)).symm (h.1.1 x) := rfl

theorem cubeDeformation_uniform_close (h : cubeDeformationNeighborhood) (x : alphaCube 4) :
    ‖h.1.1 x - x.1‖ < 1 / 2 := by
  have he := h.2.2 (mem_univ x)
  change h.1.1 x - x.1 ∈ Metric.ball (0 : AlphaFourSpace) (1 / 2) at he
  simpa only [Metric.mem_ball, dist_zero_right] using he

/-- Source boundary images avoid the entire support cube, by the original
uniform error bound and the radius-four boundary identity. -/
theorem cubeDeformation_boundary_image_norm (h : cubeDeformationNeighborhood)
    (x : alphaCube 4) (hx : x ∈ cubeFourSourceBoundary) : 3 < ‖h.1.1 x‖ := by
  have he := cubeDeformation_uniform_close h x
  have hn := (mem_cubeFourSourceBoundary_iff_norm x).mp hx
  have ht := norm_sub_le (x.1 - h.1.1 x) (-h.1.1 x)
  have htriangle : ‖x.1‖ ≤ ‖h.1.1 x - x.1‖ + ‖h.1.1 x‖ := by
    simpa only [sub_neg_eq_add, sub_add_cancel, norm_sub_rev, norm_neg] using ht
  linarith

theorem originalCubeDeformation_boundary (h : cubeDeformationNeighborhood)
    (t : unitInterval) (x : alphaCube 4) (hx : x ∈ cubeFourSourceBoundary) :
    (originalCubeDeformation (h, t)).1 x = h.1.1 x := by
  rw [originalCubeDeformation_apply]
  apply (originalLocalExtensionAlexander_outside (cubeDeformationToExtension h) t.property).2
  intro hs
  have hn : ‖h.1.1 x‖ < 3 :=
    (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 3)).mpr
      (fun i => by simpa only [Real.norm_eq_abs] using hs i)
  linarith [cubeDeformation_boundary_image_norm h x hx]

@[simp] theorem originalCubeDeformation_zero (h : cubeDeformationNeighborhood) :
    originalCubeDeformation (h, 0) = h.1 :=
  cubeDeformationRaw_zero (cubeDeformationToExtension h)

theorem originalCubeDeformation_one_central (h : cubeDeformationNeighborhood)
    (x : alphaCube 1) :
    (originalCubeDeformation (h, 1)).1 ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩ = x.1 :=
  cubeDeformationRaw_one_central (cubeDeformationToExtension h) x

@[simp] theorem originalCubeDeformation_inclusion (t : unitInterval) :
    originalCubeDeformation
      (⟨alphaEmbeddingInclusion, inclusion_mem_cubeDeformationNeighborhood⟩, t) =
        alphaEmbeddingInclusion :=
  cubeDeformationRaw_inclusion t

/-- Compact time turns the actual continuous deformation into an open
condition that its entire trajectory remain in a prescribed open Q. -/
def cubeControlledParameters (Q : TopologicalSpace.Opens Emb4) :
    TopologicalSpace.Opens cubeDeformationNeighborhood :=
  ⟨{h | MapsTo (originalCubeDeformation.curry h) univ Q},
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Q.isOpen).preimage
      originalCubeDeformation.curry.continuous⟩

theorem inclusion_mem_cubeControlledParameters (Q : TopologicalSpace.Opens Emb4)
    (hQ : alphaEmbeddingInclusion ∈ Q) :
    (⟨alphaEmbeddingInclusion, inclusion_mem_cubeDeformationNeighborhood⟩ :
      cubeDeformationNeighborhood) ∈ cubeControlledParameters Q := by
  intro t _
  change originalCubeDeformation
    (⟨alphaEmbeddingInclusion, inclusion_mem_cubeDeformationNeighborhood⟩, t) ∈ Q
  rw [originalCubeDeformation_inclusion]
  exact hQ

/-- The smaller controlled neighbourhood is open in the original Emb4, by
the actual open subtype embedding. No new parameter model is introduced. -/
def cubeControlledNeighborhood (Q : TopologicalSpace.Opens Emb4) :
    TopologicalSpace.Opens Emb4 :=
  ⟨Subtype.val '' (cubeControlledParameters Q : Set cubeDeformationNeighborhood),
    cubeDeformationNeighborhood.isOpenEmbedding'.isOpenMap _
      (cubeControlledParameters Q).isOpen⟩

theorem inclusion_mem_cubeControlledNeighborhood (Q : TopologicalSpace.Opens Emb4)
    (hQ : alphaEmbeddingInclusion ∈ Q) : alphaEmbeddingInclusion ∈ cubeControlledNeighborhood Q :=
  ⟨⟨alphaEmbeddingInclusion, inclusion_mem_cubeDeformationNeighborhood⟩,
    inclusion_mem_cubeControlledParameters Q hQ, rfl⟩

theorem cubeControlledNeighborhood_subset (Q : TopologicalSpace.Opens Emb4) :
    (cubeControlledNeighborhood Q : Set Emb4) ⊆ cubeDeformationNeighborhood := by
  rintro h ⟨g, _, rfl⟩
  exact g.property

theorem cubeControlledNeighborhood_subset_extension (Q : TopologicalSpace.Opens Emb4) :
    (cubeControlledNeighborhood Q : Set Emb4) ⊆ originalExtensionNeighborhood :=
  (cubeControlledNeighborhood_subset Q).trans cubeDeformationNeighborhood_subset

/-- Restrict the original parameter without making a selection. -/
def cubeControlledToBase (Q : TopologicalSpace.Opens Emb4) :
    C(cubeControlledNeighborhood Q, cubeDeformationNeighborhood) :=
  ⟨fun h => ⟨h.1, cubeControlledNeighborhood_subset Q h.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The same concrete deformation, restricted to the constructed ordinary
compact-open neighbourhood. -/
def originalCubeDeformationWithin (Q : TopologicalSpace.Opens Emb4) :
    C(cubeControlledNeighborhood Q × unitInterval, Emb4) :=
  originalCubeDeformation.comp
    ⟨fun q => (cubeControlledToBase Q q.1, q.2),
      ((cubeControlledToBase Q).continuous.comp continuous_fst).prodMk continuous_snd⟩

@[simp] theorem originalCubeDeformationWithin_apply (Q : TopologicalSpace.Opens Emb4)
    (h : cubeControlledNeighborhood Q) (t : unitInterval) (x : alphaCube 4) :
    (originalCubeDeformationWithin Q (h, t)).1 x =
      (originalLocalExtensionAlexander
        ⟨h.1, cubeControlledNeighborhood_subset_extension Q h.property⟩ (t : ℝ)).symm
          (h.1.1 x) := rfl

theorem originalCubeDeformationWithin_mem (Q : TopologicalSpace.Opens Emb4)
    (h : cubeControlledNeighborhood Q) (t : unitInterval) :
    originalCubeDeformationWithin Q (h, t) ∈ Q := by
  obtain ⟨g, hg, he⟩ := h.property
  have hm := hg (mem_univ t)
  change originalCubeDeformation (g, t) ∈ Q at hm
  have hh : cubeControlledToBase Q h = g := by
    apply Subtype.ext
    exact he.symm
  change originalCubeDeformation (cubeControlledToBase Q h, t) ∈ Q
  rw [hh]
  exact hm

@[simp] theorem originalCubeDeformationWithin_zero (Q : TopologicalSpace.Opens Emb4)
    (h : cubeControlledNeighborhood Q) : originalCubeDeformationWithin Q (h, 0) = h.1 :=
  originalCubeDeformation_zero (cubeControlledToBase Q h)

theorem originalCubeDeformationWithin_one_central (Q : TopologicalSpace.Opens Emb4)
    (h : cubeControlledNeighborhood Q) (x : alphaCube 1) :
    (originalCubeDeformationWithin Q (h, 1)).1
      ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩ = x.1 :=
  originalCubeDeformation_one_central (cubeControlledToBase Q h) x

theorem originalCubeDeformationWithin_boundary (Q : TopologicalSpace.Opens Emb4)
    (h : cubeControlledNeighborhood Q) (t : unitInterval)
    (x : alphaCube 4) (hx : x ∈ cubeFourSourceBoundary) :
    (originalCubeDeformationWithin Q (h, t)).1 x = h.1.1 x :=
  originalCubeDeformation_boundary (cubeControlledToBase Q h) t x hx

theorem originalCubeDeformationWithin_inclusion (Q : TopologicalSpace.Opens Emb4)
    (hQ : alphaEmbeddingInclusion ∈ Q) (t : unitInterval) :
    originalCubeDeformationWithin Q
      (⟨alphaEmbeddingInclusion, inclusion_mem_cubeControlledNeighborhood Q hQ⟩, t) =
        alphaEmbeddingInclusion :=
  originalCubeDeformation_inclusion t

theorem cubeControlledNeighborhood_uniform_close (Q : TopologicalSpace.Opens Emb4)
    (h : cubeControlledNeighborhood Q) (x : alphaCube 4) :
    ‖h.1.1 x - x.1‖ < 1 / 2 :=
  cubeDeformation_uniform_close (cubeControlledToBase Q h) x

/-- Actual k=0 closed-cube deformation, with ordinary neighbourhood control.
Every witness is constructed from the original extension and actual Alexander
family. The boundary and the full original source are retained throughout. -/
theorem exists_original_cube_deformation (Q : TopologicalSpace.Opens Emb4)
    (hQ : alphaEmbeddingInclusion ∈ Q) :
    ∃ (P : TopologicalSpace.Opens Emb4) (hi : alphaEmbeddingInclusion ∈ P)
      (hsub : (P : Set Emb4) ⊆ originalExtensionNeighborhood)
      (Psi : C(P × unitInterval, Emb4)),
      (∀ h t x, (Psi (h, t)).1 x =
        (originalLocalExtensionAlexander ⟨h.1, hsub h.property⟩ (t : ℝ)).symm (h.1.1 x)) ∧
      (∀ h, Psi (h, 0) = h.1) ∧
      (∀ (h : P) (x : alphaCube 1), (Psi (h, 1)).1
        ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩ = x.1) ∧
      (∀ t, Psi (⟨alphaEmbeddingInclusion, hi⟩, t) = alphaEmbeddingInclusion) ∧
      (∀ h t x, x ∈ cubeFourSourceBoundary → (Psi (h, t)).1 x = h.1.1 x) ∧
      (∀ h t, Psi (h, t) ∈ Q) ∧
      (∀ (h : P) (x : alphaCube 4), ‖h.1.1 x - x.1‖ < 1 / 2) :=
  ⟨cubeControlledNeighborhood Q, inclusion_mem_cubeControlledNeighborhood Q hQ,
    cubeControlledNeighborhood_subset_extension Q, originalCubeDeformationWithin Q,
    originalCubeDeformationWithin_apply Q, originalCubeDeformationWithin_zero Q,
    originalCubeDeformationWithin_one_central Q, originalCubeDeformationWithin_inclusion Q hQ,
    originalCubeDeformationWithin_boundary Q, originalCubeDeformationWithin_mem Q,
    cubeControlledNeighborhood_uniform_close Q⟩

end EdwardsKirbyPeriodization
