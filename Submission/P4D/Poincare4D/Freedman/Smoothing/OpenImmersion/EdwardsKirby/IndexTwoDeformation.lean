import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexTwoBoundedLift
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.MultiCoordinateSupportedFamily

noncomputable section

/-! The actual index-two deformation of the original mixed-coordinate Emb2.
The complete terminal Alexander specification is consumed, including its
central two-norm law, exterior support, initial value and identity parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace EdwardsKirbyMultiHandle
open Set Topology Function EdwardsKirbyRelativeHandle
open scoped ContinuousMap

private theorem carrier_presentation : indexTwoCarrier =
    MultiCoordinateBlock.carrier MultiCoordinateBlock.indexTwo := by
  ext x
  exact (MultiCoordinateBlock.indexTwo_coordinates x).symm

private def blockPresentation : Space2 ≃ₜ MultiCoordinateBlock.IndexTwoBlock :=
  indexTwoBlockHomeomorph.trans (Homeomorph.setCongr carrier_presentation)

private theorem blockPresentation_isometry : Isometry blockPresentation :=
  isometry_indexTwoBlockHomeomorph

private def coordinateImage2 (x : Space2) : Fin 4 → ℝ := (blockPresentation x).val

private theorem blockPresentation_boundary (x : Space2) :
    blockPresentation x ∈ MultiCoordinateBlock.boundary MultiCoordinateBlock.indexTwo ↔
      sideBoundary x.1 := by
  change (∃ i ∈ ({0, 1} : Finset (Fin 4)),
    |(indexTwoBlockHomeomorph x).val i| = 1) ↔ sideBoundary x.1
  simpa only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] using
    (indexTwoBlockHomeomorph_boundary x).symm

@[irreducible] private def blockLift (p : indexTwoLiftParameters) :
    MultiCoordinateBlock.IndexTwoBlock ≃ₜ MultiCoordinateBlock.IndexTwoBlock :=
  blockPresentation.symm.trans ((indexTwoBoundedLift p).trans blockPresentation)

private theorem blockLift_apply (p : indexTwoLiftParameters) (x : MultiCoordinateBlock.IndexTwoBlock) :
    blockLift p x = blockPresentation (indexTwoBoundedLift p (blockPresentation.symm x)) := by
  unfold blockLift
  rfl

private theorem blockLift_symm_apply (p : indexTwoLiftParameters) (x : MultiCoordinateBlock.IndexTwoBlock) :
    (blockLift p).symm x = blockPresentation ((indexTwoBoundedLift p).symm (blockPresentation.symm x)) := by
  unfold blockLift
  rfl

private theorem continuous_conjugate {A B P : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]
    (e : A ≃ₜ B) (H : P → A ≃ₜ A)
    (hc : Continuous (fun p : P × A => H p.1 p.2)) :
    Continuous (fun p : P × B => e (H p.1 (e.symm p.2))) :=
  e.continuous.comp (hc.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))

private theorem continuous_blockLift : Continuous
    (fun q : indexTwoLiftParameters × MultiCoordinateBlock.IndexTwoBlock => blockLift q.1 q.2) := by
  simpa only [blockLift_apply] using continuous_conjugate blockPresentation
    indexTwoBoundedLift continuous_indexTwoBoundedLift

private theorem continuous_blockLift_symm : Continuous
    (fun q : indexTwoLiftParameters × MultiCoordinateBlock.IndexTwoBlock => (blockLift q.1).symm q.2) := by
  simpa only [blockLift_symm_apply] using continuous_conjugate blockPresentation
    (fun p => (indexTwoBoundedLift p).symm) continuous_indexTwoBoundedLift_symm

private theorem blockLift_fixed (p : indexTwoLiftParameters) (x : MultiCoordinateBlock.IndexTwoBlock)
    (hx : x ∈ MultiCoordinateBlock.boundary MultiCoordinateBlock.indexTwo) : blockLift p x = x := by
  have hy : sideBoundary (blockPresentation.symm x).1 :=
    (blockPresentation_boundary (blockPresentation.symm x)).mp (by simpa using hx)
  rw [blockLift_apply, indexTwoBoundedLift_fixes_sides p _ hy, Homeomorph.apply_symm_apply]

private theorem blockLift_bound (p : indexTwoLiftParameters) (x : MultiCoordinateBlock.IndexTwoBlock) :
    ‖(blockLift p x).val - x.val‖ ≤ 2 := by
  rw [← dist_eq_norm]
  change dist (blockLift p x) x ≤ 2
  rw [blockLift_apply, ← blockPresentation.apply_symm_apply x]
  rw [blockPresentation_isometry.dist_eq]
  exact indexTwoBoundedLift_dist_bound p (blockPresentation.symm x)

private def blockAlexander (p : indexTwoLiftParameters) (t : unitInterval) :
    MultiCoordinateBlock.IndexTwoBlock ≃ₜ MultiCoordinateBlock.IndexTwoBlock :=
  MultiCoordinateBlock.alexander MultiCoordinateBlock.indexTwo
    (blockLift p) (blockLift_fixed p) (blockLift_bound p) t

private theorem blockAlexander_spec :
    Continuous (fun q : indexTwoLiftParameters × unitInterval × MultiCoordinateBlock.IndexTwoBlock =>
      blockAlexander q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : indexTwoLiftParameters × unitInterval × MultiCoordinateBlock.IndexTwoBlock =>
      (blockAlexander q.1 q.2.1).symm q.2.2) ∧
    (∀p, blockAlexander p 0 = Homeomorph.refl _) ∧
    (∀p t x, x ∈ MultiCoordinateBlock.boundary MultiCoordinateBlock.indexTwo →
      blockAlexander p t x = x ∧ (blockAlexander p t).symm x = x) ∧
    (∀p t (x : MultiCoordinateBlock.IndexTwoBlock), 3 ≤ ‖x.val‖ →
      blockAlexander p t x = x ∧ (blockAlexander p t).symm x = x) ∧
    (∀p (x : MultiCoordinateBlock.IndexTwoBlock), ‖x.val‖ ≤ 3/2 → ‖(blockLift p x).val‖ ≤ 3/2 →
      blockAlexander p 1 x = blockLift p x) ∧
    (∀p, blockLift p = Homeomorph.refl _ → ∀t, blockAlexander p t = Homeomorph.refl _) :=
  MultiCoordinateBlock.parametric_alexander_spec MultiCoordinateBlock.indexTwo blockLift
    continuous_blockLift continuous_blockLift_symm blockLift_fixed blockLift_bound

@[irreducible] private def actualAlexander (p : indexTwoLiftParameters) (t : unitInterval) :
    Space2 ≃ₜ Space2 :=
  blockPresentation.trans ((blockAlexander p t).trans blockPresentation.symm)

private theorem actualAlexander_apply (p : indexTwoLiftParameters) (t : unitInterval) (x : Space2) :
    actualAlexander p t x = blockPresentation.symm (blockAlexander p t (blockPresentation x)) := by
  unfold actualAlexander
  rfl

private theorem actualAlexander_symm_apply (p : indexTwoLiftParameters) (t : unitInterval) (x : Space2) :
    (actualAlexander p t).symm x = blockPresentation.symm ((blockAlexander p t).symm (blockPresentation x)) := by
  unfold actualAlexander
  rfl

private theorem supportedFamily_exists :
    ∃ A : indexTwoLiftParameters → unitInterval → Space2 ≃ₜ Space2,
      Continuous (fun q : indexTwoLiftParameters × unitInterval × Space2 => A q.1 q.2.1 q.2.2) ∧
      Continuous (fun q : indexTwoLiftParameters × unitInterval × Space2 => (A q.1 q.2.1).symm q.2.2) ∧
      (∀ p, A p 0 = Homeomorph.refl Space2) ∧
      (∀ p t x, sideBoundary x.1 → A p t x = x) ∧
      (∀ p t x, 3 ≤ ‖coordinateImage2 x‖ → A p t x = x ∧ (A p t).symm x = x) ∧
      (∀ p x, ‖coordinateImage2 x‖ ≤ 3 / 2 →
        ‖coordinateImage2 (indexTwoBoundedLift p x)‖ ≤ 3 / 2 →
        A p 1 x = indexTwoBoundedLift p x) ∧
      (∀ p, indexTwoBoundedLift p = Homeomorph.refl Space2 →
        ∀ t, A p t = Homeomorph.refl Space2) := by
  have hs := blockAlexander_spec
  refine ⟨actualAlexander, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [actualAlexander_apply, Function.comp_def] using blockPresentation.symm.continuous.comp
      (hs.1.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (blockPresentation.continuous.comp (continuous_snd.comp continuous_snd)))))
  · simpa only [actualAlexander_symm_apply, Function.comp_def] using blockPresentation.symm.continuous.comp
      (hs.2.1.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (blockPresentation.continuous.comp (continuous_snd.comp continuous_snd)))))
  · intro p
    apply Homeomorph.ext
    intro x
    rw [actualAlexander_apply, show blockAlexander p 0 = Homeomorph.refl _ from hs.2.2.1 p]
    exact blockPresentation.symm_apply_apply x
  · intro p t x hx
    rw [actualAlexander_apply, (hs.2.2.2.1 p t _ ((blockPresentation_boundary x).mpr hx)).1]
    exact blockPresentation.symm_apply_apply x
  · intro p t x hx
    have he := hs.2.2.2.2.1 p t (blockPresentation x) hx
    constructor
    · rw [actualAlexander_apply, he.1]
      exact blockPresentation.symm_apply_apply x
    · rw [actualAlexander_symm_apply, he.2]
      exact blockPresentation.symm_apply_apply x
  · intro p x hx hy
    have htarget : ‖(blockLift p (blockPresentation x)).val‖ ≤ 3 / 2 := by
      rw [blockLift_apply, Homeomorph.symm_apply_apply]
      exact hy
    rw [actualAlexander_apply, hs.2.2.2.2.2.1 p (blockPresentation x) hx htarget,
      blockLift_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  · intro p hp t
    have hb : blockLift p = Homeomorph.refl _ := by
      apply Homeomorph.ext
      intro x
      rw [blockLift_apply, hp]
      exact blockPresentation.apply_symm_apply x
    have he := hs.2.2.2.2.2.2 p hb t
    apply Homeomorph.ext
    intro x
    rw [actualAlexander_apply, he]
    exact blockPresentation.symm_apply_apply x

/-- The full ambient boundary of the original compact four-dimensional handle. -/
def sourceBoundary2 : Set Source2 := {x | sideBoundary x.1 ∨ ‖x.2.val‖ = 4}

def indexTwoSupportedFamily : indexTwoLiftParameters → unitInterval → Space2 ≃ₜ Space2 :=
  supportedFamily_exists.choose

private theorem supportedFamily_spec :
    let A := indexTwoSupportedFamily;
      Continuous (fun q : indexTwoLiftParameters × unitInterval × Space2 => A q.1 q.2.1 q.2.2) ∧
      Continuous (fun q : indexTwoLiftParameters × unitInterval × Space2 =>
        (A q.1 q.2.1).symm q.2.2) ∧
      (∀ p, A p 0 = Homeomorph.refl Space2) ∧
      (∀ p t x, sideBoundary x.1 → A p t x = x) ∧
      (∀ p t x, 3 ≤ ‖coordinateImage2 x‖ →
        A p t x = x ∧ (A p t).symm x = x) ∧
      (∀ p x, ‖coordinateImage2 x‖ ≤ 3 / 2 →
        ‖coordinateImage2 (indexTwoBoundedLift p x)‖ ≤ 3 / 2 →
        A p 1 x = indexTwoBoundedLift p x) ∧
      (∀ p, indexTwoBoundedLift p = Homeomorph.refl Space2 →
        ∀ t, A p t = Homeomorph.refl Space2) := supportedFamily_exists.choose_spec

def indexTwoOriginalParameter : C(indexTwoLiftParameters, Emb2) :=
  ⟨fun p => p.1.1, continuous_subtype_val.comp continuous_subtype_val⟩

private theorem supported_symm_fixes_sides (p : indexTwoLiftParameters) (t : unitInterval)
    (x : Space2) (hx : sideBoundary x.1) : (indexTwoSupportedFamily p t).symm x = x := by
  apply (indexTwoSupportedFamily p t).injective
  exact ((indexTwoSupportedFamily p t).apply_symm_apply x).trans
    (supportedFamily_spec.2.2.2.1 p t x hx).symm

def indexTwoDeformationMap (p : indexTwoLiftParameters) (t : unitInterval) :
    C(Source2, Space2) :=
  ⟨fun x => (indexTwoSupportedFamily p t).symm ((indexTwoOriginalParameter p).1 x),
    (indexTwoSupportedFamily p t).symm.continuous.comp (indexTwoOriginalParameter p).1.continuous⟩

private theorem indexTwoDeformationMap_attaching (p : indexTwoLiftParameters) (t : unitInterval)
    (x : Source2) (hx : sideBoundary x.1) :
    indexTwoDeformationMap p t x = inclusion2 x := by
  change (indexTwoSupportedFamily p t).symm ((indexTwoOriginalParameter p).1 x) = inclusion2 x
  rw [(indexTwoOriginalParameter p).property.2.2 x hx]
  exact supported_symm_fixes_sides p t (inclusion2 x) hx

private theorem indexTwoDeformationMap_boundary_iff (p : indexTwoLiftParameters) (t : unitInterval)
    (x : Source2) : sideBoundary (indexTwoDeformationMap p t x).1 ↔ sideBoundary x.1 := by
  constructor
  · intro hx
    have hfixed := supportedFamily_spec.2.2.2.1 p t (indexTwoDeformationMap p t x) hx
    have heq : (indexTwoOriginalParameter p).1 x = indexTwoDeformationMap p t x := by
      change indexTwoSupportedFamily p t
        ((indexTwoSupportedFamily p t).symm ((indexTwoOriginalParameter p).1 x)) = _ at hfixed
      simpa only [Homeomorph.apply_symm_apply] using hfixed
    exact ((indexTwoOriginalParameter p).property.2.1 x).mp (heq.symm ▸ hx)
  · intro hx
    rw [indexTwoDeformationMap_attaching p t x hx]
    exact hx

/-- Actual inverse composition on the entire original source. -/
def indexTwoDeformationEmbedding (p : indexTwoLiftParameters) (t : unitInterval) : Emb2 :=
  ⟨indexTwoDeformationMap p t,
    (indexTwoSupportedFamily p t).symm.injective.comp (indexTwoOriginalParameter p).property.1,
    indexTwoDeformationMap_boundary_iff p t, indexTwoDeformationMap_attaching p t⟩

theorem continuous_indexTwoDeformationEmbedding : Continuous
    (fun q : indexTwoLiftParameters × unitInterval => indexTwoDeformationEmbedding q.1 q.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hp : Continuous (fun q : (indexTwoLiftParameters × unitInterval) × Source2 => q.1.1) :=
    continuous_fst.comp continuous_fst
  have ht : Continuous (fun q : (indexTwoLiftParameters × unitInterval) × Source2 => q.1.2) :=
    continuous_snd.comp continuous_fst
  have he : Continuous (fun q : (indexTwoLiftParameters × unitInterval) × Source2 =>
      (indexTwoOriginalParameter q.1.1).1 q.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp
      (indexTwoOriginalParameter.continuous.comp hp)).prodMk continuous_snd)
  exact supportedFamily_spec.2.1.comp (hp.prodMk (ht.prodMk he))

def indexTwoDeformationRaw : C(indexTwoLiftParameters × unitInterval, Emb2) :=
  ⟨fun q => indexTwoDeformationEmbedding q.1 q.2, continuous_indexTwoDeformationEmbedding⟩

@[simp] theorem indexTwoDeformationRaw_zero (p : indexTwoLiftParameters) :
    indexTwoDeformationRaw (p, 0) = indexTwoOriginalParameter p := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change (indexTwoSupportedFamily p 0).symm ((indexTwoOriginalParameter p).1 x) = _
  rw [show indexTwoSupportedFamily p 0 = Homeomorph.refl Space2 from supportedFamily_spec.2.2.1 p]
  rfl

@[simp] theorem indexTwoDeformationRaw_inclusion (t : unitInterval) :
    indexTwoDeformationRaw (indexTwoLiftInclusion, t) = inclusionEmbedding2 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change (indexTwoSupportedFamily indexTwoLiftInclusion t).symm (inclusion2 x) = inclusion2 x
  rw [show indexTwoSupportedFamily indexTwoLiftInclusion t = Homeomorph.refl Space2 from
    supportedFamily_spec.2.2.2.2.2.2 indexTwoLiftInclusion indexTwoBoundedLift_inclusion t]
  rfl

private theorem coordinateImage_norm (x : Space2) :
    ‖coordinateImage2 x‖ = max (max |(x.1.1 : ℝ)| |(x.1.2 : ℝ)|) ‖x.2‖ := by
  change ‖indexTwoCoordinates (((x.1.1 : ℝ), (x.1.2 : ℝ)), x.2)‖ = _
  rw [indexTwoCoordinates.norm_map, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- The entire ambient boundary of the original compact indexTwo is retained. -/
theorem indexTwoDeformationRaw_sourceBoundary2 (p : indexTwoLiftParameters) (t : unitInterval) :
    EqOn (indexTwoDeformationRaw (p, t)).1 (indexTwoOriginalParameter p).1 sourceBoundary2 := by
  intro x hx
  rcases hx with hs | ht
  · exact (indexTwoDeformationMap_attaching p t x hs).trans
      ((indexTwoOriginalParameter p).property.2.2 x hs).symm
  · have he := indexTwoLiftOriginal_spatial_error p x
    have hn := norm_le_norm_sub_add x.2.val ((indexTwoOriginalParameter p).1 x).2
    rw [norm_sub_rev, ht] at hn
    have himage : 3 ≤ ‖coordinateImage2
        ((indexTwoOriginalParameter p).1 x)‖ := by
      rw [coordinateImage_norm]
      apply le_trans _ (le_max_right _ _)
      change ‖((indexTwoOriginalParameter p).1 x).2 - x.2.val‖ < 1 / 4 at he
      linarith
    exact (supportedFamily_spec.2.2.2.2.1 p t ((indexTwoOriginalParameter p).1 x) himage).2

/-- The whole central unit indexTwo is fixed at the terminal time. -/
theorem indexTwoDeformationRaw_one_central (p : indexTwoLiftParameters) (x : Source2)
    (hx : ‖x.2.val‖ ≤ 1) : (indexTwoDeformationRaw (p, 1)).1 x = inclusion2 x := by
  let q : SidePair × Metric.closedBall (0 : Spatial2) 2 :=
    (x.1, ⟨x.2.val, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩)
  have hq : indexTwoCubeTwoInFour q = x := by
    apply Prod.ext rfl
    apply Subtype.ext
    rfl
  have hcentral : indexTwoBoundedLift p (inclusion2 x) = (indexTwoOriginalParameter p).1 x := by
    simpa only [hq, indexTwoLiftOriginal, indexTwoOriginalParameter] using indexTwoBoundedLift_central p q
  have hsource : ‖coordinateImage2 (inclusion2 x)‖ ≤ 3 / 2 := by
    rw [coordinateImage_norm]
    apply max_le
    · exact (max_le (abs_le.mpr x.1.1.property) (abs_le.mpr x.1.2.property)).trans
        (by norm_num)
    · exact hx.trans (by norm_num)
  have htarget : ‖coordinateImage2
      (indexTwoBoundedLift p (inclusion2 x))‖ ≤ 3 / 2 := by
    rw [hcentral, coordinateImage_norm]
    apply max_le
    · exact (max_le (abs_le.mpr ((indexTwoOriginalParameter p).1 x).1.1.property)
        (abs_le.mpr ((indexTwoOriginalParameter p).1 x).1.2.property)).trans (by norm_num)
    · have he := indexTwoLiftOriginal_spatial_error p x
      change ‖((indexTwoOriginalParameter p).1 x).2 - x.2.val‖ < 1 / 4 at he
      have hn := norm_le_norm_sub_add ((indexTwoOriginalParameter p).1 x).2 x.2.val
      linarith
  have heq : indexTwoSupportedFamily p 1 (inclusion2 x) = (indexTwoOriginalParameter p).1 x :=
    (supportedFamily_spec.2.2.2.2.2.1 p (inclusion2 x) hsource htarget).trans hcentral
  change (indexTwoSupportedFamily p 1).symm ((indexTwoOriginalParameter p).1 x) = inclusion2 x
  rw [← heq, Homeomorph.symm_apply_apply]

private theorem isOpenEmbedding_indexTwoOriginalParameter : IsOpenEmbedding indexTwoOriginalParameter :=
  isOpenEmbedding_indexTwoLiftOriginal

/-- Flatten the actual nested open restrictions back into the original Emb2. -/
def originalIndexTwoNeighborhood : TopologicalSpace.Opens Emb2 :=
  ⟨range indexTwoOriginalParameter, isOpenEmbedding_indexTwoOriginalParameter.isOpen_range⟩

private def indexTwoOriginalEquiv : indexTwoLiftParameters ≃ₜ originalIndexTwoNeighborhood :=
  isOpenEmbedding_indexTwoOriginalParameter.isEmbedding.toHomeomorph

theorem inclusion_mem_originalIndexTwoNeighborhood : inclusionEmbedding2 ∈ originalIndexTwoNeighborhood :=
  ⟨indexTwoLiftInclusion, rfl⟩

def originalIndexTwoDeformation : C(originalIndexTwoNeighborhood × unitInterval, Emb2) :=
  indexTwoDeformationRaw.comp
    ⟨fun q => (indexTwoOriginalEquiv.symm q.1, q.2),
      (indexTwoOriginalEquiv.symm.continuous.comp continuous_fst).prodMk continuous_snd⟩

private theorem originalParameter_equiv_symm (e : originalIndexTwoNeighborhood) :
    indexTwoOriginalParameter (indexTwoOriginalEquiv.symm e) = e.val :=
  congrArg Subtype.val (indexTwoOriginalEquiv.apply_symm_apply e)

@[simp] theorem originalIndexTwoDeformation_zero (e : originalIndexTwoNeighborhood) :
    originalIndexTwoDeformation (e, 0) = e.val := by
  change indexTwoDeformationRaw (indexTwoOriginalEquiv.symm e, 0) = e.val
  rw [indexTwoDeformationRaw_zero, originalParameter_equiv_symm]

theorem originalIndexTwoDeformation_sourceBoundary2 (e : originalIndexTwoNeighborhood) (t : unitInterval) :
    EqOn (originalIndexTwoDeformation (e, t)).1 e.val.1 sourceBoundary2 := by
  change EqOn (indexTwoDeformationRaw (indexTwoOriginalEquiv.symm e, t)).1 e.val.1 sourceBoundary2
  simpa only [originalParameter_equiv_symm] using
    indexTwoDeformationRaw_sourceBoundary2 (indexTwoOriginalEquiv.symm e) t

theorem originalIndexTwoDeformation_one_central (e : originalIndexTwoNeighborhood) (x : Source2)
    (hx : ‖x.2.val‖ ≤ 1) : (originalIndexTwoDeformation (e, 1)).1 x = inclusion2 x :=
  indexTwoDeformationRaw_one_central (indexTwoOriginalEquiv.symm e) x hx

@[simp] theorem originalIndexTwoDeformation_inclusion (t : unitInterval) :
    originalIndexTwoDeformation (⟨inclusionEmbedding2, inclusion_mem_originalIndexTwoNeighborhood⟩, t) =
      inclusionEmbedding2 := by
  have h : indexTwoOriginalEquiv.symm
      ⟨inclusionEmbedding2, inclusion_mem_originalIndexTwoNeighborhood⟩ = indexTwoLiftInclusion := by
    apply indexTwoOriginalEquiv.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  change indexTwoDeformationRaw (_, t) = _
  rw [h, indexTwoDeformationRaw_inclusion]

/-- An actual index-two relative indexTwo deformation in the original
compact-open embedding space, with arbitrary prescribed neighborhood
control. The central spatial radius is one and the outer radius is four. -/
theorem exists_original_indexTwo_deformation (Q : TopologicalSpace.Opens Emb2)
    (hQ : inclusionEmbedding2 ∈ Q) :
    ∃ (P : TopologicalSpace.Opens Emb2) (hi : inclusionEmbedding2 ∈ P)
      (Ψ : C(P × unitInterval, Emb2)),
      (∀ e, Ψ (e, 0) = e.val) ∧
      (∀ e x, ‖x.2.val‖ ≤ 1 → (Ψ (e, 1)).1 x = inclusion2 x) ∧
      (∀ e t, EqOn (Ψ (e, t)).1 e.val.1 sourceBoundary2) ∧
      (∀ t, Ψ (⟨inclusionEmbedding2, hi⟩, t) = inclusionEmbedding2) ∧
      (∀ e t, Ψ (e, t) ∈ Q) := by
  let R : TopologicalSpace.Opens originalIndexTwoNeighborhood :=
    ⟨{e | MapsTo (originalIndexTwoDeformation.curry e) univ Q},
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Q.isOpen).preimage
        originalIndexTwoDeformation.curry.continuous⟩
  have hR : (⟨inclusionEmbedding2, inclusion_mem_originalIndexTwoNeighborhood⟩ :
      originalIndexTwoNeighborhood) ∈ R := by
    intro t _
    change originalIndexTwoDeformation (_, t) ∈ Q
    rw [originalIndexTwoDeformation_inclusion]
    exact hQ
  let P : TopologicalSpace.Opens Emb2 :=
    ⟨Subtype.val '' (R : Set originalIndexTwoNeighborhood),
      originalIndexTwoNeighborhood.isOpenEmbedding'.isOpenMap _ R.isOpen⟩
  have hi : inclusionEmbedding2 ∈ P :=
    ⟨⟨inclusionEmbedding2, inclusion_mem_originalIndexTwoNeighborhood⟩, hR, rfl⟩
  have hsub : (P : Set Emb2) ⊆ originalIndexTwoNeighborhood := by
    rintro e ⟨p, _, rfl⟩
    exact p.property
  let toBase : C(P, originalIndexTwoNeighborhood) :=
    ⟨fun e => ⟨e.val, hsub e.property⟩, continuous_subtype_val.subtype_mk _⟩
  let Ψ : C(P × unitInterval, Emb2) := originalIndexTwoDeformation.comp
    ⟨fun q => (toBase q.1, q.2),
      (toBase.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨P, hi, Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    exact originalIndexTwoDeformation_zero (toBase e)
  · intro e x hx
    exact originalIndexTwoDeformation_one_central (toBase e) x hx
  · intro e t
    exact originalIndexTwoDeformation_sourceBoundary2 (toBase e) t
  · intro t
    exact originalIndexTwoDeformation_inclusion t
  · intro e t
    obtain ⟨g, hg, he⟩ := e.property
    have hm := hg (mem_univ t)
    change originalIndexTwoDeformation (g, t) ∈ Q at hm
    have hbase : toBase e = g := Subtype.ext he.symm
    change originalIndexTwoDeformation (toBase e, t) ∈ Q
    rw [hbase]
    exact hm

end EdwardsKirbyMultiHandle
