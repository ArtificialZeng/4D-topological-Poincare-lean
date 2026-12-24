import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleBoundedLift
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.SupportedSlabFamily

noncomputable section

/-! # Deforming the original relative handle embedding

The homeomorphism family is supplied by the actual relative torus lift,
identity extension, full-dimensional radial compactification and Alexander
construction. The source embedding is retained literally throughout.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace EdwardsKirbyRelativeHandle

private theorem supportedFamily_exists :
    ∃ A : handleLiftParameters → unitInterval → HandleSpace ≃ₜ HandleSpace,
      Continuous (fun q : handleLiftParameters × unitInterval × HandleSpace => A q.1 q.2.1 q.2.2) ∧
      Continuous (fun q : handleLiftParameters × unitInterval × HandleSpace =>
        (A q.1 q.2.1).symm q.2.2) ∧
      (∀ p, A p 0 = Homeomorph.refl HandleSpace) ∧
      (∀ p t x, |(x.1 : ℝ)| = 1 → A p t x = x) ∧
      (∀ p t x, 3 ≤ ‖HandleSlabIdentityExtension.coordinateImage x‖ →
        A p t x = x ∧ (A p t).symm x = x) ∧
      (∀ p x, ‖HandleSlabIdentityExtension.coordinateImage x‖ ≤ 3 / 2 →
        ‖HandleSlabIdentityExtension.coordinateImage (handleBoundedLift p x)‖ ≤ 3 / 2 →
        A p 1 x = handleBoundedLift p x) ∧
      (∀ p, handleBoundedLift p = Homeomorph.refl HandleSpace →
        ∀ t, A p t = Homeomorph.refl HandleSpace) :=
  HandleSlabIdentityExtension.exists_supported_side_family handleBoundedLift
    continuous_handleBoundedLift continuous_handleBoundedLift_symm
    handleBoundedLift_fixes_sides handleBoundedLift_dist_bound

def handleSupportedFamily : handleLiftParameters → unitInterval → HandleSpace ≃ₜ HandleSpace :=
  supportedFamily_exists.choose

private theorem supportedFamily_spec :
    let A := handleSupportedFamily;
      Continuous (fun q : handleLiftParameters × unitInterval × HandleSpace => A q.1 q.2.1 q.2.2) ∧
      Continuous (fun q : handleLiftParameters × unitInterval × HandleSpace =>
        (A q.1 q.2.1).symm q.2.2) ∧
      (∀ p, A p 0 = Homeomorph.refl HandleSpace) ∧
      (∀ p t x, |(x.1 : ℝ)| = 1 → A p t x = x) ∧
      (∀ p t x, 3 ≤ ‖HandleSlabIdentityExtension.coordinateImage x‖ →
        A p t x = x ∧ (A p t).symm x = x) ∧
      (∀ p x, ‖HandleSlabIdentityExtension.coordinateImage x‖ ≤ 3 / 2 →
        ‖HandleSlabIdentityExtension.coordinateImage (handleBoundedLift p x)‖ ≤ 3 / 2 →
        A p 1 x = handleBoundedLift p x) ∧
      (∀ p, handleBoundedLift p = Homeomorph.refl HandleSpace →
        ∀ t, A p t = Homeomorph.refl HandleSpace) := supportedFamily_exists.choose_spec

def handleOriginalParameter : C(handleLiftParameters, Emb1) :=
  ⟨fun p => p.1.1, continuous_subtype_val.comp continuous_subtype_val⟩

private theorem supported_symm_fixes_sides (p : handleLiftParameters) (t : unitInterval)
    (x : HandleSpace) (hx : |(x.1 : ℝ)| = 1) : (handleSupportedFamily p t).symm x = x := by
  apply (handleSupportedFamily p t).injective
  exact ((handleSupportedFamily p t).apply_symm_apply x).trans
    (supportedFamily_spec.2.2.2.1 p t x hx).symm

def handleDeformationMap (p : handleLiftParameters) (t : unitInterval) :
    C(HandleSource, HandleSpace) :=
  ⟨fun x => (handleSupportedFamily p t).symm ((handleOriginalParameter p).1 x),
    (handleSupportedFamily p t).symm.continuous.comp (handleOriginalParameter p).1.continuous⟩

private theorem handleDeformationMap_attaching (p : handleLiftParameters) (t : unitInterval)
    (x : HandleSource) (hx : |(x.1 : ℝ)| = 1) :
    handleDeformationMap p t x = inclusion x := by
  change (handleSupportedFamily p t).symm ((handleOriginalParameter p).1 x) = inclusion x
  rw [(handleOriginalParameter p).property.2.2 x hx]
  exact supported_symm_fixes_sides p t (inclusion x) hx

private theorem handleDeformationMap_boundary_iff (p : handleLiftParameters) (t : unitInterval)
    (x : HandleSource) : |((handleDeformationMap p t x).1 : ℝ)| = 1 ↔ |(x.1 : ℝ)| = 1 := by
  constructor
  · intro hx
    have hfixed := supportedFamily_spec.2.2.2.1 p t (handleDeformationMap p t x) hx
    have heq : (handleOriginalParameter p).1 x = handleDeformationMap p t x := by
      change handleSupportedFamily p t
        ((handleSupportedFamily p t).symm ((handleOriginalParameter p).1 x)) = _ at hfixed
      simpa only [Homeomorph.apply_symm_apply] using hfixed
    exact ((handleOriginalParameter p).property.2.1 x).mp (heq.symm ▸ hx)
  · intro hx
    rw [handleDeformationMap_attaching p t x hx]
    exact hx

/-- Actual inverse composition on the entire original source. -/
def handleDeformationEmbedding (p : handleLiftParameters) (t : unitInterval) : Emb1 :=
  ⟨handleDeformationMap p t,
    (handleSupportedFamily p t).symm.injective.comp (handleOriginalParameter p).property.1,
    handleDeformationMap_boundary_iff p t, handleDeformationMap_attaching p t⟩

theorem continuous_handleDeformationEmbedding : Continuous
    (fun q : handleLiftParameters × unitInterval => handleDeformationEmbedding q.1 q.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hp : Continuous (fun q : (handleLiftParameters × unitInterval) × HandleSource => q.1.1) :=
    continuous_fst.comp continuous_fst
  have ht : Continuous (fun q : (handleLiftParameters × unitInterval) × HandleSource => q.1.2) :=
    continuous_snd.comp continuous_fst
  have he : Continuous (fun q : (handleLiftParameters × unitInterval) × HandleSource =>
      (handleOriginalParameter q.1.1).1 q.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp
      (handleOriginalParameter.continuous.comp hp)).prodMk continuous_snd)
  exact supportedFamily_spec.2.1.comp (hp.prodMk (ht.prodMk he))

def handleDeformationRaw : C(handleLiftParameters × unitInterval, Emb1) :=
  ⟨fun q => handleDeformationEmbedding q.1 q.2, continuous_handleDeformationEmbedding⟩

@[simp] theorem handleDeformationRaw_zero (p : handleLiftParameters) :
    handleDeformationRaw (p, 0) = handleOriginalParameter p := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change (handleSupportedFamily p 0).symm ((handleOriginalParameter p).1 x) = _
  rw [show handleSupportedFamily p 0 = Homeomorph.refl HandleSpace from supportedFamily_spec.2.2.1 p]
  rfl

@[simp] theorem handleDeformationRaw_inclusion (t : unitInterval) :
    handleDeformationRaw (handleLiftInclusion, t) = inclusionEmbedding := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change (handleSupportedFamily handleLiftInclusion t).symm (inclusion x) = inclusion x
  rw [show handleSupportedFamily handleLiftInclusion t = Homeomorph.refl HandleSpace from
    supportedFamily_spec.2.2.2.2.2.2 handleLiftInclusion handleBoundedLift_inclusion t]
  rfl

private theorem coordinateImage_norm (x : HandleSpace) :
    ‖HandleSlabIdentityExtension.coordinateImage x‖ = max |(x.1 : ℝ)| ‖x.2‖ := by
  rw [HandleSlabIdentityExtension.coordinateImage,
    HandleSlabIdentityExtension.headTail.norm_map, Prod.norm_def, Real.norm_eq_abs]

/-- The entire ambient boundary of the original compact handle is retained. -/
theorem handleDeformationRaw_sourceBoundary (p : handleLiftParameters) (t : unitInterval) :
    EqOn (handleDeformationRaw (p, t)).1 (handleOriginalParameter p).1 sourceBoundary := by
  intro x hx
  rcases hx with hs | ht
  · exact (handleDeformationMap_attaching p t x hs).trans
      ((handleOriginalParameter p).property.2.2 x hs).symm
  · have he := handleLiftOriginal_spatial_error p x
    have hn := norm_le_norm_sub_add x.2.val ((handleOriginalParameter p).1 x).2
    rw [norm_sub_rev, ht] at hn
    have himage : 3 ≤ ‖HandleSlabIdentityExtension.coordinateImage
        ((handleOriginalParameter p).1 x)‖ := by
      rw [coordinateImage_norm]
      apply le_trans _ (le_max_right _ _)
      change ‖((handleOriginalParameter p).1 x).2 - x.2.val‖ < 1 / 4 at he
      linarith
    exact (supportedFamily_spec.2.2.2.2.1 p t ((handleOriginalParameter p).1 x) himage).2

/-- The whole central unit handle is fixed at the terminal time. -/
theorem handleDeformationRaw_one_central (p : handleLiftParameters) (x : HandleSource)
    (hx : ‖x.2.val‖ ≤ 1) : (handleDeformationRaw (p, 1)).1 x = inclusion x := by
  let q : Side × Metric.closedBall (0 : Spatial) 2 :=
    (x.1, ⟨x.2.val, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩)
  have hq : handleCubeTwoInFour q = x := by
    apply Prod.ext rfl
    apply Subtype.ext
    rfl
  have hcentral : handleBoundedLift p (inclusion x) = (handleOriginalParameter p).1 x := by
    simpa only [hq, handleLiftOriginal, handleOriginalParameter] using handleBoundedLift_central p q
  have hsource : ‖HandleSlabIdentityExtension.coordinateImage (inclusion x)‖ ≤ 3 / 2 := by
    rw [coordinateImage_norm]
    apply max_le
    · exact (abs_le.mpr x.1.property).trans (by norm_num)
    · exact hx.trans (by norm_num)
  have htarget : ‖HandleSlabIdentityExtension.coordinateImage
      (handleBoundedLift p (inclusion x))‖ ≤ 3 / 2 := by
    rw [hcentral, coordinateImage_norm]
    apply max_le
    · exact (abs_le.mpr ((handleOriginalParameter p).1 x).1.property).trans (by norm_num)
    · have he := handleLiftOriginal_spatial_error p x
      change ‖((handleOriginalParameter p).1 x).2 - x.2.val‖ < 1 / 4 at he
      have hn := norm_le_norm_sub_add ((handleOriginalParameter p).1 x).2 x.2.val
      linarith
  have heq : handleSupportedFamily p 1 (inclusion x) = (handleOriginalParameter p).1 x :=
    (supportedFamily_spec.2.2.2.2.2.1 p (inclusion x) hsource htarget).trans hcentral
  change (handleSupportedFamily p 1).symm ((handleOriginalParameter p).1 x) = inclusion x
  rw [← heq, Homeomorph.symm_apply_apply]

private theorem isOpenEmbedding_handleOriginalParameter : IsOpenEmbedding handleOriginalParameter :=
  isOpenEmbedding_handleLiftOriginal

/-- Flatten the actual nested open restrictions back into the original Emb1. -/
def originalHandleNeighborhood : TopologicalSpace.Opens Emb1 :=
  ⟨range handleOriginalParameter, isOpenEmbedding_handleOriginalParameter.isOpen_range⟩

private def handleOriginalEquiv : handleLiftParameters ≃ₜ originalHandleNeighborhood :=
  isOpenEmbedding_handleOriginalParameter.isEmbedding.toHomeomorph

theorem inclusion_mem_originalHandleNeighborhood : inclusionEmbedding ∈ originalHandleNeighborhood :=
  ⟨handleLiftInclusion, rfl⟩

def originalHandleDeformation : C(originalHandleNeighborhood × unitInterval, Emb1) :=
  handleDeformationRaw.comp
    ⟨fun q => (handleOriginalEquiv.symm q.1, q.2),
      (handleOriginalEquiv.symm.continuous.comp continuous_fst).prodMk continuous_snd⟩

private theorem originalParameter_equiv_symm (e : originalHandleNeighborhood) :
    handleOriginalParameter (handleOriginalEquiv.symm e) = e.val :=
  congrArg Subtype.val (handleOriginalEquiv.apply_symm_apply e)

@[simp] theorem originalHandleDeformation_zero (e : originalHandleNeighborhood) :
    originalHandleDeformation (e, 0) = e.val := by
  change handleDeformationRaw (handleOriginalEquiv.symm e, 0) = e.val
  rw [handleDeformationRaw_zero, originalParameter_equiv_symm]

theorem originalHandleDeformation_sourceBoundary (e : originalHandleNeighborhood) (t : unitInterval) :
    EqOn (originalHandleDeformation (e, t)).1 e.val.1 sourceBoundary := by
  change EqOn (handleDeformationRaw (handleOriginalEquiv.symm e, t)).1 e.val.1 sourceBoundary
  simpa only [originalParameter_equiv_symm] using
    handleDeformationRaw_sourceBoundary (handleOriginalEquiv.symm e) t

theorem originalHandleDeformation_one_central (e : originalHandleNeighborhood) (x : HandleSource)
    (hx : ‖x.2.val‖ ≤ 1) : (originalHandleDeformation (e, 1)).1 x = inclusion x :=
  handleDeformationRaw_one_central (handleOriginalEquiv.symm e) x hx

@[simp] theorem originalHandleDeformation_inclusion (t : unitInterval) :
    originalHandleDeformation (⟨inclusionEmbedding, inclusion_mem_originalHandleNeighborhood⟩, t) =
      inclusionEmbedding := by
  have h : handleOriginalEquiv.symm
      ⟨inclusionEmbedding, inclusion_mem_originalHandleNeighborhood⟩ = handleLiftInclusion := by
    apply handleOriginalEquiv.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  change handleDeformationRaw (_, t) = _
  rw [h, handleDeformationRaw_inclusion]

/-- An actual index-one relative handle deformation in the original
compact-open embedding space, with arbitrary prescribed neighborhood
control. The central spatial radius is one and the outer radius is four. -/
theorem exists_original_handle_deformation (Q : TopologicalSpace.Opens Emb1)
    (hQ : inclusionEmbedding ∈ Q) :
    ∃ (P : TopologicalSpace.Opens Emb1) (hi : inclusionEmbedding ∈ P)
      (Ψ : C(P × unitInterval, Emb1)),
      (∀ e, Ψ (e, 0) = e.val) ∧
      (∀ e x, ‖x.2.val‖ ≤ 1 → (Ψ (e, 1)).1 x = inclusion x) ∧
      (∀ e t, EqOn (Ψ (e, t)).1 e.val.1 sourceBoundary) ∧
      (∀ t, Ψ (⟨inclusionEmbedding, hi⟩, t) = inclusionEmbedding) ∧
      (∀ e t, Ψ (e, t) ∈ Q) := by
  let R : TopologicalSpace.Opens originalHandleNeighborhood :=
    ⟨{e | MapsTo (originalHandleDeformation.curry e) univ Q},
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Q.isOpen).preimage
        originalHandleDeformation.curry.continuous⟩
  have hR : (⟨inclusionEmbedding, inclusion_mem_originalHandleNeighborhood⟩ :
      originalHandleNeighborhood) ∈ R := by
    intro t _
    change originalHandleDeformation (_, t) ∈ Q
    rw [originalHandleDeformation_inclusion]
    exact hQ
  let P : TopologicalSpace.Opens Emb1 :=
    ⟨Subtype.val '' (R : Set originalHandleNeighborhood),
      originalHandleNeighborhood.isOpenEmbedding'.isOpenMap _ R.isOpen⟩
  have hi : inclusionEmbedding ∈ P :=
    ⟨⟨inclusionEmbedding, inclusion_mem_originalHandleNeighborhood⟩, hR, rfl⟩
  have hsub : (P : Set Emb1) ⊆ originalHandleNeighborhood := by
    rintro e ⟨p, _, rfl⟩
    exact p.property
  let toBase : C(P, originalHandleNeighborhood) :=
    ⟨fun e => ⟨e.val, hsub e.property⟩, continuous_subtype_val.subtype_mk _⟩
  let Ψ : C(P × unitInterval, Emb1) := originalHandleDeformation.comp
    ⟨fun q => (toBase q.1, q.2),
      (toBase.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨P, hi, Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    exact originalHandleDeformation_zero (toBase e)
  · intro e x hx
    exact originalHandleDeformation_one_central (toBase e) x hx
  · intro e t
    exact originalHandleDeformation_sourceBoundary (toBase e) t
  · intro t
    exact originalHandleDeformation_inclusion t
  · intro e t
    obtain ⟨g, hg, he⟩ := e.property
    have hm := hg (mem_univ t)
    change originalHandleDeformation (g, t) ∈ Q at hm
    have hbase : toBase e = g := Subtype.ext he.symm
    change originalHandleDeformation (toBase e, t) ∈ Q
    rw [hbase]
    exact hm

end EdwardsKirbyRelativeHandle
