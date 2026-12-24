import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexThreeSupportedFamily

noncomputable section

/-! Actual original-index-three deformation. The bounded producer, full
radial/Alexander family, same-original-e composition and arbitrary compact-time
neighbourhood control are all constructed here with no output certificate input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Topology Function
open scoped ContinuousMap
namespace EdwardsKirbyIndexThree

def originalParameter3 : C(liftParameters3, Emb3) :=
  ⟨fun p => p.1.1, continuous_subtype_val.comp continuous_subtype_val⟩

private theorem supported_symm_fixes_sides (p : liftParameters3) (t : unitInterval)
    (x : M3) (hx : attachingBoundary x.1) : (supportedFamily3 p t).symm x = x := by
  apply (supportedFamily3 p t).injective
  exact ((supportedFamily3 p t).apply_symm_apply x).trans
    (supportedFamily3_spec.2.2.2.1 p t x hx).symm

def deformationMap3 (p : liftParameters3) (t : unitInterval) :
    C(K3, M3) :=
  ⟨fun x => (supportedFamily3 p t).symm ((originalParameter3 p).1 x),
    (supportedFamily3 p t).symm.continuous.comp (originalParameter3 p).1.continuous⟩

private theorem deformationMap3_attaching (p : liftParameters3) (t : unitInterval)
    (x : K3) (hx : attachingBoundary x.1) :
    deformationMap3 p t x = inclusion3 x := by
  change (supportedFamily3 p t).symm ((originalParameter3 p).1 x) = inclusion3 x
  rw [(originalParameter3 p).property.2.2 x hx]
  exact supported_symm_fixes_sides p t (inclusion3 x) hx

private theorem deformationMap3_boundary_iff (p : liftParameters3) (t : unitInterval)
    (x : K3) : attachingBoundary (deformationMap3 p t x).1 ↔ attachingBoundary x.1 := by
  constructor
  · intro hx
    have hfixed := supportedFamily3_spec.2.2.2.1 p t (deformationMap3 p t x) hx
    have heq : (originalParameter3 p).1 x = deformationMap3 p t x := by
      change supportedFamily3 p t
        ((supportedFamily3 p t).symm ((originalParameter3 p).1 x)) = _ at hfixed
      simpa only [Homeomorph.apply_symm_apply] using hfixed
    exact ((originalParameter3 p).property.2.1 x).mp (heq.symm ▸ hx)
  · intro hx
    rw [deformationMap3_attaching p t x hx]
    exact hx

/-- Actual inverse composition on the entire original source. -/
def deformationEmbedding3 (p : liftParameters3) (t : unitInterval) : Emb3 :=
  ⟨deformationMap3 p t,
    (supportedFamily3 p t).symm.injective.comp (originalParameter3 p).property.1,
    deformationMap3_boundary_iff p t, deformationMap3_attaching p t⟩

theorem continuous_deformationEmbedding3 : Continuous
    (fun q : liftParameters3 × unitInterval => deformationEmbedding3 q.1 q.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hp : Continuous (fun q : (liftParameters3 × unitInterval) × K3 => q.1.1) :=
    continuous_fst.comp continuous_fst
  have ht : Continuous (fun q : (liftParameters3 × unitInterval) × K3 => q.1.2) :=
    continuous_snd.comp continuous_fst
  have he : Continuous (fun q : (liftParameters3 × unitInterval) × K3 =>
      (originalParameter3 q.1.1).1 q.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp
      (originalParameter3.continuous.comp hp)).prodMk continuous_snd)
  exact supportedFamily3_spec.2.1.comp (hp.prodMk (ht.prodMk he))

def deformationRaw3 : C(liftParameters3 × unitInterval, Emb3) :=
  ⟨fun q => deformationEmbedding3 q.1 q.2, continuous_deformationEmbedding3⟩

@[simp] theorem deformationRaw3_zero (p : liftParameters3) :
    deformationRaw3 (p, 0) = originalParameter3 p := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change (supportedFamily3 p 0).symm ((originalParameter3 p).1 x) = _
  rw [show supportedFamily3 p 0 = Homeomorph.refl M3 from supportedFamily3_spec.2.2.1 p]
  rfl

@[simp] theorem deformationRaw3_inclusion (t : unitInterval) :
    deformationRaw3 (liftInclusion3, t) = inclusionEmbedding3 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change (supportedFamily3 liftInclusion3 t).symm (inclusion3 x) = inclusion3 x
  rw [show supportedFamily3 liftInclusion3 t = Homeomorph.refl M3 from
    supportedFamily3_spec.2.2.2.2.2.2 liftInclusion3 boundedLift3_inclusion t]
  rfl

/-- The entire ambient boundary of the original compact handle is retained. -/
theorem deformationRaw3_sourceBoundary (p : liftParameters3) (t : unitInterval) :
    EqOn (deformationRaw3 (p, t)).val (originalParameter3 p).val sourceBoundary3 := by
  intro x hx
  rcases hx with hs | ht
  · exact (deformationMap3_attaching p t x hs).trans
      ((originalParameter3 p).property.2.2 x hs).symm
  · have he := liftOriginal3_transverse_error p x
    have hn : |x.2.val| ≤ |((originalParameter3 p).val x).2 - x.2.val| +
        |((originalParameter3 p).val x).2| := by
      have h := norm_le_norm_sub_add x.2.val ((originalParameter3 p).val x).2
      change |x.2.val| ≤ |x.2.val - ((originalParameter3 p).val x).2| +
        |((originalParameter3 p).val x).2| at h
      rw [abs_sub_comm x.2.val ((originalParameter3 p).val x).2] at h
      exact h
    rw [ht] at hn
    have himage : 3 ≤ ‖coordinateImage3 ((originalParameter3 p).val x)‖ := by
      rw [coordinateImage3_norm]
      apply le_trans _ (le_max_right _ _)
      change |((originalParameter3 p).val x).2 - x.2.val| < 1 / 4 at he
      linarith
    exact (supportedFamily3_spec.2.2.2.2.1 p t ((originalParameter3 p).val x) himage).2

/-- The whole Side^3 times the central transverse unit interval is fixed at
the terminal time. Both full four-dimensional endpoint norm bounds are proved. -/
theorem deformationRaw3_one_central (p : liftParameters3) (x : K3)
    (hx : |x.2.val| ≤ 1) : (deformationRaw3 (p, 1)).val x = inclusion3 x := by
  let q : SideTriple × Metric.closedBall (0 : ℝ) 2 :=
    (x.1, ⟨x.2.val, by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      linarith⟩)
  have hq : cubeTwoInFour3 q = x := by
    apply Prod.ext rfl
    apply Subtype.ext
    rfl
  have hcentral : boundedLift3 p (inclusion3 x) = (originalParameter3 p).val x := by
    simpa only [hq, liftOriginal3, originalParameter3] using boundedLift3_central p q
  have hsource : ‖coordinateImage3 (inclusion3 x)‖ ≤ 3 / 2 := by
    rw [coordinateImage3_norm]
    exact max_le ((coordinateImage3_side_bound (inclusion3 x)).trans (by norm_num))
      (hx.trans (by norm_num))
  have htarget : ‖coordinateImage3 (boundedLift3 p (inclusion3 x))‖ ≤ 3 / 2 := by
    rw [hcentral, coordinateImage3_norm]
    apply max_le ((coordinateImage3_side_bound ((originalParameter3 p).val x)).trans (by norm_num))
    have he := liftOriginal3_transverse_error p x
    change |((originalParameter3 p).val x).2 - x.2.val| < 1 / 4 at he
    have hn : |((originalParameter3 p).val x).2| ≤
        |((originalParameter3 p).val x).2 - x.2.val| + |x.2.val| := by
      simpa only [Real.norm_eq_abs] using
        (norm_le_norm_sub_add ((originalParameter3 p).val x).2 x.2.val)
    linarith
  have heq : supportedFamily3 p 1 (inclusion3 x) = (originalParameter3 p).val x :=
    (supportedFamily3_spec.2.2.2.2.2.1 p (inclusion3 x) hsource htarget).trans hcentral
  change (supportedFamily3 p 1).symm ((originalParameter3 p).val x) = inclusion3 x
  rw [← heq, Homeomorph.symm_apply_apply]

private theorem isOpenEmbedding_originalParameter3 : IsOpenEmbedding originalParameter3 :=
  isOpenEmbedding_liftOriginal3

/-- Flatten the actual nested open restrictions back into the original Emb3. -/
def originalNeighborhood3 : TopologicalSpace.Opens Emb3 :=
  ⟨range originalParameter3, isOpenEmbedding_originalParameter3.isOpen_range⟩

private def originalEquiv3 : liftParameters3 ≃ₜ originalNeighborhood3 :=
  isOpenEmbedding_originalParameter3.isEmbedding.toHomeomorph

theorem inclusion_mem_originalNeighborhood3 : inclusionEmbedding3 ∈ originalNeighborhood3 :=
  ⟨liftInclusion3, rfl⟩

def originalDeformation3 : C(originalNeighborhood3 × unitInterval, Emb3) :=
  deformationRaw3.comp
    ⟨fun q => (originalEquiv3.symm q.1, q.2),
      (originalEquiv3.symm.continuous.comp continuous_fst).prodMk continuous_snd⟩

private theorem originalParameter_equiv_symm (e : originalNeighborhood3) :
    originalParameter3 (originalEquiv3.symm e) = e.val :=
  congrArg Subtype.val (originalEquiv3.apply_symm_apply e)

@[simp] theorem originalDeformation3_zero (e : originalNeighborhood3) :
    originalDeformation3 (e, 0) = e.val := by
  change deformationRaw3 (originalEquiv3.symm e, 0) = e.val
  rw [deformationRaw3_zero, originalParameter_equiv_symm]

theorem originalDeformation3_sourceBoundary (e : originalNeighborhood3) (t : unitInterval) :
    EqOn (originalDeformation3 (e, t)).1 e.val.1 sourceBoundary3 := by
  change EqOn (deformationRaw3 (originalEquiv3.symm e, t)).1 e.val.1 sourceBoundary3
  simpa only [originalParameter_equiv_symm] using
    deformationRaw3_sourceBoundary (originalEquiv3.symm e) t

theorem originalDeformation3_one_central (e : originalNeighborhood3) (x : K3)
    (hx : |x.2.val| ≤ 1) : (originalDeformation3 (e, 1)).1 x = inclusion3 x :=
  deformationRaw3_one_central (originalEquiv3.symm e) x hx

@[simp] theorem originalDeformation3_inclusion (t : unitInterval) :
    originalDeformation3 (⟨inclusionEmbedding3, inclusion_mem_originalNeighborhood3⟩, t) =
      inclusionEmbedding3 := by
  have h : originalEquiv3.symm
      ⟨inclusionEmbedding3, inclusion_mem_originalNeighborhood3⟩ = liftInclusion3 := by
    apply originalEquiv3.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  change deformationRaw3 (_, t) = _
  rw [h, deformationRaw3_inclusion]

/-- An actual index-three relative handle deformation in the original
compact-open embedding space, with arbitrary prescribed neighborhood
control. The central transverse radius is one and the outer radius is four. -/
theorem exists_original_indexThree_deformation (Q : TopologicalSpace.Opens Emb3)
    (hQ : inclusionEmbedding3 ∈ Q) :
    ∃ (P : TopologicalSpace.Opens Emb3) (hi : inclusionEmbedding3 ∈ P)
      (Ψ : C(P × unitInterval, Emb3)),
      (∀ e, Ψ (e, 0) = e.val) ∧
      (∀ e x, |x.2.val| ≤ 1 → (Ψ (e, 1)).1 x = inclusion3 x) ∧
      (∀ e t, EqOn (Ψ (e, t)).1 e.val.1 sourceBoundary3) ∧
      (∀ t, Ψ (⟨inclusionEmbedding3, hi⟩, t) = inclusionEmbedding3) ∧
      (∀ e t, Ψ (e, t) ∈ Q) := by
  let R : TopologicalSpace.Opens originalNeighborhood3 :=
    ⟨{e | MapsTo (originalDeformation3.curry e) univ Q},
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Q.isOpen).preimage
        originalDeformation3.curry.continuous⟩
  have hR : (⟨inclusionEmbedding3, inclusion_mem_originalNeighborhood3⟩ :
      originalNeighborhood3) ∈ R := by
    intro t _
    change originalDeformation3 (_, t) ∈ Q
    rw [originalDeformation3_inclusion]
    exact hQ
  let P : TopologicalSpace.Opens Emb3 :=
    ⟨Subtype.val '' (R : Set originalNeighborhood3),
      originalNeighborhood3.isOpenEmbedding'.isOpenMap _ R.isOpen⟩
  have hi : inclusionEmbedding3 ∈ P :=
    ⟨⟨inclusionEmbedding3, inclusion_mem_originalNeighborhood3⟩, hR, rfl⟩
  have hsub : (P : Set Emb3) ⊆ originalNeighborhood3 := by
    rintro e ⟨p, _, rfl⟩
    exact p.property
  let toBase : C(P, originalNeighborhood3) :=
    ⟨fun e => ⟨e.val, hsub e.property⟩, continuous_subtype_val.subtype_mk _⟩
  let Ψ : C(P × unitInterval, Emb3) := originalDeformation3.comp
    ⟨fun q => (toBase q.1, q.2),
      (toBase.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨P, hi, Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    exact originalDeformation3_zero (toBase e)
  · intro e x hx
    exact originalDeformation3_one_central (toBase e) x hx
  · intro e t
    exact originalDeformation3_sourceBoundary (toBase e) t
  · intro t
    exact originalDeformation3_inclusion t
  · intro e t
    obtain ⟨g, hg, he⟩ := e.property
    have hm := hg (mem_univ t)
    change originalDeformation3 (g, t) ∈ Q at hm
    have hbase : toBase e = g := Subtype.ext he.symm
    change originalDeformation3 (toBase e, t) ∈ Q
    rw [hbase]
    exact hm

end EdwardsKirbyIndexThree
