import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleTorusFamily
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.SmallTorusLift

noncomputable section

/-! Actual bounded lifts of the relative torus family produced from Emb1.
Only the three spatial coordinates are covered; the side is an actual
spatial output, and may change in the interior. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyRelativeHandle
open Set Topology Function EdwardsKirbyPeriodization
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

abbrev SpatialTorus := Fin 3 → PeriodCircle

private def reindexTorus : SideFullTorus 2 ≃ₜ Side × SpatialTorus where
  toFun p := (p.2.1, ![p.1, p.2.2 0, p.2.2 1])
  invFun p := (p.2 0, (p.1, fun i => p.2 i.succ))
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext i
        fin_cases i <;> rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.prodMk (continuous_fst.comp continuous_snd)
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  continuous_invFun := by fun_prop

@[irreducible] private def indexedTorusHomeomorph (e : handleEmbeddingNeighborhood) :
    (Side × SpatialTorus) ≃ₜ (Side × SpatialTorus) :=
  reindexTorus.symm.trans ((handleTorusHomeomorph e).trans reindexTorus)

private theorem indexed_apply (e : handleEmbeddingNeighborhood) (y : Side × SpatialTorus) :
    indexedTorusHomeomorph e y = reindexTorus (handleTorusHomeomorph e (reindexTorus.symm y)) := by
  unfold indexedTorusHomeomorph
  rfl

private theorem indexed_symm_apply (e : handleEmbeddingNeighborhood) (y : Side × SpatialTorus) :
    (indexedTorusHomeomorph e).symm y =
      reindexTorus ((handleTorusHomeomorph e).symm (reindexTorus.symm y)) := by
  unfold indexedTorusHomeomorph
  rfl

private theorem continuous_reindexed {A B Q : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q]
    (e : A ≃ₜ B) (H : Q → A ≃ₜ A)
    (hc : Continuous (fun p : Q × A => H p.1 p.2)) :
    Continuous (fun p : Q × B => e (H p.1 (e.symm p.2))) :=
  e.continuous.comp (hc.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))

private theorem continuous_indexed : Continuous
    (fun p : handleEmbeddingNeighborhood × (Side × SpatialTorus) =>
      indexedTorusHomeomorph p.1 p.2) := by
  simpa only [indexed_apply] using
    continuous_reindexed reindexTorus handleTorusHomeomorph continuous_handleTorusHomeomorph

private theorem continuous_indexed_symm : Continuous
    (fun p : handleEmbeddingNeighborhood × (Side × SpatialTorus) =>
      (indexedTorusHomeomorph p.1).symm p.2) := by
  simpa only [indexed_symm_apply] using
    continuous_reindexed reindexTorus (fun e => (handleTorusHomeomorph e).symm)
      continuous_handleTorusHomeomorph_symm

private theorem indexed_inclusion : indexedTorusHomeomorph handleInclusionParameter =
    Homeomorph.refl (Side × SpatialTorus) := by
  apply Homeomorph.ext
  intro y
  rw [indexed_apply, handleTorusHomeomorph_inclusion]
  exact reindexTorus.apply_symm_apply y

private def torusSmallSet : Set handleEmbeddingNeighborhood :=
  {p | ∀ y : Side × SpatialTorus, ∀ i : Fin 3,
    (indexedTorusHomeomorph p y).2 i - y.2 i ∈ SmallTorusLift.smallChart.target}

private theorem isOpen_torusSmallSet : IsOpen torusSmallSet := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have ho : IsOpen {q : handleEmbeddingNeighborhood × (Side × SpatialTorus) |
      ∀ i : Fin 3, (indexedTorusHomeomorph q.1 q.2).2 i - q.2.2 i ∈
        SmallTorusLift.smallChart.target} := by
    have heq : {q : handleEmbeddingNeighborhood × (Side × SpatialTorus) |
        ∀ i : Fin 3, (indexedTorusHomeomorph q.1 q.2).2 i - q.2.2 i ∈
          SmallTorusLift.smallChart.target} =
        ⋂ i : Fin 3, (fun q : handleEmbeddingNeighborhood × (Side × SpatialTorus) =>
          (indexedTorusHomeomorph q.1 q.2).2 i - q.2.2 i) ⁻¹' SmallTorusLift.smallChart.target := by
      ext q
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => SmallTorusLift.smallChart.open_target.preimage
      ((((continuous_apply i).comp continuous_snd).comp continuous_indexed).sub
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
  have he := (isCompact_univ : IsCompact (univ : Set (Side × SpatialTorus))).eventually_forall_of_forall_eventually (x₀ := p)
      (P := fun p y => ∀ i : Fin 3,
        (indexedTorusHomeomorph p y).2 i - y.2 i ∈ SmallTorusLift.smallChart.target)
      (fun y _ => ho.mem_nhds (hp y))
  simpa only [torusSmallSet, Filter.Eventually, mem_univ, forall_true_left] using he

/-- Both actual uniform conditions come from the original inclusion. -/
def handleLiftParameters : TopologicalSpace.Opens handleEmbeddingNeighborhood :=
  ⟨torusSmallSet ∩ Subtype.val ⁻¹' (collarNeighborhood : Set Emb1),
    isOpen_torusSmallSet.inter (collarNeighborhood.isOpen.preimage continuous_subtype_val)⟩

theorem inclusion_mem_handleLiftParameters : handleInclusionParameter ∈ handleLiftParameters := by
  refine ⟨?_, inclusion_mem_collarNeighborhood⟩
  intro y i
  simpa [indexed_inclusion] using SmallTorusLift.zero_mem_target

def handleLiftInclusion : handleLiftParameters :=
  ⟨handleInclusionParameter, inclusion_mem_handleLiftParameters⟩

private def spatialCover (z : Spatial) : SpatialTorus := fun i => (z i : PeriodCircle)

private theorem continuous_spatialCover : Continuous spatialCover :=
  continuous_pi fun i => (AddCircle.continuous_mk' (8 : ℝ)).comp (continuous_apply i)

private def sideCover (x : HandleSpace) : Side × SpatialTorus := (x.1, spatialCover x.2)

private theorem continuous_sideCover : Continuous sideCover :=
  continuous_fst.prodMk (continuous_spatialCover.comp continuous_snd)

private def displacement (p : handleLiftParameters) (y : Side × SpatialTorus) : Spatial :=
  fun i => SmallTorusLift.smallChart.symm ((indexedTorusHomeomorph p.1 y).2 i - y.2 i)

private theorem displacement_abs_lt (p : handleLiftParameters) (y : Side × SpatialTorus) (i : Fin 3) :
    |displacement p y i| < 1 := SmallTorusLift.chart_symm_abs_lt (p.property.1 y i)

private theorem displacement_norm_lt (p : handleLiftParameters) (y : Side × SpatialTorus) :
    ‖displacement p y‖ < 1 :=
  (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
    (fun i => by simpa only [Real.norm_eq_abs] using displacement_abs_lt p y i)

private theorem cover_displacement (p : handleLiftParameters) (y : Side × SpatialTorus) :
    spatialCover (displacement p y) = (indexedTorusHomeomorph p.1 y).2 - y.2 := by
  funext i
  exact SmallTorusLift.smallChart.right_inv (p.property.1 y i)

private theorem continuous_displacement : Continuous
    (fun q : handleLiftParameters × (Side × SpatialTorus) => displacement q.1 q.2) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun q : handleLiftParameters × (Side × SpatialTorus) =>
      (indexedTorusHomeomorph q.1.1 q.2).2 i - q.2.2 i) :=
    ((((continuous_apply i).comp continuous_snd).comp continuous_indexed).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).sub
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  exact SmallTorusLift.smallChart.continuousOn_symm.comp_continuous hc
    (fun q => q.1.property.1 q.2 i)

private def liftForward (p : handleLiftParameters) (x : HandleSpace) : HandleSpace :=
  ((indexedTorusHomeomorph p.1 (sideCover x)).1, x.2 + displacement p (sideCover x))

private def liftBackward (p : handleLiftParameters) (y : HandleSpace) : HandleSpace :=
  (((indexedTorusHomeomorph p.1).symm (sideCover y)).1,
    y.2 - displacement p ((indexedTorusHomeomorph p.1).symm (sideCover y)))

private theorem cover_forward (p : handleLiftParameters) (x : HandleSpace) :
    sideCover (liftForward p x) = indexedTorusHomeomorph p.1 (sideCover x) := by
  apply Prod.ext
  · rfl
  · change spatialCover x.2 + spatialCover (displacement p (sideCover x)) = _
    rw [cover_displacement]
    change (sideCover x).2 + ((indexedTorusHomeomorph p.1 (sideCover x)).2 - (sideCover x).2) = _
    abel

private theorem cover_backward (p : handleLiftParameters) (y : HandleSpace) :
    sideCover (liftBackward p y) = (indexedTorusHomeomorph p.1).symm (sideCover y) := by
  apply Prod.ext
  · rfl
  · change spatialCover y.2 - spatialCover
      (displacement p ((indexedTorusHomeomorph p.1).symm (sideCover y))) = _
    rw [cover_displacement, Homeomorph.apply_symm_apply]
    change (sideCover y).2 - ((sideCover y).2 -
      ((indexedTorusHomeomorph p.1).symm (sideCover y)).2) = _
    abel

private theorem backward_forward (p : handleLiftParameters) (x : HandleSpace) :
    liftBackward p (liftForward p x) = x := by
  rw [liftBackward, cover_forward, Homeomorph.symm_apply_apply]
  apply Prod.ext
  · rfl
  · change x.2 + displacement p (sideCover x) - displacement p (sideCover x) = _
    abel

private theorem forward_backward (p : handleLiftParameters) (y : HandleSpace) :
    liftForward p (liftBackward p y) = y := by
  rw [liftForward, cover_backward, Homeomorph.apply_symm_apply]
  apply Prod.ext
  · rfl
  · change y.2 - displacement p ((indexedTorusHomeomorph p.1).symm (sideCover y)) +
      displacement p ((indexedTorusHomeomorph p.1).symm (sideCover y)) = _
    abel

set_option maxHeartbeats 1200000 in
private theorem continuous_liftForward : Continuous
    (fun q : handleLiftParameters × HandleSpace => liftForward q.1 q.2) := by
  have hc : Continuous (fun q : handleLiftParameters × HandleSpace =>
      indexedTorusHomeomorph q.1.1 (sideCover q.2)) := by
    simpa only [Function.comp_def] using continuous_indexed.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_sideCover.comp continuous_snd))
  exact (continuous_fst.comp hc).prodMk ((continuous_snd.comp continuous_snd).add
    (continuous_displacement.comp (continuous_fst.prodMk (continuous_sideCover.comp continuous_snd))))

set_option maxHeartbeats 1200000 in
private theorem continuous_liftBackward : Continuous
    (fun q : handleLiftParameters × HandleSpace => liftBackward q.1 q.2) := by
  have hc : Continuous (fun q : handleLiftParameters × HandleSpace =>
      (indexedTorusHomeomorph q.1.1).symm (sideCover q.2)) := by
    simpa only [Function.comp_def] using continuous_indexed_symm.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_sideCover.comp continuous_snd))
  exact (continuous_fst.comp hc).prodMk ((continuous_snd.comp continuous_snd).sub
    (continuous_displacement.comp (continuous_fst.prodMk hc)))

set_option maxHeartbeats 1200000 in
/-- Actual relative bounded homeomorphisms from the original Emb1 neighborhood. -/
def handleBoundedLift (p : handleLiftParameters) : HandleSpace ≃ₜ HandleSpace where
  toFun := liftForward p
  invFun := liftBackward p
  left_inv := backward_forward p
  right_inv := forward_backward p
  continuous_toFun := continuous_liftForward.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_liftBackward.comp (continuous_const.prodMk continuous_id)

theorem continuous_handleBoundedLift : Continuous
    (fun q : handleLiftParameters × HandleSpace => handleBoundedLift q.1 q.2) := continuous_liftForward

theorem continuous_handleBoundedLift_symm : Continuous
    (fun q : handleLiftParameters × HandleSpace => (handleBoundedLift q.1).symm q.2) :=
  continuous_liftBackward

theorem handleBoundedLift_spatial_bound (p : handleLiftParameters) (x : HandleSpace) :
    ‖(handleBoundedLift p x).2 - x.2‖ ≤ 1 := by
  change ‖x.2 + displacement p (sideCover x) - x.2‖ ≤ 1
  simpa only [add_sub_cancel_left] using (displacement_norm_lt p (sideCover x)).le

theorem handleBoundedLift_fixes_sides (p : handleLiftParameters) (x : HandleSpace)
    (hx : |(x.1 : ℝ)| = 1) : handleBoundedLift p x = x := by
  have hid : indexedTorusHomeomorph p.1 (sideCover x) = sideCover x := by
    apply reindexTorus.symm.injective
    rw [indexed_apply, Homeomorph.symm_apply_apply]
    exact handleTorusHomeomorph_fixes_sides p.1 _ hx
  have hd : displacement p (sideCover x) = 0 := by
    funext i
    simp [displacement, hid]
  change ((indexedTorusHomeomorph p.1 (sideCover x)).1, x.2 + displacement p (sideCover x)) = x
  rw [hid, hd, add_zero]
  rfl

theorem handleBoundedLift_symm_fixes_sides (p : handleLiftParameters) (x : HandleSpace)
    (hx : |(x.1 : ℝ)| = 1) : (handleBoundedLift p).symm x = x := by
  apply (handleBoundedLift p).injective
  rw [Homeomorph.apply_symm_apply, handleBoundedLift_fixes_sides p x hx]

/-- Uniform full product distance, including the genuinely moving side. -/
theorem handleBoundedLift_dist_bound (p : handleLiftParameters) (x : HandleSpace) :
    dist (handleBoundedLift p x) x ≤ 2 := by
  rw [Prod.dist_eq]
  apply max_le
  · change |(((handleBoundedLift p x).1 : ℝ) - (x.1 : ℝ))| ≤ 2
    have ha := (handleBoundedLift p x).1.property
    have hb := x.1.property
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  · simpa only [dist_eq_norm] using
      (handleBoundedLift_spatial_bound p x).trans (by norm_num : (1 : ℝ) ≤ 2)

theorem handleBoundedLift_inclusion :
    handleBoundedLift handleLiftInclusion = Homeomorph.refl HandleSpace := by
  apply Homeomorph.ext
  intro x
  have hid : indexedTorusHomeomorph handleLiftInclusion.1 = Homeomorph.refl (Side × SpatialTorus) :=
    indexed_inclusion
  have hd : displacement handleLiftInclusion (sideCover x) = 0 := by
    funext i
    simp [displacement, hid]
  change ((indexedTorusHomeomorph handleLiftInclusion.1 (sideCover x)).1,
    x.2 + displacement handleLiftInclusion (sideCover x)) = x
  rw [hid, hd, add_zero]
  rfl

/-- Forget the two actual open restrictions, retaining the original embedding. -/
def handleLiftOriginal : C(handleLiftParameters, Emb1) :=
  ⟨fun p => p.1.1, continuous_subtype_val.comp continuous_subtype_val⟩

theorem isOpenEmbedding_handleLiftOriginal : IsOpenEmbedding handleLiftOriginal :=
  handleEmbeddingNeighborhood.isOpenEmbedding'.comp handleLiftParameters.isOpenEmbedding'

theorem handleLiftOriginal_inclusion :
    handleLiftOriginal handleLiftInclusion = inclusionEmbedding := rfl

/-- This is smallness of the original embedding on its whole compact source,
not a conclusion inferred from height control. -/
theorem handleLiftOriginal_spatial_error (p : handleLiftParameters) (x : HandleSource) :
    ‖((handleLiftOriginal p).1 x).2 - x.2.1‖ < 1 / 4 := by
  have h := p.property.2 (mem_univ x)
  rw [Metric.mem_ball, dist_zero_right] at h
  exact h

private theorem reindex_cover (x : HandleSpace) :
    reindexTorus (handleProductCover x) = sideCover x := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

private theorem liftForward_eq_of_small_representative (p : handleLiftParameters)
    (x y : HandleSpace) (hcover : sideCover y = indexedTorusHomeomorph p.1 (sideCover x))
    (hsmall : ∀ i : Fin 3, |y.2 i - x.2 i| < 1) : liftForward p x = y := by
  apply Prod.ext
  · exact (congrArg Prod.fst hcover).symm
  · funext i
    have hs : y.2 i - x.2 i ∈ SmallTorusLift.smallChart.source := by
      have hi := abs_lt.mp (hsmall i)
      change y.2 i - x.2 i ∈ Ioo (-4 : ℝ) (-4 + 8) ∩ Ioo (-1) 1
      exact ⟨⟨by linarith, by linarith⟩, hi⟩
    have hc : SmallTorusLift.smallChart (y.2 i - x.2 i) =
        (indexedTorusHomeomorph p.1 (sideCover x)).2 i - (sideCover x).2 i := by
      change (sideCover y).2 i - (sideCover x).2 i = _
      rw [hcover]
    have hd : displacement p (sideCover x) i = y.2 i - x.2 i := by
      dsimp only [displacement]
      rw [← hc]
      exact SmallTorusLift.smallChart.left_inv hs
    change x.2 i + displacement p (sideCover x) i = y.2 i
    rw [hd]
    ring

/-- Literal agreement with the original, possibly coordinate-mixing embedding
on the entire closed central handle. -/
theorem handleBoundedLift_central (p : handleLiftParameters)
    (q : Side × Metric.closedBall (0 : Spatial) 2) :
    handleBoundedLift p (inclusion (handleCubeTwoInFour q)) =
      (handleLiftOriginal p).1 (handleCubeTwoInFour q) := by
  apply liftForward_eq_of_small_representative
  · have hc := congrArg reindexTorus (handleTorusHomeomorph_central p.1 q)
    rw [reindex_cover] at hc
    rw [indexed_apply]
    have hx : reindexTorus.symm (sideCover (inclusion (handleCubeTwoInFour q))) =
        handleProductCover (inclusion (handleCubeTwoInFour q)) := by
      rw [← reindex_cover, Homeomorph.symm_apply_apply]
    rw [hx]
    exact hc.symm
  · intro i
    have hi := norm_le_pi_norm
      (((handleLiftOriginal p).1 (handleCubeTwoInFour q)).2 -
        (inclusion (handleCubeTwoInFour q)).2) i
    have he := handleLiftOriginal_spatial_error p (handleCubeTwoInFour q)
    change |(((handleLiftOriginal p).1 (handleCubeTwoInFour q)).2 i -
      (inclusion (handleCubeTwoInFour q)).2 i)| < 1
    have hi' : |(((handleLiftOriginal p).1 (handleCubeTwoInFour q)).2 i -
        (inclusion (handleCubeTwoInFour q)).2 i)| < 1 / 4 := by
      exact lt_of_le_of_lt hi he
    linarith

end EdwardsKirbyRelativeHandle
