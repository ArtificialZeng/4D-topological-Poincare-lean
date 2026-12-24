import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexThreeTorusFamily
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.SmallTorusLift

noncomputable section

/-! Actual bounded lifts of the circle family produced from original Emb3.
Only the transverse real coordinate is covered; all three attaching
coordinates are genuine spatial outputs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace EdwardsKirbyIndexThree
open Set Topology Function EdwardsKirbyPeriodization EdwardsKirbyRelativeHandle
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

private def reindexTorus : ThreeSideFullTorus 0 ≃ₜ SideTriple × PeriodCircle where
  toFun p := (p.2.1, p.1)
  invFun p := (p.2, (p.1, fun i : Fin 0 => Fin.elim0 i))
  left_inv p := by
    apply Prod.ext
    · rfl
    · exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[irreducible] private def indexedTorusHomeomorph (e : embeddingNeighborhood3) :
    (SideTriple × PeriodCircle) ≃ₜ (SideTriple × PeriodCircle) :=
  reindexTorus.symm.trans ((torusHomeomorph3 e).trans reindexTorus)
private theorem indexed_apply (e : embeddingNeighborhood3) (y : SideTriple × PeriodCircle) :
    indexedTorusHomeomorph e y = reindexTorus (torusHomeomorph3 e (reindexTorus.symm y)) := by
  unfold indexedTorusHomeomorph
  rfl
private theorem indexed_symm_apply (e : embeddingNeighborhood3) (y : SideTriple × PeriodCircle) :
    (indexedTorusHomeomorph e).symm y = reindexTorus ((torusHomeomorph3 e).symm (reindexTorus.symm y)) := by
  unfold indexedTorusHomeomorph
  rfl
private theorem continuous_reindexed {A B Q : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q]
    (e : A ≃ₜ B) (H : Q → A ≃ₜ A)
    (hc : Continuous (fun p : Q × A => H p.1 p.2)) :
    Continuous (fun p : Q × B => e (H p.1 (e.symm p.2))) :=
  e.continuous.comp (hc.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
private theorem continuous_indexed : Continuous
    (fun p : embeddingNeighborhood3 × (SideTriple × PeriodCircle) => indexedTorusHomeomorph p.1 p.2) := by
  simpa only [indexed_apply] using
    continuous_reindexed reindexTorus torusHomeomorph3 continuous_torusHomeomorph3
private theorem continuous_indexed_symm : Continuous
    (fun p : embeddingNeighborhood3 × (SideTriple × PeriodCircle) =>
      (indexedTorusHomeomorph p.1).symm p.2) := by
  simpa only [indexed_symm_apply] using
    continuous_reindexed reindexTorus (fun e => (torusHomeomorph3 e).symm) continuous_torusHomeomorph3_symm
private theorem indexed_inclusion : indexedTorusHomeomorph inclusionParameter3 =
    Homeomorph.refl (SideTriple × PeriodCircle) := by
  apply Homeomorph.ext
  intro y
  rw [indexed_apply, torusHomeomorph3_inclusion]
  exact reindexTorus.apply_symm_apply y

private def torusSmallSet : Set embeddingNeighborhood3 :=
  {p | ∀ y : SideTriple × PeriodCircle,
    (indexedTorusHomeomorph p y).2 - y.2 ∈ SmallTorusLift.smallChart.target}
private theorem isOpen_torusSmallSet : IsOpen torusSmallSet := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have ho : IsOpen {q : embeddingNeighborhood3 × (SideTriple × PeriodCircle) |
      (indexedTorusHomeomorph q.1 q.2).2 - q.2.2 ∈ SmallTorusLift.smallChart.target} :=
    SmallTorusLift.smallChart.open_target.preimage
      ((continuous_snd.comp continuous_indexed).sub (continuous_snd.comp continuous_snd))
  have he := (isCompact_univ : IsCompact (univ : Set (SideTriple × PeriodCircle))).eventually_forall_of_forall_eventually
    (x₀ := p) (P := fun p y => (indexedTorusHomeomorph p y).2 - y.2 ∈ SmallTorusLift.smallChart.target)
    (fun y _ => ho.mem_nhds (hp y))
  simpa only [torusSmallSet, Filter.Eventually, mem_univ, forall_true_left] using he

def liftParameters3 : TopologicalSpace.Opens embeddingNeighborhood3 :=
  ⟨torusSmallSet ∩ Subtype.val ⁻¹' (spatialNeighborhood3 : Set Emb3),
    isOpen_torusSmallSet.inter (spatialNeighborhood3.isOpen.preimage continuous_subtype_val)⟩
theorem inclusion_mem_liftParameters3 : inclusionParameter3 ∈ liftParameters3 := by
  refine ⟨?_, inclusion_mem_spatialNeighborhood3⟩
  intro y
  simpa [indexed_inclusion] using SmallTorusLift.zero_mem_target

def liftInclusion3 : liftParameters3 := ⟨inclusionParameter3, inclusion_mem_liftParameters3⟩
private def sideCover (x : M3) : SideTriple × PeriodCircle := (x.1, (x.2 : PeriodCircle))
private theorem continuous_sideCover : Continuous sideCover :=
  continuous_fst.prodMk ((AddCircle.continuous_mk' (8 : ℝ)).comp continuous_snd)
private def displacement (p : liftParameters3) (y : SideTriple × PeriodCircle) : ℝ :=
  SmallTorusLift.smallChart.symm ((indexedTorusHomeomorph p.val y).2 - y.2)
private theorem displacement_abs_lt (p : liftParameters3) (y : SideTriple × PeriodCircle) :
    |displacement p y| < 1 := SmallTorusLift.chart_symm_abs_lt (p.property.1 y)
private theorem cover_displacement (p : liftParameters3) (y : SideTriple × PeriodCircle) :
    (displacement p y : PeriodCircle) = (indexedTorusHomeomorph p.val y).2 - y.2 :=
  SmallTorusLift.smallChart.right_inv (p.property.1 y)
private theorem continuous_displacement : Continuous
    (fun q : liftParameters3 × (SideTriple × PeriodCircle) => displacement q.1 q.2) := by
  have hc : Continuous (fun q : liftParameters3 × (SideTriple × PeriodCircle) =>
      (indexedTorusHomeomorph q.1.val q.2).2 - q.2.2) :=
    ((continuous_snd.comp continuous_indexed).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_snd.comp continuous_snd)
  exact SmallTorusLift.smallChart.continuousOn_symm.comp_continuous hc
    (fun q => q.1.property.1 q.2)
private def liftForward (p : liftParameters3) (x : M3) : M3 :=
  ((indexedTorusHomeomorph p.val (sideCover x)).1, x.2 + displacement p (sideCover x))
private def liftBackward (p : liftParameters3) (y : M3) : M3 :=
  (((indexedTorusHomeomorph p.val).symm (sideCover y)).1,
    y.2 - displacement p ((indexedTorusHomeomorph p.val).symm (sideCover y)))
private theorem cover_forward (p : liftParameters3) (x : M3) :
    sideCover (liftForward p x) = indexedTorusHomeomorph p.val (sideCover x) := by
  apply Prod.ext
  · rfl
  · change (x.2 : PeriodCircle) + (displacement p (sideCover x) : PeriodCircle) = _
    rw [cover_displacement]
    change (sideCover x).2 + ((indexedTorusHomeomorph p.val (sideCover x)).2 - (sideCover x).2) = _
    abel
private theorem cover_backward (p : liftParameters3) (y : M3) :
    sideCover (liftBackward p y) = (indexedTorusHomeomorph p.val).symm (sideCover y) := by
  apply Prod.ext
  · rfl
  · change (y.2 : PeriodCircle) - (displacement p ((indexedTorusHomeomorph p.val).symm (sideCover y)) : PeriodCircle) = _
    rw [cover_displacement, Homeomorph.apply_symm_apply]
    change (sideCover y).2 - ((sideCover y).2 - ((indexedTorusHomeomorph p.val).symm (sideCover y)).2) = _
    abel
private theorem backward_forward (p : liftParameters3) (x : M3) : liftBackward p (liftForward p x) = x := by
  rw [liftBackward, cover_forward, Homeomorph.symm_apply_apply]
  apply Prod.ext
  · rfl
  · change x.2 + displacement p (sideCover x) - displacement p (sideCover x) = _
    abel
private theorem forward_backward (p : liftParameters3) (y : M3) : liftForward p (liftBackward p y) = y := by
  rw [liftForward, cover_backward, Homeomorph.apply_symm_apply]
  apply Prod.ext
  · rfl
  · change y.2 - displacement p ((indexedTorusHomeomorph p.val).symm (sideCover y)) +
      displacement p ((indexedTorusHomeomorph p.val).symm (sideCover y)) = _
    abel
private theorem continuous_liftForward : Continuous
    (fun q : liftParameters3 × M3 => liftForward q.1 q.2) := by
  have hc : Continuous (fun q : liftParameters3 × M3 => indexedTorusHomeomorph q.1.val (sideCover q.2)) := by
    simpa only [Function.comp_def] using continuous_indexed.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_sideCover.comp continuous_snd))
  exact (continuous_fst.comp hc).prodMk ((continuous_snd.comp continuous_snd).add
    (continuous_displacement.comp (continuous_fst.prodMk (continuous_sideCover.comp continuous_snd))))
private theorem continuous_liftBackward : Continuous
    (fun q : liftParameters3 × M3 => liftBackward q.1 q.2) := by
  have hc : Continuous (fun q : liftParameters3 × M3 => (indexedTorusHomeomorph q.1.val).symm (sideCover q.2)) := by
    simpa only [Function.comp_def] using continuous_indexed_symm.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_sideCover.comp continuous_snd))
  exact (continuous_fst.comp hc).prodMk ((continuous_snd.comp continuous_snd).sub
    (continuous_displacement.comp (continuous_fst.prodMk hc)))

def boundedLift3 (p : liftParameters3) : M3 ≃ₜ M3 where
  toFun := liftForward p
  invFun := liftBackward p
  left_inv := backward_forward p
  right_inv := forward_backward p
  continuous_toFun := continuous_liftForward.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_liftBackward.comp (continuous_const.prodMk continuous_id)

theorem continuous_boundedLift3 : Continuous
    (fun q : liftParameters3 × M3 => boundedLift3 q.1 q.2) := continuous_liftForward

theorem continuous_boundedLift3_symm : Continuous
    (fun q : liftParameters3 × M3 => (boundedLift3 q.1).symm q.2) := continuous_liftBackward

theorem boundedLift3_transverse_bound (p : liftParameters3) (x : M3) :
    |(boundedLift3 p x).2 - x.2| ≤ 1 := by
  change |x.2 + displacement p (sideCover x) - x.2| ≤ 1
  simpa only [add_sub_cancel_left] using (displacement_abs_lt p (sideCover x)).le

theorem boundedLift3_fixes_sides (p : liftParameters3) (x : M3)
    (hx : attachingBoundary x.1) : boundedLift3 p x = x := by
  have hid : indexedTorusHomeomorph p.val (sideCover x) = sideCover x := by
    apply reindexTorus.symm.injective
    rw [indexed_apply, Homeomorph.symm_apply_apply]
    exact torusHomeomorph3_fixes_sides p.val _ hx
  have hd : displacement p (sideCover x) = 0 := by simp [displacement, hid]
  change ((indexedTorusHomeomorph p.val (sideCover x)).1, x.2 + displacement p (sideCover x)) = x
  rw [hid, hd, add_zero]
  rfl
private theorem side_dist (a b : Side) : dist a b ≤ 2 := by
  change |(a : ℝ) - (b : ℝ)| ≤ 2
  exact abs_le.mpr ⟨by linarith [a.property.1, b.property.2], by linarith [a.property.2, b.property.1]⟩

theorem boundedLift3_dist_bound (p : liftParameters3) (x : M3) : dist (boundedLift3 p x) x ≤ 2 := by
  rw [Prod.dist_eq]
  apply max_le
  · rw [Prod.dist_eq]
    apply max_le
    · rw [Prod.dist_eq]
      exact max_le (side_dist _ _) (side_dist _ _)
    · exact side_dist _ _
  · simpa only [Real.dist_eq] using (boundedLift3_transverse_bound p x).trans (by norm_num : (1 : ℝ) ≤ 2)

theorem boundedLift3_inclusion : boundedLift3 liftInclusion3 = Homeomorph.refl M3 := by
  apply Homeomorph.ext
  intro x
  have hid : indexedTorusHomeomorph liftInclusion3.val = Homeomorph.refl (SideTriple × PeriodCircle) := indexed_inclusion
  have hd : displacement liftInclusion3 (sideCover x) = 0 := by simp [displacement, hid]
  change ((indexedTorusHomeomorph liftInclusion3.val (sideCover x)).1,
    x.2 + displacement liftInclusion3 (sideCover x)) = x
  rw [hid, hd, add_zero]
  rfl

def liftOriginal3 : C(liftParameters3, Emb3) :=
  ⟨fun p => p.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
theorem isOpenEmbedding_liftOriginal3 : IsOpenEmbedding liftOriginal3 :=
  embeddingNeighborhood3.isOpenEmbedding'.comp liftParameters3.isOpenEmbedding'
theorem liftOriginal3_inclusion : liftOriginal3 liftInclusion3 = inclusionEmbedding3 := rfl

theorem liftOriginal3_transverse_error (p : liftParameters3) (x : K3) :
    |((liftOriginal3 p).val x).2 - x.2.val| < 1 / 4 := by
  exact spatialNeighborhood3_error ⟨p.val.val, p.property.2⟩ x
private theorem reindex_cover (x : M3) : reindexTorus (productCover3 x) = sideCover x := rfl
private theorem liftForward_eq_of_small_representative (p : liftParameters3)
    (x y : M3) (hcover : sideCover y = indexedTorusHomeomorph p.val (sideCover x))
    (hsmall : |y.2 - x.2| < 1) : liftForward p x = y := by
  apply Prod.ext
  · exact (congrArg Prod.fst hcover).symm
  · have hs : y.2 - x.2 ∈ SmallTorusLift.smallChart.source := by
      have hi := abs_lt.mp hsmall
      change y.2 - x.2 ∈ Ioo (-4 : ℝ) (-4 + 8) ∩ Ioo (-1) 1
      exact ⟨⟨by linarith, by linarith⟩, hi⟩
    have hc : SmallTorusLift.smallChart (y.2 - x.2) =
        (indexedTorusHomeomorph p.val (sideCover x)).2 - (sideCover x).2 := by
      change (sideCover y).2 - (sideCover x).2 = _
      rw [hcover]
    have hd : displacement p (sideCover x) = y.2 - x.2 := by
      dsimp only [displacement]
      rw [← hc]
      exact SmallTorusLift.smallChart.left_inv hs
    change x.2 + displacement p (sideCover x) = y.2
    rw [hd]
    ring

/-- Literal same-e agreement on the complete closed transverse radius-two
handle, not merely agreement of its circle image. -/
theorem boundedLift3_central (p : liftParameters3)
    (q : SideTriple × Metric.closedBall (0 : ℝ) 2) :
    boundedLift3 p (inclusion3 (cubeTwoInFour3 q)) = (liftOriginal3 p).val (cubeTwoInFour3 q) := by
  apply liftForward_eq_of_small_representative
  · have hc := congrArg reindexTorus (torusHomeomorph3_central p.val q)
    rw [reindex_cover] at hc
    rw [indexed_apply]
    have hx : reindexTorus.symm (sideCover (inclusion3 (cubeTwoInFour3 q))) =
        productCover3 (inclusion3 (cubeTwoInFour3 q)) := by
      rw [← reindex_cover, Homeomorph.symm_apply_apply]
    rw [hx]
    exact hc.symm
  · have he := liftOriginal3_transverse_error p (cubeTwoInFour3 q)
    exact he.trans (by norm_num)

end EdwardsKirbyIndexThree
