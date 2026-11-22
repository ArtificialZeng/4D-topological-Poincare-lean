import R11FUniversalFrameR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45 H456
open Section10SkeletonR2 (StandardTransversePointR2)

variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- Agreement as a germ in the actual common level. -/
def SameAscendingNear (S A A' : Set (W U)) (p : W U) : Prop :=
  ∃ (hp : p ∈ S) (O : Set S), IsOpen O ∧ (⟨p,hp⟩ : S) ∈ O ∧
    ∀ y ∈ O, y.val ∈ A ↔ y.val ∈ A'

theorem sameAscendingNear_refl (S A : Set (W U)) (p : W U) (hp : p ∈ S) :
    SameAscendingNear S A A p :=
  ⟨hp,univ,isOpen_univ,mem_univ _,fun _ _ => Iff.rfl⟩

/-- The standard transverse chart in the delta transfers to any ascending
carrier with the same germ at the retained crossing. -/
theorem transverse_of_sameAscendingNear {S A A' D : Set (W U)} {p : W U}
    (g : StandardTransversePointR2 S A D p) (h : SameAscendingNear S A A' p) :
    Nonempty (StandardTransversePointR2 S A' D p) := by
  obtain ⟨hp,O,hO,hOp,he⟩ := h
  let e := g.chart.restrOpen O hO
  have heq : e.source = g.chart.source ∩ O :=
    OpenPartialHomeomorph.restrOpen_source _ _ _
  refine ⟨⟨g.point_in,e,?_,g.center,?_⟩⟩
  · rw [heq]
    exact ⟨g.source,hOp⟩
  · intro y hy
    rw [heq] at hy
    exact ⟨(he y hy.2).symm.trans (g.sheets y hy.1).1,(g.sheets y hy.1).2⟩

variable [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
  {seed : OriginalRealization U} {C : CanonicalReturns seed}

/-- Geometric residual at the moved columns. The delta supplies the
standard crossing itself after these local and global carrier reads. -/
structure CanonicalMovedCrossingChecks {b : CanonicalBAction C} (x : CanonicalXSide C b)
    (L : BeltWindowsR3 (canonicalR3World C) b) : Prop where
  no_new_hits : ∀ i k (a : (canonicalR3World C).P i ⊕ (canonicalR3World C).M i),
    (canonicalR3World C).movedD x i k ∩ range (L.belts.belt i (Sum.inr a)) ⊆
      (canonicalR3World C).movedD x i k ∩ (canonicalR3World C).movedA b i (Sum.inr a)
  partner_germ : ∀ i k (a : (canonicalR3World C).P i ⊕ (canonicalR3World C).M i),
    (canonicalR3World C).matching i k = Sum.inr a → ∀ p : W U,
    (canonicalR3World C).movedD x i k ∩ (canonicalR3World C).movedA b i (Sum.inr a) = {p} →
      SameAscendingNear ((canonicalR3World C).level i) ((canonicalR3World C).movedA b i (Sum.inr a))
        (range (L.belts.belt i (Sum.inr a))) p

theorem canonicalMovedPairing_of_crossingChecks {b : CanonicalBAction C} (x : CanonicalXSide C b)
    (L : BeltWindowsR3 (canonicalR3World C) b) (h : CanonicalMovedCrossingChecks x L) :
    CanonicalMovedPairing x L := by
  intro i k a
  dsimp only
  by_cases hm : (canonicalR3World C).matching i k = Sum.inr a
  · obtain ⟨q,hq,⟨t⟩⟩ := (x.delta i k (Sum.inr a)).1 hm
    have hp := h.partner_germ i k a hm q hq
    have hhit : q ∈ (canonicalR3World C).movedD x i k ∩
        (canonicalR3World C).movedA b i (Sum.inr a) :=
      hq.symm ▸ mem_singleton q
    have hbelt : q ∈ range (L.belts.belt i (Sum.inr a)) := by
      obtain ⟨hqS,O,_,hqO,hagree⟩ := hp
      exact (hagree ⟨q,hqS⟩ hqO).mp hhit.2
    refine ⟨subset_antisymm (h.no_new_hits i k a) ?_,fun _ p hpp => ?_⟩
    · intro y hy
      change y ∈ movedD C.h3.toR3 x.Xmove i k ∩
        movedA C.h3.toR3 b.Bmove i (Sum.inr a) at hy
      rw [hq,mem_singleton_iff] at hy
      subst y
      exact ⟨hhit.1,hbelt⟩
    · have eq : q = p := Set.singleton_injective (hq.symm.trans hpp)
      exact eq ▸ transverse_of_sameAscendingNear t hp
  · refine ⟨subset_antisymm (h.no_new_hits i k a) ?_,fun he => (hm he).elim⟩
    change movedD C.h3.toR3 x.Xmove i k ∩
      movedA C.h3.toR3 b.Bmove i (Sum.inr a) ⊆ _
    rw [disjoint_iff_inter_eq_empty.mp ((x.delta i k (Sum.inr a)).2 hm)]
    exact empty_subset _

theorem canonical_h5_of_h4_framing_R3_from_crossings (C : CanonicalReturns seed)
    (M : H4BoundaryPhaseReads C.h3 C.h4)
    (framing : H4WhitneyFramingLeaf C.h3 C.h4 M)
    (geometry : CanonicalCalibratedAtlasInputs C M)
    (rooms : CanonicalRooms C (canonicalChartsOfH4Framing C M framing geometry))
    (moves : CanonicalExtensions C (canonicalChartsOfH4Framing C M framing geometry))
    (minus : CanonicalMinusTransport moves.b.side)
    (plus : CanonicalPlusComparison moves.b.side)
    (hem : CanonicalMovedEmbedding (canonicalWindowsOfMoved moves.b.side minus plus))
    (hc : CanonicalMovedCrossingChecks moves.x.side (canonicalWindowsOfMoved moves.b.side minus plus)) :
    Nonempty (CanonicalH5OutputR3 C) :=
  canonical_h5_of_h4_framing_R3_universal C M framing geometry rooms moves minus plus hem
    (canonicalMovedPairing_of_crossingChecks moves.x.side _ hc)

end Poincare4D.R11F.R3
