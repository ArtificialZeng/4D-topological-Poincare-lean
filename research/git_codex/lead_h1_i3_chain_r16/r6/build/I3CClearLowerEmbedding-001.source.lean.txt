import I3CClearLowerRead

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3C
open I3SmoothMiddle I3SmoothMiddle.FullLowerWindows
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}
  {AP : Presentation X}

theorem paste_clear_lower_read (F : AnchoredCollarBatch R m b N AP) (B : FullLowerWindows D)
    (hClear : ∀ t ∈ enlargedTipParameters T B.β, haPi U (D.lower t) ∉ F.projectedBoundaries)
    (hL : T.leftSupport ⊆ (haPi U ⁻¹' F.projectedBoundaries)ᶜ)
    (hR : T.rightSupport ⊆ (haPi U ⁻¹' F.projectedBoundaries)ᶜ) :
    ∃ K : EmbeddedLowerMiddle T,
      EqOn K.loop B.doubledCurve B.fixed ∧
      (∀ t ∈ Icc T.a T.d, (t,K.lower t) ∈ B.targetGraph) ∧
      IsEmbedding (K.lower : I → W U) ∧
      ∀ t, haPi U (K.lower t) ∉ F.projectedBoundaries := by
  let _ := physicalAtlas U
  obtain ⟨g,hg,hper,hfix,hreg,hinj,hgraph,hsafe⟩ := exists_clear_embedded_lower_read F B hClear
  have he : EqOn g T.nativeCurve T.protectedClosed := fun _ ht =>
    (hfix (B.fixed_contains_protected ht)).trans (B.doubledCurve_eq_original_on_protected ht)
  have hc (t : I) (ht : t ∈ Icc T.a T.d) :
      (t,(g (T.sampleTime t)).val) ∈ T.middle.control.domain := (hgraph t ht).1
  obtain ⟨K,H,hmid,hout,hold,hl,hr⟩ := T.lower_class_of_protected_read g hg.continuous he hc
  have hmidInj : InjOn K (Icc T.a T.d) := by
    intro x hx y hy e
    exact T.middle_read_injOn g hinj hx hy ((hmid x hx).symm.trans (e.trans (hmid y hy)))
  have hmidEmb : IsEmbedding (fun t : Icc T.a T.d => K t.val) := by
    let _ : CompactSpace (Icc T.a T.d) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact ((K.continuous.comp continuous_subtype_val).isClosedEmbedding
      (fun x y e => Subtype.ext (hmidInj x.property y.property e))).isEmbedding
  obtain ⟨hfs,hfr⟩ := T.middle_read_smooth_regular g hg hreg
  let read := T.gluedLowerRead (fun t => (g (T.sampleTime t)).val)
  obtain ⟨hread,hs,hd⟩ := T.gluedLowerRead_smooth_regular K
    (fun t => (g (T.sampleTime t)).val) hmid (T.left_read_of_tip K hl)
    (T.right_read_of_tip K hr) hfs hfr
  let E : EmbeddedLowerMiddle T :=
    ⟨g,hg,hper,he,hreg,hinj,hc,K,H,hmid,hmidEmb,hout,hold,hl,hr,read,hread,hs,hd⟩
  have havoid := B.central_avoids_fixed_outer g hfix hinj hgraph K hmid
  have hInj : Injective E.lower := E.full_injective_iff_central_avoids_fixed_outer.mpr havoid
  refine ⟨E,hfix,?_,(E.lower.continuous.isClosedEmbedding hInj).isEmbedding,?_⟩
  · intro t ht
    change (t,K t) ∈ B.targetGraph
    rw [hmid t ht]
    exact hgraph t ht
  · intro t
    change haPi U (K t) ∉ F.projectedBoundaries
    by_cases ht : t ∈ Icc T.a T.d
    · rw [hmid t ht]
      exact hsafe t ht
    · have hTip : t ∈ enlargedTipParameters T 0 := by
        change ¬ (T.a ≤ t ∧ t ≤ T.d) at ht
        push_neg at ht
        by_cases ha : T.a ≤ t
        · right
          change 1-3*T.ε/4-0 ≤ (t:ℝ)
          have h := ht ha
          change (T.d:ℝ) < t.val at h
          linarith [T.d_exact,T.ε_pos]
        · left
          change (t:ℝ) ≤ 3*T.ε/4+0
          have h : (t:ℝ) < T.a.val := lt_of_not_ge ha
          linarith [T.a_exact,T.ε_pos]
      rw [hout ht,← D.fixed_outer ht]
      exact lower_tips_avoid D hL hR t hTip


theorem full_lower_embedding_clear (F : AnchoredCollarBatch R m b N AP)
    (hL : T.leftSupport ⊆ (haPi U ⁻¹' F.projectedBoundaries)ᶜ)
    (hR : T.rightSupport ⊆ (haPi U ⁻¹' F.projectedBoundaries)ᶜ) :
    ∃ D : EmbeddedLowerMiddle T, ∃ E : FullLowerEmbedding D,
      ∀ t, haPi U (E.improved.lower t) ∉ F.projectedBoundaries := by
  obtain ⟨D⟩ := T.native_embedded_lower_middle
  obtain ⟨B,hClear⟩ := clear_full_lower_windows D
    (F.projectedBoundaries_compact.isClosed.preimage haPi_smooth.continuous) hL hR
  obtain ⟨E,he,hgraph,hEmb,hAvoid⟩ := paste_clear_lower_read F B hClear hL hR
  exact ⟨D,⟨B,E,hEmb,he,hgraph,fun _ ht => (E.fixed_outer ht).trans (D.fixed_outer ht).symm,
    fun t ht => (E.left_tip t ht).trans (D.left_tip t ht).symm,
    fun t ht => (E.right_tip t ht).trans (D.right_tip t ht).symm,
    E.lower_inter_upper.trans D.lower_inter_upper.symm⟩,hAvoid⟩

end Poincare4D.H1.Handle.I3C
