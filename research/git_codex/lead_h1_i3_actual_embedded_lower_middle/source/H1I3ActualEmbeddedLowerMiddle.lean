import H1I3EmbeddedLowerSeams

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}

structure EmbeddedLowerMiddle (T : PreparedTipPair R m b N s L A) where
  loop : ℝ → PhysicalInterior U
  loop_smooth : let _ := physicalAtlas U; ContMDiff 𝓘(ℝ) physicalModel ∞ loop
  loop_periodic : Periodic loop 1
  loop_protected : EqOn loop T.nativeCurve T.protectedClosed
  loop_regular : let _ := physicalAtlas U; ∀ u, mfderiv 𝓘(ℝ) physicalModel loop u 1 ≠ 0
  loop_inj : ∀ u v, loop u = loop v → ∃ k : ℤ, v = u+k
  graph : ∀ t ∈ Icc T.a T.d, (t,(loop (T.sampleTime t)).val) ∈ T.middle.control.domain
  lower : Path p q
  homotopy : T.lower.Homotopy lower
  middle_read : ∀ t ∈ Icc T.a T.d, lower t = (loop (T.sampleTime t)).val
  middle_embedding : IsEmbedding (fun t : Icc T.a T.d => lower t.val)
  fixed_outer : EqOn lower T.lower (Icc T.a T.d)ᶜ
  old_class : ∀ z, (T.lowerHom.trans homotopy) z ∈ X ∩ H1.band R m b
  left_tip : ∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → lower t =
    tipGerm T.leftBox T.leftTangent true (insertedTipTime true true T.ε t)
  right_tip : ∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → lower.symm t =
    tipGerm T.rightBox T.rightTangent false (insertedTipTime false true T.ε t)
  real_read : ℝ → W U
  real_read_path : ∀ t : I, real_read t = lower t
  real_read_smooth : ContMDiffOn 𝓘(ℝ) nativeModel ∞ real_read T.lowerOpenInterval
  real_read_regular : ∀ t ∈ T.lowerOpenInterval, mfderiv 𝓘(ℝ) nativeModel real_read t 1 ≠ 0

theorem EmbeddedLowerMiddle.middle_injOn {T : PreparedTipPair R m b N s L A}
    (D : EmbeddedLowerMiddle T) : InjOn D.lower (Icc T.a T.d) := by
  intro t ht v hv e
  exact congrArg Subtype.val (D.middle_embedding.injective (a₁ := ⟨t,ht⟩) (a₂ := ⟨v,hv⟩) e)

namespace PreparedTipPair
variable (T : PreparedTipPair R m b N s L A)

theorem left_read_of_tip (K : Path p q)
    (hl : ∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → K t =
      tipGerm T.leftBox T.leftTangent true (insertedTipTime true true T.ε t)) :
    ∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → K t = T.lowerLeftRead t := by
  intro t ht
  simpa only [lowerLeftRead,insertedTipTime,tipSigned,ite_true] using hl t ht

theorem right_read_of_tip (K : Path p q)
    (hr : ∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → K.symm t =
      tipGerm T.rightBox T.rightTangent false (insertedTipTime false true T.ε t)) :
    ∀ t : I, 1-3*T.ε/4 ≤ (t:ℝ) → K t = T.lowerRightRead t := by
  intro t ht
  have htime : (unitInterval.symm t : ℝ) ≤ 3*T.ε/4 := by
    rw [reverse_time_depth]
    linarith
  have h := hr (unitInterval.symm t) htime
  simpa only [Path.symm_apply,Function.comp_apply,unitInterval.symm_symm,lowerRightRead,
    insertedTipTime,tipSigned,Bool.false_eq_true,ite_true,ite_false,reverse_time_depth,
    ← neg_div,neg_sub] using h

/-- The trimmed middle is embedded, and the exact pasted lower path has a
smooth regular real extension across both switches and both endpoints. -/
theorem native_embedded_lower_middle : Nonempty (EmbeddedLowerMiddle T) := by
  let _ := physicalAtlas U
  obtain ⟨g,hg,hper,hfixed,hreg,hinj,hgraph⟩ := T.native_embedded_middle_loop
  obtain ⟨K,H,hmid,hout,hold,hl,hr⟩ := T.lower_class_of_protected_read g hg.continuous hfixed hgraph
  have hmidInj : InjOn K (Icc T.a T.d) := by
    intro x hx y hy he
    exact T.middle_read_injOn g hinj hx hy ((hmid x hx).symm.trans (he.trans (hmid y hy)))
  have hmidEmb : IsEmbedding (fun t : Icc T.a T.d => K t.val) := by
    let _ : CompactSpace (Icc T.a T.d) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact ((K.continuous.comp continuous_subtype_val).isClosedEmbedding
      (fun x y he => Subtype.ext (hmidInj x.property y.property he))).isEmbedding
  obtain ⟨hfs,hfr⟩ := T.middle_read_smooth_regular g hg hreg
  let read := T.gluedLowerRead (fun t => (g (T.sampleTime t)).val)
  obtain ⟨hread,hs,hd⟩ := T.gluedLowerRead_smooth_regular K
    (fun t => (g (T.sampleTime t)).val) hmid (T.left_read_of_tip K hl)
    (T.right_read_of_tip K hr) hfs hfr
  exact ⟨⟨g,hg,hper,hfixed,hreg,hinj,hgraph,K,H,hmid,hmidEmb,hout,hold,hl,hr,read,hread,hs,hd⟩⟩

/-- The chosen whiskers, lower class, and original homotopy to the side are
consumed on the very same prepared pair. -/
theorem native_embedded_lower_middle_with_whiskers
    {p₀ q₀ : W U} {γ δ : Path p₀ q₀} (Δ : γ.Homotopy δ)
    (left : Path p p₀) (right : Path q₀ q)
    (ηL : ((left.trans γ).trans right).Homotopy L)
    (T₀ : PreparedTipPair R m b N s L ((left.trans δ).trans right))
    (hηL : ∀ z, ηL z ∈ X ∩ H1.band R m b)
    (hleft : ∀ t, left t ∈ H1.band R m b)
    (hright : ∀ t, right t ∈ H1.band R m b)
    (hΔ : ∀ z, Δ z ∈ H1.band R m b) :
    ∃ D : EmbeddedLowerMiddle T₀,
      (∀ z, (ηL.trans (T₀.lowerHom.trans D.homotopy)) z ∈ X ∩ H1.band R m b) ∧
      (∀ z, (((ηL.trans (T₀.lowerHom.trans D.homotopy)).symm.trans
          (I3Collar.whiskerHomotopy left right Δ)).trans T₀.upperHom) z ∈ H1.band R m b) := by
  obtain ⟨D⟩ := T₀.native_embedded_lower_middle
  obtain ⟨htrack,hband⟩ := middle_class_compositions Δ left right ηL (T₀.lowerHom.trans D.homotopy)
    hηL D.old_class hleft hright hΔ
  exact ⟨D,htrack,I3Collar.trans_mem _ _ hband (fun z => (T₀.upper_side z).2)⟩

end PreparedTipPair
end Poincare4D.H1.Handle.I3SmoothMiddle
