import H1I3FullLowerApproximation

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
  {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}

namespace FullLowerWindows

theorem phase_total_width (T : PreparedTipPair R m b N s L A) :
    T.sampleTime 1 - T.sampleTime 0 < 1 := by
  have h : T.sampleTime 1 - T.sampleTime 0 = 1/denominator (T := T) := by
    unfold PreparedTipPair.sampleTime denominator
    ring
  rw [h]
  apply (div_lt_iff₀ (denominator_pos (T := T))).mpr
  rw [one_mul,denominator_eq]
  linarith [T.ε_small]

theorem sample_injective_of_mod_integer {t u : I}
    (e : ∃ k : ℤ, T.sampleTime u = T.sampleTime t + k) : t = u := by
  obtain ⟨k,hk⟩ := e
  have hw := phase_total_width T
  have ht₀ := T.sampleTime_mono.monotone t.property.1
  have ht₁ := T.sampleTime_mono.monotone t.property.2
  have hu₀ := T.sampleTime_mono.monotone u.property.1
  have hu₁ := T.sampleTime_mono.monotone u.property.2
  have hklo : (-1 : ℝ) < (k : ℝ) := by linarith
  have hkhi : (k : ℝ) < 1 := by linarith
  have hzero : k = 0 := by
    have hl : (-1 : ℤ) < k := by exact_mod_cast hklo
    have hh : k < 1 := by exact_mod_cast hkhi
    omega
  rw [hzero,Int.cast_zero,add_zero] at hk
  exact Subtype.ext (T.sampleTime_mono.injective hk.symm)

variable (B : FullLowerWindows D)

theorem outer_read_on_long_tip (g : ℝ → PhysicalInterior U) (he : EqOn g B.doubledCurve B.fixed)
    {t : I} (ht : t ∉ Icc T.a T.d) (hshort : t ∉ shortTipParameters B.η) :
    (g (T.sampleTime t)).val = T.lower t := by
  have hlo : B.η < (t:ℝ) := lt_of_not_ge (fun h => hshort (Or.inl h))
  have hhi : (t:ℝ) < 1-B.η := lt_of_not_ge (fun h => hshort (Or.inr h))
  have hfixed : T.sampleTime t ∈ B.fixed := by
    by_cases h : T.a ≤ t
    · have hd := lt_of_not_ge (fun hd => ht ⟨h,hd⟩)
      have hd' : (T.d:ℝ) < (t:ℝ) := hd
      exact B.phase_fixed_right (by linarith [T.d_exact,T.ε_pos]) hhi.le
    · have ha : (t:ℝ) < (T.a:ℝ) := lt_of_not_ge h
      exact B.phase_fixed_left hlo.le (by linarith [T.a_exact,T.ε_pos])
  rw [he hfixed,B.doubledCurve_sample (by linarith [B.η_pos]) (by linarith [B.η_pos])]
  exact D.fixed_outer ht

theorem central_avoids_fixed_outer (g : ℝ → PhysicalInterior U)
    (he : EqOn g B.doubledCurve B.fixed)
    (hinj : ∀ v w, g v = g w → ∃ k : ℤ, w = v+k)
    (hg : ∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ B.targetGraph)
    (K : Path p q) (hK : ∀ t ∈ Icc T.a T.d, K t = (g (T.sampleTime t)).val) :
    Disjoint (K '' T.lowerCentralParameters) (T.lower '' (Icc T.a T.d)ᶜ) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨t,ht,rfl⟩ ⟨u,hu,e⟩
  have ht' := T.lowerCentral_subset_middle ht
  by_cases hs : u ∈ shortTipParameters B.η
  · exact (hg t ht').2 ⟨u,hs,e.trans (hK t ht')⟩
  · have hval := B.outer_read_on_long_tip g he hu hs
    have hloops : g (T.sampleTime t) = g (T.sampleTime u) :=
      Subtype.ext ((hK t ht').symm.trans (e.symm.trans hval.symm))
    have et : t = u := sample_injective_of_mod_integer (hinj _ _ hloops)
    exact hu (et ▸ ht')

/-- The original class bridge on the untouched cuts, now with the enlarged
relative loop and retained short-tip graph control. -/
theorem paste_embedded_read :
    ∃ K : EmbeddedLowerMiddle T,
      EqOn K.loop B.doubledCurve B.fixed ∧
      (∀ t ∈ Icc T.a T.d, (t,K.lower t) ∈ B.targetGraph) ∧
      IsEmbedding (K.lower : I → W U) := by
  let _ := physicalAtlas U
  obtain ⟨g,hg,hper,hfix,hreg,hinj,hgraph⟩ := B.exists_embedded_read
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
  refine ⟨E,hfix,?_,(E.lower.continuous.isClosedEmbedding hInj).isEmbedding⟩
  intro t ht
  change (t,K t) ∈ B.targetGraph
  rw [hmid t ht]
  exact hgraph t ht

end FullLowerWindows

structure FullLowerEmbedding (D : EmbeddedLowerMiddle T) where
  windows : FullLowerWindows D
  improved : EmbeddedLowerMiddle T
  full_embedding : IsEmbedding (improved.lower : I → W U)
  loop_fixed : EqOn improved.loop windows.doubledCurve windows.fixed
  graph : ∀ t ∈ Icc T.a T.d, (t,improved.lower t) ∈ windows.targetGraph
  same_outer : EqOn improved.lower D.lower (Icc T.a T.d)ᶜ
  same_left_tip : ∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → improved.lower t = D.lower t
  same_right_tip : ∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → improved.lower.symm t = D.lower.symm t
  same_upper_intersection : range improved.lower ∩ range T.upper = range D.lower ∩ range T.upper

namespace EmbeddedLowerMiddle

/-- Full embedding of the improved lower path, starting from this actual
previously produced middle and keeping its original relative data. -/
theorem original_full_lower_embedding (D : EmbeddedLowerMiddle T) : Nonempty (FullLowerEmbedding D) := by
  obtain ⟨B⟩ := FullLowerWindows.exists_windows D
  obtain ⟨E,he,hgraph,hEmb⟩ := B.paste_embedded_read
  exact ⟨⟨B,E,hEmb,he,hgraph,fun _ ht => (E.fixed_outer ht).trans (D.fixed_outer ht).symm,
    fun t ht => (E.left_tip t ht).trans (D.left_tip t ht).symm,
    fun t ht => (E.right_tip t ht).trans (D.right_tip t ht).symm,
    E.lower_inter_upper.trans D.lower_inter_upper.symm⟩⟩

end EmbeddedLowerMiddle

/-- Supply the original full lower embedding from the already-proved
actual middle construction on the same prepared pair. -/
theorem PreparedTipPair.original_full_lower_embedding (T : PreparedTipPair R m b N s L A) :
    ∃ D : EmbeddedLowerMiddle T, Nonempty (FullLowerEmbedding D) := by
  obtain ⟨D⟩ := T.native_embedded_lower_middle
  exact ⟨D,D.original_full_lower_embedding⟩

/-- The original chosen whiskers and side homotopy give the same old-set
and band class after the full lower embedding. -/
theorem original_full_lower_embedding_with_whiskers
    {p₀ q₀ : W U} {γ δ : Path p₀ q₀} (Δ : γ.Homotopy δ)
    (left : Path p p₀) (right : Path q₀ q)
    (ηL : ((left.trans γ).trans right).Homotopy L)
    (T₀ : PreparedTipPair R m b N s L ((left.trans δ).trans right))
    (D₀ : EmbeddedLowerMiddle T₀)
    (hηL : ∀ z, ηL z ∈ X ∩ H1.band R m b)
    (hleft : ∀ t, left t ∈ H1.band R m b)
    (hright : ∀ t, right t ∈ H1.band R m b)
    (hΔ : ∀ z, Δ z ∈ H1.band R m b) :
    ∃ E : FullLowerEmbedding D₀,
      (∀ z, (ηL.trans (T₀.lowerHom.trans E.improved.homotopy)) z ∈ X ∩ H1.band R m b) ∧
      (∀ z, (((ηL.trans (T₀.lowerHom.trans E.improved.homotopy)).symm.trans
          (I3Collar.whiskerHomotopy left right Δ)).trans T₀.upperHom) z ∈ H1.band R m b) := by
  obtain ⟨E⟩ := D₀.original_full_lower_embedding
  obtain ⟨hold,hband⟩ := middle_class_compositions Δ left right ηL
    (T₀.lowerHom.trans E.improved.homotopy) hηL E.improved.old_class hleft hright hΔ
  exact ⟨E,hold,I3Collar.trans_mem _ _ hband (fun z => (T₀.upper_side z).2)⟩

end Poincare4D.H1.Handle.I3SmoothMiddle
