import H1I3UpperSideAssembly

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3UpperSide
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A}

theorem fixed_short_tips_compact (T : PreparedTipPair R m b N s L A) :
    IsCompact (T.upper '' shortTipParameters (T.ε/4)) :=
  (isClosed_shortTipParameters _).isCompact.image T.upper.continuous

namespace FullUpperEmbedding
variable (K : FullUpperEmbedding T)

theorem upper_side_band (t : I) : K.upper t ∈ sideSet U s ∩ H1.band R m b :=
  (show K.homotopy (1,t) = K.upper t from K.homotopy.apply_one t) ▸ K.track (1,t)

theorem original_upper_class :
    ∀ z, (T.upperHom.trans K.homotopy) z ∈ sideSet U s ∩ H1.band R m b :=
  I3Collar.trans_mem _ _ T.upper_side K.track

/-- The full protected sampler excludes collisions of the new middle with
every unchanged outer parameter, including the compact short tips. -/
theorem avoids_fixed_outer :
    Disjoint (K.upper '' Icc T.a T.d) (T.upper '' (Icc T.a T.d)ᶜ) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨t,ht,rfl⟩ ⟨u,hu,e⟩
  have htu := K.embedded.injective (e.symm.trans (K.fixed_outer hu).symm)
  exact hu (htu ▸ ht)

theorem avoids_fixed_short_tips :
    Disjoint (K.upper '' Icc T.a T.d) (T.upper '' shortTipParameters (T.ε/4)) := by
  apply K.avoids_fixed_outer.mono_right
  apply image_mono
  intro t ht hm
  rcases ht with hl | hr
  · have h₁ : T.ε/2 ≤ (t:ℝ) := T.a_exact ▸ (show (T.a:ℝ) ≤ (t:ℝ) from hm.1)
    have h₂ : (t:ℝ) ≤ T.ε/4 := hl
    linarith [T.ε_pos]
  · have h₁ : (t:ℝ) ≤ 1-T.ε/2 := T.d_exact ▸ (show (t:ℝ) ≤ (T.d:ℝ) from hm.2)
    have h₂ : 1-T.ε/4 ≤ (t:ℝ) := hr
    linarith [T.ε_pos]

/-- The previous full lower path is used literally. Its non-endpoints lie
in the physical interior, and the new upper stays on the chosen side. -/
theorem same_full_lower_intersection {D : EmbeddedLowerMiddle T}
    (E : FullLowerEmbedding D) :
    range E.improved.lower ∩ range K.upper = {p,q} := by
  ext x
  constructor
  · rintro ⟨⟨t,rfl⟩,⟨u,hu⟩⟩
    by_cases h₀ : t = 0
    · subst t
      rw [E.improved.lower.source]
      exact mem_insert _ _
    by_cases h₁ : t = 1
    · subst t
      rw [E.improved.lower.target]
      exact mem_insert_of_mem _ rfl
    exact False.elim (Set.disjoint_left.mp (interiorStratum_disjoint_side s)
      (E.improved.lower_nonendpoint_interior t h₀ h₁)
      (hu ▸ (K.upper_side_band u).1))
  · intro hx
    rcases mem_insert_iff.mp hx with h | h
    · subst x
      exact ⟨⟨0,E.improved.lower.source⟩,⟨0,K.upper.source⟩⟩
    · have h' : x = q := h
      subst x
      exact ⟨⟨1,E.improved.lower.target⟩,⟨1,K.upper.target⟩⟩

end FullUpperEmbedding

theorem original_full_upper_side_embedding (T : PreparedTipPair R m b N s L A)
    {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) :
    ∃ K : FullUpperEmbedding T,
      range E.improved.lower ∩ range K.upper = range E.improved.lower ∩ range T.upper ∧
      (∀ z, (T.upperHom.trans K.homotopy) z ∈ sideSet U s ∩ H1.band R m b) ∧
      Disjoint (K.upper '' Icc T.a T.d) (T.upper '' shortTipParameters (T.ε/4)) := by
  obtain ⟨K⟩ := original_full_upper_embedding T
  exact ⟨K,(K.same_full_lower_intersection E).trans E.improved.lower_inter_upper.symm,
    K.original_upper_class,K.avoids_fixed_short_tips⟩

theorem original_embedded_pair_with_whiskers
    {p₀ q₀ : W U} {γ δ : Path p₀ q₀} (Δ : γ.Homotopy δ)
    (left : Path p p₀) (right : Path q₀ q)
    (ηL : ((left.trans γ).trans right).Homotopy L)
    (T₀ : PreparedTipPair R m b N s L ((left.trans δ).trans right))
    {D : EmbeddedLowerMiddle T₀} (E : FullLowerEmbedding D)
    (hηL : ∀ z, ηL z ∈ X ∩ H1.band R m b)
    (hleft : ∀ t, left t ∈ H1.band R m b)
    (hright : ∀ t, right t ∈ H1.band R m b)
    (hΔ : ∀ z, Δ z ∈ H1.band R m b) :
    ∃ K : FullUpperEmbedding T₀,
      range E.improved.lower ∩ range K.upper = {p,q} ∧
      (∀ z, (ηL.trans (T₀.lowerHom.trans E.improved.homotopy)) z ∈ X ∩ H1.band R m b) ∧
      (∀ z, (T₀.upperHom.trans K.homotopy) z ∈ sideSet U s ∩ H1.band R m b) ∧
      (∀ z, (((ηL.trans (T₀.lowerHom.trans E.improved.homotopy)).symm.trans
          (I3Collar.whiskerHomotopy left right Δ)).trans (T₀.upperHom.trans K.homotopy)) z ∈
            H1.band R m b) := by
  obtain ⟨K,_,hUpper,_⟩ := original_full_upper_side_embedding T₀ E
  obtain ⟨hold,hband⟩ := middle_class_compositions Δ left right ηL
    (T₀.lowerHom.trans E.improved.homotopy) hηL E.improved.old_class hleft hright hΔ
  exact ⟨K,K.same_full_lower_intersection E,hold,hUpper,
    I3Collar.trans_mem _ _ hband (fun z => (hUpper z).2)⟩

end Poincare4D.H1.Handle.I3UpperSide
