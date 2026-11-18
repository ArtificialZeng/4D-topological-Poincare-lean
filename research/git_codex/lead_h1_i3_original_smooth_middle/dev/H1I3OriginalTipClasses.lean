import H1I3PreparedTipPair

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The fixed interval bridge on the prepared path, with its original
lower homotopy composed into the all-time old-set track. -/
theorem PreparedTipPair.middle_replacement
    {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A)
    (L' : Path p q) (hnear : L'.toContinuousMap ∈ T.middle.neighborhood)
    (hfix : EqOn L' T.lower (Icc T.a T.d)ᶜ) :
    ∃ H : T.lower.Homotopy L',
      (∀ u t, t ∉ Ioo T.a T.d → H (u,t) = T.lower t) ∧
      (∀ z, H z ∈ X ∩ H1.band R m b) ∧
      (∀ z, H z ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
      (∀ u t, t ≠ 0 → t ≠ 1 → H (u,t) ∈ interiorStratum U) ∧
      (∀ z, (T.lowerHom.trans H) z ∈ X ∩ H1.band R m b) := by
  have hs (t : I) : T.lower t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b := by
    have h : T.lowerHom (1,t) = T.lower t := T.lowerHom.apply_one t
    exact h ▸ T.lower_strict (1,t)
  have hi (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : T.lower t ∈ interiorStratum U := by
    have h : T.lowerHom (1,t) = T.lower t := T.lowerHom.apply_one t
    exact h ▸ T.lower_interior 1 t h0 h1
  obtain ⟨H,fix,old,strict,inside⟩ :=
    controlled_middle_track R m b N T.lower L' T.a_pos T.a_lt_d T.d_lt_one
      hs hi T.middle hnear hfix
  exact ⟨H,fix,old,strict,inside,I3Collar.trans_mem _ _ T.lower_old old⟩

/-- Protect the closed overlaps of both endpoint collars with the middle cut.
The same original germ is then read on the full two closed tip intervals. -/
theorem PreparedTipPair.protected_middle_replacement
    {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A)
    (L' : Path p q) (hnear : L'.toContinuousMap ∈ T.middle.neighborhood)
    (hfix : EqOn L' T.lower (Icc T.a T.d)ᶜ)
    (hl : ∀ t : I, T.ε/2 ≤ (t:ℝ) → (t:ℝ) ≤ 3*T.ε/4 → L' t = T.lower t)
    (hr : ∀ t : I, T.ε/2 ≤ (t:ℝ) → (t:ℝ) ≤ 3*T.ε/4 → L'.symm t = T.lower.symm t) :
    ∃ H : T.lower.Homotopy L',
      (∀ z, (T.lowerHom.trans H) z ∈ X ∩ H1.band R m b) ∧
      (∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → L' t =
        tipGerm T.leftBox T.leftTangent true (insertedTipTime true true T.ε t)) ∧
      (∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → L'.symm t =
        tipGerm T.rightBox T.rightTangent false (insertedTipTime false true T.ε t)) := by
  obtain ⟨H,_,_,_,_,hOld⟩ := T.middle_replacement L' hnear hfix
  refine ⟨H,hOld,?_,?_⟩
  · intro t ht
    have h : L' t = T.lower t := by
      by_cases h : T.ε/2 ≤ (t:ℝ)
      · exact hl t h ht
      · apply hfix
        intro he
        apply h
        have hle : (T.a:ℝ) ≤ (t:ℝ) := he.1
        rwa [T.a_exact] at hle
    exact h.trans (T.left_lower t (ht.trans (by linarith [T.ε_pos])))
  · intro t ht
    have h : L'.symm t = T.lower.symm t := by
      by_cases h : T.ε/2 ≤ (t:ℝ)
      · exact hr t h ht
      · change L' (unitInterval.symm t) = T.lower (unitInterval.symm t)
        apply hfix
        intro he
        apply h
        have hle : (unitInterval.symm t : ℝ) ≤ (T.d:ℝ) := he.2
        rw [reverse_time_depth,T.d_exact] at hle
        linarith
    exact h.trans (T.right_lower t (ht.trans (by linarith [T.ε_pos])))

theorem PreparedTipPair.separated
    {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A) :
    range T.lower ∩ range T.upper = {p,q} := by
  apply separated_path_ranges s T.lower T.upper
  · intro t h0 h1
    have h : T.lowerHom (1,t) = T.lower t := T.lowerHom.apply_one t
    exact h ▸ T.lower_interior 1 t h0 h1
  · intro t
    have h : T.upperHom (1,t) = T.upper t := T.upperHom.apply_one t
    exact h ▸ (T.upper_side (1,t)).1

/-- The original feet and literal prior homotopy supply the prepared
regular common germs and the two exact class compositions. -/
theorem finite_original_common_tip_preparation
    (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    (s : Side) {ι : Type} [Finite ι] (p q : ι → W U)
    (γ δ : ∀ i, Path (p i) (q i)) (Δ : ∀ i, (γ i).Homotopy (δ i))
    (hγ : ∀ i t, γ i t ∈ X ∩ H1.band R m b)
    (hδ : ∀ i t, δ i t ∈ sideSet U s ∩ H1.band R m b)
    (hΔ : ∀ i z, Δ i z ∈ H1.band R m b) :
    ∃ F : TaggedStrictFeet (B := H1.band R m b) N s p q,
      ∃ lower : ∀ i, Path (F.foot (i,false)) (F.foot (i,true)),
      ∃ ηL : ∀ i, (((F.left i).trans (γ i)).trans (F.right i)).Homotopy (lower i),
      (∀ i z, ηL i z ∈ X ∩ H1.band R m b) ∧
      ∀ i, ∃ T : PreparedTipPair R m b N s (lower i) (((F.left i).trans (δ i)).trans (F.right i)),
        IsOpen T.middle.neighborhood ∧ T.lower.toContinuousMap ∈ T.middle.neighborhood ∧
        range T.lower ∩ range T.upper = {F.foot (i,false),F.foot (i,true)} ∧
        (∀ z, ((ηL i).trans T.lowerHom) z ∈ X ∩ H1.band R m b) ∧
        (∀ z, ((((ηL i).trans T.lowerHom).symm.trans
          (I3Collar.whiskerHomotopy (F.left i) (F.right i) (Δ i))).trans T.upperHom) z ∈
            H1.band R m b) := by
  obtain ⟨F,lower,ηL,hηL,hL,hI,hU,_,_,_⟩ :=
    finite_strict_lower_middle_replacement R m b N s p q γ δ Δ hγ hδ hΔ
  refine ⟨F,lower,ηL,hηL,?_⟩
  intro i
  have hne : F.foot (i,false) ≠ F.foot (i,true) := by
    intro h
    have e := congrArg Prod.snd (F.inj h)
    cases e
  obtain ⟨T⟩ := prepare_original_tip_pair R m b N s hne (lower i)
    (((F.left i).trans (δ i)).trans (F.right i)) (hL i) (hI i) (hU i)
  obtain ⟨old,band⟩ := middle_class_compositions (Δ i) (F.left i) (F.right i)
    (ηL i) T.lowerHom (hηL i) T.lower_old (fun t => (F.left_mem i t).2.1)
    (fun t => (F.right_mem i t).2.1) (hΔ i)
  exact ⟨T,T.middle.neighborhood_open isCompact_Icc,T.middle.original_mem,T.separated,old,
    I3Collar.trans_mem _ _ band (fun z => (T.upper_side z).2)⟩

end Poincare4D.H1.Handle.I3SmoothMiddle
