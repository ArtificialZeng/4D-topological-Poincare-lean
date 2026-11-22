import R11FMovedCrossingGerms

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45 H456

/-- The two ascending carriers agree on the common level outside a closed cap
region. It is sufficient to protect the passed descending sheets from that region. -/
structure CommonLevelComparisonAway {W : Type} [TopologicalSpace W] (S A A' : Set W) where
  exceptional : Set W
  closed_on_level : IsClosed ((Subtype.val : S → W) ⁻¹' exceptional)
  agree : ∀ y ∈ S, y ∉ exceptional → (y ∈ A ↔ y ∈ A')

namespace CommonLevelComparisonAway

variable {W : Type} [TopologicalSpace W] {S A A' D : Set W}
  (J : CommonLevelComparisonAway S A A')

theorem no_new_hits (hlevel : A' ⊆ S) (hav : Disjoint D J.exceptional) :
    D ∩ A' ⊆ D ∩ A :=
  fun y hy => ⟨hy.1,(J.agree y (hlevel hy.2)
    (fun he => Set.disjoint_left.mp hav hy.1 he)).mpr hy.2⟩

theorem germ_at {p : W} (hp : p ∈ S) (hpe : p ∉ J.exceptional) :
    ∃ (O : Set S), IsOpen O ∧ (⟨p,hp⟩ : S) ∈ O ∧ ∀ y ∈ O, y.val ∈ A ↔ y.val ∈ A' :=
  ⟨_,J.closed_on_level.isOpen_compl,hpe,fun y hy => J.agree y.val y.property hy⟩

end CommonLevelComparisonAway

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {C : CanonicalReturns seed} {b : CanonicalBAction C}

/-- Exact cap comparison and a pullback condition on the original passed X
descenders. The region and its pullback are in the actual common-level geometry. -/
structure CanonicalCapCrossingComparison (x : CanonicalXSide C b)
    (L : BeltWindowsR3 (canonicalR3World C) b) where
  cap : ∀ i (a : (canonicalR3World C).P i ⊕ (canonicalR3World C).M i),
    CommonLevelComparisonAway ((canonicalR3World C).level i)
      ((canonicalR3World C).movedA b i (Sum.inr a)) (range (L.belts.belt i (Sum.inr a)))
  avoids_pullback : ∀ i k a,
    Disjoint (Subtype.val '' range (C.h3.toR3.N.descending i k))
      (((x.Xmove i).map 1) ⁻¹' (cap i a).exceptional)

/-- A cap region outside the motion support is pulled back to itself. Thus an
existing collar avoidance on the passed descenders is sufficient on fixed caps. -/
theorem fixed_cap_avoids_pullback (x : CanonicalXSide C b) (i : ℕ)
    (k : (canonicalR3World C).Row i) (E : Set (W U))
    (havoid : Disjoint (Subtype.val '' range (C.h3.toR3.N.descending i k)) E)
    (hfixed : Disjoint E (x.Xmove i).support) :
    Disjoint (Subtype.val '' range (C.h3.toR3.N.descending i k))
      (((x.Xmove i).map 1) ⁻¹' E) := by
  apply Set.disjoint_left.mpr
  intro y hy hEy
  let f := (x.Xmove i).map 1
  have hE : f y ∈ E := hEy
  have hfy : f (f y) = f y :=
    (x.Xmove i).fixed_outside 1 (f y) (fun h => Set.disjoint_left.mp hfixed hE h)
  have eq : f y = y := f.injective hfy
  exact Set.disjoint_left.mp havoid hy (eq ▸ hE)

private theorem CanonicalCapCrossingComparison.moved_avoids {x : CanonicalXSide C b}
    {L : BeltWindowsR3 (canonicalR3World C) b} (J : CanonicalCapCrossingComparison x L)
    (i : ℕ) (k : (canonicalR3World C).Row i)
    (a : (canonicalR3World C).P i ⊕ (canonicalR3World C).M i) :
    Disjoint ((canonicalR3World C).movedD x i k) (J.cap i a).exceptional := by
  apply Set.disjoint_left.mpr
  intro y hy he
  change y ∈ (x.Xmove i).map 1 '' (Subtype.val '' range (C.h3.toR3.N.descending i k)) at hy
  obtain ⟨p,hp,rfl⟩ := hy
  exact Set.disjoint_left.mp (J.avoids_pullback i k a) hp he

theorem canonicalMovedCrossingChecks_of_capComparison (x : CanonicalXSide C b)
    (L : BeltWindowsR3 (canonicalR3World C) b) (J : CanonicalCapCrossingComparison x L) :
    CanonicalMovedCrossingChecks x L where
  no_new_hits i k a := (J.cap i a).no_new_hits (L.level i (Sum.inr a)) (J.moved_avoids i k a)
  partner_germ i k a hm p hpair := by
    obtain ⟨q,hq,⟨chart⟩⟩ := (x.delta i k (Sum.inr a)).1 hm
    have hqp : q = p := Set.singleton_injective (hq.symm.trans hpair)
    subst q
    have hpD : p ∈ (canonicalR3World C).movedD x i k :=
      (show p ∈ (canonicalR3World C).movedD x i k ∩
        (canonicalR3World C).movedA b i (Sum.inr a) from hpair.symm ▸ mem_singleton p).1
    have hpe : p ∉ (J.cap i a).exceptional := fun he =>
      Set.disjoint_left.mp (J.moved_avoids i k a) hpD he
    exact ⟨chart.point_in,(J.cap i a).germ_at chart.point_in hpe⟩

theorem canonicalMovedPairing_of_capComparison (x : CanonicalXSide C b)
    (L : BeltWindowsR3 (canonicalR3World C) b) (J : CanonicalCapCrossingComparison x L) :
    CanonicalMovedPairing x L :=
  canonicalMovedPairing_of_crossingChecks x L (canonicalMovedCrossingChecks_of_capComparison x L J)

end Poincare4D.R11F.R3
