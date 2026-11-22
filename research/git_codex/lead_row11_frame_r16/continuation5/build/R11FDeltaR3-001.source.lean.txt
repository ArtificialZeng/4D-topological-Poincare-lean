import R11FCanonicalR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 H45 H456

variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V]

/-- The literal final delta over moved complexes, before any belt comparison. -/
def ComplexDeltaR3 (G : BeltWorld W V) {b : G.BAction} (x : G.XAction b) : Prop :=
  ∀ i k a,
    let D := G.movedD x i k
    let A := G.movedA b i a
    (G.matching i k = a → ∃ p, D ∩ A = {p} ∧ G.transverse i A D p) ∧
    (G.matching i k ≠ a → Disjoint D A)

/-- The positive comparison is localized at the unique complex crossing.
The negative one concerns the entire arrived sphere. -/
structure ArrivedCrossingComparisons (G : BeltWorld W V) {b : G.BAction}
    (x : G.XAction b) (L : BeltDataR3 G b) : Prop where
  other : ∀ i k a, G.matching i k ≠ a → Disjoint (G.movedD x i k) (range (L.belt i a))
  matched : ∀ i k p,
    let a := G.matching i k
    let D := G.movedD x i k
    D ∩ G.movedA b i a = {p} →
      D ∩ range (L.belt i a) = {p} ∧ G.transverse i (range (L.belt i a)) D p

theorem finalPairing_iff_crossingComparisons (G : BeltWorld W V) {b : G.BAction}
    (x : G.XAction b) (h : ComplexDeltaR3 G x) (L : BeltDataR3 G b) :
    FinalPairingR3 G x L ↔ ArrivedCrossingComparisons G x L := by
  constructor
  · intro result
    constructor
    · intro i k a hn
      exact disjoint_iff_inter_eq_empty.mpr
        ((result i k a).1.trans (disjoint_iff_inter_eq_empty.mp ((h i k a).2 hn)))
    · intro i k p
      dsimp only
      intro hp
      exact ⟨(result i k _).1.trans hp,(result i k _).2 rfl p hp⟩
  · intro hits i k a
    by_cases he : G.matching i k = a
    · subst a
      obtain ⟨p,hp,_⟩ := (h i k _).1 rfl
      refine ⟨(hits.matched i k p hp).1.trans hp.symm,?_⟩
      exact fun _ q hq => (hits.matched i k q hq).2
    · exact ⟨(disjoint_iff_inter_eq_empty.mp (hits.other i k a he)).trans
          (disjoint_iff_inter_eq_empty.mp ((h i k a).2 he)).symm,
        fun hm => (he hm).elim⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {C : CanonicalReturns seed} {b : CanonicalBAction C}

theorem canonical_complex_delta (x : CanonicalXSide C b) :
    ComplexDeltaR3 (canonicalR3World C) x := x.delta

end Poincare4D.R11F.R3
