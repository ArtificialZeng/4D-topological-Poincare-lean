import R11FTrapChecksR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

def canonicalR3World (C : CanonicalReturns seed) : BeltWorld (W U) Sphere2 :=
  actualBeltWorld C.h3 (CanonicalBAction C) (CanonicalXSide C)
    (fun b => b.Bmove) (fun x => x.Xmove) (fun b => b.offB)

structure CanonicalH5OutputR3 (C : CanonicalReturns seed) where
  charts : CanonicalChartFamily C
  rooms : CanonicalRooms C charts
  moves : CanonicalExtensions C charts
  windows : BeltWindowsR3 (canonicalR3World C) moves.b.side
  belt_embedding : ∀ i a, IsEmbedding (windows.belts.belt i a)
  final_pairing : FinalPairingR3 (canonicalR3World C) moves.x.side windows.belts

def CanonicalH5OutputR3.toH5Output {C : CanonicalReturns seed} (out : CanonicalH5OutputR3 C) :
    H5OutputR3 (canonicalR3World C) :=
  H5OutputR3.ofWindows out.moves.x.side out.windows out.belt_embedding out.final_pairing

theorem canonical_h5_of_leaves_R3 (C : CanonicalReturns seed)
    (charts : CanonicalChartFamily C) (rooms : CanonicalRooms C charts)
    (moves : CanonicalExtensions C charts)
    (windows : BeltWindowsR3 (canonicalR3World C) moves.b.side)
    (emb : ∀ i a, IsEmbedding (windows.belts.belt i a))
    (pair : FinalPairingR3 (canonicalR3World C) moves.x.side windows.belts) :
    Nonempty (CanonicalH5OutputR3 C) :=
  ⟨⟨charts,rooms,moves,windows,emb,pair⟩⟩

theorem canonical_h5_of_relative_products_R3 (C : CanonicalReturns seed)
    (hb : ∀ i j, Nonempty (CanonicalBRelativeProductAtlas C i j))
    (hx : ∀ i j, Nonempty (CanonicalXRelativeProductAtlas C i j))
    (rooms : CanonicalRooms C (canonicalChartsOfRelativeProducts C hb hx))
    (moves : CanonicalExtensions C (canonicalChartsOfRelativeProducts C hb hx))
    (windows : BeltWindowsR3 (canonicalR3World C) moves.b.side)
    (emb : ∀ i a, IsEmbedding (windows.belts.belt i a))
    (pair : FinalPairingR3 (canonicalR3World C) moves.x.side windows.belts) :
    Nonempty (CanonicalH5OutputR3 C) :=
  canonical_h5_of_leaves_R3 C (canonicalChartsOfRelativeProducts C hb hx) rooms moves windows emb pair

theorem canonical_active_h5_of_relative_products_R3 (h : actualActiveReturns seed) :
    let C := (canonicalReturns h).returns
    ∀ (hb : ∀ i j, Nonempty (CanonicalBRelativeProductAtlas C i j))
      (hx : ∀ i j, Nonempty (CanonicalXRelativeProductAtlas C i j)),
      let A := canonicalChartsOfRelativeProducts C hb hx
      CanonicalRooms C A → ∀ (moves : CanonicalExtensions C A)
        (windows : BeltWindowsR3 (canonicalR3World C) moves.b.side),
        (∀ i a, IsEmbedding (windows.belts.belt i a)) →
        FinalPairingR3 (canonicalR3World C) moves.x.side windows.belts →
        Nonempty (CanonicalH5OutputR3 C) :=
  fun hb hx rooms moves windows emb pair =>
    canonical_h5_of_relative_products_R3 _ hb hx rooms moves windows emb pair

/-- The final X delta is read on the arrived belts at the common level. -/
theorem CanonicalH5OutputR3.final_delta {C : CanonicalReturns seed} (out : CanonicalH5OutputR3 C)
    (i : ℕ) (k : Fin (C.blueprint.core.raw.Xhandles i).three) (a : AIndex C.h3.toR3.T i) :
    let D := movedD C.h3.toR3 out.moves.x.side.Xmove i k
    let L := range (out.toH5Output.belts.belt i a)
    (C.h3.toR3.N.matching i k = a → ∃ p, D ∩ L = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (C.h3.toR3.T.M2 i) L D p)) ∧
    (C.h3.toR3.N.matching i k ≠ a → Disjoint D L) := by
  have hp := out.final_pairing i k a
  constructor
  · intro hm
    obtain ⟨p,he,_⟩ := (out.moves.x.side.delta i k a).1 hm
    exact ⟨p,hp.1.trans he,hp.2 hm p he⟩
  · intro hm
    change Disjoint (movedD C.h3.toR3 out.moves.x.side.Xmove i k)
      (range (out.windows.belts.belt i a))
    have hpair : movedD C.h3.toR3 out.moves.x.side.Xmove i k ∩
        range (out.windows.belts.belt i a) =
        movedD C.h3.toR3 out.moves.x.side.Xmove i k ∩ movedA C.h3.toR3 out.moves.b.side.Bmove i a :=
      hp.1
    rw [Set.disjoint_iff_inter_eq_empty, hpair]
    exact Set.disjoint_iff_inter_eq_empty.mp ((out.moves.x.side.delta i k a).2 hm)

end Poincare4D.R11F.R3
