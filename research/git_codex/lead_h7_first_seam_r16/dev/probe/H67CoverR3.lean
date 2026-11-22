import H67ExchangeR3
import H67WindowSupportR3

/-! Ambient cover and local finiteness at the live action, with the precise H2 readouts. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H67.R3

open OriginalCountableMorseDecomposition Section10Skeleton
open H1.Handle.H1F H2F H2R5 H345 H7S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {L : Layout w} {S : SlabLayout L}
  {push : ∀ i, SlabPushR2 S i} {labels : Diagram106Labels}

theorem preExchangeCover_iff_H2R3 (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F) :
    R2.PreExchangeCoverLeaf (blueprintR3 F h) ↔ PushedCollarCoverLeaf S :=
  precover_iff_collar h.e1Selection h.consecutive h.a2

theorem preExchangeLocallyFinite_iff_H2R3 (F : FrameDataR3 L S push labels)
    (h : VerifiedFrameR3 F) :
    R2.PreExchangeLocallyFiniteLeaf (blueprintR3 F h) ↔ MovingPiecesEscapeLeaf S push :=
  prefinite_iff_movingPieces h.e1Selection h.a2

/-- The existing H2 tail bracket controls the canonical B and X cores. -/
theorem canonicalCores_locallyFinite {B : BlueprintR21 O} (p : ChunkTailProvenanceR21 B) :
    LocallyFinite (fun i => (B.Bexport i).canonical.carrier ∪ (B.Xexport i).canonical.carrier) := by
  intro x
  obtain ⟨m, hm⟩ := O.ends.raw.cofinal {x} isCompact_singleton
  have hx : x ∈ (O.ends.raw.tail m)ᶜ :=
    fun hmem => disjoint_left.mp hm (mem_singleton x) hmem
  obtain ⟨N, hN⟩ := p.low_unbounded m
  refine ⟨(O.ends.raw.tail m)ᶜ, (O.ends.raw.closed m).isOpen_compl.mem_nhds hx,
    (finite_lt_nat N).subset ?_⟩
  rintro i ⟨y, hy, hyout⟩
  change i < N
  by_contra! hn
  have hy' : y ∈ O.ends.raw.tail (p.low i) :=
    hy.elim (fun hb => (p.B_between i hb).1) (fun hc => (p.X_between i hc).1)
  exact hyout (tail_antitone (O := O) (hN i hn) hy')

variable {C : H2Read O labels}

theorem actualPreExchangeCover_iff (adj : H6ConsecutiveWindows C.frame.windows) :
    R2.PreExchangeCoverLeaf C.blueprint ↔ PushedCollarCoverLeaf C.frame.carving :=
  precover_iff_collar C.checked.e1Selection adj C.checked.a2

theorem actualPreExchangeLocallyFinite_iff :
    R2.PreExchangeLocallyFiniteLeaf C.blueprint ↔
      MovingPiecesEscapeLeaf C.frame.carving C.frame.push :=
  prefinite_iff_movingPieces C.checked.e1Selection C.checked.a2

variable (I : H345CertificateR3 C)
  (top : ∀ i, ExchangeTopLeaf (C.blueprint.core.raw.z i))
  (charts : ∀ i, ExchangeChartLeaf I.live i (C.blueprint.core.raw.z i))

theorem exchangeCover_iff_pre :
    AmbientCoverLeaf (exchangeFamily_of_h56 I top charts) ↔ R2.PreExchangeCoverLeaf C.blueprint :=
  ⟨fun h => h, R2.ambientCover_of_preExchangeCover I.live (exchangeFamily_of_h56 I top charts)⟩

theorem exchangeLocallyFinite_iff_pre :
    LocalFinitenessLeaf (exchangeFamily_of_h56 I top charts) ↔
      R2.PreExchangeLocallyFiniteLeaf C.blueprint :=
  ⟨fun h => h, R2.localFiniteness_of_preExchange I.live (exchangeFamily_of_h56 I top charts)⟩

theorem exchangeCover_iff_collar (adj : H6ConsecutiveWindows C.frame.windows) :
    AmbientCoverLeaf (exchangeFamily_of_h56 I top charts) ↔ PushedCollarCoverLeaf C.frame.carving :=
  (exchangeCover_iff_pre I top charts).trans (actualPreExchangeCover_iff adj)

theorem exchangeLocallyFinite_iff_moving :
    LocalFinitenessLeaf (exchangeFamily_of_h56 I top charts) ↔
      MovingPiecesEscapeLeaf C.frame.carving C.frame.push :=
  (exchangeLocallyFinite_iff_pre I top charts).trans actualPreExchangeLocallyFinite_iff

end Poincare4D.H67.R3
