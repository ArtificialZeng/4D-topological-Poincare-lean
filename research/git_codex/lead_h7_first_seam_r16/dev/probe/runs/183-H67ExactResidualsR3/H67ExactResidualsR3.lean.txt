import H67IncidenceR3

/-! Exact residuals for the choice to retain the original marked triads. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H67.R3

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6
open H1.Handle.H1F H2F H2R5 H345 H7S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {L : Layout w} {S : SlabLayout L}
  {push : ∀ i, SlabPushR2 S i} {labels : Diagram106Labels}

theorem preIncidence_iff_window_marks (h : E1SelectionR2 w) (adj : H6ConsecutiveWindows w)
    (a2 : A2TargetR2 L S push) :
    H7S.R3.ExchangedSeamIncidence L.Z ↔
      SharedCutUpperLeaf L ∧ MovingPieceIncidenceLeaf S push := by
  refine ⟨fun inc => ⟨?_, ?_⟩, fun needs => preIncidence_of_window_marks h adj a2 needs.1 needs.2⟩
  · intro i x _ hi hj hs
    exact (inc i (i+1) x (by omega) hi hj hs).2
  · intro i j x ne hi hj _ hs
    exact inc i j x ne hi hj hs

variable {C : H2Read O labels}

theorem marked_exchangeFamily_iff (I : H345CertificateR3 C) :
    Nonempty {F : ExchangeFamily I.live.source //
      ∀ i, (F i).triad = C.blueprint.core.raw.z i} ↔
    (∀ i, ExchangeTopLeaf (C.blueprint.core.raw.z i)) ∧
      (∀ i, ExchangeChartLeaf I.live i (C.blueprint.core.raw.z i)) := by
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨fun i => ⟨hF i ▸ (F i).certificate⟩, ?_⟩
    intro i
    let D : ExchangeChartRead I.live i (F i).triad :=
      ⟨(F i).presentation, (F i).threeIndex, (F i).twoIndex,
        (F i).descending_eq, (F i).ascending_eq⟩
    exact ⟨hF i ▸ D⟩
  · rintro ⟨top, charts⟩
    exact ⟨⟨exchangeFamily_of_h56 I top charts, exchangeFamily_of_h56_triad I top charts⟩⟩

theorem exchangeIncidence_iff_window_marks (I : H345CertificateR3 C)
    (top : ∀ i, ExchangeTopLeaf (C.blueprint.core.raw.z i))
    (charts : ∀ i, ExchangeChartLeaf I.live i (C.blueprint.core.raw.z i))
    (adj : H6ConsecutiveWindows C.frame.windows) :
    H7S.R3.ExchangeIncidenceLeaf (exchangeFamily_of_h56 I top charts) ↔
      SharedCutUpperLeaf C.frame.layout ∧ MovingPieceIncidenceLeaf C.frame.carving C.frame.push :=
  preIncidence_iff_window_marks C.checked.e1Selection adj C.checked.a2

end Poincare4D.H67.R3
