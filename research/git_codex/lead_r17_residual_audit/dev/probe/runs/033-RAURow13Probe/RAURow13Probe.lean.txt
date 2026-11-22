import H345MasterR4
import H67AssemblyR4

/-! Row 13 (Proper infinite cancellation and product on the same W):
compiled T3 connection terms and exact T3 gap propositions. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.RAU

open OriginalCountableMorseDecomposition Section10Skeleton TopChainTerminal
open CompactBlockStage ProperExhaustionProduct H2R5Port H7S H345

/-! ## T3 CONNECTED terms (Row 13 accepted gluing/terminal engines) -/

/-- Row 13's exhaustion gluing (`ProperExhaustionProduct`), compact block stage gluing
(`CompactBlockStage`), and own-realization terminal (`TopChainTerminal`) are fully connected:
`OwnAnchoredH7` implies `OwnRealizationBlockCharts`, `OwnRealizationProduct`, and `H9Target`. -/
theorem r13_ownH7_to_ownBlockCharts_connected (h7 : OwnAnchoredH7) :
    OwnRealizationBlockCharts :=
  ownBlockCharts_of_ownH7 h7

theorem r13_ownBlockCharts_to_ownProduct_connected (hB : OwnRealizationBlockCharts) :
    OwnRealizationProduct :=
  ownProduct_of_blockCharts hB

theorem r13_ownProduct_to_H9_connected (hP : OwnRealizationProduct) : H9Target :=
  fun M _ _ _ hm => terminal_of_ownProduct hP M hm

/-- Row 13's per-certificate H6–H7 reduction (`H7S.R3.h7Target_of_sourceLeaves`) turns
`H67AtR4 I` directly into `H2R5Port.H7TargetR3` on the same anchored realization. -/
theorem r13_h67Leaves_to_h7Target_connected
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {seed : OriginalRealization U} {A : H2F.AnchoredOutput seed}
    {labels : H2F.Diagram106Labels} {C : H2Read A labels}
    {K : R4.H3Family seed labels} (I : R4.H345CertificateR4 C K)
    (h : R4.H67AtR4 I) :
    H7TargetR3 (H1.Handle.H1F.anchoredOriginalRealization seed) :=
  H7S.R3.h7Target_of_sourceLeaves h

/-! ## T3 GAP propositions (exact missing statements for Row 13 consumers) -/

/-- GAP R13.1: Universal H6–H7 leaf contract (`OwnH67LeavesR4 K`), the exact fourth geometric
hypothesis of `poincare_of_all_named_leaves_R4` (combines exchange family, off-side incidence,
ambient cover, local finiteness, seam pasting, and itinerary remainder across all own realizations). -/
def R13Gap_OwnH67LeavesR4 {labels : H2F.Diagram106Labels} (K : R4.H3Policy labels) : Prop :=
  R4.OwnH67LeavesR4 K

/-- GAP R13.2: Per-certificate six-leaf H6–H7 geometric supply (`ExchangeLeaves`, consecutive windows,
shared-cut/moving-piece/retained/transfer incidence, pushed-collar cover, moving-piece escape,
and `ChosenProductGeometryLeaf` for seam pasting & itinerary remainder). -/
def R13Gap_PerCertificateH67Geometry
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {seed : OriginalRealization U} {A : H2F.AnchoredOutput seed}
    {labels : H2F.Diagram106Labels} {C : H2Read A labels}
    {K : R4.H3Family seed labels} (I : R4.H345CertificateR4 C K) : Prop :=
  ∃ (L : H67.R4.ExchangeLeaves I.live)
    (adj : H2F.H6ConsecutiveWindows C.frame.windows)
    (cut : H67.R3.SharedCutUpperLeaf C.frame.layout)
    (moving : H67.R3.MovingPieceIncidenceLeaf C.frame.carving C.frame.push)
    (ends : H67.R4.RetainedUpperLeaf I.live L)
    (transfer : H67.R4.TransferIncidenceLeaf I.live L)
    (cover : H67.R3.PushedCollarCoverLeaf C.frame.carving)
    (escape : H67.R3.MovingPiecesEscapeLeaf C.frame.carving C.frame.push),
    H67.R3.ChosenProductGeometryLeaf (H67.R4.exchangeFamily_of_h56 I.live L)
      (H67.R4.incidence_of_h2_and_transfer I L adj cut moving ends transfer)
      (H67.R4.cover_of_h2 I L adj cover)
      (H67.R4.localFiniteness_of_h2 I L escape)

/-- The six per-certificate leaves of `R13Gap_PerCertificateH67Geometry I` connect directly
via `H67.R4.h67At_of_exchange_leaves_R4` to `H67AtR4 I` and `H7TargetR3`. -/
theorem r13_perCertificate_sixLeaves_to_h7Target_connected
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {seed : OriginalRealization U} {A : H2F.AnchoredOutput seed}
    {labels : H2F.Diagram106Labels} {C : H2Read A labels}
    {K : R4.H3Family seed labels} (I : R4.H345CertificateR4 C K)
    (h : R13Gap_PerCertificateH67Geometry I) :
    H7TargetR3 (H1.Handle.H1F.anchoredOriginalRealization seed) := by
  rcases h with ⟨L, adj, cut, moving, ends, transfer, cover, escape, geom⟩
  exact H7S.R3.h7Target_of_sourceLeaves
    (H67.R4.h67At_of_exchange_leaves_R4 I L adj cut moving ends transfer cover escape geom)

/-- GAP R13.3: Universal compact block charts for every own realization (`OwnRealizationBlockCharts`),
the single top-chain input whose proof immediately closes `OwnRealizationProduct` and `H9Target`. -/
def R13Gap_OwnRealizationBlockCharts : Prop :=
  OwnRealizationBlockCharts

/-- GAP R13.4: Universal proper product on the same `W U` (`OwnRealizationProduct`). -/
def R13Gap_OwnRealizationProduct : Prop :=
  OwnRealizationProduct

end Poincare4D.RAU
