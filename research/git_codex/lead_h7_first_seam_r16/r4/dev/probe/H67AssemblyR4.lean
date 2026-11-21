import H67ExchangeR4
import H67CarrierR4
import H67LiveAssemblyR3
import H345LeavesR4
import H7SReviewR3

/-! The six H67 leaves on the selected R4 action. Retained and transferred
overlaps have separate sources of incidence on the new marked carriers. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H67.R4

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6
open ProperCobordism H1.Handle.H1F H2F H2R5 H2R5PortBridge H3 H345 H7S
open Poincare4D.H345.R2 (H4Read)
open Poincare4D.H345.R4 (Action)
open Poincare4D.H67.R3 (PushedCollarCoverLeaf MovingPiecesEscapeLeaf
  SharedCutUpperLeaf MovingPieceIncidenceLeaf)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Φ : FlowExportR3 B} {Pk : PackageR3 B Φ} {H : H4Read Pk}

abbrev retained (F : Action Pk H) (i : ℕ) :=
  closure ((B.core.raw.z i).carrier \ F.removed i)

def RetainedUpperLeaf (F : Action Pk H) (L : ExchangeLeaves F) : Prop :=
  ∀ i x, x ∈ retained F i → x ∈ (B.core.raw.z i).upper →
    x ∈ ((exchangeFamily_of_h56 F L) i).triad.upper

def TransferIncidenceLeaf (F : Action Pk H) (L : ExchangeLeaves F) : Prop :=
  let Z := exchangedTriads (exchangeFamily_of_h56 F L)
  ∀ i j x, i ≠ j → x ∈ (Z i).carrier → x ∈ (Z j).carrier →
    (x ∈ F.added i ∨ x ∈ F.added j) → x ∉ (Z i).side ∩ (Z j).side →
    i % 2 ≠ j % 2 ∧ x ∈ (Z i).upper ∧ x ∈ (Z j).upper

theorem incidence_of_retention_and_transfers (F : Action Pk H) (L : ExchangeLeaves F)
    (pre : H7S.R3.ExchangedSeamIncidence B.core.raw.z)
    (ends : RetainedUpperLeaf F L) (transfer : TransferIncidenceLeaf F L) :
    H7S.R3.ExchangeIncidenceLeaf (exchangeFamily_of_h56 F L) := by
  intro i j x hij hx hy hs
  have hxi : x ∈ retained F i ∪ F.added i := hx
  have hxj : x ∈ retained F j ∪ F.added j := hy
  rcases hxi with hi | ai
  · rcases hxj with hj | aj
    · have hpre (k : ℕ) : retained F k ⊆ (B.core.raw.z k).carrier :=
        closure_minimal sdiff_subset (B.core.raw.z k).compact.isClosed
      obtain ⟨parity, ui, uj⟩ := pre i j x hij (hpre i hi) (hpre j hj) hs
      exact ⟨parity, ends i x hi ui, ends j x hj uj⟩
    · exact transfer i j x hij hx hy (Or.inr aj) hs
  · exact transfer i j x hij hx hy (Or.inl ai) hs

variable {seed : OriginalRealization U} {A : AnchoredOutput seed}
  {labels : Diagram106Labels} {C : H2Read A labels} {K : H345.R4.H3Family seed labels}

theorem active_transfer_nonempty (I : H345.R4.H345CertificateR4 C K)
    (i : ℕ) (j : Fin (I.h3.T.Bconstructed (i+1)).count) :
    (I.live.added i).Nonempty := by
  let k := ((I.h3.a.bsys (i+1)).cover.pair j).k
  obtain ⟨x, hx⟩ := H2R5.characteristic_trace_nonempty_coreR21 (B := C.blueprint) (i+1) k
  exact ⟨(I.live.h5.b.Bmove (i+1)).map 1 x, mem_iUnion.mpr ⟨k, mem_image_of_mem _ hx⟩⟩

theorem incidence_of_h2_and_transfer (I : H345.R4.H345CertificateR4 C K)
    (L : ExchangeLeaves I.live) (adj : H6ConsecutiveWindows C.frame.windows)
    (cut : SharedCutUpperLeaf C.frame.layout) (moving : MovingPieceIncidenceLeaf C.frame.carving C.frame.push)
    (ends : RetainedUpperLeaf I.live L) (transfer : TransferIncidenceLeaf I.live L) :
    H7S.R3.ExchangeIncidenceLeaf (exchangeFamily_of_h56 I.live L) :=
  incidence_of_retention_and_transfers I.live L
    (R3.preIncidence_of_window_marks C.checked.e1Selection adj C.checked.a2 cut moving) ends transfer

theorem cover_of_h2 (I : H345.R4.H345CertificateR4 C K) (L : ExchangeLeaves I.live)
    (adj : H6ConsecutiveWindows C.frame.windows) (cover : PushedCollarCoverLeaf C.frame.carving) :
    AmbientCoverLeaf (exchangeFamily_of_h56 I.live L) :=
  H345.R4.ambientCover_of_preExchangeCover I.live (exchangeFamily_of_h56 I.live L)
    ((R3.actualPreExchangeCover_iff (C := C) adj).mpr cover)

theorem localFiniteness_of_h2 (I : H345.R4.H345CertificateR4 C K) (L : ExchangeLeaves I.live)
    (escape : MovingPiecesEscapeLeaf C.frame.carving C.frame.push) :
    LocalFinitenessLeaf (exchangeFamily_of_h56 I.live L) :=
  H345.R4.localFiniteness_of_preExchange I.live (exchangeFamily_of_h56 I.live L)
    ((R3.actualPreExchangeLocallyFinite_iff (C := C)).mpr escape)

theorem h67At_of_exchange_leaves_R4 (I : H345.R4.H345CertificateR4 C K)
    (L : ExchangeLeaves I.live) (adj : H6ConsecutiveWindows C.frame.windows)
    (cut : SharedCutUpperLeaf C.frame.layout) (moving : MovingPieceIncidenceLeaf C.frame.carving C.frame.push)
    (ends : RetainedUpperLeaf I.live L) (transfer : TransferIncidenceLeaf I.live L)
    (cover : PushedCollarCoverLeaf C.frame.carving)
    (escape : MovingPiecesEscapeLeaf C.frame.carving C.frame.push)
    (geometry : R3.ChosenProductGeometryLeaf (exchangeFamily_of_h56 I.live L)
      (incidence_of_h2_and_transfer I L adj cut moving ends transfer) (cover_of_h2 I L adj cover)
      (localFiniteness_of_h2 I L escape)) : H345.R4.H67AtR4 I :=
  ⟨exchangeFamily_of_h56 I.live L, incidence_of_h2_and_transfer I L adj cut moving ends transfer,
    cover_of_h2 I L adj cover, localFiniteness_of_h2 I L escape, R3.trajectory_of_chosenProducts geometry⟩

/-- The literal chart carries the R3 even raw lower endpoint to the physical
H2 bottom. This proof reads the placed, transferred family itself. -/
theorem even_preChunk_side_lower_subset_bottom (F : Action Pk H)
    (C : ExchangeFamily F.source) (inc : H7S.R3.ExchangeIncidenceLeaf C)
    (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C)
    (traj : H7S.R3.ProductTrajectoryLeaf C inc cover finite) {i : ℕ} (hi : i % 2 = 0) :
    (B.core.raw.z i).side ∩ (B.core.raw.z i).lower ⊆ range (bottom (U : Set P)) := by
  rintro x ⟨hs, hl⟩
  obtain ⟨p, D, rem⟩ := traj (localProducts_of_source C)
  let S := exchangeSystem C p cover finite
  have hS : x ∈ (C i).triad.side := (C i).side_eq.symm ▸ hs
  have bc : ((B.core.raw.z i).side_chart ⟨x, hs⟩).2 = 0 :=
    ((B.core.raw.z i).side_lower ⟨x, hs⟩).mp hl
  have ec : ((C i).triad.side_chart ⟨x, hS⟩).2 = 0 :=
    (congrArg Prod.snd ((C i).side_chart_eq ⟨x, hS⟩ hs)).trans bc
  exact H7S.R3.even_raw_lower_subset_bottom S (H7S.R3.chosenSeamReads S inc D).mark D.stop rem hi
    (((C i).triad.side_lower ⟨x, hS⟩).mpr ec)

end Poincare4D.H67.R4
