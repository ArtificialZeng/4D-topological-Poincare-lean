import H345PhaseR2
import H7SFrame

/-! H6 reads the fixation-free belts directly. Its chunks retain the literal
carrier exchange, markings, presentation and transverse kept points. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H345.R2
open OriginalCountableMorseDecomposition Section10Skeleton Section10H6
open H2R5 H2R5Port H2R5PortBridge H3 H45 H7S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Φ : FlowExportR3 B} {Pk : PackageR3 B Φ} {H : H4Read Pk}

structure Action (Pk : PackageR3 B Φ) (H : H4Read Pk) where
  h5 : H5Read Pk H
  casson : CassonExtensionLeaf Pk
  cellular : CellularExportR4 B.core

variable (F : Action Pk H)

theorem Action.whitneyFormula : WhitneyFormulaLeaf F.h5 := whitneyFormula_of_h5 F.h5

theorem Action.support : Bsupport Pk H F.h5.b.Bmove := F.h5.b.support

theorem Action.boundary (i : ℕ) (t : unitInterval) (x : W U) (hx : x ∈ finalBoundary Pk i) :
    (F.h5.b.Bmove i).map t x = x := whole_boundary_of_phases F.h5.b F.casson i t x hx

theorem Action.level (i : ℕ) (t : unitInterval) :
    (F.h5.b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7 :=
  whole_level_of_phases F.h5.b F.casson i t

def Action.removed (i : ℕ) : Set (W U) :=
  ⋃ k, (F.h5.b.Bmove i).map 1 '' B.core.BhandleTrace i k

def Action.added (i : ℕ) : Set (W U) := F.removed (i+1)

theorem Action.added_eq_successor (i : ℕ) :
    F.added i = ⋃ k, (F.h5.b.Bmove (i+1)).map 1 '' B.core.BhandleTrace (i+1) k := rfl

theorem Action.removed_zero : F.removed 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨k, _⟩ := mem_iUnion.mp hx
  exact no_B0_threeR4 F.cellular k

def Action.descending (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three) : Set (W U) :=
  movedD Pk F.h5.x.Xmove i k

def Action.ascending (i : ℕ) (a : AIndex Pk.T i) : Set (W U) :=
  range (F.h5.belts.belt i a)

theorem Action.pairing_eq (i : ℕ) (k) (a : AIndex Pk.T i) :
    F.descending i k ∩ F.ascending i a =
      F.descending i k ∩ movedA Pk F.h5.b.Bmove i a :=
  (F.h5.final_pairing i k a).1

theorem Action.final_delta (i : ℕ) (k) (a : AIndex Pk.T i) :
    (Pk.N.matching i k = a → ∃ p,
      F.descending i k ∩ F.ascending i a = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i)
        (F.ascending i a) (F.descending i k) p)) ∧
    (Pk.N.matching i k ≠ a → Disjoint (F.descending i k) (F.ascending i a)) := by
  constructor
  · intro h
    obtain ⟨p, he, _⟩ := (F.h5.x.delta i k a).1 h
    exact ⟨p, (F.pairing_eq i k a).trans he, (F.h5.final_pairing i k a).2 h p he⟩
  · intro h
    rw [disjoint_iff_inter_eq_empty, F.pairing_eq]
    exact disjoint_iff_inter_eq_empty.mp ((F.h5.x.delta i k a).2 h)

/-- The original exchanged-chunk geometry indexed by the revised action. -/
structure ExchangedChunk (i : ℕ) where
  triad : RelTriad U
  certificate : TopCertificate triad
  exchange : triad.carrier = exchangedCarrier (B.core.raw.z i).carrier (F.removed i) (F.added i)
  side_eq : triad.side = (B.core.raw.z i).side
  side_chart_eq : ∀ (x : triad.side) (hx : x.val ∈ (B.core.raw.z i).side),
    H2R5PortH6.sideCoordinate triad x = H2R5PortH6.sideCoordinate (B.core.raw.z i) ⟨x.val,hx⟩
  presentation : CancellingPresentation triad
  threeIndex : Fin presentation.three ≃ Fin (B.core.raw.Xhandles i).three
  twoIndex : Fin presentation.two ≃ AIndex Pk.T i
  matching_eq : ∀ k, twoIndex (presentation.matching k) = Pk.N.matching i (threeIndex k)
  descending_eq : ∀ k, presentation.attachingSphere k = F.descending i (threeIndex k)
  ascending_eq : ∀ j, presentation.beltSphere j = F.ascending i (twoIndex j)
  kept : ∀ k, presentation.keptPoint k ∈ F.descending i (threeIndex k) ∩
    F.ascending i (Pk.N.matching i (threeIndex k))
  kept_transverse : ∀ k, Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i)
    (F.ascending i (Pk.N.matching i (threeIndex k)))
    (F.descending i (threeIndex k)) (presentation.keptPoint k))

def oneChunkExchangeTarget (i : ℕ) : Prop := Nonempty (ExchangedChunk F i)

def Action.source : H67Source U where
  Chunk := ExchangedChunk F
  triad := fun _ x => x.triad
  certificate := fun _ x => x.certificate
  products := fun _ x => cancellationProductTarget_holds x.triad x.certificate x.presentation

/-- The generic itinerary and cancellation consumers are independent of the old action record. -/
theorem h7Target_of_liveLeaves (h : H67Leaves F.source) : H7TargetR3 R := by
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  obtain ⟨C, p, cov, fin, _, ⟨L⟩⟩ := itinerary_of_leaves h
  obtain ⟨D, _⟩ := chunkTrajectoryBridgeTarget_holds
    (flowSystem (exchangeSystem C p cov fin)) L
  exact ⟨D⟩

end Poincare4D.H345.R2
