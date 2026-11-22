import I3CInteriorCutRequest
import I3CAnchoredRetention
import I3CExchangeSelection
import I3CExchangeRoute

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Collar I3Middle I3SmoothMiddle I3UpperSide I3AttachingCircle I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem exchange_band_open (R : OriginalRealization U) (m b : ℕ) : IsOpen (H1.band R m b) :=
  (isOpen_lt continuous_const R.data.smooth.continuous).inter
    (isOpen_lt R.data.smooth.continuous continuous_const)

theorem original_disks_widen_upper_band (R : OriginalRealization U) (m b b' : ℕ)
    {X : Set (W U)} {A : Presentation X} (hb : b ≤ b') (h : OriginalDisks R m b A) :
    OriginalDisks R m b' A := by
  obtain ⟨δ,Δ,D,hδ,hD,hRead,hOld,hLower,hUpper⟩ := h
  exact ⟨δ,Δ,D,hδ,fun i z => ⟨(hD i z).1,(hD i z).2.trans_le ((level_strictMono R).monotone hb)⟩,
    hRead,hOld,hLower,hUpper⟩

/-- Equip the simultaneous embedded family with its actual boundary marking
and its comparison to the original finite presentation. -/
def AnchoredEmbeddedBatch.exchangeGeometry {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X}
    (D : AnchoredEmbeddedBatch R m b N A) : ExchangeGeometry (H1.band R m b) N where
  presentation := A
  V := fun _ => H1.band R m b ∩ interiorStratum U
  openV := fun _ => (exchange_band_open R m b).inter DGP.interior_open
  inV := fun _ => Subset.rfl
  input := fun i => (D.collars.admitted i).diskTwo
  disk := D.disk
  disjoint := D.disjoint
  boundary := fun i => by
    let F := D.collars.admitted i
    let K := F.upper
    refine ⟨?_,K.real_read,K.smooth,?_,fun t _ => K.regular t,?_,F.upper_regular,?_⟩
    · intro t
      have h := (relative_result_reads_actual_annulus F (D.disk i) _ (lower_diskRadius t)).trans
        (F.annulus.lower_read (D.collars.raw i).E K t)
      rw [h]
      exact ((D.collars.raw i).E.improved.lower_in_strict_band (longitude t)).1
    · intro x hx y hy h
      let a : unitInterval := ⟨x,hx⟩
      let b : unitInterval := ⟨y,hy⟩
      exact congrArg Subtype.val (K.embedded.injective
        ((K.real_path a).symm.trans (h.trans (K.real_path b))))
    · intro t ht
      exact (K.real_path ⟨t,ht⟩).symm ▸ (K.upper_side_band ⟨t,ht⟩).1
    · intro t
      exact ((relative_result_reads_actual_annulus F (D.disk i) _ (upper_diskRadius t)).trans
        (F.annulus.upper_read (D.collars.raw i).E K t)).trans (K.real_path (longitude t)).symm
  retained := retained_anchored_batch_gives_relations D

def AnchoredContourFinitenessLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (A : Presentation X)
    (D : AnchoredEmbeddedBatch R m b N A), Finite D.exchangeGeometry.Components

theorem initial_exchange_state_of_collars_and_finite_contours (R : OriginalRealization U)
    (hCollars : DisjointAnchoredCollarsLeaf R) (hFinite : AnchoredContourFinitenessLeaf R) :
    DGPInitialExchangeStateLeaf R := by
  intro hGP m n h b₀ hn hh X N hX hInv hDeep hHigh A hOrig
  let b := b₀+1
  have hb : b₀ ≤ b := Nat.le_succ _
  obtain ⟨F,hF⟩ := hCollars m b X N A (original_disks_widen_upper_band R m b₀ b hb hOrig)
  obtain ⟨D⟩ := embedded_batch_of_disjoint_anchored_collars R m b hGP F hF
  exact ⟨b,hb,⟨⟨hInv,D.exchangeGeometry,hFinite m b X N A D⟩⟩⟩

theorem decreasing_moves_of_selection_and_cut_updates (R : OriginalRealization U)
    (hSelect : InnermostExchangeSelectionLeaf R)
    (hCircle : InteriorCutUpdateLeaf R) (hHalf : HalfCutUpdateLeaf R) :
    DecreasingExchangeMovesLeaf R := by
  intro m b n Y NY T hPos
  have hB := exchange_band_open R m b
  rcases hSelect m b n Y NY T hPos with hDone | ⟨i,⟨C⟩⟩ | hHalfCut
  · exact Or.inl hDone
  · obtain ⟨mode,Q,hDisk,_⟩ := interior_request_of_actual_circle_cut (T.geometry.disk i) hB
      (fun _ hx => (T.geometry.inV i hx).2) C
    obtain ⟨M,_,_,hM⟩ := hCircle m b n Y NY T i C mode Q hDisk
    refine Or.inr (Or.inl ⟨M,?_⟩)
    intro r hr
    obtain ⟨T',hDec⟩ := hM r hr
    exact ⟨T'.complexity,hDec,T',rfl⟩
  · obtain ⟨C⟩ := hHalfCut
    obtain ⟨M,_,_,hM⟩ := hHalf m b n Y NY T C
    refine Or.inr (Or.inr ⟨M,?_⟩)
    intro r hr
    obtain ⟨E',i,C',M',hm,_,hM'⟩ := hM r hr
    refine ⟨M',hm,?_⟩
    intro r' hr'
    obtain ⟨T',hDec⟩ := hM' r' hr'
    exact ⟨T'.complexity,hDec,T',rfl⟩

theorem dgp_exchange_routing_of_collars_and_cut_updates (R : OriginalRealization U)
    (hCollars : DisjointAnchoredCollarsLeaf R)
    (hFinite : AnchoredContourFinitenessLeaf R)
    (hSelect : InnermostExchangeSelectionLeaf R)
    (hCircle : InteriorCutUpdateLeaf R) (hHalf : HalfCutUpdateLeaf R) :
    DGPExchangeRoutingLeaf R :=
  dgp_exchange_routing_of_initial_state_and_moves R
    (initial_exchange_state_of_collars_and_finite_contours R hCollars hFinite)
    (decreasing_moves_of_selection_and_cut_updates R hSelect hCircle hHalf)

theorem i3GeometryW_of_collars_and_cut_updates (R : OriginalRealization U)
    (hCollars : DisjointAnchoredCollarsLeaf R)
    (hFinite : AnchoredContourFinitenessLeaf R)
    (hSelect : InnermostExchangeSelectionLeaf R)
    (hCircle : InteriorCutUpdateLeaf R) (hHalf : HalfCutUpdateLeaf R) :
    i3GeometryW R :=
  i3GeometryW_of_terminalRouting R
    (finitePresentation_of_loopPresentation R (finiteLoopPresentationLeaf_holds R))
    (dgp_exchange_routing_of_collars_and_cut_updates R hCollars hFinite hSelect hCircle hHalf
      DGP.diskGeneralPosition_holds) interiorTwoBatchEffectLeaf_holds

end Poincare4D.H1.Handle.I3C
