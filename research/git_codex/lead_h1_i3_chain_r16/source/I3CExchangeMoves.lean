import I3CContinuation
import HNFCFinal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

structure InteriorExchange (B : Set (W U)) {X : Set (W U)} (N : NeatFrontier U X) where
  mode : Mode
  site : HandleSiteR2 X N mode
  index : site.k = 2
  placement : site.placement = .interior
  window : Set (W U)
  open_window : IsOpen window
  disk_in : site.disk ⊆ window
  band_in : window ⊆ B

structure HalfExchange (B : Set (W U)) {X : Set (W U)} (N : NeatFrontier U X) where
  mode : Mode
  side : Side
  site : HandleSiteR2 X N mode
  index : site.k = 1
  placement : site.placement = .half side
  window : Set (W U)
  open_window : IsOpen window
  disk_in : site.disk ⊆ window
  band_in : window ⊆ B
  feet : mode = .attach →
    ∃ a : X, a.val ∈ site.disk ∧ ∀ w ∈ site.disk ∩ X, JoinedIn X a.val w

abbrev InteriorExchange.Result {B X : Set (W U)} {N : NeatFrontier U X}
    (M : InteriorExchange B N) :=
  HandleResultR2 X N M.mode (fun _ : Fin 1 => M.site) M.window

abbrev HalfExchange.Result {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) :=
  HandleResultR2 X N M.mode (fun _ : Fin 1 => M.site) M.window

private theorem singleton_sites_disjoint {Y : Type} (S : Set Y) :
    Pairwise (fun _ _ : Fin 1 => Disjoint S S) :=
  fun i j hij => (hij (Subsingleton.elim i j)).elim

theorem InteriorExchange.result_nonempty {B X : Set (W U)} {N : NeatFrontier U X}
    (M : InteriorExchange B N) : Nonempty M.Result :=
  handleNeatTargetR2_holds M.mode X N 1 (fun _ => M.site) (singleton_sites_disjoint _)
    M.window M.open_window (fun _ => M.disk_in)

theorem HalfExchange.result_nonempty {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) : Nonempty M.Result :=
  handleNeatTargetR2_holds M.mode X N 1 (fun _ => M.site) (singleton_sites_disjoint _)
    M.window M.open_window (fun _ => M.disk_in)

theorem InteriorExchange.invUpTo_two (R : OriginalRealization U) (m b n : ℕ)
    {X : Set (W U)} {N : NeatFrontier U X} (M : InteriorExchange (H1.band R m b) N)
    (r : M.Result) (hInv : InvUpTo 2 n X) : InvUpTo 2 n r.tail := by
  obtain ⟨mode,S,hk,hp,O,_,_,hOB⟩ := M
  cases mode
  · exact interior_two_preserves_invUpTo_two n (fun _ => S) O (singleton_sites_disjoint _)
      (fun _ => ⟨hk,hp⟩) r hInv
  · exact interior_two_subtract_preserves_invUpTo_two_in_band R m b n S hk hp O hOB r hInv

theorem HalfExchange.invUpTo_two (R : OriginalRealization U) (m b n : ℕ)
    {X : Set (W U)} {N : NeatFrontier U X} (M : HalfExchange (H1.band R m b) N)
    (r : M.Result) (hInv : InvUpTo 2 n X) : InvUpTo 2 n r.tail := by
  obtain ⟨mode,s,S,_,hp,O,_,_,hOB,hFeet⟩ := M
  cases mode
  · exact half_attach_preserves_invUpTo_two_of_same_component S s hp (hFeet rfl) O r hInv
  · exact half_subtract_preserves_invUpTo_two S s hp O
      ((I5X.isCompact_closure_band R m b).of_isClosed_subset isClosed_closure (closure_mono hOB)) r hInv

theorem InteriorExchange.step {B X : Set (W U)} {N : NeatFrontier U X}
    (M : InteriorExchange B N) {Q : ∀ Y : Set (W U), NeatFrontier U Y → Prop}
    (h : ∀ r : M.Result, Q r.tail r.neat) : stepW i3Allowed B X N Q :=
  ⟨M.mode,1,(fun _ => M.site),fun _ => M.site.le_two,singleton_sites_disjoint _,
    M.window,M.open_window,(fun _ => M.disk_in),M.band_in,h⟩

theorem HalfExchange.step {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) {Q : ∀ Y : Set (W U), NeatFrontier U Y → Prop}
    (h : ∀ r : M.Result, Q r.tail r.neat) : stepW i3Allowed B X N Q :=
  ⟨M.mode,1,(fun _ => M.site),fun _ => M.site.le_two,singleton_sites_disjoint _,
    M.window,M.open_window,(fun _ => M.disk_in),M.band_in,h⟩

/-- The second move is elected after the actual half-handle result. Both
intermediate tails retain the first two invariants. -/
theorem half_then_interior_step (R : OriginalRealization U) (m b n : ℕ)
    {X : Set (W U)} {N : NeatFrontier U X} (M : HalfExchange (H1.band R m b) N)
    (hInv : InvUpTo 2 n X) {Q : ∀ Y : Set (W U), NeatFrontier U Y → Prop}
    (h : ∀ r : M.Result, InvUpTo 2 n r.tail →
      ∃ M' : InteriorExchange (H1.band R m b) r.neat, M'.mode = M.mode ∧
        ∀ r' : M'.Result, InvUpTo 2 n r'.tail → Q r'.tail r'.neat) :
    iterProg (stepW i3Allowed) 2 (H1.band R m b) X N Q := by
  apply M.step
  intro r
  have hI := M.invUpTo_two R m b n r hInv
  obtain ⟨M',_,h'⟩ := h r hI
  exact M'.step fun r' => h' r' (M'.invUpTo_two R m b n r' hI)

end Poincare4D.H1.Handle.I3C
