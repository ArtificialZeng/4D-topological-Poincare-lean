import I3CExchangeState
import I3CInteriorCutContract
import I3CHalfArcSite

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

structure BoundaryCut {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) where
  i : Fin E.presentation.count
  a : ℝ
  d : ℝ
  ordered : a < d
  interval : Icc a d ⊆ Icc 0 1
  a_level : N.ρ ((E.boundary i).upper a) = N.c
  d_level : N.ρ ((E.boundary i).upper d) = N.c
  off_level : ∀ t ∈ Ioo a d, N.ρ ((E.boundary i).upper t) ≠ N.c
  edge : Icc a d → Disk 2
  edge_cont : Continuous edge
  edge_emb : Injective edge
  edge_on_circle : ∀ t, edge t ∈ cutCircle
  edge_read : ∀ t, (E.disk i).read (edge t) = (E.boundary i).upper t.val
  curved : Path (edge ⟨a,le_rfl,ordered.le⟩) (edge ⟨d,ordered.le,le_rfl⟩)
  curved_emb : IsEmbedding (curved : unitInterval → Disk 2)
  curved_level : ∀ t, curved t ∈ diskFrontierPreimage N (E.disk i).read
  curved_inside : ∀ t, t ≠ 0 → t ≠ 1 → curved t ∈ cutBall
  carrier : Set (Disk 2)
  compact_carrier : IsCompact carrier
  carrier_in : carrier ⊆ cutDisk
  carrier_boundary : frontier carrier = range curved ∪ range edge
  carrier_clear : ∀ z ∈ interior carrier, N.ρ ((E.disk i).read z) ≠ N.c

theorem BoundaryCut.supplies_half_index_one {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) (hB : IsOpen B) :
    ∃ M : HalfExchange B N,
      M.side = (E.presentation.mark C.i).side ∧
      M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d := by
  let F := E.boundary C.i
  let l : Icc C.a C.d := ⟨C.a,le_rfl,C.ordered.le⟩
  let r : Icc C.a C.d := ⟨C.d,C.ordered.le,le_rfl⟩
  have hCurve : JoinedIn (frontier X) (F.upper C.a) (F.upper C.d) := by
    let G : C(↥cutDisk,W U) := ⟨fun z => (E.disk C.i).read z.val,
      continuousOn_iff_continuous_domRestrict.mp (E.disk C.i).smooth.continuousOn⟩
    let h : C(unitInterval,↥cutDisk) := ⟨fun t => ⟨C.curved t,(C.curved_level t).1⟩,
      C.curved.continuous.subtype_mk _⟩
    refine ⟨⟨G.comp h,?_,?_⟩,?_⟩
    · change (E.disk C.i).read (C.curved 0) = F.upper C.a
      rw [C.curved.source]
      exact C.edge_read l
    · change (E.disk C.i).read (C.curved 1) = F.upper C.d
      rw [C.curved.target]
      exact C.edge_read r
    · intro t
      change (E.disk C.i).read (C.curved t) ∈ frontier X
      rw [neat_frontier_eq N]
      exact (C.curved_level t).2
  obtain ⟨M,hSide,_,hDisk⟩ := half_exchange_of_interval_on_side hB Subset.rfl
    (E.presentation.mark C.i).side F.upper F.upper_smooth C.ordered
    (F.upper_inj.mono C.interval) (fun t ht => F.upper_rank t (C.interval ht))
    (fun t ht => ⟨(C.edge_read ⟨t,ht⟩) ▸ (E.disk C.i).band (sphere_subset_closedBall (C.edge_on_circle _)),
      F.upper_side (C.interval ht)⟩)
    C.a_level C.d_level
    (F.upper_regular _ (C.interval l.property) C.a_level)
    (F.upper_regular _ (C.interval r.property) C.d_level) C.off_level hCurve
  exact ⟨M,hSide,hDisk⟩

/-- Select an actual innermost circle or half-disk in the present finite
frontier preimage, or certify that the marked relations already hold. -/
def InnermostExchangeSelectionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), 0 < S.complexity →
    SettledExchange n X ∨
      (∃ i : Fin S.geometry.presentation.count,
        Nonempty (InteriorCutCircle N (S.geometry.disk i).read)) ∨
      Nonempty (BoundaryCut S.geometry)

/-- Choose a controlled support for the actual interior cut. For every
possible result rebuild the marked data with a smaller contour count. -/
def InteriorCutUpdateLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N) (i : Fin S.geometry.presentation.count)
    (C : InteriorCutCircle N (S.geometry.disk i).read) (mode : Mode)
    (Q : InteriorDiskRequest (H1.band R m b) X N mode),
    Q.seed '' cutDisk = (S.geometry.disk i).read '' C.closedCut →
    ∃ M : InteriorExchange (H1.band R m b) N, M.mode = mode ∧ M.site.disk = Q.seed '' cutDisk ∧
      ∀ r : M.Result, InvUpTo 2 n r.tail →
        ∃ S' : ExchangeState (H1.band R m b) n r.neat, S'.complexity < S.complexity

/-- The first support realizes the actual flat arc. After each result the
second support realizes an actual remaining circle cut in the same mode. -/
def HalfCutUpdateLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N) (C : BoundaryCut S.geometry),
    ∃ M : HalfExchange (H1.band R m b) N,
      M.side = (S.geometry.presentation.mark C.i).side ∧
      M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
      ∀ r : M.Result, InvUpTo 2 n r.tail →
        ∃ (E' : ExchangeGeometry (H1.band R m b) r.neat) (i : Fin E'.presentation.count)
          (D : InteriorCutCircle r.neat (E'.disk i).read)
          (M' : InteriorExchange (H1.band R m b) r.neat),
          M'.mode = M.mode ∧ M'.site.disk = (E'.disk i).read '' D.closedCut ∧
          ∀ r' : M'.Result, InvUpTo 2 n r'.tail →
            ∃ S' : ExchangeState (H1.band R m b) n r'.neat, S'.complexity < S.complexity

end Poincare4D.H1.Handle.I3C
