import I4XFinal
import I3CMixedObstruction

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def NonmixedPlacement (p : Placement) : Prop := p = .interior ∨ ∃ s, p = .half s

def i4AllowedNonmixed (mode : Mode) (p : Placement) (k : ℕ) : Prop :=
  i4Allowed mode p k ∧ NonmixedPlacement p

theorem site_nonmixed {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) : NonmixedPlacement S.placement := by
  cases h : S.placement with
  | interior => exact Or.inl rfl
  | half s => exact Or.inr ⟨s, rfl⟩
  | mixed s => exact (I3C.mixed_handleSiteR2_impossible S s h).elim

/-- Every frozen I4 instruction already uses only realizable placements. -/
theorem stepW_i4Allowed_eq_nonmixed :
    (stepW i4Allowed : Program U) = stepW i4AllowedNonmixed := by
  funext B X N Q
  apply propext
  constructor
  · rintro ⟨mode, j, S, ha, hd, O, ho, hs, hb, hr⟩
    exact ⟨mode, j, S, fun i => ⟨ha i, site_nonmixed (S i)⟩, hd, O, ho, hs, hb, hr⟩
  · rintro ⟨mode, j, S, ha, hd, O, ho, hs, hb, hr⟩
    exact ⟨mode, j, S, fun i => (ha i).1, hd, O, ho, hs, hb, hr⟩

theorem i4GeometryWR21_iff_nonmixed (R : OriginalRealization U) :
    i4GeometryWR21 R ↔ improvementGeometryIf R 3
      (fun n X => ComponentsMeetFrontier U (minusSide n) X)
      (seqProg (stepW i4AllowedNonmixed)) := by
  unfold i4GeometryWR21
  rw [stepW_i4Allowed_eq_nonmixed]

theorem batch_sites_interior {R : OriginalRealization U} {m n b : ℕ} {X : Set (W U)}
    {N : NeatFrontier U X} (B : Batch R m n b X N) (i : Fin B.j) :
    (B.sites i).placement = .interior := by
  rcases B.minus_placement i with hi | hm
  · exact hi
  · exact (I3C.mixed_handleSiteR2_impossible (B.sites i) (minusSide n) hm).elim

/-- The first-run generator leaf, with literal interior-only sites. -/
def InteriorBatchRealizationLeaf (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ (m n h : ℕ) (X : Set (W U)) (N : NeatFrontier U X), TailInput R d m n h X →
    FiniteDiskSpan n X →
    ∃ b, h ≤ b ∧ ∃ B : Batch R m n b X N,
      (∀ i, (B.sites i).placement = .interior) ∧ BatchGenerates B

theorem batchRealizationLeaf_iff_interior (R : OriginalRealization U) :
    BatchRealizationLeaf R ↔ InteriorBatchRealizationLeaf R := by
  constructor
  · rintro ⟨d, h⟩
    refine ⟨d, fun m n k X N hX hgen => ?_⟩
    obtain ⟨b, hb, B, hB⟩ := h m n k X N hX hgen
    exact ⟨b, hb, B, batch_sites_interior B, hB⟩
  · rintro ⟨d, h⟩
    refine ⟨d, fun m n k X N hX hgen => ?_⟩
    obtain ⟨b, hb, B, _, hB⟩ := h m n k X N hX hgen
    exact ⟨b, hb, B, hB⟩

theorem i4GeometryWR21_of_interior_leaves (R : OriginalRealization U)
    (hcompact : CompactSideBufferLeaf R) (hfg : CompactSideAbsoluteFiniteLeaf R)
    (habs : AbsoluteDiskImageLeaf R) (hboundary : ConnectingDiskImageLeaf R)
    (hbatch : InteriorBatchRealizationLeaf R) (hh1 : CorePairH1Leaf R)
    (hpreserve : CocoreRemovalPreserveLeaf R) : i4GeometryWR21 R :=
  i4GeometryWR21_of_remaining_leaves R hcompact hfg habs hboundary
    ((batchRealizationLeaf_iff_interior R).mpr hbatch) hh1 hpreserve

end Poincare4D.H1.Handle.I4X
