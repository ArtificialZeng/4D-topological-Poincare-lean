import I4XStatements

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

theorem continuous_fc (k : ℕ) : Continuous (fc (k := k)) := by
  classical
  unfold fc
  split
  · rename_i hk
    exact PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) ⟨0, hk⟩
  · exact continuous_const

theorem compact_coreDom (p : Placement) (k : ℕ) : IsCompact (coreDom p k) := by
  cases p with
  | mixed s =>
    exact (isCompact_closedBall (0 : Disk k) 1).inter_right (isClosed_le continuous_const (continuous_fc k))
  | interior | half => exact isCompact_closedBall (0 : Disk k) 1

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem subtractDisk_subset {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .subtract) (hclosed : IsClosed X) : S.disk ⊆ X := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases ha : x ∈ attachArc S.placement S.k
  · exact hclosed.frontier_subset (S.attaching ⟨x, ha, rfl⟩)
  · exact interior_subset (S.side ⟨x, ⟨hx, ha⟩, rfl⟩)

def subtractCoreMap {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .subtract) (hclosed : IsClosed X) : C(coreDom S.placement S.k, X) :=
  ⟨fun x => ⟨S.core x.val, subtractDisk_subset S hclosed ⟨x.val, x.property, rfl⟩⟩,
    (S.smooth.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem subtractCoreMap_isClosedEmbedding {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .subtract) (hclosed : IsClosed X) :
    IsClosedEmbedding (subtractCoreMap S hclosed) := by
  have : CompactSpace (coreDom S.placement S.k) :=
    isCompact_iff_compactSpace.mp (compact_coreDom S.placement S.k)
  apply (subtractCoreMap S hclosed).continuous.isClosedEmbedding
  intro a b h
  exact Subtype.ext (S.injOn a.property b.property (congrArg (fun x : X => x.val) h))

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem interiorStratum_avoids_side (s : Side) {x : W U} (hx : x ∈ interiorStratum U) :
    x ∉ sideSet U s := by
  cases s with
  | bottom => exact fun hs => hx (Or.inl hs)
  | top => exact fun hs => hx (Or.inr hs)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The actual core meets the actual minus boundary exactly along its
curved attaching arc and, for a mixed handle, its flat face. -/
theorem subtractCoreMap_preimage_minusBoundary (n : ℕ) {X : Set (W U)}
    {N : NeatFrontier U X} (S : HandleSiteR2 X N .subtract) (hclosed : IsClosed X)
    (hp : MinusPlacement n S.placement) :
    (subtractCoreMap S hclosed) ⁻¹' minusBoundary n X = coreBoundary S.placement S.k := by
  ext x
  change S.core x.val ∈ frontier X ∪ (X ∩ sideSet U (minusSide n)) ↔
    x.val ∈ attachArc S.placement S.k ∪ coreFace S.placement S.k
  constructor
  · intro hminus
    by_cases harc : x.val ∈ attachArc S.placement S.k
    · exact Or.inl harc
    · apply Or.inr
      by_contra hface
      have hi : S.core x.val ∈ interior X := S.side ⟨x.val, ⟨x.property, harc⟩, rfl⟩
      have hw : S.core x.val ∈ interiorStratum U := by
        have hstr := S.in_stratum
        rcases hp with hP | hP
        · rw [hP] at hstr
          exact hstr ⟨x.val, hP ▸ x.property, rfl⟩
        · rw [hP] at hstr
          exact hstr.1 ⟨x.val, ⟨hP ▸ x.property, hP ▸ hface⟩, rfl⟩
      rcases hminus with hF | hV
      · exact hF.2 hi
      · exact interiorStratum_avoids_side _ hw hV.2
  · rintro (harc | hface)
    · exact Or.inl (S.attaching ⟨x.val, harc, rfl⟩)
    · apply Or.inr
      refine ⟨(subtractCoreMap S hclosed x).property, ?_⟩
      rcases hp with hP | hP
      · have he : coreFace S.placement S.k = ∅ := by rw [hP]; rfl
        have hn : x.val ∉ coreFace S.placement S.k := by rw [he]; exact notMem_empty _
        exact (hn hface).elim
      · have hstr := S.in_stratum
        rw [hP] at hstr
        exact hstr.2 ⟨x.val, hP ▸ hface, rfl⟩

end Poincare4D.H1.Handle.I4X
