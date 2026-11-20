import I3AReduction

/-!
# H1 Improvement 3 — Sub-split of Riskiest Leaf L3 into L2 + L3b + L3c (`I3AL3Split`)

Reduces `EmbeddedTransverseDiskFamilyLeaf R` (L3) to `MarkedStripGermLeaf U` (L2),
`RelativeDiskInteriorEmbeddingLeaf R` (L3b), and `DiskFrontierTransversalityLeaf R` (L3c),
consuming the already-proved I3 boundary preparation and collar filling chain.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3A
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Collar I3StrictLower I3SmoothMiddle I3UpperSide
open I3AttachingCircle I3AttachingAnnulus

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Builds a `CollaredDisk` for a single generator `(s, p, q, γ, δ, Δ)` from L2 and the
already-proved I3 boundary preparation + collar filling chain. -/
theorem collaredDisk_of_markedStripGerm {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (hL2 : MarkedStripGermLeaf U)
    (s : Side) {p q : W U} (γ δ : Path p q) (Δ : γ.Homotopy δ)
    (hγ : ∀ t, γ t ∈ X ∩ band R m b)
    (hδ : ∀ t, δ t ∈ sideSet U s ∩ band R m b)
    (hΔ : ∀ z, Δ z ∈ band R m b) :
    Nonempty (CollaredDisk R m b X N s γ δ Δ) := by
  obtain ⟨F, lower, ηL, hηL, hlowStrict, hlowInt, hupSide, _, _⟩ :=
    finite_strict_separated_lower_paths R m b N s (ι := Unit)
      (fun _ => p) (fun _ => q) (fun _ => γ) (fun _ => δ) (fun _ => Δ)
      (fun _ => hγ) (fun _ => hδ) (fun _ => hΔ)
  have hpq : F.foot ((), false) ≠ F.foot ((), true) := fun h => by
    have := F.inj h; exact Bool.false_ne_true (congrArg Prod.snd this)
  obtain ⟨T⟩ := prepare_original_tip_pair R m b N s hpq (lower ())
    (((F.left ()).trans δ).trans (F.right ())) (hlowStrict ()) (hlowInt ()) (hupSide ())
  obtain ⟨D, ⟨E⟩⟩ := T.original_full_lower_embedding
  obtain ⟨K, _, _, _⟩ := original_full_upper_side_embedding T E
  obtain ⟨S⟩ := hL2 T E K
  obtain ⟨M, _, _⟩ := S.original_annulus_exact
  have hleft : ∀ t, F.left () t ∈ X ∩ sideSet U s ∩ band R m b := fun t =>
    ⟨⟨(F.left_mem () t).1, (F.left_mem () t).2.2⟩, (F.left_mem () t).2.1⟩
  have hright : ∀ t, F.right () t ∈ X ∩ sideSet U s ∩ band R m b := fun t =>
    ⟨⟨(F.right_mem () t).1, (F.right_mem () t).2.2⟩, (F.right_mem () t).2.1⟩
  obtain ⟨v, hv, hv₁, Fdisk, hBand, hShell, hEmb, hLower, hUpper⟩ :=
    M.fill_original_marked_disk Δ (F.left ()) (F.right ()) (ηL ()) T E K (hηL ()) hleft hright hΔ
  exact ⟨⟨F.foot ((), false), F.foot ((), true), F.left (), F.right (), hleft, hright,
    lower (), ηL (), hηL (), T, D, E, K, M, v, hv, hv₁, Fdisk, hBand, hShell, hEmb, hLower, hUpper⟩⟩

/-- Reduces the riskiest leaf L3 (`EmbeddedTransverseDiskFamilyLeaf R`) to L2 + L3b + L3c. -/
theorem embeddedTransverseDiskFamily_of_split (R : OriginalRealization U)
    (hL2 : MarkedStripGermLeaf U)
    (hL3b : RelativeDiskInteriorEmbeddingLeaf R)
    (hL3c : DiskFrontierTransversalityLeaf R) :
    EmbeddedTransverseDiskFamilyLeaf R := by
  intro m b X N k side p q γ δ Δ hγ hδ hΔ
  have hcol : ∀ i : Fin k, Nonempty (CollaredDisk R m b X N (side i) (γ i) (δ i) (Δ i)) :=
    fun i => collaredDisk_of_markedStripGerm hL2 (side i) (γ i) (δ i) (Δ i) (hγ i) (hδ i) (hΔ i)
  obtain ⟨p', q', left, right, lower, ηL, hleft, hright, hηL, ⟨S⟩⟩ :=
    hL3b m b X N side p q γ δ Δ (fun i => Classical.choice (hcol i))
  exact ⟨p', q', left, right, lower, ηL, hleft, hright, hηL,
    hL3c m b X N side p' q' lower S⟩

/-- Full split reduction of `i3GeometryW R` to L1, L2, L3b, L3c, L4, L5, L6. -/
theorem i3GeometryW_of_split_leaves (R : OriginalRealization U)
    (hL1 : FiniteRelPi1GenLeaf R) (hL2 : MarkedStripGermLeaf U)
    (hL3b : RelativeDiskInteriorEmbeddingLeaf R) (hL3c : DiskFrontierTransversalityLeaf R)
    (hL4 : InnermostSubdiskSiteLeaf R) (hL5 : TwoHandleInv2PreservationLeaf U)
    (hL6 : TwoHandleRelPi1TransportLeaf U) :
    i3GeometryW R :=
  i3GeometryW_of_leaves R hL1 (embeddedTransverseDiskFamily_of_split R hL2 hL3b hL3c) hL4 hL5 hL6

end Poincare4D.H1.Handle.I3A
