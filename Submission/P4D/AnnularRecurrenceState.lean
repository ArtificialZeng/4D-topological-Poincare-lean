import Submission.P4D.Port436
import Submission.P4D.AnnularRepresentativeStageStep
import Submission.P4D.CompactChartPieceCover

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofActualPerforatedCompactExtension LashofAnnularRepresentativeStageStep
open DS057OriginalPerforatedCarrier (TopFaces)
namespace LashofFiniteAnnularStageIteration

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]

/-- An actual finite original-hole ledger with actual original-parameter data. -/
structure RecurrenceState
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ) where
  Index : Type
  finite : Finite Index
  charts : Index → OpenPartialHomeomorph Euclidean4 M
  radii : Index → ℝ
  D : Set M
  closed : IsClosed D
  source_one : ∀ i, closedBall 0 1 ⊆ (charts i).source
  radius_bounds : ∀ i, 0 < radii i ∧ radii i < 1/2
  shells : ∀ i, charts i '' (closedBall 0 1 \ ball 0 (radii i)) ⊆ D
  separated : Pairwise fun i j => Disjoint
    (charts i '' closedBall 0 (2 * radii i))
    (charts j '' closedBall 0 (2 * radii j))
  f : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 D
  H : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 D
  zero : germ (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
    germ (regularDifferentialRepresentative (E := Euclidean4) f)
  one : germ (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
    germ (restrictRepresentative (subset_univ D) φ)

variable {φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ}

def RecurrenceState.holes (s : RecurrenceState φ) : Set M :=
  ⋃ i, s.charts i '' ball 0 (s.radii i)

def CoreCoverage (K : CompactExhaustion M) (n : ℕ) (s : RecurrenceState φ) : Prop :=
  K (n+1) \ s.holes ⊆ s.D

/-- One original compact coordinate piece in the prescribed exhaustion window. -/
structure AnnularPiece (K : CompactExhaustion M) (n : ℕ) where
  chart : OpenPartialHomeomorph Euclidean4 M
  compact : Set Euclidean4
  isCompact : IsCompact compact
  source : compact ⊆ chart.source
  inside : chart '' compact ⊆ interior (K (n+3))

def remainder (K : CompactExhaustion M) (n : ℕ)
    (s : RecurrenceState φ) (p : AnnularPiece K n) : Set Euclidean4 :=
  p.compact \ p.chart ⁻¹' (interior (K (n+1)) ∪
    ⋃ i, s.charts i '' ball 0 ((1 + 2 * s.radii i)/2))

/-- A concrete generated batch, not an assumed availability predicate.
The normalized family and the actual g remain stored for downstream grouping. -/
structure BatchStep (K : CompactExhaustion M) (n : ℕ)
    (s : RecurrenceState φ) (p : AnnularPiece K n) where
  U : Set Euclidean4
  B : Set Euclidean4
  compact_remainder : IsCompact (remainder K n s p)
  open_U : IsOpen U
  compact_B : IsCompact B
  remainder_subset_U : remainder K n s p ⊆ U
  U_subset_B : U ⊆ B
  B_source : B ⊆ p.chart.source
  placement : p.chart '' B ⊆ interior (K (n+3)) \
    (K n ∪ ⋃ i, s.charts i '' closedBall 0 (2 * s.radii i))
  g : BufferedShellData p.chart s.D univ B (remainder K n s p)
  d : OriginalHoleFamily g
  geometry : StageGeometry K n s.charts s.radii p.compact g
  exact_geometry : ExactPerforatedGeometry g d
  f : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 g.carrier
  H : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 g.carrier
  zero : germ (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
    germ (regularDifferentialRepresentative (E := Euclidean4) f)
  one : germ (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
    germ (restrictRepresentative (subset_univ g.carrier) φ)
  agreement : WholeOldRepresentativeAgreement s.f s.H f H

def BatchStep.result {K : CompactExhaustion M} {n : ℕ}
    {s : RecurrenceState φ} {p : AnnularPiece K n} (b : BatchStep K n s p) :
    RecurrenceState φ where
  Index := Sum s.Index (TopFaces b.g.S b.g.L)
  finite := b.geometry.finite
  charts := extendedCharts s.charts b.g
  radii := extendedRadii s.radii b.g
  D := b.g.carrier
  closed := b.geometry.closed
  source_one := b.geometry.source_one
  radius_bounds := b.geometry.radii
  shells := b.geometry.shells
  separated := b.geometry.separated
  f := b.f
  H := b.H
  zero := b.zero
  one := b.one

theorem exists_batch_step (K : CompactExhaustion M) (n : ℕ)
    (s : RecurrenceState φ) (hcore : CoreCoverage K n s) (p : AnnularPiece K n) :
    Nonempty (BatchStep K n s p) := by
  let : Finite s.Index := s.finite
  obtain ⟨U, B, hC, hU, hB, hCU, hUB, hBS, hplace,
      g, d, f, H, hgeom, hexact, _hzero, _hone, hzero, hone, hagree⟩ :=
    exists_annular_representative_stage_step K n s.charts s.radii
      p.chart p.compact s.D s.closed s.source_one s.radius_bounds s.separated
      p.isCompact p.source p.inside hcore s.shells s.f φ s.H s.zero s.one
  exact ⟨⟨U, B, hC, hU, hB, hCU, hUB, hBS, hplace,
    g, d, hgeom, hexact, f, H, hzero, hone, hagree⟩⟩

omit [T2Space M] in
theorem BatchStep.old_subset {K : CompactExhaustion M} {n : ℕ}
    {s : RecurrenceState φ} {p : AnnularPiece K n} (b : BatchStep K n s p) :
    s.D ⊆ b.result.D := b.geometry.old_subset

omit [T2Space M] in
theorem BatchStep.old_holes_subset {K : CompactExhaustion M} {n : ℕ}
    {s : RecurrenceState φ} {p : AnnularPiece K n} (b : BatchStep K n s p) :
    s.holes ⊆ b.result.holes := b.geometry.old_open_subset

omit [T2Space M] in
theorem BatchStep.core_coverage {K : CompactExhaustion M} {n : ℕ}
    {s : RecurrenceState φ} {p : AnnularPiece K n} (b : BatchStep K n s p) :
    CoreCoverage K n b.result := b.geometry.core_coverage

omit [T2Space M] in
theorem BatchStep.piece_coverage {K : CompactExhaustion M} {n : ℕ}
    {s : RecurrenceState φ} {p : AnnularPiece K n} (b : BatchStep K n s p) :
    (p.chart '' p.compact) \ b.result.holes ⊆ b.result.D := b.geometry.piece_coverage

end LashofFiniteAnnularStageIteration
