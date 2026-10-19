import ActualPerforatedCompactExtension
import OriginalAnnularBuffer
import TubeAssembly

/-! SPECIFICATION ONLY. These proposition definitions assert no new theorem.
Each hole is the same chart from the actual finite producer. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open DS057OriginalPerforatedCarrier (TopFaces)
open LashofActualPerforatedCompactExtension
namespace CrossBatchHolesConsumerContract

/-- Checkpoint 1: translate actual selection inside B into placement of the
same normalized doubled carriers; separation is a conclusion. -/
def ActualBatchPlacementSpec : Prop :=
  ∀ {M : Type} [TopologicalSpace M]
    (K : CompactExhaustion M) (n : ℕ)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D F : Set M) (B C : Set Euclidean4)
    (g : BufferedShellData χ D F B C) (d : OriginalHoleFamily g)
    {ι : Type} (oldDouble : ι → Set M),
    χ '' B ⊆ interior (K (n+3)) \ (K n ∪ ⋃ i, oldDouble i) →
    (∀ s : TopFaces g.S g.L, d.charts s '' closedBall 0 2 ⊆
      interior (K (n+3)) \ (K n ∪ ⋃ i, oldDouble i)) ∧
    (∀ s : TopFaces g.S g.L, ∀ i, Disjoint
      (d.charts s '' closedBall 0 2) (oldDouble i))

/-- Checkpoint 2: actually run DS058 and the finite representative producer.
The formal datum is global, while all holes remain the original chosen holes. -/
def GeneratedAnnularBatchSpec : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
    {ι : Type} [Finite ι] (K : CompactExhaustion M) (n : ℕ)
    (old : ι → OpenPartialHomeomorph Euclidean4 M) (ρ : ι → ℝ)
    (χ : OpenPartialHomeomorph Euclidean4 M) (C₀ : Set Euclidean4) (D : Set M)
    (_hD : IsClosed D)
    (_hsrc : ∀ i, closedBall (0 : Euclidean4) 1 ⊆ (old i).source)
    (_hρ : ∀ i, 0 < ρ i ∧ ρ i < 1/2)
    (_hC₀ : IsCompact C₀) (_hC₀χ : C₀ ⊆ χ.source)
    (_hC₀K : χ '' C₀ ⊆ interior (K (n+3)))
    (_hcore : (K (n+1) \ ⋃ i, old i '' ball 0 (ρ i)) ⊆ D)
    (_hshell : ∀ i, old i '' (closedBall 0 1 \ ball 0 (ρ i)) ⊆ D)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 D)
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ)
    (hOld : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 D),
    germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := Euclidean4) fOld) →
    germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative (subset_univ D) φ) →
    let H : Set M := ⋃ i, old i '' ball 0 (ρ i)
    let F : Set M := ⋃ i, old i '' closedBall 0 (2 * ρ i)
    let O : Set M := ⋃ i, old i '' ball 0 ((1 + 2 * ρ i)/2)
    let C : Set Euclidean4 := C₀ \ χ ⁻¹' (interior (K (n+1)) ∪ O)
    ∃ U B : Set Euclidean4,
      IsCompact C ∧ IsOpen U ∧ IsCompact B ∧ C ⊆ U ∧ U ⊆ B ∧ B ⊆ χ.source ∧
      χ '' B ⊆ interior (K (n+3)) \ (K n ∪ F) ∧
      ∃ (g : BufferedShellData χ D univ B C) (d : OriginalHoleFamily g),
        ExactPerforatedGeometry g d ∧
        IntervalRepresentativeComparison fOld (restrictRepresentative g.inside φ) hOld ∧
        ((χ '' C₀) \ (H ∪ d.closedHoles)) ⊆ g.carrier ∧
        (∀ s, d.charts s '' closedBall 0 2 ⊆
          interior (K (n+3)) \ (K n ∪ F)) ∧
        (∀ s, ∀ i, Disjoint (d.charts s '' closedBall 0 2)
          (old i '' closedBall 0 (2 * ρ i)))

/-- Checkpoint 3 is conditional on an actual sequence of finite generated
batch data and its placement invariant. It does NOT assert such a sequence exists.
In particular the indexed family is definitionally the existing d_n charts. -/
def ActualBatchSigmaFamilySpec : Prop :=
  ∀ {M : Type} [TopologicalSpace M]
    (K : CompactExhaustion M)
    (χ : ℕ → OpenPartialHomeomorph Euclidean4 M)
    (D F : ℕ → Set M) (B C : ℕ → Set Euclidean4)
    (g : ∀ n, BufferedShellData (χ n) (D n) (F n) (B n) (C n))
    (d : ∀ n, OriginalHoleFamily (g n)),
    (∀ n, χ n '' B n ⊆ interior (K (n+3)) \
      (K n ∪ ⋃ m : ℕ, ⋃ (_ : m < n),
        ⋃ s : TopFaces (g m).S (g m).L, (d m).charts s '' closedBall 0 2)) →
    let I := Σ n : ℕ, TopFaces (g n).S (g n).L
    let charts : I → OpenPartialHomeomorph Euclidean4 M :=
      fun i => (d i.1).charts i.2
    (∀ i, closedBall 0 2 ⊆ (charts i).source) ∧
    (∀ i, IsCompact (charts i '' closedBall 0 2)) ∧
    Pairwise (fun i j => Disjoint (charts i '' closedBall 0 2)
      (charts j '' closedBall 0 2)) ∧
    LocallyFinite (fun i => charts i '' closedBall 0 2)

#check DS058OriginalAnnularBuffer.exists_original_annular_buffer
#check LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension
#check LashofTubeAssembly.locallyFinite_of_avoids_exhaustion
#check CompactExhaustion.exists_mem
#check CompactExhaustion.subset_interior_succ
#check OriginalHoleFamily.doubleInside
#check OriginalHoleFamily.separated2
#check OriginalHoleFamily.finiteFaces
#check Set.Finite.sigma
#check ActualBatchPlacementSpec
#check GeneratedAnnularBatchSpec
#check ActualBatchSigmaFamilySpec
end CrossBatchHolesConsumerContract
