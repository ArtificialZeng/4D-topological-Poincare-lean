import CrossBatchHoles
import WholeOldPunctureRegularGlobalization

/-! DS060 specification only. No checkpoint below is asserted as a theorem. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofActualPerforatedCompactExtension
open DS057OriginalPerforatedCarrier (TopFaces)

namespace DS060GroupedAnnularHolesContract

/-- Actual finite-output data, retaining its original charts and hole equalities.
No separation between batches or local-finiteness certificate is a field. -/
structure GroupedOriginalBatches (M : Type) [TopologicalSpace M] (k : ℕ → ℕ) where
  chart : ∀ n, Fin (k n) → OpenPartialHomeomorph Euclidean4 M
  oldCarrier : ∀ n, Fin (k n) → Set M
  target : ∀ n, Fin (k n) → Set M
  buffer : ∀ n, Fin (k n) → Set Euclidean4
  compactPiece : ∀ n, Fin (k n) → Set Euclidean4
  geometry : ∀ n j, BufferedShellData (chart n j) (oldCarrier n j)
    (target n j) (buffer n j) (compactPiece n j)
  holes : ∀ n j, OriginalHoleFamily (geometry n j)

namespace GroupedOriginalBatches
variable {M : Type} [TopologicalSpace M] {k : ℕ → ℕ}

abbrev Faces (b : GroupedOriginalBatches M k) (n : ℕ) (j : Fin (k n)) :=
  TopFaces (b.geometry n j).S (b.geometry n j).L
abbrev Index (b : GroupedOriginalBatches M k) := Σ n : ℕ, Σ j : Fin (k n), b.Faces n j

def charts (b : GroupedOriginalBatches M k) (i : b.Index) :
    OpenPartialHomeomorph Euclidean4 M := (b.holes i.1 i.2.1).charts i.2.2

/-- Earlier means layer order followed by the actual finite chart-batch order. -/
def Before (m : ℕ) (l : Fin (k m)) (n : ℕ) (j : Fin (k n)) : Prop :=
  m < n ∨ (m = n ∧ l.val < j.val)

def Placement (b : GroupedOriginalBatches M k) (K : CompactExhaustion M) : Prop :=
  ∀ n j, b.chart n j '' b.buffer n j ⊆ interior (K (n+3)) \
    (K n ∪ ⋃ m : ℕ, ⋃ l : Fin (k m), ⋃ (_ : Before m l n j),
      ⋃ s : b.Faces m l, (b.holes m l).charts s '' closedBall 0 2)

/-- All actual holes through layer n, not just holes of the last batch. -/
abbrev Prefix (b : GroupedOriginalBatches M k) (n : ℕ) :=
  Σ m : Fin (n+1), Σ j : Fin (k m.val), b.Faces m.val j

def select (b : GroupedOriginalBatches M k) (n : ℕ) (i : b.Prefix n) : b.Index :=
  ⟨i.1.val, i.2.1, i.2.2⟩

end GroupedOriginalBatches

/-- Checkpoint 1: grouped geometric producer, including exact original holes.
The author must PROVE this proposition; it is not an imported hypothesis. -/
def GroupedFamilyCheckpoint : Prop :=
  ∀ {M : Type} [TopologicalSpace M] (K : CompactExhaustion M)
    (k : ℕ → ℕ) (b : GroupedOriginalBatches M k), b.Placement K →
    (∀ i, closedBall 0 2 ⊆ (b.charts i).source) ∧
    (∀ i, IsCompact (b.charts i '' closedBall 0 2)) ∧
    Pairwise (fun i j => Disjoint (b.charts i '' closedBall 0 2)
      (b.charts j '' closedBall 0 2)) ∧
    LocallyFinite (fun i => b.charts i '' closedBall 0 2) ∧
    (∀ n, Finite (b.Prefix n)) ∧
    (⋃ i : b.Index, b.charts i '' closedBall 0 1) =
      (⋃ n, ⋃ j : Fin (k n), (b.holes n j).closedHoles) ∧
    (∀ n, (⋃ i : b.Prefix n, b.charts (b.select n i) '' closedBall 0 1) =
      (⋃ m : Fin (n+1), ⋃ j : Fin (k m.val), (b.holes m.val j).closedHoles))

/-- Checkpoint 2: consume checkpoint 1 and the existing whole-old consumer.
Actual outer-stage coverage/representatives are inputs still owned by root;
this does not claim that this task constructs that infinite stage sequence. -/
def GroupedPunctureConsumerCheckpoint : Prop :=
  ∀ {M : Type} [MetricSpace M] [CompactSpace M] [ChartedSpace Euclidean4 M]
    (p : M) [ContractibleSpace ({p}ᶜ : Set M)] [ChartedSpace Euclidean4 ({p}ᶜ : Set M)]
    (K : CompactExhaustion ({p}ᶜ : Set M)) (k : ℕ → ℕ)
    (b : GroupedOriginalBatches ({p}ᶜ : Set M) k), b.Placement K →
    ∀ (D : ℕ → Set ({p}ᶜ : Set M)) (_hD : ∀ n, D n ⊆ D (n+1))
      (f : ∀ n, LashofRegularGerms.Representative (Parameter ⦋0⦌)
        ({p}ᶜ : Set M) Euclidean4 (D n))
      (H : ∀ n, FormalRepresentative (E := Euclidean4) unitInterval
        ({p}ᶜ : Set M) Euclidean4 (D n)),
      (∀ n, WholeOldRepresentativeAgreement (f n) (H n) (f (n+1)) (H (n+1))) →
      (∀ n, K (n+1) \
        (⋃ m : Fin (n+1), ⋃ j : Fin (k m.val), (b.holes m.val j).closedHoles) ⊆ D n) →
      ∃ (Ψ : C(unitInterval × ({p}ᶜ : Set M), ({p}ᶜ : Set M)))
        (G : LashofHandleContract.RegularFamily (Parameter ⦋0⦌) ({p}ᶜ : Set M) Euclidean4),
        (∀ x, Ψ (0,x) = x) ∧
        (∀ t, IsOpenEmbedding (fun x => Ψ (t,x))) ∧
        Disjoint (range (fun x => Ψ (1,x)))
          (⋃ n, ⋃ j : Fin (k n), (b.holes n j).closedHoles) ∧
        ∀ (n : ℕ) (a : Parameter ⦋0⦌) (x : ({p}ᶜ : Set M))
          (hx : Ψ (1,x) ∈ interior (D n)),
          G.eval (a,x) = (f n).family.eval
            (a,⟨Ψ (1,x),(f n).contains (interior_subset hx)⟩)

#check GroupedFamilyCheckpoint
#check GroupedPunctureConsumerCheckpoint
#check DS059CrossBatchHoles.actual_batch_sigma_family_spec
#check LashofTubeAssembly.locallyFinite_of_avoids_exhaustion
#check LashofPerforatedExhaustionInteriorCover.exists_original_puncture_regular_family_of_whole_old_stages

-- Actual downstream application with these exact nested-sigma charts. This
-- leaves its genuine inputs visible; it does not prove either checkpoint.
#check fun {M : Type} [MetricSpace M] [CompactSpace M] [ChartedSpace Euclidean4 M]
  (p : M) [ContractibleSpace ({p}ᶜ : Set M)] [ChartedSpace Euclidean4 ({p}ᶜ : Set M)]
  (k : ℕ → ℕ) (b : GroupedOriginalBatches ({p}ᶜ : Set M) k) =>
  LashofPerforatedExhaustionInteriorCover.exists_original_puncture_regular_family_of_whole_old_stages
    (E := Euclidean4) (Q := Euclidean4) p b.charts

end DS060GroupedAnnularHolesContract
