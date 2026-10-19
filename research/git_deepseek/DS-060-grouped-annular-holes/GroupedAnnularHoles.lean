import CrossBatchHoles
import WholeOldPunctureRegularGlobalization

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

end DS060GroupedAnnularHolesContract
