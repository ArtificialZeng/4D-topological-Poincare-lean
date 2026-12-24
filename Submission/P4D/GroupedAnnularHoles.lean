import Submission.P4D.Port436
import Submission.P4D.CrossBatchHoles
import Submission.P4D.WholeOldPunctureRegularGlobalization

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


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

/-- Checkpoint 1: grouped geometric producer, including exact original holes. -/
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

/-- Checkpoint 1 proved. -/
theorem grouped_family_checkpoint : GroupedFamilyCheckpoint := by
  intro M _ K k b hplace
  classical
  have hcarrier : ∀ (n : ℕ) (j : Fin (k n)) (s : b.Faces n j),
      (b.holes n j).charts s '' closedBall (0 : Euclidean4) 2 ⊆ b.chart n j '' b.buffer n j := by
    intro n j s
    refine ((b.holes n j).doubleInside s).trans ?_
    apply Set.image_mono
    intro x hx
    exact ((((b.geometry n j).selected s.val s.property.1)).1 (interior_subset hx)).2
  -- one earlier batch carrier lies in the old-batch union of the later batch
  have hold : ∀ (n : ℕ) (j : Fin (k n)) (m : ℕ) (l : Fin (k m)) (s : b.Faces m l),
      GroupedOriginalBatches.Before (k := k) m l n j →
      (b.holes m l).charts s '' closedBall (0 : Euclidean4) 2 ⊆
        ⋃ m' : ℕ, ⋃ l' : Fin (k m'), ⋃ (_ : GroupedOriginalBatches.Before (k := k) m' l' n j),
          ⋃ s' : b.Faces m' l', (b.holes m' l').charts s' '' closedBall (0 : Euclidean4) 2 := by
    intro n j m l s hb y hy
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr
      ⟨hb, Set.mem_iUnion.mpr ⟨s, hy⟩⟩⟩⟩
  -- a strictly earlier batch carrier is disjoint from the later batch carrier
  have hstep : ∀ (n : ℕ) (j : Fin (k n)) (m : ℕ) (l : Fin (k m))
      (s : b.Faces n j) (t : b.Faces m l),
      GroupedOriginalBatches.Before (k := k) m l n j →
      Disjoint ((b.holes m l).charts t '' closedBall (0 : Euclidean4) 2)
        ((b.holes n j).charts s '' closedBall (0 : Euclidean4) 2) := by
    intro n j m l s t hb
    rw [Set.disjoint_left]
    intro y hy hyj
    exact (hplace n j (hcarrier n j s hyj)).2 (Set.mem_union_right _ (hold n j m l t hb hy))
  haveI hface : ∀ (m : ℕ) (j : Fin (k m)), Finite (b.Faces m j) :=
    fun m j => (b.holes m j).finiteFaces.to_subtype
  refine ⟨fun i => (b.holes i.1 i.2.1).source2 i.2.2,
    fun i => (b.holes i.1 i.2.1).compact2 i.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rcases i with ⟨ni, ji, si⟩
    rcases j with ⟨nj, jj, sj⟩
    by_cases hb1 : GroupedOriginalBatches.Before (k := k) ni ji nj jj
    · exact hstep nj jj ni ji sj si hb1
    · by_cases hb2 : GroupedOriginalBatches.Before (k := k) nj jj ni ji
      · exact (hstep ni ji nj jj si sj hb2).symm
      · -- neither is earlier: same genuine layer and same finite batch
        have h1 : ni = nj := by
          unfold GroupedOriginalBatches.Before at hb1 hb2
          omega
        subst nj
        have h2 : ji = jj := by
          apply Fin.ext
          unfold GroupedOriginalBatches.Before at hb1 hb2
          omega
        subst jj
        exact (b.holes ni ji).separated2
          (fun h => hij (congrArg (fun s => (⟨ni, ji, s⟩ : b.Index)) h))
  · -- local finiteness: batch unions first, then the finite fibers
    let T : ℕ → Set M := fun n => ⋃ j : Fin (k n), ⋃ s : b.Faces n j,
      (b.holes n j).charts s '' closedBall (0 : Euclidean4) 2
    have hT : ∀ n, Disjoint (T n) (K n) := by
      intro n
      rw [Set.disjoint_left]
      intro y hy hyK
      obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
      obtain ⟨s, hys⟩ := Set.mem_iUnion.mp hyj
      exact (hplace n j (hcarrier n j s hys)).2 (Set.mem_union_left _ hyK)
    have hlf := LashofTubeAssembly.locallyFinite_of_avoids_exhaustion
      (fun x => K.exists_mem x) (fun n => CompactExhaustion.subset_interior_succ K n) hT
    intro x
    obtain ⟨u, hu, hfin⟩ := hlf x
    refine ⟨u, hu, ?_⟩
    let Bad : Set ℕ := fun n => (T n ∩ u).Nonempty
    have hBad : Bad.Finite := hfin
    have hsub : ∀ i : b.Index,
        ((b.charts i '' closedBall (0 : Euclidean4) 2) ∩ u).Nonempty →
        i ∈ ⋃ n, ⋃ (_ : n ∈ Bad),
          (fun p : (Σ j : Fin (k n), b.Faces n j) =>
            (⟨n, p.1, p.2⟩ : b.Index)) '' Set.univ := by
      rintro ⟨n, j, s⟩ ⟨y, hy, hyu⟩
      refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨⟨y,
        Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨s, hy⟩⟩, hyu⟩, ?_⟩⟩
      exact Set.mem_image_of_mem
        (fun p : (Σ j : Fin (k n), b.Faces n j) => (⟨n, p.1, p.2⟩ : b.Index))
        (Set.mem_univ (⟨j, s⟩ : Σ j : Fin (k n), b.Faces n j))
    have hfin' : (⋃ n, ⋃ (_ : n ∈ Bad),
        (fun p : (Σ j : Fin (k n), b.Faces n j) =>
          (⟨n, p.1, p.2⟩ : b.Index)) '' Set.univ).Finite :=
      hBad.biUnion (fun n _ => by
        haveI : Finite (Σ j : Fin (k n), b.Faces n j) := inferInstance
        exact Set.finite_univ.image _)
    exact hfin'.subset (fun i hi => hsub i hi)
  · intro n
    haveI : Finite (b.Prefix n) := inferInstance
    exact inferInstance
  · ext y
    simp only [Set.mem_iUnion, Sigma.exists, GroupedOriginalBatches.charts,
      OriginalHoleFamily.closedHoles]
  · intro n
    ext y
    simp only [Set.mem_iUnion, Sigma.exists, GroupedOriginalBatches.charts,
      GroupedOriginalBatches.select, OriginalHoleFamily.closedHoles]

/-- Checkpoint 2: consume checkpoint 1 and the existing whole-old consumer. -/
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

/-- Checkpoint 2 proved. -/
theorem grouped_puncture_consumer_checkpoint : GroupedPunctureConsumerCheckpoint := by
  intro M _ _ _ p _ _ K k b hplace D hD f H hOld hcover
  obtain ⟨hsource, -, hpair, hlf, hfin, hunion, hprefix⟩ :=
    grouped_family_checkpoint K k b hplace
  have hcover' : ∀ n, K (n+1) \
      (⋃ j : b.Prefix n, b.charts (b.select n j) '' closedBall (0 : Euclidean4) 1) ⊆ D n := by
    intro n
    rw [hprefix n]
    exact hcover n
  obtain ⟨Ψ, G, h0, hemp, hdisj, heval⟩ :=
    LashofPerforatedExhaustionInteriorCover.exists_original_puncture_regular_family_of_whole_old_stages
      (E := Euclidean4) (Q := Euclidean4) (ι := b.Index) p b.charts hsource hpair hlf K D hD
      (fun n => b.Prefix n) (fun n i => b.select n i) hcover' f H hOld
  refine ⟨Ψ, G, h0, hemp, ?_, heval⟩
  rw [← hunion]
  exact hdisj

end DS060GroupedAnnularHolesContract

#print axioms DS060GroupedAnnularHolesContract.grouped_family_checkpoint
#print axioms DS060GroupedAnnularHolesContract.grouped_puncture_consumer_checkpoint
