import Submission.P4D.Port436
import Submission.P4D.ActualPerforatedCompactExtension
import Submission.P4D.OriginalAnnularBuffer
import Submission.P4D.TubeAssembly

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open DS057OriginalPerforatedCarrier (TopFaces)
open LashofActualPerforatedCompactExtension

namespace DS059CrossBatchHoles

/-- Copy of the checkpoint-1 specification (specification text only). -/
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

/-- Monotonicity of an exhaustion, derived from its successor inclusion. -/
theorem exhaustion_mono {M : Type*} [TopologicalSpace M] (K : CompactExhaustion M)
    {a b : ℕ} (hab : a ≤ b) : K a ⊆ K b := by
  induction b, hab using Nat.le_induction with
  | base => exact subset_rfl
  | succ b _ ih =>
    exact ih.trans ((CompactExhaustion.subset_interior_succ K b).trans interior_subset)

/-- Checkpoint 1 proved. -/
theorem actual_batch_placement_spec : ActualBatchPlacementSpec := by
  intro M _ K n χ D F B C g d ι oldDouble hplace
  have hdouble : ∀ s : TopFaces g.S g.L,
      d.charts s '' closedBall (0 : Euclidean4) 2 ⊆ χ '' B := by
    intro s
    refine (d.doubleInside s).trans ?_
    apply Set.image_mono
    intro x hx
    exact (((g.selected s.val s.property.1).1) (interior_subset hx)).2
  have hsub : ∀ s : TopFaces g.S g.L,
      d.charts s '' closedBall (0 : Euclidean4) 2 ⊆
        interior (K (n + 3)) \ (K n ∪ ⋃ i, oldDouble i) :=
    fun s => (hdouble s).trans hplace
  refine ⟨hsub, fun s i => ?_⟩
  rw [Set.disjoint_left]
  intro y hy hyi
  exact (hsub s hy).2 (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hyi⟩))


/-- Copy of the checkpoint-2 specification (specification text only). -/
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

/-- Checkpoint 2 proved: DS058 plus the actual finite representative producer. -/
theorem generated_annular_batch_spec : GeneratedAnnularBatchSpec := by
  intro M _ _ _ _ ι _ K n old ρ χ C₀ D hD hsrc hρ hC₀ hC₀χ hC₀K hcore hshell fOld φ hOld h₀ h₁
  dsimp only
  set O : Set M := ⋃ i, old i '' ball (0 : Euclidean4) ((1 + 2 * ρ i) / 2) with hO
  set F : Set M := ⋃ i, old i '' closedBall (0 : Euclidean4) (2 * ρ i) with hF
  set H : Set M := ⋃ i, old i '' ball (0 : Euclidean4) (ρ i) with hH
  set C : Set Euclidean4 := C₀ \ χ ⁻¹' (interior (K (n + 1)) ∪ O) with hCdef
  obtain ⟨hC, U, B, hU, hB, hCU, hUB, hBS, hplace, hcov⟩ :=
    DS058OriginalAnnularBuffer.exists_original_annular_buffer
      K n old ρ χ C₀ D hsrc hρ hC₀ hC₀χ hC₀K hcore hshell
  obtain ⟨g, d, hgeom, hcmp⟩ :=
    LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension
      χ D univ B C U hD hB hBS hC hU hCU hUB (subset_univ D) (subset_univ _) fOld φ hOld h₀ h₁
  have hplace' : χ '' B ⊆ interior (K (n + 3)) \
      (K n ∪ ⋃ i, old i '' closedBall (0 : Euclidean4) (2 * ρ i)) := hplace
  obtain ⟨hplace2, hsep2⟩ :=
    actual_batch_placement_spec K n χ D univ B C g d
      (fun i => old i '' closedBall (0 : Euclidean4) (2 * ρ i)) hplace'
  refine ⟨U, B, hC, hU, hB, hCU, hUB, hBS, hplace, g, d, hgeom, hcmp, ?_, hplace2, hsep2⟩
  rintro y ⟨hyC₀, hyout⟩
  have hyH : y ∈ (χ '' C₀) \ H := ⟨hyC₀, fun h => hyout (Or.inl h)⟩
  have hycov := hcov hyH
  have hyd : y ∉ d.closedHoles := fun h => hyout (Or.inr h)
  rcases hycov with hD' | hC'
  · exact hgeom.2.1 hD'
  · exact hgeom.2.2.2.2 ⟨hC', hyd⟩

#print axioms DS059CrossBatchHoles.actual_batch_placement_spec
#print axioms DS059CrossBatchHoles.generated_annular_batch_spec

/-- Copy of the checkpoint-3 specification (specification text only). -/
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

/-- Checkpoint 3 proved: the sigma-index family of the actual generated batches has
double-ball sources, compact carriers, pairwise separation and local finiteness. -/
theorem actual_batch_sigma_family_spec : ActualBatchSigmaFamilySpec := by
  intro M _ K χ D F B C g d hplace
  dsimp only
  let I := Σ n : ℕ, TopFaces (g n).S (g n).L
  let charts : I → OpenPartialHomeomorph Euclidean4 M := fun i => (d i.1).charts i.2
  have hcarrier : ∀ (n : ℕ) (s : TopFaces (g n).S (g n).L),
      (d n).charts s '' closedBall (0 : Euclidean4) 2 ⊆ χ n '' (B n) := by
    intro n s
    refine ((d n).doubleInside s).trans ?_
    apply Set.image_mono
    intro x hx
    exact (((g n).selected s.val s.property.1).1 (interior_subset hx)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (d i.1).source2 i.2
  · intro i
    exact (d i.1).compact2 i.2
  · intro i j hij
    rcases i with ⟨ni, si⟩
    rcases j with ⟨nj, sj⟩
    by_cases hn : ni = nj
    · subst hn
      have h2 : si ≠ sj := fun h => hij (by rw [h])
      exact (d ni).separated2 h2
    · rcases Nat.lt_or_gt_of_ne hn with hlt | hgt
      · rw [Set.disjoint_left]
        intro y hy hyj
        have hyold : y ∈ ⋃ m : ℕ, ⋃ (_ : m < nj),
            ⋃ s : TopFaces (g m).S (g m).L, (d m).charts s '' closedBall (0 : Euclidean4) 2 :=
          Set.mem_iUnion.mpr ⟨ni, Set.mem_iUnion.mpr ⟨hlt, Set.mem_iUnion.mpr ⟨si, hy⟩⟩⟩
        exact (hplace nj (hcarrier nj sj hyj)).2 (Set.mem_union_right _ hyold)
      · rw [Set.disjoint_left]
        intro y hy hyj
        have hyold : y ∈ ⋃ m : ℕ, ⋃ (_ : m < ni),
            ⋃ s : TopFaces (g m).S (g m).L, (d m).charts s '' closedBall (0 : Euclidean4) 2 :=
          Set.mem_iUnion.mpr ⟨nj, Set.mem_iUnion.mpr ⟨hgt, Set.mem_iUnion.mpr ⟨sj, hyj⟩⟩⟩
        exact (hplace ni (hcarrier ni si hy)).2 (Set.mem_union_right _ hyold)
  · let T : ℕ → Set M := fun n =>
      ⋃ s : TopFaces (g n).S (g n).L, (d n).charts s '' closedBall (0 : Euclidean4) 2
    have hT : ∀ n, Disjoint (T n) (K n) := by
      intro n
      rw [Set.disjoint_left]
      intro y hy hyK
      obtain ⟨s, hys⟩ := Set.mem_iUnion.mp hy
      exact (hplace n (hcarrier n s hys)).2 (Set.mem_union_left _ hyK)
    have hlf := LashofTubeAssembly.locallyFinite_of_avoids_exhaustion
      (fun x => K.exists_mem x) (fun n => CompactExhaustion.subset_interior_succ K n) hT
    intro x
    obtain ⟨u, hu, hfin⟩ := hlf x
    refine ⟨u, hu, ?_⟩
    let Bad : Set ℕ := fun n => (T n ∩ u).Nonempty
    have hBad : Bad.Finite := hfin
    have hsub : ∀ i : (Σ n : ℕ, TopFaces (g n).S (g n).L),
        ((d i.1).charts i.2 '' closedBall (0 : Euclidean4) 2 ∩ u).Nonempty →
        i ∈ ⋃ n, ⋃ (_ : n ∈ Bad),
          (fun s : TopFaces (g n).S (g n).L =>
            (⟨n, s⟩ : Σ n : ℕ, TopFaces (g n).S (g n).L)) '' Set.univ := by
      rintro ⟨n, s⟩ ⟨y, hy, hyu⟩
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr
        ⟨⟨y, Set.mem_iUnion.mpr ⟨s, hy⟩, hyu⟩,
          Set.mem_image_of_mem _ (Set.mem_univ s)⟩⟩
    have hfin' : (⋃ n, ⋃ (_ : n ∈ Bad),
        (fun s : TopFaces (g n).S (g n).L =>
          (⟨n, s⟩ : Σ n : ℕ, TopFaces (g n).S (g n).L)) '' Set.univ).Finite :=
      hBad.biUnion (fun n _ => by
        haveI : Finite (TopFaces (g n).S (g n).L) := (d n).finiteFaces.to_subtype
        exact Set.finite_univ.image _)
    exact hfin'.subset (fun i hi => hsub i hi)

#print axioms DS059CrossBatchHoles.actual_batch_sigma_family_spec

end DS059CrossBatchHoles
