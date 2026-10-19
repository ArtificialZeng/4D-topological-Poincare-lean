import ActualPerforatedCompactExtension
import OriginalAnnularBuffer
import TubeAssembly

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

end DS059CrossBatchHoles
