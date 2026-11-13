import H1HandleReduceR2
import H1HandleSanity

/-!
# Handle sub-leaf R2 sanity
* honest instance: the empty batch (both modes, any support);
* R1 shape checks: half-handle cocores are (5−k)-dimensional half-disks with flat face in `V_s`;
* rejected variant (conditional on one site): no support;
* R5: an official step with no result is impossible; the weak step is vacuous then (why it is
  only used together with `handleNeatTargetR2`).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.SanityR2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open Poincare4D.H1.Handle.Sanity

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def noSitesR2 (X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) : Fin 0 → HandleSiteR2 X N mode :=
  fun i => i.elim0

/-- HONEST INSTANCE (R2): the empty batch has a result. -/
def emptyResultR2 (X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) (O : Set (W U)) :
    HandleResultR2 X N mode (noSitesR2 X N mode) O where
  tail := X
  closed := neat_isClosed N
  neat := N
  outside := rfl
  nested := by cases mode <;> exact subset_rfl
  core_done i := i.elim0
  cocore i := i.elim0
  retract_core := stratRetract_self (by rw [trace_self X N mode, iUnion_of_empty, union_empty])
  retract_cocore := stratRetract_self (by rw [trace_self X N mode, iUnion_of_empty, union_empty])

/-- R1 shape: cocores have dimension `5 − k`; a half-handle cocore is the half `q.2 ≥ 0`. -/
example : Module.finrank ℝ (CD 1) = 4 ∧ Module.finrank ℝ (CD 2) = 3 := by
  constructor <;> simp
example (s : Side) (k : ℕ) : cocoreDom (.half s) k = closedBall 0 1 ∩ {q : CD k | 0 ≤ q.2} := rfl
example (k : ℕ) : cocoreDom .interior k = closedBall (0 : CD k) 1 := rfl

/-- R1: the flat face of a half-handle cocore lies in the stratum, the rest off `V ∪ V'`. -/
theorem half_cocore_face {Y T O : Set (W U)} {s : Side} {k : ℕ} (C : CocoreR2 Y T O (.half s) k) :
    C.map '' (cocoreDom (.half s) k ∩ {q | q.2 = 0}) ⊆ sideSet U s ∧
      C.map '' (cocoreDom (.half s) k ∩ {q | 0 < q.2}) ⊆ interiorStratum U :=
  C.in_stratum

theorem zero_mem_coreDom (p : Placement) (k : ℕ) : (0 : Disk k) ∈ coreDom p k \ attachArc p k := by
  have h0 : (0 : Disk k) ∉ sphere (0 : Disk k) 1 := by simp
  cases p with
  | interior => exact ⟨mem_closedBall_self zero_le_one, h0⟩
  | half s => exact ⟨mem_closedBall_self zero_le_one, h0⟩
  | mixed s =>
    refine ⟨⟨mem_closedBall_self zero_le_one, ?_⟩, fun h => h0 h.1⟩
    show 0 ≤ fc (0 : Disk k)
    unfold fc; split <;> simp

/-- The core's centre must lie in the support (both modes, every placement). -/
theorem core_zero_mem_support {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N mode} {O : Set (W U)} (Res : HandleResultR2 X N mode S O)
    (i : Fin j) : (S i).core 0 ∈ O := by
  by_contra hO
  have hz := zero_mem_coreDom (S i).placement (S i).k
  have hd : (S i).core 0 ∈ (S i).disk := ⟨0, hz.1, rfl⟩
  have hs := (S i).side ⟨0, hz, rfl⟩
  have hc := Res.core_done i
  have ho := Res.outside
  cases mode with
  | attach =>
    have hc' : (S i).disk ⊆ interior Res.tail := hc
    have h1 : (S i).core 0 ∈ Res.tail \ O := ⟨interior_subset (hc' hd), hO⟩
    rw [ho] at h1
    exact (hs : (S i).core 0 ∈ Xᶜ) h1.1
  | subtract =>
    have h1 : (S i).core 0 ∈ X \ O := ⟨interior_subset (hs : (S i).core 0 ∈ interior X), hO⟩
    rw [← ho] at h1
    have hc' : Disjoint (S i).disk Res.tail := hc
    exact disjoint_left.mp hc' hd h1.1

variable (U) in
def noSupportVariantR2 (mode : Mode) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N mode),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ O : Set (W U), IsOpen O → Nonempty (HandleResultR2 X N mode S O)

/-- REJECTED (conditional on one site): the leaf without "support ⊇ cores". -/
theorem noSupportVariantR2_false (mode : Mode) (X : Set (W U)) (N : NeatFrontier U X)
    (S : HandleSiteR2 X N mode) : ¬ noSupportVariantR2 U mode := by
  intro h
  obtain ⟨Res⟩ := h X N 1 (fun _ => S) (fun i i' hii' => absurd (Subsingleton.elim i i') hii')
    ∅ isOpen_empty
  exact core_zero_mem_support Res 0

/-- R5: the reviewer's empty-result batch (C1) CANNOT discharge an official step. -/
theorem not_afterBatchR2_of_isEmpty {mode : Mode} {a : Placement → ℕ → Prop} {B X : Set (W U)}
    {N : NeatFrontier U X} {Q : (Y : Set (W U)) → NeatFrontier U Y → Prop}
    (hE : ∀ (j : ℕ) (S : Fin j → HandleSiteR2 X N mode) (O : Set (W U)),
      IsEmpty (HandleResultR2 X N mode S O)) : ¬ AfterBatchR2 mode a B X N Q := by
  rintro ⟨j, S, -, -, O, -, -, -, ⟨Res⟩, -⟩
  exact (hE j S O).false Res

/-- ... while the WEAK step is vacuous for such a batch (the reason weak geometry is only used
together with `handleNeatTargetR2`, in `improveTarget_*_of_W`). -/
theorem afterBatchW_of_isEmpty {mode : Mode} {a : Placement → ℕ → Prop} {B X : Set (W U)}
    {N : NeatFrontier U X} {Q : (Y : Set (W U)) → NeatFrontier U Y → Prop} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N mode) (hall : ∀ i, a (S i).placement (S i).k)
    (hdisj : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk)) (O : Set (W U))
    (hO : IsOpen O) (hcore : ∀ i, (S i).disk ⊆ O) (hOB : O ⊆ B)
    (hE : IsEmpty (HandleResultR2 X N mode S O)) : AfterBatchW mode a B X N Q :=
  ⟨j, S, hall, hdisj, O, hO, hcore, hOB, fun Res => (hE.false Res).elim⟩

end Poincare4D.H1.Handle.SanityR2
