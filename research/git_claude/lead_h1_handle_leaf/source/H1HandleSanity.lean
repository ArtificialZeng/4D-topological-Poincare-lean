import H1HandleReduce

/-!
# Handle sub-leaf sanity (LEAD-CL-H1-HANDLE)

* Honest instance: the EMPTY batch has a result for every neat tail, every mode, every support
  (`handleNeatTarget` restricted to `j = 0` holds; trace = frontier, identity retractions).
* Rejected false variant: dropping the hypothesis "the support contains the cores". A result
  forces every point of the open core into the support; so the variant is false as soon as one
  handle site exists (conditional: no site is constructed in this packet).
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.Sanity
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The constant homotopy retracts a set onto itself, strata-preservingly. -/
theorem stratRetract_self {T S : Set (W U)} (h : T = S) : StratRetract U T S := by
  subst h
  refine ⟨subset_rfl, ⟨fun p => (p.2 : W U), continuous_subtype_val.comp continuous_snd⟩,
    fun _ => rfl, fun _ x => x.2, fun x => x.2, fun _ _ _ => rfl, fun _ _ h => h, fun _ _ h => h⟩

/-- The empty batch. -/
def noSites (X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) : Fin 0 → HandleSite X N mode :=
  fun i => i.elim0

theorem trace_self (X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) :
    trace mode X X = frontier X := by
  cases mode <;>
  · change X \ interior X = frontier X
    rw [frontier, (neat_isClosed N).closure_eq]

/-- HONEST INSTANCE: the handle leaf holds for the empty batch (any mode, any support). -/
def emptyResult (X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) (O : Set (W U)) :
    HandleResult X N mode (noSites X N mode) O where
  tail := X
  closed := neat_isClosed N
  neat := N
  outside := rfl
  nested := by cases mode <;> exact subset_rfl
  core_done i := i.elim0
  cocore i := i.elim0
  retract_core := stratRetract_self (by rw [trace_self X N mode, iUnion_of_empty, union_empty])
  retract_cocore := stratRetract_self (by rw [trace_self X N mode, iUnion_of_empty, union_empty])

theorem handleNeatTarget_empty (mode : Mode) (X : Set (W U)) (N : NeatFrontier U X)
    (O : Set (W U)) : Nonempty (HandleResult X N mode (noSites X N mode) O) :=
  ⟨emptyResult X N mode O⟩

/-- Every point of the OPEN core must lie in the support (both modes). -/
theorem core_mem_support {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode} {j : ℕ}
    {S : Fin j → HandleSite X N mode} {O : Set (W U)} (Res : HandleResult X N mode S O)
    (i : Fin j) {x : Disk (S i).k} (hx : x ∈ ball (0 : Disk (S i).k) 1) : (S i).core x ∈ O := by
  by_contra hO
  have hd : (S i).core x ∈ (S i).disk := ⟨x, ball_subset_closedBall hx, rfl⟩
  have hs := (S i).side ⟨x, hx, rfl⟩
  have hc := Res.core_done i
  have ho := Res.outside
  cases mode with
  | attach =>
    have hc' : (S i).disk ⊆ interior Res.tail := hc
    have h1 : (S i).core x ∈ Res.tail \ O := ⟨interior_subset (hc' hd), hO⟩
    rw [ho] at h1
    exact (hs : (S i).core x ∈ Xᶜ) h1.1
  | subtract =>
    have h1 : (S i).core x ∈ X \ O := ⟨interior_subset (hs : (S i).core x ∈ interior X), hO⟩
    rw [← ho] at h1
    have hc' : Disjoint (S i).disk Res.tail := hc
    exact disjoint_left.mp hc' hd h1.1

variable (U) in
/-- FALSE VARIANT: the handle leaf without "the support contains the cores". -/
def noSupportVariant (mode : Mode) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSite X N mode),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ O : Set (W U), IsOpen O → Nonempty (HandleResult X N mode S O)

/-- REJECTED (conditionally on the existence of one site): the variant fails with `O = ∅`. -/
theorem noSupportVariant_false (mode : Mode) (X : Set (W U)) (N : NeatFrontier U X)
    (S : HandleSite X N mode) : ¬ noSupportVariant U mode := by
  intro h
  obtain ⟨Res⟩ := h X N 1 (fun _ => S) (fun i i' hii' => absurd (Subsingleton.elim i i') hii')
    ∅ isOpen_empty
  exact core_mem_support Res 0 (mem_ball_self one_pos)

end Poincare4D.H1.Handle.Sanity
