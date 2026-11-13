import H1HandleTarget
/-!
# RevHH — reviewer's compiled checks on the frozen H1 handle sub-leaf (LEAD-CL-REVIEW-H1-HANDLE)
Statement-level facts only. No `sorry`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.RevHH
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- C1. `AfterBatch` is VACUOUSLY true for any goal `Q` as soon as the chosen batch has no
result. So every `iℓGeometry` can be discharged by a batch for which `handleNeatTarget` fails. -/
theorem afterBatch_of_isEmpty {mode : Mode} {allowed : Stratum → ℕ → Prop} {B X : Set (W U)}
    {N : NeatFrontier U X} {Q : (Y : Set (W U)) → NeatFrontier U Y → Prop} {j : ℕ}
    (S : Fin j → HandleSite X N mode) (hall : ∀ i, allowed (S i).stratum (S i).k)
    (hdisj : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk)) (O : Set (W U))
    (hO : IsOpen O) (hcore : ∀ i, (S i).disk ⊆ O) (hOB : O ⊆ B)
    (hE : IsEmpty (HandleResult X N mode S O)) : AfterBatch mode allowed B X N Q :=
  ⟨j, S, hall, hdisj, O, hO, hcore, hOB, fun Res => (hE.false Res).elim⟩

/-- C2. Such an empty batch refutes `handleNeatTarget` (the two leaves cannot both be "easy"). -/
theorem not_handleNeatTarget_of_isEmpty {mode : Mode} {X : Set (W U)} {N : NeatFrontier U X}
    {j : ℕ} (S : Fin j → HandleSite X N mode)
    (hdisj : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk)) (O : Set (W U))
    (hO : IsOpen O) (hcore : ∀ i, (S i).disk ⊆ O)
    (hE : IsEmpty (HandleResult X N mode S O)) : ¬ handleNeatTarget U mode :=
  fun h => hE.false (h X N j S hdisj O hO hcore).some

/-- C3. The frozen cocore of a half-handle is the (4−k)-disk INSIDE the stratum. -/
example : cocoreDim .bottom 1 = 3 ∧ cocoreDim .top 2 = 2 ∧ cocoreDim .interior 2 = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- C4. Any cocore of a bottom half-handle lies in `V` (so it cannot be the (5−k)-dim half-disk). -/
theorem cocore_bottom_in_V {Y T O : Set (W U)} {m : ℕ} (C : Cocore Y T O m .bottom) :
    C.map '' closedBall 0 1 ⊆ range (bottom (U : Set P)) := C.in_stratum

/-- C5. The I3 and I5 programs admit only interior sites; I4's admits any stratum. -/
example : ¬ (fun (s : Stratum) (k : ℕ) => s = .interior ∧ k = 2) .bottom 2 ∧
    ¬ (fun (s : Stratum) (k : ℕ) => s = .interior ∧ k = 2) .top 2 ∧
    (fun (_ : Stratum) (k : ℕ) => k = 2) .top 2 :=
  by simp only [not_and]; exact ⟨(fun h => nomatch h), (fun h => nomatch h), trivial⟩

/-- C6. Inhabited input: neat tails exist (`univ`, via a constant defining function). -/
def neatUniv : NeatFrontier U (univ : Set (W U)) where
  ρ := fun _ => 1
  c := 0
  smooth := contMDiff_const
  eq := by ext x; simp
  regular := fun _ h => absurd h one_ne_zero
  bottom_regular := fun _ h => absurd h one_ne_zero
  top_regular := fun _ h => absurd h one_ne_zero

/-- C7. ... and `∅` (constant `0`, level `1`). -/
def neatEmpty : NeatFrontier U (∅ : Set (W U)) where
  ρ := fun _ => 0
  c := 1
  smooth := contMDiff_const
  eq := by ext x; simp
  regular := fun _ h => absurd h.symm one_ne_zero
  bottom_regular := fun _ h => absurd h.symm one_ne_zero
  top_regular := fun _ h => absurd h.symm one_ne_zero

end Poincare4D.H1.Handle.RevHH
