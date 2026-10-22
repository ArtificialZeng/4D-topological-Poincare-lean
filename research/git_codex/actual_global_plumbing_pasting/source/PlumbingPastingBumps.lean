import PlumbingPastingTarget
import GlobalPlumbingConsumers
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

/-- Every original branch is labeled separately, without changing P. -/
abbrev BranchLabel (P : IsolatedDoublePointPacket d S) := P.representatives × Bool

def branchCenter (k : BranchLabel P) : ℂ :=
  if k.2 then k.1.val.val.2 else k.1.val.val.1

/-- The actual packet's closed source rooms are disjoint for ALL branch labels,
including the two branches of the SAME original double point. -/
theorem actual_branch_rooms_pairwise (J : PlumbingJetData d S P) :
    Pairwise (fun k l : BranchLabel P => Disjoint
      (sourceClosedBall (branchCenter k) J.rooms.radius)
      (sourceClosedBall (branchCenter l) J.rooms.radius)) := by
  have hsub : ∀ k : BranchLabel P,
      sourceClosedBall (branchCenter k) J.rooms.radius ⊆
        sourceClosedBall k.1.val.val.1 J.rooms.radius ∪
          sourceClosedBall k.1.val.val.2 J.rooms.radius := by
    rintro ⟨i,b⟩
    cases b
    · exact fun _ hz=>Or.inl hz
    · exact fun _ hz=>Or.inr hz
  rintro ⟨i,b⟩ ⟨j,c⟩ hne
  by_cases hij : i=j
  · subst j
    cases b <;> cases c
    · exact False.elim (hne rfl)
    · exact J.rooms.source_disjoint i
    · exact (J.rooms.source_disjoint i).symm
    · exact False.elim (hne rfl)
  · exact (J.rooms.source_pairwise hij).mono (hsub (i,b)) (hsub (j,c))

/-- Genuine globally smooth source-only cutoff, with compact support strictly
inside the actual chosen source room and an inner closed plateau. -/
def sourceOnlyBump (x : ℂ) (r : ℝ) (hr : 0<r) : ContDiffBump x where
  rIn := r/4
  rOut := r/2
  rIn_pos := div_pos hr (by norm_num)
  rIn_lt_rOut := by linarith

theorem source_bump_smooth (x : ℂ) (r : ℝ) (hr : 0<r) :
    ContDiff ℝ ∞ (sourceOnlyBump x r hr) := (sourceOnlyBump x r hr).contDiff

theorem source_bump_bounds (x : ℂ) (r : ℝ) (hr : 0<r) (z : ℂ) :
    sourceOnlyBump x r hr z∈Icc (0:ℝ) 1 :=
  ⟨(sourceOnlyBump x r hr).nonneg,(sourceOnlyBump x r hr).le_one⟩

theorem source_bump_plateau (x : ℂ) (r : ℝ) (hr : 0<r)
    {z : ℂ} (hz : z∈closedBall x (r/4)) : sourceOnlyBump x r hr z=1 :=
  (sourceOnlyBump x r hr).one_of_mem_closedBall hz

theorem source_bump_support (x : ℂ) (r : ℝ) (hr : 0<r) :
    tsupport (sourceOnlyBump x r hr)=closedBall x (r/2) :=
  (sourceOnlyBump x r hr).tsupport_eq

theorem source_bump_support_in_original_room (x : ℂ) (r R : ℝ)
    (hr : 0<r) (hsmall : r≤R) :
    tsupport (sourceOnlyBump x r hr)⊆sourceClosedBall x R := by
  rw [source_bump_support]
  intro z hz
  have hnorm : ‖z-x‖≤r/2 := mem_closedBall_iff_norm.mp hz
  refine ⟨z-x,?_,by abel⟩
  change dist (z-x) 0≤R
  rw [dist_zero_right]
  exact hnorm.trans ((half_le_self (le_of_lt hr)).trans hsmall)

/-- All actual source cutoffs can be chosen simultaneously, with pairwise
DISJOINT CLOSED supports. Their source labels are the original P centers. -/
theorem actual_source_bumps_pairwise (J : PlumbingJetData d S P)
    (r : ℝ) (hr : 0<r) (hsmall : r≤J.rooms.radius) :
    Pairwise (fun k l : BranchLabel P => Disjoint
      (tsupport (sourceOnlyBump (branchCenter k) r hr))
      (tsupport (sourceOnlyBump (branchCenter l) r hr))) := by
  intro k l hkl
  exact (actual_branch_rooms_pairwise J hkl).mono
    (source_bump_support_in_original_room _ _ _ hr hsmall)
    (source_bump_support_in_original_room _ _ _ hr hsmall)

end Poincare4D.ActualGlobalPlumbingPasting
