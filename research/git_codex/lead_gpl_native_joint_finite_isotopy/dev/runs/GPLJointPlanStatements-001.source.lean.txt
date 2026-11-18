import GPLFiniteCoveredPlan
import GPLIncidence

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

/-- The frame at position k runs on the slot [k/n,(k+1)/n]. Its own
constant ends supply the extension to every real time. -/
def frameTime (n k : ℕ) (t : ℝ) : ℝ := (n : ℝ) * t - (k : ℝ)

/-- Compose all actual frames in order, using their affine slot times. -/
def scheduledFrames {ι Z : Type*} [TopologicalSpace Z] (n : ℕ)
    (F : ι → ℝ → Z ≃ₜ Z) : List ι → ℕ → ℝ → Z ≃ₜ Z :=
  List.rec (motive := fun _ => ℕ → ℝ → Z ≃ₜ Z)
    (fun _ _ => Homeomorph.refl Z)
    (fun i _ rest k t => (F i (frameTime n k t)).trans (rest (k + 1) t))

theorem scheduledFrames_nil {ι Z : Type*} [TopologicalSpace Z] (n k : ℕ)
    (F : ι → ℝ → Z ≃ₜ Z) (t : ℝ) :
    scheduledFrames n F [] k t = Homeomorph.refl Z := rfl

theorem scheduledFrames_cons {ι Z : Type*} [TopologicalSpace Z] (n k : ℕ)
    (F : ι → ℝ → Z ≃ₜ Z) (i : ι) (l : List ι) (t : ℝ) :
    scheduledFrames n F (i :: l) k t =
      (F i (frameTime n k t)).trans (scheduledFrames n F l (k + 1) t) := rfl

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {K : OriginalIncidenceCover P} {cores : OriginalIncidenceCores K} {upper : ℝ}

def FiniteCoveredPlanOutcome.jointH (O : FiniteCoveredPlanOutcome cores upper) :
    ℝ → M.Space ≃ₜ M.Space :=
  scheduledFrames K.n CoveredPlanFrame.H O.trace.frames 0

def FiniteCoveredPlanOutcome.jointLift (O : FiniteCoveredPlanOutcome cores upper) :
    ℝ → X ≃ₜ X :=
  scheduledFrames K.n CoveredPlanFrame.lift O.trace.frames 0

/-- Exact joint relative family for the actual ordered finite trace. -/
structure JointCoveredPlan (O : FiniteCoveredPlanOutcome cores upper) : Prop where
  marking : ∀ t x, M.into (O.jointLift t x) = O.jointH t (M.into x)
  joint : Continuous (fun p : ℝ × M.Space => O.jointH p.1 p.2)
  joint_inverse : Continuous (fun p : ℝ × M.Space => (O.jointH p.1).symm p.2)
  lift_joint : Continuous (fun p : ℝ × X => O.jointLift p.1 p.2)
  lift_joint_inverse : Continuous (fun p : ℝ × X => (O.jointLift p.1).symm p.2)
  smooth : SmoothCharts M O.jointH
  smooth_inverse : SmoothCharts M (fun t => (O.jointH t).symm)
  initial : ∀ t ≤ 0, O.jointH t = Homeomorph.refl M.Space
  lift_initial : ∀ t ≤ 0, O.jointLift t = Homeomorph.refl X
  terminal : ∀ t, 1 ≤ t → O.jointH t = O.terminal.state.mark.H
  lift_terminal : ∀ t, 1 ≤ t → O.jointLift t = O.terminal.state.mark.lift
  fixed : ∀ t y, y ∉ O.terminal.state.support →
    O.jointH t y = y ∧ (O.jointH t).symm y = y
  fixed_near : ∃ U : Set M.Space, IsOpen U ∧ P.fixedSet ⊆ U ∧
    ∀ t y, y ∈ U → O.jointH t y = y ∧ (O.jointH t).symm y = y
  small : ∀ t y, D.metric.dist (O.jointH t y) y < O.budget.B ∧
    D.metric.dist ((O.jointH t).symm y) y < O.budget.B

/-- Finite actual source-parameter pairs, provided the actual hits are
in the two specified original compact windows. -/
def finiteNativeHitsTarget (P : Problem D S T) (I : ImmersedSurface M f') : Prop :=
  (∀ a b, f' a = g b → a ∈ P.first.window ∧ b ∈ P.second.window) →
  (∀ a b, f' a = g b → TransverseAt I T a b) →
  {p : A × B | f' p.1 = g p.2}.Finite

end Poincare4D.GPL.Global
