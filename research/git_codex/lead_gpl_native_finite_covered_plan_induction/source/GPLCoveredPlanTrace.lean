import GPLCoveredStages

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}
  {P : Problem D S T} {K : OriginalIncidenceCover P} {cores : OriginalIncidenceCores K}
  {F₀ : PreparedCoreFamily P P cores.protectedCore} {ε : ℝ} {j : ℕ}

/-- The trace is indexed by its actual dependent endpoint. A constructor stores
the selected step and the new prepared family at the next original index. -/
inductive CoveredPlanTrace (cores : OriginalIncidenceCores K)
    (F₀ : PreparedCoreFamily P P cores.protectedCore) (ε : ℝ) :
    {j : ℕ} → CoveredPlanStage cores F₀.δ ε j → Type _
  | start : CoveredPlanTrace cores F₀ ε (CoveredPlanStage.initial cores F₀ ε)
  | next {j : ℕ} {V : CoveredPlanStage cores F₀.δ ε j}
      (prev : CoveredPlanTrace cores F₀ ε V) (hj : j < K.n)
      (W : PlannedSardStep (K.plan ⟨j, hj⟩) V.state V.inputs ((j : ℝ) * ε) ε)
      (Fnew : PreparedCoreFamily P W.refreshed.problem (cores.core ⟨j, hj⟩))
      (hnew : Fnew.δ = (K.plan ⟨j, hj⟩).δ) :
      CoveredPlanTrace cores F₀ ε (V.advance hj W Fnew hnew)

/-- One actual time-dependent map in the ordered trace. The fixed support,
joint maps and slice smoothness are kept for later time composition. -/
structure CoveredPlanFrame (K : OriginalIncidenceCover P) (ε : ℝ) where
  index : Fin K.n
  H : ℝ → M.Space ≃ₜ M.Space
  lift : ℝ → X ≃ₜ X
  marking : ∀ t y, M.into (lift t y) = H t (M.into y)
  joint : Continuous (fun p : ℝ × M.Space => H p.1 p.2)
  joint_inverse : Continuous (fun p : ℝ × M.Space => (H p.1).symm p.2)
  lift_joint : Continuous (fun p : ℝ × X => lift p.1 p.2)
  lift_joint_inverse : Continuous (fun p : ℝ × X => (lift p.1).symm p.2)
  smooth : SmoothCharts M H
  smooth_inverse : SmoothCharts M (fun t => (H t).symm)
  fixed : ∀ t y, y ∉ (K.plan index).outer → H t y = y ∧ (H t).symm y = y
  initial : ∀ t ≤ 0, H t = Homeomorph.refl _
  terminal : ∀ t, 1 ≤ t → H t = H 1
  small : ∀ t y, D.metric.dist (H t y) y < ε ∧ D.metric.dist ((H t).symm y) y < ε
  chart_small : ChartSmall D H ε
  chart_small_inverse : ChartSmall D (fun t => (H t).symm) ε

def CoveredPlanStage.frame (V : CoveredPlanStage cores F₀.δ ε j) (hj : j < K.n)
    (W : PlannedSardStep (K.plan ⟨j, hj⟩) V.state V.inputs ((j : ℝ) * ε) ε) :
    CoveredPlanFrame K ε where
  index := ⟨j, hj⟩
  H := (W.family.pasted W.v).H
  lift := W.family.lift W.v
  marking := W.family.marking W.v
  joint := (W.family.pasted W.v).joint
  joint_inverse := (W.family.pasted W.v).joint_inverse
  lift_joint := W.family.lift_joint W.v
  lift_joint_inverse := W.family.lift_inverse W.v
  smooth := (W.family.pasted W.v).smooth
  smooth_inverse := (W.family.pasted W.v).smooth_inverse
  fixed := (W.family.pasted W.v).fixed
  initial := fun t ht => (W.family.pasted W.v).identity_of_local t (W.family.local_initial W.v t ht)
  terminal := fun t ht => (W.family.pasted W.v).eq_of_local_eq t 1 (W.family.local_terminal W.v t ht)
  small := fun t y => ⟨(W.small t y).1.trans_le W.step_requested,
    (W.small t y).2.trans_le W.step_requested⟩
  chart_small := W.chart_small
  chart_small_inverse := W.chart_small_inverse

/-- Project the exact time-dependent moves in their original order. -/
def CoveredPlanTrace.frames {V : CoveredPlanStage cores F₀.δ ε j}
    (path : CoveredPlanTrace cores F₀ ε V) : List (CoveredPlanFrame K ε) :=
  CoveredPlanTrace.rec (motive := fun {_j} _ _ => List (CoveredPlanFrame K ε))
    [] (fun {_ V} _ hj W _ _ prev => prev ++ [V.frame hj W]) path

theorem CoveredPlanTrace.frames_next {V : CoveredPlanStage cores F₀.δ ε j}
    (path : CoveredPlanTrace cores F₀ ε V) (hj : j < K.n)
    (W : PlannedSardStep (K.plan ⟨j, hj⟩) V.state V.inputs ((j : ℝ) * ε) ε)
    (Fnew : PreparedCoreFamily P W.refreshed.problem (cores.core ⟨j, hj⟩))
    (hnew : Fnew.δ = (K.plan ⟨j, hj⟩).δ) :
    (CoveredPlanTrace.next path hj W Fnew hnew).frames = path.frames ++ [V.frame hj W] := rfl

/-- Terminal result of the literal finite induction, prior to joint time
composition and finiteness of the intersection parameters. -/
structure FiniteCoveredPlanOutcome (cores : OriginalIncidenceCores K) (upper : ℝ) where
  initialFamily : PreparedCoreFamily P P cores.protectedCore
  budget : CoveredPlanBudget cores initialFamily upper
  terminal : CoveredPlanStage cores initialFamily.δ budget.ε K.n
  trace : CoveredPlanTrace cores initialFamily budget.ε terminal
  forward_small : ∀ y, D.metric.dist (terminal.state.mark.H y) y < budget.B
  inverse_small : ∀ y, D.metric.dist (terminal.state.mark.H.symm y) y < budget.B
  exact_support : terminal.state.support = ⋃ i : Fin K.n, (K.plan i).outer
  transverse : ∀ a b, terminal.map a = g b → TransverseAt terminal.immersion T a b

def finiteCoveredPlanTarget (P : Problem D S T) (K : OriginalIncidenceCover P)
    (cores : OriginalIncidenceCores K) (upper : ℝ) : Prop :=
  0 < upper → Nonempty (FiniteCoveredPlanOutcome cores upper)

end Poincare4D.GPL.Global
