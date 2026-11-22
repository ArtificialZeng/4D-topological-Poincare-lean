import GPLFixedCaptureSard
import GPLPreparedTileRefresh

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2 ActualSupportedTranslation

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {Q : Problem D S' T} {x : M.Space}
  {C : CommonCapture P x}

/-- A cumulative marked state together with the actual compact region where
earlier ambient moves may act. -/
structure CumulativeWindowState (P : Problem D S T) (Q : Problem D S' T) where
  mark : MarkedWindowRefresh P Q
  support : Set M.Space
  compact : IsCompact support
  allowed : support ⊆ P.region \ P.fixedSet
  fixed : ∀ y ∉ support, mark.H y = y ∧ mark.H.symm y = y

/-- The all-vector family using the radius and chart named by the original
plan. The bounded smooth vector continuation is literal on the parameter ball. -/
structure PlannedSardFamily (L : FixedChartPlan C) (Q : Problem D S' T) where
  ρ : E → ℝ
  cutoff : Cutoff ρ (closedBall (C.chart x) (2 * L.r)) (ball (C.chart x) (4 * L.r))
  variation : SupportedVariation Q
  support_eq : variation.support = L.outer
  parameter_radius : ℝ
  parameter_pos : 0 < parameter_radius
  parameters_eq : variation.parameters = ball 0 parameter_radius
  vector : E → E
  vector_smooth : ContDiff ℝ ∞ vector
  vector_bound : ∃ b > 0, ∀ v, ‖vector v‖ ≤ b
  vector_eq : ∀ v ∈ variation.parameters, vector v = v
  localMove : E → ℝ → E ≃ₜ E
  formula : ∀ v t z, localMove v t z = z + ρ z • (Real.smoothTransition t • vector v)
  local_initial : ∀ v t, t ≤ 0 → localMove v t = Homeomorph.refl E
  local_terminal : ∀ v t, 1 ≤ t → localMove v t = localMove v 1
  local_small : ∀ v t z, dist (localMove v t z) z ≤ ‖vector v‖ ∧
    dist ((localMove v t).symm z) z ≤ ‖vector v‖
  pasted : ∀ v, PastedFamily M (D.atlas.anchor C.slot) (closedBall (C.chart x) (4 * L.r)) (localMove v)
  lift : E → ℝ → X ≃ₜ X
  marking : ∀ v t y, M.into (lift v t y) = (pasted v).H t (M.into y)
  lift_joint : ∀ v, Continuous (fun p : ℝ × X => lift v p.1 p.2)
  lift_inverse : ∀ v, Continuous (fun p : ℝ × X => (lift v p.1).symm p.2)
  ambient_terminal : ∀ v, variation.H v = (pasted v).H 1
  lift_terminal : ∀ v, variation.lift v = lift v 1

/-- The seed requires only the inherited geometry of the current problem. -/
def plannedSardFamilyTarget (P : Problem D S T) (x : M.Space) (C : CommonCapture P x)
    (L : FixedChartPlan C) (Q : Problem D S' T) : Prop :=
  SameWindowGeometry P Q → Nonempty (PlannedSardFamily L Q)

/-- One step at a preassigned chart, preserving and replacing the earlier
tile certificates, together with the exact cumulative marking. -/
structure PlannedSardStep (L : FixedChartPlan C) (R : CumulativeWindowState P Q)
    {n : ℕ} (I : Fin n → PreparedTile S' T D) (b ε : ℝ) where
  capture : FixedWindowCapture L Q
  family : PlannedSardFamily L Q
  stabilityRadius : ℝ
  stabilityPositive : 0 < stabilityRadius
  stability : ∀ v : E, ‖v‖ < stabilityRadius →
    v ∈ family.variation.parameters ∧ ∀ i, (I i).preserves family.variation v
  v : E
  vector_small : ‖v‖ < stabilityRadius
  sard : capture.SardReady family.ρ v
  stepBudget : ℝ
  step_pos : 0 < stepBudget
  step_requested : stepBudget ≤ ε
  cumulative_budget : b + stepBudget ≤ L.δ
  small : ∀ t y, D.metric.dist ((family.pasted v).H t y) y < stepBudget ∧
    D.metric.dist (((family.pasted v).H t).symm y) y < stepBudget
  chart_small : ChartSmall D (family.pasted v).H ε
  chart_small_inverse : ChartSmall D (fun t => ((family.pasted v).H t).symm) ε
  immersion : ImmersedSurface M (moved (family.lift v 1) f')
  refreshed : RefreshedProblem Q immersion
  cumulative : CumulativeWindowState P refreshed.problem
  exact_update : cumulative.mark = R.mark.trans
    (MarkedWindowRefresh.ofRefreshed refreshed ((family.pasted v).H 1) (family.marking v 1))
  support_union : cumulative.support = R.support ∪ L.outer
  cumulative_small : ∀ y, D.metric.dist (cumulative.mark.H y) y < b + stepBudget
  cumulative_inverse_small : ∀ y, D.metric.dist (cumulative.mark.H.symm y) y < b + stepBudget
  tiles : Fin n → PreparedTile immersion T D
  tiles_same : ∀ i, (tiles i).pairs = (I i).pairs ∧ (tiles i).second = (I i).second ∧
    (tiles i).first.center = (I i).first.center ∧ (tiles i).first.slot = (I i).first.slot ∧
    (tiles i).first.compactSet =
      (S'.source.chart (I i).first.center).symm '' (Prod.fst '' (I i).pairs)
  native_inner : ∀ a b, moved (family.lift v 1) f' a = g b →
    M.into (g b) ∈ L.inner → TransverseAt immersion T a b

def plannedSardStepTarget (P : Problem D S T) (x : M.Space) (C : CommonCapture P x)
    (L : FixedChartPlan C) (Q : Problem D S' T) (R : CumulativeWindowState P Q)
    {n : ℕ} (I : Fin n → PreparedTile S' T D) (b ε : ℝ) : Prop :=
  0 ≤ b → b < L.δ →
  (∀ y, D.metric.dist (R.mark.H y) y ≤ b) →
  0 < ε → Nonempty (PlannedSardStep L R I b ε)

end Poincare4D.GPL.Global
