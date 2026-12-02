import GPLPreparedTileStability
import GPLProblemRefresh

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2 ActualSupportedTranslation

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}
  {P : Problem D S T} {x : M.Space}

/-- One parametric realization of the chart cutoff and its original compact
support. Near zero the ambient vector is exactly the parameter. -/
structure FixedSardFamily (C : CommonCapture P x) where
  r : ℝ
  r_pos : 0 < r
  support_region : C.moveSupport r ⊆
    (P.region \ P.fixedSet) ∩ {y | D.metric.dist y x < C.η}
  ρ : E → ℝ
  cutoff : Cutoff ρ (closedBall (C.chart x) (2 * r)) (ball (C.chart x) (4 * r))
  variation : SupportedVariation P
  support_eq : variation.support = C.moveSupport r
  parameter_radius : ℝ
  parameter_pos : 0 < parameter_radius
  parameters_eq : variation.parameters = ball 0 parameter_radius
  vector : E → E
  vector_smooth : ContDiff ℝ ∞ vector
  vector_eq : ∀ v ∈ variation.parameters, vector v = v
  localMove : E → ℝ → E ≃ₜ E
  formula : ∀ v t z, localMove v t z = z + ρ z • (Real.smoothTransition t • vector v)
  local_initial : ∀ v t, t ≤ 0 → localMove v t = Homeomorph.refl E
  local_terminal : ∀ v t, 1 ≤ t → localMove v t = localMove v 1
  local_small : ∀ v t z, dist (localMove v t z) z ≤ ‖vector v‖ ∧
    dist ((localMove v t).symm z) z ≤ ‖vector v‖
  pasted : ∀ v, PastedFamily M (D.atlas.anchor C.slot) (closedBall (C.chart x) (4 * r)) (localMove v)
  lift : E → ℝ → X ≃ₜ X
  marking : ∀ v t y, M.into (lift v t y) = (pasted v).H t (M.into y)
  lift_joint : ∀ v, Continuous (fun p : ℝ × X => lift v p.1 p.2)
  lift_inverse : ∀ v, Continuous (fun p : ℝ × X => (lift v p.1).symm p.2)
  ambient_terminal : ∀ v, variation.H v = (pasted v).H 1
  lift_terminal : ∀ v, variation.lift v = lift v 1

/-- Native incidence at a prepared tile is measured at its literal inverse
source parameters, in the unchanged original source charts. -/
def PreparedTile.nativePreserves (I : PreparedTile S T D) {k : X ≃ₜ X}
    (S' : ImmersedSurface M (moved k f)) : Prop :=
  let u := S.source.chart I.first.center
  let w := T.source.chart I.second.center
  ∀ z ∈ I.pairs, moved k f (u.symm z.1) = g (w.symm z.2) →
    TransverseAt S' T (u.symm z.1) (w.symm z.2)

def fixedSardFamilyTarget (P : Problem D S T) (x : M.Space) (C : CommonCapture P x) : Prop :=
  x ∈ P.region \ P.fixedSet → Nonempty (FixedSardFamily C)

/-- One refreshed actual move carries both the old finite prepared tile
invariant and the newly selected open incidence neighborhood. -/
def nativePreparedSardTarget (P : Problem D S T) {n : ℕ}
    (I : Fin n → PreparedTile S T D) (x : M.Space) (ε : ℝ) : Prop :=
  x ∈ P.region \ P.fixedSet →
  (∃ a ∈ P.first.window, M.into (f a) = x) →
  (∃ b ∈ P.second.window, M.into (g b) = x) →
  0 < ε →
  ∃ α > 0, α ≤ ε ∧ FirstChartMargin P α ∧
    ∃ (C : CommonCapture P x) (F : FixedSardFamily C) (δ : ℝ),
      0 < δ ∧ (∀ v : E, ‖v‖ < δ → v ∈ F.variation.parameters ∧ ∀ i, (I i).preserves F.variation v) ∧
      ∃ W : OneCommonMove C α,
        ‖W.v‖ < δ ∧ W.r = F.r ∧ W.ρ = F.ρ ∧
        W.pasted.H = (F.pasted W.v).H ∧ W.lift = F.lift W.v ∧
        Nonempty (RefreshedProblem P W.immersion) ∧
        (∀ i, (I i).nativePreserves W.immersion) ∧
        ∀ a b, moved (W.lift 1) f a = g b → M.into (g b) ∈ C.moveNeighborhood W.r →
          TransverseAt W.immersion T a b

end Poincare4D.GPL.Global
