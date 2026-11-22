import GPLCoreTileTransport

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}
  {P : Problem D S T} {K : OriginalIncidenceCover P}

/-- One numerical budget for the literal original cover, including its
initial protected compact family. -/
structure CoveredPlanBudget (cores : OriginalIncidenceCores K)
    (F₀ : PreparedCoreFamily P P cores.protectedCore) (upper : ℝ) where
  B : ℝ
  positive : 0 < B
  gap : B < cores.δ
  protected_gap : B < F₀.δ
  plan_gap : ∀ i, B < (K.plan i).δ
  requested : B < upper

def CoveredPlanBudget.ε {cores : OriginalIncidenceCores K}
    {F₀ : PreparedCoreFamily P P cores.protectedCore} {upper : ℝ}
    (b : CoveredPlanBudget cores F₀ upper) : ℝ :=
  b.B / ((K.n : ℝ) + 1)

/-- The native state after exactly the first j original plans. The first
map, its immersion and its Problem are dependent fields. -/
structure CoveredPlanStage (cores : OriginalIncidenceCores K)
    (protectedTolerance ε : ℝ) (j : ℕ) where
  j_le : j ≤ K.n
  map : C(A, X)
  immersion : ImmersedSurface M map
  problem : Problem D immersion T
  state : CumulativeWindowState P problem
  protectedFamily : PreparedCoreFamily P problem cores.protectedCore
  processed : ∀ i : Fin j, PreparedCoreFamily P problem (cores.core (Fin.castLE j_le i))
  protected_gap : protectedFamily.δ = protectedTolerance
  processed_gap : ∀ i : Fin j, (processed i).δ = (K.plan (Fin.castLE j_le i)).δ
  forward_bound : ∀ y, D.metric.dist (state.mark.H y) y ≤ (j : ℝ) * ε
  inverse_bound : ∀ y, D.metric.dist (state.mark.H.symm y) y ≤ (j : ℝ) * ε
  support_prefix : state.support = ⋃ i : Fin j, (K.plan (Fin.castLE j_le i)).outer

end Poincare4D.GPL.Global
