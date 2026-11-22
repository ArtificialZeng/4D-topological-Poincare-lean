import GPLPlannedSardStep
import GPLOriginalIncidenceCover

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {Q : Problem D S' T} {x : M.Space} {C : CommonCapture P x}

/-- Compact refinements of the actual original finite cover, with the original
prepared open supplying its own compact component. -/
structure OriginalIncidenceCores (K : OriginalIncidenceCover P) where
  protectedCore : Set M.Space
  protected_compact : IsCompact protectedCore
  protected_closed : IsClosed protectedCore
  protected_inside : protectedCore ⊆ K.preparedOpen
  core : Fin K.n → Set M.Space
  compact : ∀ i, IsCompact (core i)
  closed : ∀ i, IsClosed (core i)
  inside : ∀ i, core i ⊆ (K.plan i).inner
  δ : ℝ
  positive : 0 < δ
  within_cover : δ ≤ K.δ
  covers_near : ∀ a b, D.metric.dist (M.into (f a)) (M.into (g b)) < δ →
    M.into (g b) ∈ protectedCore ∨ ∃ i, M.into (g b) ∈ core i

/-- A tile carries this literal source pair in its actual coordinates. -/
def PreparedTile.carries (I : PreparedTile S' T D) (a : A) (b : B) : Prop :=
  a ∈ (S'.source.chart I.first.center).source ∧
  b ∈ (T.source.chart I.second.center).source ∧
  (S'.source.chart I.first.center a, T.source.chart I.second.center b) ∈ I.pairs

/-- A finite prepared family with a coverage guarantee expressed entirely
using the stationary target core and the two original native maps. -/
structure PreparedCoreFamily (P : Problem D S T) (Q : Problem D S' T) (K : Set M.Space) where
  n : ℕ
  tile : Fin n → PreparedTile S' T D
  δ : ℝ
  positive : 0 < δ
  covers : ∀ a b, M.into (g b) ∈ K →
    D.metric.dist (M.into (f a)) (M.into (g b)) < δ →
    ∃ i, (tile i).carries a b

def originalIncidenceCoresTarget (K : OriginalIncidenceCover P) : Prop :=
  Nonempty (OriginalIncidenceCores K)

def plannedCoreTilesTarget {L : FixedChartPlan C} {R : CumulativeWindowState P Q}
    {n : ℕ} {I : Fin n → PreparedTile S' T D} {b ε : ℝ}
    (W : PlannedSardStep L R I b ε) (K : Set M.Space) : Prop :=
  IsClosed K → K ⊆ L.inner →
  ∃ F : PreparedCoreFamily P W.refreshed.problem K, F.δ = L.δ

def protectedCoreTilesTarget (K : OriginalIncidenceCover P)
    (cores : OriginalIncidenceCores K) : Prop :=
  Nonempty (PreparedCoreFamily P P cores.protectedCore)

end Poincare4D.GPL.Global
