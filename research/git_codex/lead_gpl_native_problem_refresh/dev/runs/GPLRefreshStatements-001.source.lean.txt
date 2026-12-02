import GPLNativeMoveTransfer
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}

/-- A single ambient-metric tolerance for the actual image of every first piece,
measured against its own designated original chart. -/
def FirstChartMargin (P : Problem D S T) (δ : ℝ) : Prop :=
  ∀ (i : Fin P.first.count) a, a ∈ (P.first.piece i).compactSet →
    ∀ y, D.metric.dist y (M.into (f a)) < δ →
      y ∈ (M.charts.chart (D.atlas.anchor (P.first.piece i).slot)).source

def firstChartMarginTarget (P : Problem D S T) : Prop :=
  ∃ δ > 0, FirstChartMargin P δ

/-- A refreshed problem on the literal new first map, retaining the old
geometric data and all original piece indices. -/
structure RefreshedProblem (P : Problem D S T) {k : X ≃ₜ X}
    (S' : ImmersedSurface M (moved k f)) where
  problem : Problem D S' T
  same_source : S'.source = S.source
  first_window : problem.first.window = P.first.window
  first_count : problem.first.count = P.first.count
  first_pieces : ∀ i : Fin P.first.count,
    let p := P.first.piece i
    let q := problem.first.piece (Fin.cast first_count.symm i)
    q.compactSet = p.compactSet ∧ q.center = p.center ∧ q.slot = p.slot
  second : problem.second = P.second
  fixedSet : problem.fixedSet = P.fixedSet
  region : problem.region = P.region
  buffer : problem.buffer = P.buffer / 2

/-- The refresh consumes one actual supported marked family. The margin premise
controls old chart membership, and the buffer bound controls separation. -/
def supportedProblemRefreshTarget (P : Problem D S T) {k : X ≃ₜ X}
    (S' : ImmersedSurface M (moved k f)) (H : ℝ → M.Space ≃ₜ M.Space)
    (K : Set M.Space) (δ : ℝ) : Prop :=
  S'.source = S.source →
  IsCompact K → K ⊆ P.region \ P.fixedSet →
  (∀ y ∉ K, H 1 y = y ∧ (H 1).symm y = y) →
  (∀ y, M.into (k y) = H 1 (M.into y)) →
  SmoothCharts M H →
  FirstChartMargin P δ →
  (∀ y, D.metric.dist (H 1 y) y < min δ (P.buffer / 2)) →
  Nonempty (RefreshedProblem P S')

/-- Select the actual move inside the chart margin and produce its next Problem
together with the native transverse incidences in the open inner neighborhood. -/
def nativeProblemRefreshTarget (P : Problem D S T) (x : M.Space) (ε : ℝ) : Prop :=
  x ∈ P.region \ P.fixedSet →
  (∃ a ∈ P.first.window, M.into (f a) = x) →
  (∃ b ∈ P.second.window, M.into (g b) = x) →
  0 < ε →
  ∃ α > 0, α ≤ ε ∧ FirstChartMargin P α ∧
    ∃ (C : CommonCapture P x) (W : OneCommonMove C α),
      Nonempty (RefreshedProblem P W.immersion) ∧
      ∀ a b, moved (W.lift 1) f a = g b → M.into (g b) ∈ C.moveNeighborhood W.r →
        TransverseAt W.immersion T a b

end Poincare4D.GPL.Global
