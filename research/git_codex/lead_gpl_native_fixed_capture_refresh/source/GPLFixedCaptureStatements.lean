import GPLNativePreparedSard

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {x : M.Space}

/-- The part of the original Problem which is retained under arbitrarily many
refreshes. The separation buffer is allowed to change at each step. -/
structure SameWindowGeometry (P : Problem D S T) (Q : Problem D S' T) : Prop where
  source : S'.source = S.source
  first_window : Q.first.window = P.first.window
  first_count : Q.first.count = P.first.count
  first_pieces : ∀ i : Fin P.first.count,
    let p := P.first.piece i
    let q := Q.first.piece (Fin.cast first_count.symm i)
    q.compactSet = p.compactSet ∧ q.center = p.center ∧ q.slot = p.slot
  second : Q.second = P.second
  fixed : Q.fixedSet = P.fixedSet
  region : Q.region = P.region

/-- An actual cumulative marking of the current map, with respect to the
original Problem. Its displacement is measured from the original points. -/
structure MarkedWindowRefresh (P : Problem D S T) (Q : Problem D S' T) where
  geometry : SameWindowGeometry P Q
  H : M.Space ≃ₜ M.Space
  lift : X ≃ₜ X
  literal : f' = moved lift f
  marking : ∀ y, M.into (lift y) = H (M.into y)

/-- Fixed open radius-r neighborhood, closed cutoff-one radius-2r neighborhood,
and closed radius-4r support in the original common chart. The original
radius-2η metric ball is used only for capture and the chart margin. -/
structure FixedChartPlan (C : CommonCapture P x) where
  r : ℝ
  positive : 0 < r
  target : closedBall (C.chart x) (4 * r) ⊆ C.chart.target
  support_inner : C.moveSupport r ⊆ {y | D.metric.dist y x < C.η / 2}
  δ : ℝ
  δ_pos : 0 < δ
  δ_half : δ ≤ C.η / 2
  δ_buffer : δ ≤ P.buffer / 4
  common_margin : ∀ y ∈ D.captureBall x (2 * C.η), ∀ z,
    D.metric.dist z y < δ → z ∈ C.chart.source
  coordinate_margin : ∀ y ∈ D.captureBall x C.η, ∀ z ∈ D.captureBall x C.η,
    D.metric.dist z y < δ → dist (C.chart z) (C.chart y) < r

def FixedChartPlan.inner {C : CommonCapture P x} (L : FixedChartPlan C) : Set M.Space :=
  C.moveNeighborhood L.r

def FixedChartPlan.middle {C : CommonCapture P x} (L : FixedChartPlan C) : Set M.Space :=
  C.chart.symm '' closedBall (C.chart x) (2 * L.r)

def FixedChartPlan.outer {C : CommonCapture P x} (L : FixedChartPlan C) : Set M.Space :=
  C.moveSupport L.r

/-- Current first extension family on the original finite indices. The second
family is literally C.second. No fibre at x for the current first map is used. -/
structure FixedWindowCapture {C : CommonCapture P x} (L : FixedChartPlan C)
    (Q : Problem D S' T) where
  geometry : SameWindowGeometry P Q
  first : ↥(P.first.captureIndices x) → Piece D S'
  first_compact : ∀ i, (first i).compactSet = (C.first.piece i).compactSet
  first_center : ∀ i, (first i).center = (C.first.piece i).center
  first_slot : ∀ i, (first i).slot = C.slot
  covers_first : ∀ a ∈ Q.first.window, M.into (f' a) ∈ D.captureBall x C.η →
    ∃ i : ↥(P.first.captureIndices x),
      a ∈ interior (Q.first.piece (Fin.cast geometry.first_count.symm i.val)).compactSet ∧
      a ∈ (first i).compactSet
  covers_second : ∀ b ∈ Q.second.window, M.into (g b) ∈ D.captureBall x C.η →
    ∃ j : ↥(P.second.captureIndices x), b ∈ (C.second.piece j).compactSet
  near_pair : ∀ a b, M.into (g b) ∈ L.inner →
    D.metric.dist (M.into (g b)) (M.into (f' a)) < L.δ →
    a ∈ Q.first.window ∧ b ∈ Q.second.window ∧
    M.into (f' a) ∈ D.captureBall x C.η ∧ M.into (g b) ∈ D.captureBall x C.η

def fixedChartPlanTarget (P : Problem D S T) (x : M.Space) (C : CommonCapture P x) : Prop :=
  Nonempty (FixedChartPlan C)

def fixedWindowRefreshTarget (P : Problem D S T) (x : M.Space) (C : CommonCapture P x)
    (L : FixedChartPlan C) (Q : Problem D S' T) (R : MarkedWindowRefresh P Q) : Prop :=
  (∀ y, D.metric.dist (R.H y) y < L.δ) → Nonempty (FixedWindowCapture L Q)

end Poincare4D.GPL.Global
