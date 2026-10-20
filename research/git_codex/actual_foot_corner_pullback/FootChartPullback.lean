import NativeClockInterior

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualFootCornerPullback
open NativeArcNormalLift NativeSmoothEndCollar ActualOpenHalfhandleFootPairChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞}
  {A : Set X} {r c : ℝ}
  {Y : Type*} [TopologicalSpace Y]

/-- Compose a real OPEN parameter chart with the SAME old physical pairchart.
The source is the true composition source, never the closed junction itself. -/
def throughFoot (θ : OpenPartialHomeomorph ArcEndParameters Y)
    (B : OpenFootPairChart old A r c) : OpenPartialHomeomorph Y X :=
  θ.symm.trans B.chart.toOpenPartialHomeomorph

theorem throughFoot_at (θ : OpenPartialHomeomorph ArcEndParameters Y)
    (B : OpenFootPairChart old A r c) (z : ArcEndParameters)
    (hθ : z∈θ.source) (hB : z∈B.chart.source) :
    θ z∈(throughFoot θ B).source ∧
      throughFoot θ B (θ z)=B.chart z ∧
      B.chart z∈(throughFoot θ B).target := by
  have hs : θ z∈(throughFoot θ B).source := by
    refine ⟨θ.map_source hθ,?_⟩
    change θ.symm (θ z)∈B.chart.source
    rw [θ.left_inv hθ]
    exact hB
  have he : throughFoot θ B (θ z)=B.chart z := by
    change B.chart (θ.symm (θ z))=B.chart z
    rw [θ.left_inv hθ]
  refine ⟨hs,he,?_⟩
  rw [←he]
  exact (throughFoot θ B).map_source hs

/-- An actual parameter-domain computation transfers to EVERY point in the
new physical chart's actual open source, using its true inverse identities. -/
theorem throughFoot_membership
    (θ : OpenPartialHomeomorph ArcEndParameters Y)
    (B : OpenFootPairChart old A r c) (K : Set X) (Q : Y→Prop)
    (hparam : ∀ z∈θ.source,B.chart z∈K ↔ Q (θ z)) :
    ∀ y∈(throughFoot θ B).source, throughFoot θ B y∈K ↔ Q y := by
  intro y hy
  have hs : θ.symm y∈θ.source := θ.map_target hy.1
  have he := hparam (θ.symm y) hs
  rw [θ.right_inv hy.1] at he
  exact he

end Poincare4D.ActualFootCornerPullback
