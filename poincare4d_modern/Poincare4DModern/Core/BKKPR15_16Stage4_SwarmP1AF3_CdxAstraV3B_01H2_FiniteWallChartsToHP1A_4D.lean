import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H1_BranchGeometryFromLocalWallCharts4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D

/-! A finite local-footprint interface to the frozen pillar. Each branch has
a single round-one parametrization for both its wall charts and the V2 witness. -/

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
set_option autoImplicit false

structure CdxAstraV3BLocalWallCharts {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {L : Set M} {b : FramedDiskBoundary M L}
    (st : SmoothModelSurfaceStage4D b) (wall : Set M) where
  n : ℕ
  c : Fin n → Euc 2
  d : Fin n → ℝ
  D : Fin n → ℝ
  W : Fin n → Set (Euc 2)
  hd : ∀ i, 0 ≤ d i
  hD : ∀ i, d i < D i
  hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus
  hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j))
  hWall : ∀ i, W i ⊆ closedBall (c i) (d i)
  hInner : ∀ i, ∀ u ∈ W i, ‖u‖ < (3 / 4 : ℝ)
  hLocal : ∀ i, ∀ x ∈ ball (c i) (D i) \ W i, ∀ y ∈ ball (c i) (D i) \ W i,
    JoinedIn (ball (c i) (D i) \ W i) x y
  hTor : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) wall
  hChart : ∀ (u : Euc 2), ‖u‖ < 1 →
    (∀ j, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
    ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ wall ↔ u ∈ ⋃ i, W i

def CdxAstraV3BFiniteChartInvariant : P1AStage4Round1InvPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2 =>
    Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2) ∧
      ∀ x : CdxAstraV3B.Label S1,
        Nonempty (CdxAstraV3BLocalWallCharts (CdxAstraV3B.grope S2 x).stage (v6StepDKbB Qv))

theorem cdxAstraV3B_hP1A_v3_of_finite_wall_charts
    (supply : CdxAstraV3BSupplyFor CdxAstraV3BFiniteChartInvariant) : Poincare4DModern.Core.hP1A_v3 := by
  apply cdxAstraV3B_hP1A_v3_of_controlled_supply
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalfway hSep
  obtain ⟨S2,W,F⟩ := supply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalfway hSep
  refine ⟨S2,W,?_⟩
  intro x
  obtain ⟨J⟩ := F x
  exact cdxAstraV3B_stagePaths_of_local_wall_charts _ J.c J.d J.D J.W J.hd J.hD
    J.hRoom J.hSep J.hWall J.hInner J.hLocal J.hTor J.hChart

#print axioms cdxAstraV3B_hP1A_v3_of_finite_wall_charts
end Poincare4DModern.Core
