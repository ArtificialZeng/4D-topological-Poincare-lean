import ActualCompression

/-!
# CL-ACTUAL-TORUS-COMPRESSION-SPHERE: the retained cylinder in the genuine open product chart

Let `(F, S)` satisfy the compression-sphere equations for the actual interior torus. Then every point of the
retained cylinder `|h| ≤ 1/2` is a value of the genuinely OPEN product chart `innerOpenPoint` of
`actual_torus_product_neighborhood` (CP2, an open embedding into the actual quotient). It is the value on
the ZERO normal section, at chart coordinates `((x + iy)/|x + iy|, β·phase(h + 1/2))`
(`cylinder_chart_readout`).

So the retained cylinder sits inside an open product chart, with explicit chart coordinates. Any later
smoothing or immersion work therefore has to happen only in the caps, near their gluing circle. This is a
statement about the TOPOLOGICAL chart only. No smooth structure on the actual model is inferred.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CompressionSphere

open Metric
open DifferentialGeometry.Topology (CellBoundary)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open TorusNeighborhood (innerTorPoint innerOpenPoint collarWidth)

/-- **The retained cylinder is the zero section of the open product chart.** -/
theorem cylinder_chart_readout (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) (β : Circle) {F : closedBall (0 : ℂ) 1 → _} {S : CellBoundary 3 → _}
    (hS : IsCompressionSphere (innerTorPoint T v j) β F S) (p : CellBoundary 3) (hp : |sh p| ≤ 1 / 2) :
    S p = innerOpenPoint T v j ((cylDir p, cylPhase β p), ⟨0, mem_ball_self (by norm_num [collarWidth])⟩) := by
  rw [hS.2.1 p hp]
  exact ((TorusNeighborhood.innerChart_holds T hT v j).2.2.2.2.1 _).symm

end Poincare4D.CompressionSphere
