import H2FMorseTileNativeR31

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts B2S
open CompactTriadInterface (Foot)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : Crit S}

def nativeCutProductR31 (S : MorseState D) (p : Crit S) (x : W U) : ℝ :=
  let c := S.chart p.val p.property.1 p.property.2
  ‖negPart c.hk (c.χ.symm x)‖ * ‖posPart c.hk (c.χ.symm x)‖

/-- The local marks proved by the quadratic tile, expressed on a global
candidate cut with that choice of cell. -/
structure NativeCutTileGeometryR31 (J : NativeCutR2 S p) (r : ℝ) : Prop where
  cell_in_chart : range J.cell ⊆ (S.chart p.val p.property.1 p.property.2).χ.target
  above_lower : ∀ q, J.below ≤ S.f (J.cell q)
  product_le : ∀ q, nativeCutProductR31 S p (J.cell q) ≤ r
  foot_iff : ∀ q, q ∈ Foot (Index S p) ↔
    S.f (J.cell q) = J.below ∨ nativeCutProductR31 S p (J.cell q) = r

/-- The precise remaining collar compatibility. The collar may extend
outside the Morse chart. Inside it the collar stays on the outer side
of the invariant-product wall. -/
def NativeTileCollarOutsideR31 (J : NativeCutR2 S p) (r : ℝ) : Prop :=
  ∀ x ∈ range J.productCollar.collar,
    x ∈ (S.chart p.val p.property.1 p.property.2).χ.target →
      r ≤ nativeCutProductR31 S p x

theorem nativeCutOnlyFoot_of_tile_R31 (J : NativeCutR2 S p) {r : ℝ}
    (ht : NativeCutTileGeometryR31 J r) (hC : NativeTileCollarOutsideR31 J r) :
    NativeCutOnlyFootR3 J := by
  intro q hq
  rw [J.before_eq] at hq
  apply (ht.foot_iff q).2
  rcases hq with hq | hq
  · exact Or.inl (le_antisymm hq.2 (ht.above_lower q))
  · exact Or.inr (le_antisymm (ht.product_le q)
      (hC _ hq (ht.cell_in_chart (mem_range_self q))))

end Poincare4D.H2F
