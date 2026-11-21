import H2FOrderedMarksR31
import H2FMorseTileNativeR31

noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.H2F.SidedCarrier
open B2S H2R5 Section10Skeleton ProperCobordism NativeComparisonTransport
open CompactTriadInterface (Handle Foot FreeFace zeroDisk)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- All four actual positive critical points admit the corrected local
cell. The range can stay inside the carrier and the exact normal-flow
region, including the genuine intermediate critical value of the state. -/
theorem sided_ordered_local_tiles_R31 (p : Crit sidedOrderedStateR31) :
    let S := sidedOrderedStateR31
    let c := S.chart p.val p.property.1 p.property.2
    ∃ d > 0, d < 1 ∧ ∃ J : C(Handle c.k,W fullCap),
      IsClosedEmbedding J ∧ range J ⊆
        (interior sidedCore.imageTriad.carrier ∩ c.χ '' {y | morseNorm 5 y < c.r₀}) ∧
      J (zeroDisk c.k,zeroDisk (5-c.k)) = p.val ∧
      (∀ q, S.f (J q) ∈ Icc (S.f p - d^2/2) (S.f p + d^2/2)) ∧
      (∀ q, q ∈ FreeFace c.k ↔ S.f (J q) = S.f p + d^2/2) ∧
      (∀ q, ‖negPart c.hk (c.χ.symm (J q))‖ * ‖posPart c.hk (c.χ.symm (J q))‖ ≤ Real.sqrt 2*d^2) ∧
      ∀ q, q ∈ Foot c.k ↔ S.f (J q) = S.f p - d^2/2 ∨
        ‖negPart c.hk (c.χ.symm (J q))‖ * ‖posPart c.hk (c.χ.symm (J q))‖ = Real.sqrt 2*d^2 := by
  dsimp only
  let S := sidedOrderedStateR31
  let c := S.chart p.val p.property.1 p.property.2
  have hr : c.r₀ ≤ c.R' := by linarith [c.hr₀,c.hr₀R,c.hRR']
  have hmem : p.val ∈ c.χ '' {y | morseNorm 5 y < c.r₀} := ⟨0,by simpa [morseNorm] using c.hr₀,c.hχ0⟩
  have hOpen := c.isOpen_image_of_lt hr
  have hI := (S.critical_interior p.val p.property.1 p.property.2).1
  exact native_quadratic_tile_R31 p
    (Filter.inter_mem (isOpen_interior.mem_nhds hI) (hOpen.mem_nhds hmem)) zero_lt_one

end Poincare4D.H2F.SidedCarrier
