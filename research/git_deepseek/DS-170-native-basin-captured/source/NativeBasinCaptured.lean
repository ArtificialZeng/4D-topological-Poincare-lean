import NativeIndexZeroBasinTube

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

namespace RelativeGradientFlow
variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)

/-- Complete stable-slice saturation of the actual native relative flow at
`r`: every real flow time whose orbit meets `r`'s open negative-half model
ball. This is the same-orbit captured set consumed by the relative 0/1
bridge; no successful pair or terminal classifier is assumed. -/
def nativeCaptured (r : CappedCylinder (U:Set P)) (hr : r ∈ crit) :
    Set (CappedCylinder (U:Set P)) :=
  {x | ∃ T : ℝ, F.flow T x ∈ (D.chart r hr).χ ''
    {y | morseNorm 5 y < D.rm r hr ∧ negPart (D.chart r hr).hk y = 0}}

omit [T2Space P] in
/-- The captured set is exactly the saturation of one actual orbit, hence
invariant under every real flow time. In particular no openness of the
captured set is asserted (it is generally not open). -/
theorem flow_mem_nativeCaptured_iff {r : CappedCylinder (U:Set P)} {hr : r ∈ crit}
    (x : CappedCylinder (U:Set P)) (t : ℝ) :
    F.flow t x ∈ F.nativeCaptured r hr ↔ x ∈ F.nativeCaptured r hr := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T + t, ?_⟩
    have heq : F.flow T (F.flow t x) = F.flow (T + t) x := by
      rw [F.add]
      congr 1
      ring
    rwa [← heq]
  · rintro ⟨T, hT⟩
    refine ⟨T - t, ?_⟩
    have heq : F.flow (T - t) (F.flow t x) = F.flow T x := by
      rw [F.add]
      congr 1
      ring
    rwa [heq]

/-- The actual open index-zero basin of `p` is disjoint from the complete
native stable-slice saturation of any other critical point `r`. Both
memberships supply real entries; the two resulting model balls are the
original chart balls, so the existing native chart disjointness closes the
argument. No Boundaryless instance, successful pair, compact-strip
connectedness, or whole-flow-control hypothesis is used. -/
theorem disjoint_indexZeroBasin_nativeCaptured
    {p r : CappedCylinder (U:Set P)} {hp : p ∈ crit} {hr : r ∈ crit}
    (hk : (D.chart p hp).k = 0) (hpr : p ≠ r) :
    Disjoint (F.indexZeroBasin p hp) (F.nativeCaptured r hr) := by
  rw [Set.disjoint_left]
  intro x hxB hxC
  obtain ⟨T, y, hy, hyx⟩ := hxC
  let S := max T 0
  have hSB : F.flow S x ∈ F.indexZeroBasin p hp :=
    (F.flow_mem_indexZeroBasin_iff hk S).mpr hxB
  obtain ⟨s, hs, hPs⟩ := hSB
  have hS : T ≤ S := le_max_left T 0
  have ht : 0 ≤ s + S - T := by linarith
  have hconf := F.flow_mem_of_negPart_eq_zero hr hy.1 hy.2 (t := s + S - T) ht
  have heq : F.flow (s + S - T) ((D.chart r hr).χ y) = F.flow (s + S) x := by
    rw [hyx, F.add]
    congr 1
    ring
  have hR : F.flow (s + S) x ∈
      (D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' := by
    rw [← heq]
    refine image_mono ?_ hconf
    intro z hz
    exact mem_ball_of_morseNorm_lt ((hz.1.trans_lt hy.1).trans (D.rm_lt_R' r hr))
  have hcomp : F.flow s (F.flow S x) = F.flow (S + s) x := F.add x S s
  rw [hcomp] at hPs
  have hP : F.flow (s + S) x ∈
      (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := by
    rw [show s + S = S + s by ring]
    refine image_mono ?_ hPs
    intro z hz
    exact mem_ball_of_morseNorm_lt (hz.trans (D.rm_lt_R' p hp))
  exact Set.disjoint_left.mp (D.disjoint p hp r hr hpr) hP hR

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
