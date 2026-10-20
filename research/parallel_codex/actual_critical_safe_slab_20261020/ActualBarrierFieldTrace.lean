import ActualMovedBeltSafeSlab

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalSafeSlab
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ProperCobordism NativeComparisonTransport ActualSmoothMorseNormalProducts ActualRadialExteriorPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c : ℝ}

/-- The SAME original radius-rb sphere, cut by the SAME literal height slab. -/
def barrierSphereTrace (Dq : MorseChart 5 2 two_le_five c fiveModel g) (ρ : ℝ) :
    Set (CappedCylinder (U:Set P)) :=
  (Dq.χ '' {y | morseNorm 5 y=barrierRadius Dq ρ}) ∩ criticalSlab Dq

/-- Original chart injectivity puts the actual rb sphere outside the ORIGINAL
OPEN rb ball, while the strict radii bounds put it inside the matching annulus.
This is a geometric trace statement, not a trajectory-safety assumption. -/
theorem barrierSphereTrace_subset_matching_safe
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {ρ : ℝ}
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) :
    barrierSphereTrace Dq ρ ⊆ matchingAnnulus Dq ρ ∩ safeSlab Dq ρ := by
  rintro x ⟨⟨y,hy,rfl⟩,hheight⟩
  change morseNorm 5 y=barrierRadius Dq ρ at hy
  have ho := shellRadii_order Dq hρ hρr
  have hb := (barrierRadius_lt_chart_radii Dq hρ hρr).1
  have hsource : y∈Dq.χ.source := Dq.closedBall_subset_source y (hy.le.trans hb.le)
  refine ⟨⟨⟨y,⟨?_,?_⟩,rfl⟩,hheight⟩,hheight,?_⟩
  · change innerShellRadius Dq ρ ≤ morseNorm 5 y
    rw [hy]
    exact ho.2.1.le
  · change morseNorm 5 y ≤ outerShellRadius Dq ρ
    rw [hy]
    exact ho.2.2.1.le
  · rintro ⟨z,hz,heq⟩
    change morseNorm 5 z<barrierRadius Dq ρ at hz
    have hzsource : z∈Dq.χ.source := Dq.closedBall_subset_source z (hz.le.trans hb.le)
    have hzy : z=y := Dq.χ.injOn hzsource hsource heq
    rw [hzy,hy] at hz
    exact lt_irrefl _ hz

/-- Every actual field produced for these constructed sets is exactly the
SAME original radial field on the barrier trace. -/
theorem actualField_radial_on_barrier
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {ρ : ℝ}
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (V : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)) :
    ∀x∈barrierSphereTrace Dq ρ,V.V x=chartRadialField Dq x :=
  fun _ hx => V.radial _ (barrierSphereTrace_subset_matching_safe Dq hρ hρr hx)

theorem actualField_radius_rate_on_barrier
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {ρ : ℝ}
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (V : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)) :
    ∀x∈barrierSphereTrace Dq ρ,
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (actualRadiusSq Dq) x (V.V x) : ℝ)=0 :=
  fun _ hx => V.radius_rate _ (barrierSphereTrace_subset_matching_safe Dq hρ hρr hx)

end Poincare4D.ActualCriticalSafeSlab
