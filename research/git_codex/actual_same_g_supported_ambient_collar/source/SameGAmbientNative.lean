import SameGAmbientTarget
import SameGAnnularJetCore
import AnnularCompactMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGSupportedAmbientCollar
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualAnnularCompactSupportedIsotopy ActualSameGAnnularJetRoom

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

/-- Supply every analytic/compact/tube hypothesis from the SAME actual Xi.
No successful coordinate isotopy is an input. -/
theorem actual_supported_coordinate : Nonempty
    (AnnularCompactSupportedData Dov.coordinates
      (markedBoundaryAnnulus Dov.placed.placed.child.delta)
      Dov.placed.placed.child.radius (sphere (0:ℂ) 1)
      (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius)) := by
  apply annularCompactSupportedTarget_holds Dov.coordinates
    (markedBoundaryAnnulus Dov.placed.placed.child.delta)
    Dov.placed.placed.child.radius (sphere (0:ℂ) 1)
    (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius)
    isOpen_thickening Dov.placed.placed.child.radius_pos
    (actual_xi_smooth Dov) Dov.zero (actual_xi_native_invertible Dov)
    (isCompact_sphere (0:ℂ) 1) (actual_circle_in_base Dov)
    (Dov.tube.base_open.prod isOpen_ball)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨Dov.tube.source_contains hz,mem_ball_self Dov.tube.radius_pos⟩

theorem actual_chart_in_U (hfree : G.jets.free.H=G.H) :
    MapsTo G.H Dov.chart.source U := by
  intro p hp
  rw [Dov.chart_source] at hp
  have hh := Dov.tube.image_in hp
  change G.jets.free.H p∈U at hh
  rw [hfree] at hh
  exact hh

include Dov in
theorem actual_chart_zero (hfree : G.jets.free.H=G.H)
    (theta : ℂ) (htheta : theta∈sphere (0:ℂ) 1) :
    G.H (theta,0)=cap theta := by
  have hh := Dov.tube.zero theta (Dov.tube.source_contains htheta)
  change G.jets.free.H (theta,0)=cap theta at hh
  rw [hfree] at hh
  exact hh

/-- Terminal Xi of the entire supported closed core really lies in the chart.
This derives initial-jet carrier control by inverse preservation in the consumer,
without shrinking to an unrelated pre-existing uniform room. -/
theorem actual_supported_terminal_in_chart
    (D : AnnularCompactSupportedData Dov.coordinates
      (markedBoundaryAnnulus Dov.placed.placed.child.delta)
      Dov.placed.placed.child.radius (sphere (0:ℂ) 1)
      (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius))
    (p : ℂ × ℂ) (hp : p∈sphere (0:ℂ) 1 ×ˢ closedBall (0:ℂ) D.sigma) :
    Dov.coordinates p∈Dov.chart.source := by
  rw [Dov.chart_source]
  exact Dov.coordinates_in_tube (D.source_old (D.core_in_source hp))

/-- The full original supported radius is valid: use the terminal Xi carrier
and genuine inverse invariance, rather than asserting that a normal jet is
automatically inside the chart. -/
theorem actual_supported_initial_in_chart
    (D : AnnularCompactSupportedData Dov.coordinates
      (markedBoundaryAnnulus Dov.placed.placed.child.delta)
      Dov.placed.placed.child.radius (sphere (0:ℂ) 1)
      (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius))
    (hinverse : MapsTo (D.Phi 1).symm Dov.chart.source Dov.chart.source)
    (p : ℂ × ℂ) (hp : p∈sphere (0:ℂ) 1 ×ˢ closedBall (0:ℂ) D.sigma) :
    fibreNormalJet Dov.coordinates p∈Dov.chart.source := by
  have hh := hinverse (actual_supported_terminal_in_chart Dov D p hp)
  rw [← D.endpoint p hp,(D.Phi 1).symm_apply_apply] at hh
  exact hh

end Poincare4D.ActualSameGSupportedAmbientCollar
#print axioms Poincare4D.ActualSameGSupportedAmbientCollar.actual_supported_coordinate
