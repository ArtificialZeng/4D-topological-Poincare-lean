import ProtectedAmbientTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGProtectedAmbientCollar
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGSupportedAmbientCollar
open ActualAnnularCompactSupportedIsotopy ActualSameGAnnularJetRoom

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

/-- The original zero axis, using the marked chart itself, needs no free-frame
identification assumption. -/
theorem protected_chart_zero (z : ℂ)
    (hz : z∈markedBoundaryAnnulus Dov.placed.placed.child.delta) :
    (z,(0:ℂ))∈Dov.chart.source ∧ Dov.chart (z,0)=cap z := by
  have hdom : (z,(0:ℂ))∈oldMarkedDomain Dov :=
    ⟨hz,mem_ball_self Dov.placed.placed.child.radius_pos⟩
  refine ⟨?_,?_⟩
  · rw [Dov.chart_source]
    exact ⟨Dov.annulus_in_base hz,mem_ball_self Dov.tube.radius_pos⟩
  · rw [Dov.chart_map]
    have hp := Dov.physical (z,0) hdom
    rw [Dov.zero z hz] at hp
    exact hp.trans (Dov.placed.placed.child.zero z hz)

theorem protected_physical_open : IsOpen (protectedPhysical Dov) := by
  have heq : protectedPhysical Dov =
      range (fun p : oldMarkedDomain Dov => markedBoundaryPhysical c β p.val) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,p.property,rfl⟩
  rw [heq]
  exact Dov.placed.placed.child.open_embedding.isOpen_range

theorem protected_physical_in_U : protectedPhysical Dov ⊆ U := by
  rintro _ ⟨p,hp,rfl⟩
  exact Dov.placed.product_in_open hp

theorem protected_physical_no_g : Disjoint (protectedPhysical Dov) (g '' C) := by
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ hg
  exact Dov.placed.placed.whole_product_clear p hp (Or.inr hg)

/-- Recognition consumes the WHOLE original source, not merely an annular
injectivity claim. -/
theorem protected_cap_recognition (x : ℂ) (hx : x∈disk)
    (hcap : cap x∈protectedPhysical Dov) :
    (x,(0:ℂ))∈Dov.chart.source ∧ Dov.chart (x,0)=cap x := by
  obtain ⟨p,hp,heq⟩ := hcap
  have hparam := (Dov.placed.placed.whole_cap_recognition p hp x hx).mp heq
  have hxann : x∈markedBoundaryAnnulus Dov.placed.placed.child.delta := by
    rw [← hparam.2]
    exact hp.1
  exact protected_chart_zero Dov x hxann

theorem protected_coordinates_open : IsOpen (protectedCoordinates Dov) := by
  exact Dov.chart.contMDiffOn.continuousOn.isOpen_inter_preimage
    Dov.chart.open_source (protected_physical_open Dov)

theorem protected_coordinates_in_old : protectedCoordinates Dov ⊆
    Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius := by
  intro p hp
  rw [← Dov.chart_source]
  exact hp.1

theorem protected_axis_in_coordinates :
    (fun z : ℂ => (z,(0:ℂ))) '' sphere (0:ℂ) 1 ⊆ protectedCoordinates Dov := by
  rintro _ ⟨z,hz,rfl⟩
  have hzann := actual_circle_in_base Dov hz
  obtain ⟨hs,hzero⟩ := protected_chart_zero Dov z hzann
  refine ⟨hs,?_⟩
  change Dov.chart (z,0)∈protectedPhysical Dov
  rw [hzero]
  exact ⟨(z,0),⟨hzann,mem_ball_self Dov.placed.placed.child.radius_pos⟩,
    Dov.placed.placed.child.zero z hzann⟩

theorem protectedMarkedCarrierTarget_holds : protectedMarkedCarrierTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov
  exact ⟨{
    physical_open := protected_physical_open Dov
    physical_in_U := protected_physical_in_U Dov
    physical_no_g := protected_physical_no_g Dov
    coordinate_open := protected_coordinates_open Dov
    coordinate_in_old := protected_coordinates_in_old Dov
    axis_in_coordinate := protected_axis_in_coordinates Dov
    cap_in_physical := protected_cap_recognition Dov }⟩

end Poincare4D.ActualSameGProtectedAmbientCollar
#print axioms Poincare4D.ActualSameGProtectedAmbientCollar.protectedMarkedCarrierTarget_holds
