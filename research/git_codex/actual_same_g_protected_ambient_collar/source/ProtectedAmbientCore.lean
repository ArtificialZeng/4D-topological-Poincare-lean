import ProtectedMarkedCarrier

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

/-- Enlarge only the allowed support carrier. Every actual map, radius,
source and parameter equation is definitionally unchanged. -/
def enlargeSupportCarrier {f : ℂ × ℂ → ℂ × ℂ} {O S : Set ℂ} {rho : ℝ}
    {V W : Set (ℂ × ℂ)} (hVW : V⊆W)
    (D : AnnularCompactSupportedData f O rho S V) :
    AnnularCompactSupportedData f O rho S W where
  sigma := D.sigma
  sigma_pos := D.sigma_pos
  sigma_lt := D.sigma_lt
  source := D.source
  source_open := D.source_open
  core_in_source := D.core_in_source
  source_old := D.source_old
  Phi := D.Phi
  joint_forward := D.joint_forward
  joint_inverse := D.joint_inverse
  initial := D.initial
  tracking := D.tracking
  endpoint := D.endpoint
  fixed_zero := D.fixed_zero
  inverse_fixed_zero := D.inverse_fixed_zero
  support := D.support
  support_compact := D.support_compact
  support_in_V := D.support_in_V.trans hVW
  outside_support := D.outside_support

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

theorem actual_protected_coordinate (W : ProtectedMarkedCarrier Dov) :
    Nonempty (AnnularCompactSupportedData Dov.coordinates
      (markedBoundaryAnnulus Dov.placed.placed.child.delta)
      Dov.placed.placed.child.radius (sphere (0:ℂ) 1)
      (protectedCoordinates Dov)) := by
  exact annularCompactSupportedTarget_holds Dov.coordinates
    (markedBoundaryAnnulus Dov.placed.placed.child.delta)
    Dov.placed.placed.child.radius (sphere (0:ℂ) 1) (protectedCoordinates Dov)
    isOpen_thickening Dov.placed.placed.child.radius_pos
    (actual_xi_smooth Dov) Dov.zero (actual_xi_native_invertible Dov)
    (isCompact_sphere (0:ℂ) 1) (actual_circle_in_base Dov)
    W.coordinate_open W.axis_in_coordinate

/-- The full relative conclusion is obtained from a real safe support choice,
not from retrospectively relabelling the old broad-tube isotopy. -/
theorem protectedAmbientCollar_of_carrier
    (hfree : G.jets.free.H=G.H) (W : ProtectedMarkedCarrier Dov) :
    Nonempty (ProtectedAmbientCollar Dov) := by
  obtain ⟨Dsafe⟩ := actual_protected_coordinate Dov W
  let Dtube := enlargeSupportCarrier W.coordinate_in_old Dsafe
  obtain ⟨B,_hcoordinate,hsupport⟩ :=
    sameGSupportedAmbientCollar_of_coordinate hfree Dov Dtube
  have hsafe : B.support ⊆ protectedPhysical Dov := by
    rw [hsupport]
    rintro _ ⟨p,hp,rfl⟩
    exact (Dsafe.support_in_V hp).2
  have hfix : ∀ (t : ℝ) (x : ℂ), x∈disk → B.H t (cap x)=cap x := by
    intro t x hx
    by_cases hs : cap x∈B.support
    · obtain ⟨hp,hzero⟩ := W.cap_in_physical x hx (hsafe hs)
      have hptube : (x,(0:ℂ))∈Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius := by
        rwa [← Dov.chart_source]
      have heq := B.chart_conjugation t (x,0) hptube
      rw [B.coordinate.fixed_zero t x] at heq
      have hG : G.H (x,0)=cap x := by
        rw [← Dov.chart_map]
        exact hzero
      rw [hG] at heq
      exact heq
    · exact (B.outside_support t).1 hs
  have hgout : ∀ (y : ℂ), y∈C → g y∉B.support := by
    intro y hy hmem
    exact disjoint_left.mp W.physical_no_g (hsafe hmem) ⟨y,hy,rfl⟩
  exact ⟨{
    toSameGSupportedAmbientCollar := B
    support_in_marked := hsafe
    fixed_cap := hfix
    inverse_fixed_cap := by
      intro t x hx
      have heq := (B.H t).symm_apply_apply (cap x)
      rw [hfix t x hx] at heq
      exact heq
    fixed_g := by
      intro t y hy
      exact (B.outside_support t).1 (hgout y hy)
    inverse_fixed_g := by
      intro t y hy
      exact (B.outside_support t).2 (hgout y hy) }⟩

end Poincare4D.ActualSameGProtectedAmbientCollar
#print axioms Poincare4D.ActualSameGProtectedAmbientCollar.protectedAmbientCollar_of_carrier
