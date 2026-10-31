import MarkedGaugeAmbientCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMarkedRadialGaugeAmbient
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGMarkedRadialGauge ActualCompactChartTopExtension

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

/-- Actual physical family with literal SAME sigma. The input coordinate
producer is supplied by root's final gauge theorem, not assumed original-only. -/
def ambientOfCoordinate (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (D : MarkedCoordinateRadialGauge Dov) : SameGMarkedRadialGauge Dov := by
  let e := gammaChart c β
  have hKs : D.support⊆e.source :=
    Subset.trans D.support_in_marked (oldMarkedDomain_in_gamma_source Dov)
  let A : CompactChartTopData e D.Phi D.support := Classical.choice
    (compactChartTopExtensionTarget_holds (ℂ × ℂ) X ℝ e D.Phi
      D.joint_forward D.joint_inverse D.support D.support_compact hKs D.outside_support)
  have htracking (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (theta : Circle) (v : ℂ)
      (hv : v∈closedBall (0:ℂ) D.sigma) :
      A.H t (markedBoundaryPhysical c β (theta.val,v))=
        markedBoundaryPhysical c β (theta.val,normalGaugeVector Dov t theta v) := by
    have hs := oldMarkedDomain_in_gamma_source Dov (D.domain_valid t ht theta v hv).1
    have hc := A.conjugate t (theta.val,v) hs
    simpa only [e,gammaChart_apply,D.tracking t ht theta v hv] using hc
  exact {
    sigma := D.sigma
    sigma_pos := D.sigma_pos
    sigma_lt := D.sigma_lt
    J := A.H
    joint_forward := A.joint_forward
    joint_inverse := A.joint_inverse
    initial := A.identity 0 D.initial
    support := e '' D.support
    support_compact := A.support_compact
    support_in_marked := gamma_image_in_marked Dov D.support_in_marked
    support_in_U := gamma_image_in_U Dov D.support_in_marked
    outside_support := fun t => ⟨fun x hx => (A.outside_support t x hx).1,
      fun x hx => (A.outside_support t x hx).2⟩
    fixed_cap := fun t x hx => (gamma_cap_fixed Dov D A t x hx).1
    inverse_fixed_cap := fun t x hx => (gamma_cap_fixed Dov D A t x hx).2
    fixed_g := fun t y hy => (gamma_g_fixed Dov D A t y hy).1
    inverse_fixed_g := fun t y hy => (gamma_g_fixed Dov D A t y hy).2
    domain_valid := D.domain_valid
    tracking := htracking
    terminal := fun theta v hv => by
      simpa only [normalGaugeVector,sub_self,zero_add,one_mul] using
        htracking 1 ⟨zero_le_one,le_rfl⟩ theta v hv }

theorem ambientOfCoordinate_sigma
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (D : MarkedCoordinateRadialGauge Dov) : (ambientOfCoordinate Dov D).sigma=D.sigma := rfl

theorem markedGaugeAmbientTarget_holds : markedGaugeAmbientTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov D
  exact ⟨ambientOfCoordinate Dov D⟩

end Poincare4D.ActualMarkedRadialGaugeAmbient
#print axioms Poincare4D.ActualMarkedRadialGaugeAmbient.ambientOfCoordinate_sigma
#print axioms Poincare4D.ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget_holds
