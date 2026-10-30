import SameGAmbientNative
import CompactChartAmbientTarget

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
open ActualAnnularCompactSupportedIsotopy ActualCompactChartAmbientExtension

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

/-- Reusable actual physical factory for ANY supplied SAME-Xi coordinate
isotopy in the original tube. Literal coordinate and support equalities permit
a later smaller safe-carrier consumer to retain all physical equations. -/
theorem sameGSupportedAmbientCollar_of_coordinate_of_extension
    (hExtension : compactChartAmbientExtensionTarget)
    (hfree : G.jets.free.H=G.H)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (D : AnnularCompactSupportedData Dov.coordinates
      (markedBoundaryAnnulus Dov.placed.placed.child.delta)
      Dov.placed.placed.child.radius (sphere (0:ℂ) 1)
      (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius)) :
    ∃ B : SameGSupportedAmbientCollar cap g C P G c β a S R U Dov,
      B.coordinate=D ∧ B.support=Dov.chart '' D.support := by
  have hKs : D.support⊆Dov.chart.source := by
    rw [Dov.chart_source]
    exact D.support_in_V
  have hKU : Dov.chart '' D.support⊆U := by
    rintro _ ⟨p,hp,rfl⟩
    have hh := actual_chart_in_U Dov hfree (hKs hp)
    simpa only [Dov.chart_map] using hh
  obtain ⟨A⟩ := hExtension X Dov.chart D.Phi D.joint_forward
    D.joint_inverse D.initial D.support D.support_compact hKs
    (fun t p hp => ⟨(D.outside_support t).1 hp,(D.outside_support t).2 hp⟩) U hKU
  have hConj : ∀ (t : ℝ) (p : ℂ × ℂ),
      p∈Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius →
      A.H t (G.H p)=G.H (D.Phi t p) := by
    intro t p hp
    have hpS : p∈Dov.chart.source := by rwa [Dov.chart_source]
    simpa only [Dov.chart_map] using A.conjugate t p hpS
  have hFixed : ∀ (t : ℝ) (theta : ℂ),theta∈sphere (0:ℂ) 1 →
      A.H t (cap theta)=cap theta := by
    intro t theta htheta
    have hpS : (theta,(0:ℂ))∈Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius :=
      ⟨Dov.tube.source_contains htheta,mem_ball_self Dov.tube.radius_pos⟩
    have hh := hConj t (theta,0) hpS
    rw [D.fixed_zero,actual_chart_zero Dov hfree theta htheta] at hh
    exact hh
  have hTrack : ∀ (t : ℝ),t∈Icc (0:ℝ) 1 →
      ∀ (theta : ℂ),theta∈sphere (0:ℂ) 1 →
      ∀ (w : ℂ),w∈closedBall (0:ℂ) D.sigma →
      A.H t (G.H (fibreNormalJet Dov.coordinates (theta,w)))=
        G.H (annularJetFamily Dov.coordinates (t,(theta,w))) := by
    intro t ht theta htheta w hw
    have hp : (theta,w)∈sphere (0:ℂ) 1 ×ˢ closedBall (0:ℂ) D.sigma :=
      ⟨htheta,hw⟩
    have hInitial := actual_supported_initial_in_chart Dov D
      (A.coordinate_inverse_source 1) (theta,w) hp
    have hh := A.conjugate t (fibreNormalJet Dov.coordinates (theta,w)) hInitial
    rw [D.tracking t ht (theta,w) (D.core_in_source hp)] at hh
    simpa only [Dov.chart_map] using hh
  refine ⟨{
    coordinate := D
    sigma := D.sigma
    sigma_pos := D.sigma_pos
    sigma_lt_child := D.sigma_lt
    sigma_le_coordinate := le_rfl
    H := A.H
    joint_forward := A.joint_forward
    joint_inverse := A.joint_inverse
    initial := A.initial
    support := Dov.chart '' D.support
    support_compact := A.support_compact
    support_in_U := A.support_in_U
    outside_support := ?_
    chart_conjugation := hConj
    fixed_capcircle := hFixed
    inverse_fixed_capcircle := ?_
    tracking := hTrack
    terminal := ?_
  }, rfl, rfl⟩
  · intro t
    exact ⟨fun x hx => (A.outside_support t x hx).1,
      fun x hx => (A.outside_support t x hx).2⟩
  · intro t theta htheta
    have hh := (A.H t).symm_apply_apply (cap theta)
    rw [hFixed t theta htheta] at hh
    exact hh
  · intro theta htheta w hw
    have hp : (theta,w)∈sphere (0:ℂ) 1 ×ˢ closedBall (0:ℂ) D.sigma :=
      ⟨htheta,hw⟩
    have hh := hTrack 1 ⟨zero_le_one,le_rfl⟩ theta htheta w hw
    rw [annular_terminal] at hh
    exact hh.trans (Dov.physical (theta,w) (D.source_old (D.core_in_source hp)))


/-- Exact raw original consumer: the successful coordinate isotopy is supplied
internally, and the final Main supplies the proved general extension. -/
theorem sameGSupportedAmbientCollar_of_extension
    (hExtension : compactChartAmbientExtensionTarget) :
    sameGSupportedAmbientCollarTarget := by
  intro X _ _ _ _ cap g C P G hfree c β a S R U Dov
  obtain ⟨D⟩ := actual_supported_coordinate Dov
  obtain ⟨B,_hCoordinate,_hSupport⟩ :=
    sameGSupportedAmbientCollar_of_coordinate_of_extension hExtension hfree Dov D
  exact ⟨B⟩

end Poincare4D.ActualSameGSupportedAmbientCollar
#print axioms Poincare4D.ActualSameGSupportedAmbientCollar.sameGSupportedAmbientCollar_of_extension
