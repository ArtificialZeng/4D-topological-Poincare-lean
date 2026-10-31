import MarkedGaugeAmbientTarget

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

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Literal fixed marked translation followed by SAME c, forgetting only its
smooth decoration. No chart is chosen from a successful extension input. -/
def gammaChart (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) :
    OpenPartialHomeomorph (ℂ × ℂ) X :=
  ((markedBoundaryShift β).toPartialDiffeomorph.trans c).toOpenPartialHomeomorph

theorem gammaChart_apply (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (β : ℂ) (p : ℂ × ℂ) : gammaChart c β p=markedBoundaryPhysical c β p := by
  change c (markedBoundaryShift β p)=markedBoundaryPhysical c β p
  rw [markedBoundaryShift_eq]
  rfl

variable [T2Space X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

theorem oldMarkedDomain_in_gamma_source : oldMarkedDomain Dov⊆(gammaChart c β).source := by
  intro p hp
  change p∈(univ : Set (ℂ × ℂ)) ∧ markedBoundaryShift β p∈c.source
  refine ⟨mem_univ _,?_⟩
  rw [markedBoundaryShift_eq]
  exact Dov.placed.placed.child.source_valid hp

theorem gamma_image_in_marked {K : Set (ℂ × ℂ)} (hK : K⊆oldMarkedDomain Dov) :
    gammaChart c β '' K⊆protectedPhysical Dov := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,hK hp,(gammaChart_apply c β p).symm⟩

theorem gamma_image_in_U {K : Set (ℂ × ℂ)} (hK : K⊆oldMarkedDomain Dov) :
    gammaChart c β '' K⊆U := by
  rintro _ ⟨p,hp,rfl⟩
  rw [gammaChart_apply]
  exact Dov.placed.product_in_open (hK hp)

theorem gamma_image_no_g {K : Set (ℂ × ℂ)} (hK : K⊆oldMarkedDomain Dov) :
    Disjoint (gammaChart c β '' K) (g '' C) := by
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ hg
  have hgp : markedBoundaryPhysical c β p∈g '' C := by
    simpa only [gammaChart_apply] using hg
  exact Dov.placed.placed.whole_product_clear p (hK hp) (Or.inr hgp)

/-- WHOLE original cap recognition in literal Gamma coordinates. This does
not use the old G-chart source or its unrelated cap_in_physical conclusion. -/
theorem gamma_cap_zero (p : ℂ × ℂ) (hp : p∈oldMarkedDomain Dov)
    (x : ℂ) (hx : x∈disk) (heq : gammaChart c β p=cap x) : p=(x,0) := by
  have hGamma : markedBoundaryPhysical c β p=cap x :=
    (gammaChart_apply c β p).symm.trans heq
  have hparam := (Dov.placed.placed.whole_cap_recognition p hp x hx).mp hGamma
  exact Prod.ext hparam.2 hparam.1

theorem gamma_cap_fixed (D : MarkedCoordinateRadialGauge Dov)
    (A : CompactChartTopData (gammaChart c β) D.Phi D.support)
    (t : ℝ) (x : ℂ) (hx : x∈disk) :
    A.H t (cap x)=cap x ∧ (A.H t).symm (cap x)=cap x := by
  by_cases hs : cap x∈gammaChart c β '' D.support
  · obtain ⟨p,hp,hpx⟩ := hs
    have hdom := D.support_in_marked hp
    have hpzero := gamma_cap_zero Dov p hdom x hx hpx
    have hsrc := oldMarkedDomain_in_gamma_source Dov hdom
    have hfixed : D.Phi t p=p := by
      rw [hpzero]
      exact D.fixed_zero t x
    have hf := A.fixed_coordinate t p hsrc hfixed
    have hi := A.inverse_fixed_coordinate t p hsrc hfixed
    rw [hpx] at hf hi
    exact ⟨hf,hi⟩
  · exact A.outside_support t (cap x) hs

theorem gamma_g_fixed (D : MarkedCoordinateRadialGauge Dov)
    (A : CompactChartTopData (gammaChart c β) D.Phi D.support)
    (t : ℝ) (y : ℂ) (hy : y∈C) :
    A.H t (g y)=g y ∧ (A.H t).symm (g y)=g y := by
  apply A.outside_support
  intro hs
  exact disjoint_left.mp (gamma_image_no_g Dov D.support_in_marked) hs ⟨y,hy,rfl⟩

end Poincare4D.ActualMarkedRadialGaugeAmbient
#print axioms Poincare4D.ActualMarkedRadialGaugeAmbient.gamma_cap_fixed
#print axioms Poincare4D.ActualMarkedRadialGaugeAmbient.gamma_g_fixed
