import PrescribedQuotientRealization
import Mathlib.Topology.Constructions
import LocalDiffeomorphRoom

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedOpenQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualPrescribedGlobalCollisionNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedQuotientNextSpec ActualPrescribedGlobalCollisions ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

/-- The unchanged raw prescribed open quotient target, with no quotient success input. -/
theorem sameHPrescribedOpenQuotientTarget_holds : sameHPrescribedOpenQuotientTarget := by
  intro X _ _ _ _ d hd S hS hi O u hu Tn P hcenters
  obtain ⟨δ,ρ,hδ,hρ,hρr,hsource,J,Ω₀,hΩ₀,hSΩ₀,hΩ₀T,r₀,hr₀,hr₀ρ,hclass₀⟩ :=
    sameHPrescribedGlobalCollisionTarget_holds X d hd S hS hi O u hu Tn P hcenters
  obtain ⟨Ω,hΩ,hSΩ,hΩsub,r,hr,hrr₀,hsub,hlocal⟩ :=
    product_local_diffeomorph_room Tn hi hS Ω₀ hΩ₀ hSΩ₀ r₀ hr₀
  have hΩT : Ω⊆Tn.omega := hΩsub.trans hΩ₀T
  have hclass : ∀ p∈OpenParameters Ω r,∀ q∈OpenParameters Ω r,
      Tn.H p=Tn.H q ↔ p=q ∨ prescribedPlumbingStep Tn P J p q ∨ prescribedPlumbingStep Tn P J q p :=
    fun p hp q hq=>hclass₀ p (hsub hp) q (hsub hq)
  have hkernel := nonlinear_kernel Tn J Ω r hclass
  obtain ⟨hopen,E,hforward,hinverse⟩ := actual_open_quotient_realization Tn J Ω hΩ r hlocal hkernel
  refine ⟨δ,ρ,hδ,hρ,hρr,hsource,J,Ω,hΩ,hSΩ,hΩT,r,hr,hrr₀.trans hr₀ρ,
    hlocal,hkernel,hopen,?_,E,hforward,hinverse,?_,?_⟩
  · rintro y ⟨z,hz,rfl⟩
    exact ⟨(z,0),⟨hSΩ hz,mem_ball_self hr⟩,Tn.zero z (hΩT (hSΩ hz))⟩
  · intro p hp
    rw [hforward p]
    calc
      Tn.H p.val=Tn.H (p.val.1,0) := congrArg Tn.H (Prod.ext rfl hp)
      _=d p.val.1 := Tn.zero p.val.1 (hΩT p.property.1)
  · exact frontier_quotient_eq_iff Tn J Ω r

end Poincare4D.ActualPrescribedOpenQuotient
#print axioms Poincare4D.ActualPrescribedOpenQuotient.sameHPrescribedOpenQuotientTarget_holds
