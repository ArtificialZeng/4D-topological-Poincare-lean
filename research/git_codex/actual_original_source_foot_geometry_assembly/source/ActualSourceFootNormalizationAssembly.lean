import SourceFootGeometryCore
import SourceFootOutsideCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualPlumbingCutPresentation

/-- Actual G/ha/kappa source geometry, standard finite target geometry and true
restrictions are all produced internally. Only genuine planar motion remains. -/
theorem actualSourceFootNormalization_of_planar
    (hPlanar : finitePlanarClosedDiskTarget) : actualSourceFootNormalizationTarget := by
  intro X _ _ _ _ cap P G a ha n κ
  let _ : Fintype P.representatives := Fintype.ofEquiv (Fin n) κ.symm
  let e : Label P ≃ FiniteKinkPorts.Label n := κ.prodCongr (Equiv.refl Bool)
  have htInside : ∀ l : Label P,
      closedBall (FiniteKinkPorts.center (e l)) GlobalSelfPlumbing.portRadius ⊆
        ball (0:ℂ) (FiniteKinkPorts.outerRadius n) :=
    fun l => targetClosedFoot_inside n (e l)
  have htDisjoint : Pairwise (fun l k : Label P =>
      Disjoint (closedBall (FiniteKinkPorts.center (e l)) GlobalSelfPlumbing.portRadius)
        (closedBall (FiniteKinkPorts.center (e k)) GlobalSelfPlumbing.portRadius)) := by
    intro l k hlk
    exact targetClosedFeet_disjoint n (fun hh => hlk (e.injective hh))
  obtain ⟨h,hext,hfoot⟩ := hPlanar (Label P) center (fun l => FiniteKinkPorts.center (e l))
    1 (FiniteKinkPorts.outerRadius n) a GlobalSelfPlumbing.portRadius
    (by norm_num) (FiniteKinkPorts.outerRadius_pos n) ha.positive
    (by norm_num [GlobalSelfPlumbing.portRadius])
    (actualClosedFoot_inside G ha) htInside (actualClosedFeet_disjoint G ha) htDisjoint
  refine ⟨sourceFootNormalizationOfGlobalMap G a ha n κ h ?_ ?_⟩
  · intro z hz
    simpa only [div_one] using hext z hz
  · intro l u hu
    exact hfoot l u hu

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalization_of_planar
