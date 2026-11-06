import NativeWhitneyCleanFreeThickeningLiteral
import ActualImmersedNormalThickeningCore
import ContractibleOriginalSource
import ConstructedNormalFamily
import NativeLocalInverse
import CapPairingCompletionCharts
import PrescribedBlock

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyCleanFreeThickening
open WholeWhitneyCollar ActualCollarImmersionBridge ManifoldRelativeImmersion
open ActualImmersedNormalThickening ActualGlobalNormalFrame ActualEmbeddedNormalNeighborhood
open ActualPrescribedFramedNeighborhood

theorem nativeWhitneyCleanFreeThickeningTarget_holds : nativeWhitneyCleanFreeThickeningTarget := by
  intro X _ _ _ _ χ β C K left right P _hχ hβ hβI hβRank _hK _hKF _hEmbed hC hLeft hRight hFeet
  let S : Set ℂ := planeCoordinates ⁻¹' lens
  let : ContractibleSpace S := contractible_original_source χ
  have hS : IsCompact S := compact_coordinate_preimage isCompact_lens
  obtain ⟨O,hO,hSO,hORank,_,v,hv,r,hr,H,hH,hZero,hJet,hRank⟩ :=
    actualImmersedNormalThickeningTarget_holds X β hβ S hS hβRank (fun z _ => hβI z)
  let T : Set (ℂ × ℂ) := O ×ˢ ball (0 : ℂ) r
  have hT : IsOpen T := hO.prod isOpen_ball
  let Int : Set X := {x | JFour.IsInteriorPoint x}
  have hInt : IsOpen Int := JFour.isOpen_interior (n := ∞) (by simp)
  have hRoom : IsOpen (T ∩ H ⁻¹' Int) := hH.continuousOn.isOpen_inter_preimage hT hInt
  have hSRoom (z : ℂ) (hz : z ∈ S) : (z,0) ∈ T ∩ H ⁻¹' Int := by
    refine ⟨⟨hSO hz,mem_ball_self hr⟩,?_⟩
    change JFour.IsInteriorPoint (H (z,0))
    rw [hZero z (hSO hz)]
    exact hβI z
  obtain ⟨Ω,hΩ,hSΩ,ρ,hρ,hProduct⟩ := compact_source_normal_radius S hS _ hRoom hSRoom
  let Q : Set (ℂ × ℂ) := Ω ×ˢ ball (0 : ℂ) ρ
  have hQT : Q ⊆ T := fun p hp => (hProduct hp).1
  have hΩO (z : ℂ) (hz : z ∈ Ω) : z ∈ O :=
    (hQT (show (z,(0 : ℂ)) ∈ Q from ⟨hz,mem_ball_self hρ⟩)).1
  have hQ : IsOpen Q := hΩ.prod isOpen_ball
  have hHQ : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H Q := hH.mono hQT
  have hHI (p : ℂ × ℂ) (hp : p ∈ Q) : JFour.IsInteriorPoint (H p) := (hProduct hp).2
  have hHRank (p : ℂ × ℂ) (hp : p ∈ Q) :
      Injective (mfderiv (IPlane.prod IPlane) JFour H p) := hRank p (hQT hp)
  have hChart (p : ℂ × ℂ) (hp : p ∈ Q) :
      ∃ A : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
        p ∈ A.source ∧ EqOn H A A.source ∧ A.source ⊆ Q := by
    obtain ⟨L,hL⟩ := four_block_equiv _ (hHRank p hp)
    exact native_local_inverse H Q hQ hHQ p hp (hHI p hp) L hL
  have hLocal : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ H Q := by
    intro p
    obtain ⟨A,hpA,hEq,_⟩ := hChart p p.property
    exact ⟨A,hpA,hEq⟩
  refine ⟨Ω,hΩ,hSΩ,(fun z hz => hORank z (hΩO z hz)),v,(fun i => (hv i).mono hΩO),ρ,hρ,H,
    hHQ,hHI,(fun z hz => hZero z (hΩO z hz)),(fun z hz => hJet z (hΩO z hz)),
    hHRank,hLocal,hChart,?_,?_,?_,?_⟩
  · intro z hz hzΩ
    exact (hZero _ (hΩO _ hzΩ)).trans (hC z hz)
  · intro t
    have ht : planeCoordinates.symm (diam t) ∈ S := by
      change planeCoordinates (planeCoordinates.symm (diam t)) ∈ lens
      rw [planeCoordinates.apply_symm_apply]
      exact (lensDiam t).property
    exact (hZero _ (hSO ht)).trans (hLeft t)
  · intro t
    have ht : planeCoordinates.symm (upper t) ∈ S := by
      change planeCoordinates (planeCoordinates.symm (upper t)) ∈ lens
      rw [planeCoordinates.apply_symm_apply]
      exact (lensUpper t).property
    exact (hZero _ (hSO ht)).trans (hRight t)
  · intro i
    obtain ⟨hi,hj⟩ := hFeet i
    exact ⟨hZero _ (hSO (interior_subset hi)),
      (hZero _ (hSO (interior_subset hj))).trans i.val.property.2.2.2.symm⟩

end Poincare4D.ActualNativeWhitneyCleanFreeThickening
#print axioms Poincare4D.ActualNativeWhitneyCleanFreeThickening.nativeWhitneyCleanFreeThickeningTarget_holds
