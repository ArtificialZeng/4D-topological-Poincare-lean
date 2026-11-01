import PrescribedSeedTarget
import NormalThickeningZeroJetCore
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersedNormalThickening FiniteNativePatchFamily
open ActualSmoothNormalTrivialization
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Integrate the literal given B frame using existing actual atlas/master
family/weighted full jet. No frame chooser, topology replacement or IFT input. -/
theorem given_coordinates_zero_jet (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) (B : SmoothNormalCoordinateData d hd S) :
    ∃ Ω : Set ℂ,IsOpen Ω ∧ S⊆Ω ∧ Ω⊆(B.room.omega : Set ℂ) ∧
      ∃ r : ℝ,0<r ∧ ∃ H : ℂ × ℂ → X,
        ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0:ℂ) r) ∧
        (∀ z,H (z,0)=d z) ∧
        ∀ z∈Ω,∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
          (∀ i,b i=(Submodule.Quotient.mk (B.frame i z) : DiskNormalQuotient d z)) ∧
          ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
            mfderiv (IPlane.prod IPlane) JFour H (z,0)=L.toContinuousLinearMap ∧
            (∀ a : ℂ,L (a,0)=mfderiv IPlane JFour d z a) ∧
            (∀ w : ℂ,L (0,w)=frameColumn (fun i=>B.frame i z) w) := by
  let O : Set ℂ := B.room.omega
  have hO : IsOpen O := B.room.omega.isOpen
  have hSO : S⊆O := B.room.contains
  have hv : ∀ i,ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z=>(⟨d z,B.frame i z⟩ : TangentBundle JFour X)) O := B.frame_smooth
  let A : SubordinateNativeAtlas d S O := Classical.choice
    (subordinateNativeAtlasTarget_holds X d hd S hS O hO hSO
      (fun z hz=>B.room.injective_derivative z (hSO hz))
      (fun z hz=>B.room.native_interior z (hSO hz)))
  obtain ⟨U,hU,hSU,r,hr,hfamily,hzero⟩ := constructed_normal_family_smooth d hd S hS B.frame O hO hv
    A.charts A.weights A.weights_smooth A.weight_support A.cutoffs A.cutoffs_smooth
    A.compactSets A.compactSets_compact A.cutoff_support A.charts_contain
  let H : ℂ × ℂ → X := fun p=>
    masterFamily A.charts A.cutoffs d (weightedNormalParameters d B.frame A.charts A.weights p) p.1
  let Ω : Set ℂ := U ∩ A.room
  have hΩO : Ω⊆O := fun _ hz=>A.room_subset hz.2
  refine ⟨Ω,hU.inter A.room_open,(fun z hz=>⟨hSU hz,A.contains hz⟩),hΩO,r,hr,H,
    hfamily.mono (prod_mono inter_subset_left subset_rfl),hzero,?_⟩
  intro z hz
  let b := B.basis ⟨z,hΩO hz⟩
  have hb : ∀ i,b i=(Submodule.Quotient.mk (B.frame i z) : DiskNormalQuotient d z) :=
    B.basis_eq ⟨z,hΩO hz⟩
  obtain ⟨L,hLh,hLv⟩ := native_normal_block d z
    (B.room.injective_derivative z (hΩO hz)) (fun i=>B.frame i z) b hb
  have hc (i : Fin A.n) (hi : A.cutoffs i z≠0) : d z∈(A.charts i).source :=
    A.charts_contain i (A.cutoff_support i (subset_tsupport _ hi))
  have hq (i : Fin A.n) (hi : A.weights i z≠0) : A.cutoffs i z=1 :=
    (A.cutoff_one_near i).self_of_nhdsSet z (subset_tsupport _ hi)
  have hvertical := weighted_master_normal_first_jet d B.frame A.charts A.weights A.cutoffs z hc hq
    (A.weight_sum z hz.2)
  have hdiff : MDifferentiableAt (IPlane.prod IPlane) JFour H (z,0) :=
    (hfamily.contMDiffAt ((hU.prod isOpen_ball).mem_nhds
      ⟨hz.1,mem_ball_self hr⟩)).mdifferentiableAt (by simp)
  exact ⟨b,hb,L,native_product_jet_equiv H d z hdiff hzero
    (frameColumn (fun i=>B.frame i z)).toContinuousLinearMap hvertical L hLh hLv,hLh,hLv⟩
end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
