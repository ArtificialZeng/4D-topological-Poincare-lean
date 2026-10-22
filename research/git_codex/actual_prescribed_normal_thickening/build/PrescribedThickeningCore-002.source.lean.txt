import PrescribedThickeningTarget
import ConstructedNormalFamilyConsumer
import SubordinateNativeAtlasCore
import NativeProductJet
import NativeFullRankRoom

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame FiniteNativePatchFamily
open ActualImmersedNormalThickening ActualPrescribedThickeningNextSpec
open ActualSmoothNormalTrivialization

/-- The same map and the supplied first native vector are retained literally. -/
theorem prescribedNativeThickeningTarget_holds : prescribedNativeThickeningTarget := by
  intro X _ _ _ _ d hd K hK _ hr hi u O hO hKO hu hn
  obtain ⟨R,hRO,_hnu,second,hs,hbasis⟩ :=
    actualPrescribedNormalCompletionTarget_holds X d hd K hK hr hi u O hO hKO hu hn
  let v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z) := ![u,second]
  have hv : ∀ j, ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨d z,v j z⟩ : TangentBundle JFour X)) R.omega := by
    intro j
    fin_cases j
    · exact hu.mono hRO
    · exact hs
  let A : SubordinateNativeAtlas d K R.omega := Classical.choice
    (subordinateNativeAtlasTarget_holds X d hd K hK R.omega R.omega.isOpen
      R.contains hr hi)
  obtain ⟨U,hU,hKU,r,hrpos,hfamily,hzero⟩ :=
    constructed_normal_family_smooth d hd K hK v R.omega R.omega.isOpen hv
      A.charts A.weights A.weights_smooth A.weight_support
      A.cutoffs A.cutoffs_smooth A.compactSets A.compactSets_compact
      A.cutoff_support A.charts_contain
  let H : ℂ × ℂ → X := fun p =>
    masterFamily A.charts A.cutoffs d
      (weightedNormalParameters d v A.charts A.weights p) p.1
  let Ω : Set ℂ := U ∩ A.room
  have hΩ : IsOpen Ω := hU.inter A.room_open
  have hKΩ : K ⊆ Ω := fun z hz => ⟨hKU hz,A.contains hz⟩
  have hΩR : Ω ⊆ R.omega := fun _ hz => A.room_subset hz.2
  have hH : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0 : ℂ) r) :=
    hfamily.mono (prod_mono inter_subset_left subset_rfl)
  have hjet : ∀ z ∈ Ω, ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
      mfderiv (IPlane.prod IPlane) JFour H (z,0)=L.toContinuousLinearMap ∧
      (∀ a : ℂ, L (a,0)=mfderiv IPlane JFour d z a) ∧
      (∀ w : ℂ, L (0,w)=frameColumn (fun j => v j z) w) := by
    intro z hz
    obtain ⟨b,hb0,hb1⟩ := hbasis z (hΩR hz)
    have hb : ∀ j, b j=(Submodule.Quotient.mk (v j z) : DiskNormalQuotient d z) := by
      intro j
      fin_cases j
      · exact hb0
      · exact hb1
    obtain ⟨L,hLh,hLv⟩ := native_normal_block d z (R.injective_derivative z (hΩR hz))
      (fun j => v j z) b hb
    have hc (i : Fin A.n) (hi : A.cutoffs i z≠0) : d z∈(A.charts i).source :=
      A.charts_contain i (A.cutoff_support i (subset_tsupport _ hi))
    have hq (i : Fin A.n) (hi : A.weights i z≠0) : A.cutoffs i z=1 :=
      (A.cutoff_one_near i).self_of_nhdsSet z (subset_tsupport _ hi)
    have hvertical := weighted_master_normal_first_jet d v A.charts A.weights A.cutoffs z hc hq
      (A.weight_sum z hz.2)
    have hdiff : MDifferentiableAt (IPlane.prod IPlane) JFour H (z,0) :=
      (hfamily.contMDiffAt ((hU.prod isOpen_ball).mem_nhds
        ⟨hz.1,mem_ball_self hrpos⟩)).mdifferentiableAt (by simp)
    exact ⟨L,native_product_jet_equiv H d z hdiff hzero
      (frameColumn (fun j => v j z)).toContinuousLinearMap hvertical L hLh hLv,hLh,hLv⟩
  have hformula : ∀ z∈Ω, ∀ a w : ℂ,
      mfderiv (IPlane.prod IPlane) JFour H (z,0) (a,w)=
        mfderiv IPlane JFour d z a+w.re • u z+w.im • second z := by
    intro z hz a w
    obtain ⟨L,hL,hLh,hLv⟩ := hjet z hz
    rw [hL]
    change L (a,w)=_
    have heq : (a,w)=(a,0)+(0,w) := by simp
    rw [heq,map_add,hLh,hLv,frameColumn_re_im]
    change _+(_+_)=_
    exact (add_assoc _ _ _).symm
  have hfull : ∀ z∈K, Injective (mfderiv (IPlane.prod IPlane) JFour H (z,0)) := by
    intro z hz
    obtain ⟨L,hL,_⟩ := hjet z (hKΩ hz)
    rw [hL]
    exact L.injective
  obtain ⟨Ω',hΩ',hKΩ',ρ,hρ,hprod,hrank⟩ :=
    uniform_native_full_rank_room H K Ω hK hΩ hKΩ r hrpos hH hfull
  have hsub : Ω' ⊆ Ω := by
    intro z hz
    exact (hprod (show (z,(0 : ℂ)) ∈ Ω' ×ˢ ball (0 : ℂ) ρ from ⟨hz,mem_ball_self hρ⟩)).1
  refine ⟨{
    omega := Ω', omega_open := hΩ', contains := hKΩ', subset := fun _ hz => hRO (hΩR (hsub hz)),
    second := second, second_smooth := hs.mono (fun _ hz => hΩR (hsub hz)),
    normal_basis := fun z hz => hbasis z (hΩR (hsub hz)),
    radius := ρ, radius_pos := hρ, H := H, smooth := hH.mono hprod,
    zero := fun z _ => hzero z, jet := fun z hz => hformula z (hsub hz),
    first := ?_, rank := hrank }⟩
  intro z hz
  rw [hformula z (hsub hz)]
  simp

end Poincare4D.ActualPrescribedNormalThickening
#print axioms Poincare4D.ActualPrescribedNormalThickening.prescribedNativeThickeningTarget_holds
