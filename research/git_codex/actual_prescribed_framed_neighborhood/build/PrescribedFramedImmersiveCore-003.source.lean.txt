import PrescribedProductJet

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedFramedNeighborhood
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualImmersedNormalThickening ActualEmbeddedNormalNeighborhood
open ActualSmoothNormalQuotientBundle FiniteNativePatchFamily

/-- A general compact core and the actual GIVEN smooth frame produce one
jointly native smooth family, with precisely its prescribed jet on an open room. -/
theorem prescribedFramedImmersiveTarget_holds : prescribedFramedImmersiveTarget := by
  intro X _ _ _ _ d hd S O hS hO hSO himm hint v hv hind
  obtain ⟨R⟩ := regularRoom_of_native_rank d hd S himm hint
  let A : SubordinateNativeAtlas d S O := Classical.choice
    (subordinateNativeAtlasTarget_holds X d hd S hS O hO hSO himm hint)
  obtain ⟨U,hU,hSU,r,hr,hfamily,hzero⟩ := rawConstructedNormalFamilyConsumer d hd S hS v O hO hv
    A.charts A.weights A.weights_smooth A.weight_support A.cutoffs A.cutoffs_smooth
    A.compactSets A.compactSets_compact A.cutoff_support A.charts_contain
  let H : ℂ × ℂ → X := fun p =>
    masterFamily A.charts A.cutoffs d (weightedNormalParameters d v A.charts A.weights p) p.1
  let B : Set ℂ := (U ∩ A.room) ∩ R.omega
  have hB : IsOpen B := (hU.inter A.room_open).inter R.omega.isOpen
  have hSB : S ⊆ B := fun z hz => ⟨⟨hSU hz,A.contains hz⟩,R.contains hz⟩
  have hBO : B ⊆ O := fun _ hz => A.room_subset hz.1.2
  have hBH : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (B ×ˢ ball (0 : ℂ) r) :=
    hfamily.mono (prod_mono (fun _ hz => hz.1.1) subset_rfl)
  have hjet (z : ℂ) (hz : z ∈ B) :
      mfderiv (IPlane.prod IPlane) JFour H (z,0) =
        (mfderiv IPlane JFour d z).coprod (frameColumn (fun j => v j z)).toContinuousLinearMap := by
    have hc (i : Fin A.n) (hi : A.cutoffs i z ≠ 0) : d z ∈ (A.charts i).source :=
      A.charts_contain i (A.cutoff_support i (subset_tsupport _ hi))
    have hq (i : Fin A.n) (hi : A.weights i z ≠ 0) : A.cutoffs i z = 1 :=
      (A.cutoff_one_near i).self_of_nhdsSet z (subset_tsupport _ hi)
    have hvertical := weighted_master_normal_first_jet d v A.charts A.weights A.cutoffs z hc hq
      (A.weight_sum z hz.1.2)
    have hdiff : MDifferentiableAt (IPlane.prod IPlane) JFour H (z,0) :=
      (hBH.contMDiffAt ((hB.prod isOpen_ball).mem_nhds
        ⟨hz,mem_ball_self hr⟩)).mdifferentiableAt (by simp)
    exact native_product_first_jet H d z hdiff hzero
      (frameColumn (fun j => v j z)).toContinuousLinearMap hvertical
  have hzero_rank (z : ℂ) (hz : z ∈ S) :
      Injective (mfderiv (IPlane.prod IPlane) JFour H (z,0)) := by
    rw [hjet z (hSB hz)]
    exact prescribed_block_injective (mfderiv IPlane JFour d z) (himm z hz)
      (fun j => v j z) (hind z hz)
  obtain ⟨V,hV,hSV,t,ht,hVroom,hfull⟩ :=
    uniform_native_full_rank_room H S B hS hB hSB r hr hBH hzero_rank
  let D : Set (ℂ × ℂ) := {p | IsLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ H p}
  have hD : IsOpen D := isOpen_local_diffeomorph_room H
  have hSD (z : ℂ) (hz : z ∈ S) : (z,(0 : ℂ)) ∈ D := by
    obtain ⟨L,hL⟩ := four_block_equiv
      (mfderiv (IPlane.prod IPlane) JFour H (z,0)) (hzero_rank z hz)
    have hHp : JFour.IsInteriorPoint (H (z,0)) := by
      rw [show H (z,0) = d z from hzero z]
      exact hint z hz
    obtain ⟨C,hpC,hEq,_hCT⟩ := native_local_inverse H _ (hB.prod isOpen_ball) hBH
      (z,0) ⟨hSB hz,mem_ball_self hr⟩ hHp L hL
    exact ⟨C,hpC,hEq⟩
  obtain ⟨Ω,hΩ,hSΩ,ρ,hρ,hprod⟩ := compact_source_normal_radius S hS
    ((V ×ˢ ball (0 : ℂ) t) ∩ D) ((hV.prod isOpen_ball).inter hD)
    (fun z hz => ⟨⟨hSV hz,mem_ball_self ht⟩,hSD z hz⟩)
  have hroom : Ω ×ˢ ball (0 : ℂ) ρ ⊆ B ×ˢ ball (0 : ℂ) r :=
    fun _ hp => hVroom (hprod hp).1
  have hΩB : Ω ⊆ B := by
    intro z hz
    exact (hroom (show (z,(0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ from
      ⟨hz,mem_ball_self hρ⟩)).1
  have hfullrank : ∀ p ∈ Ω ×ˢ ball (0 : ℂ) ρ,
      Injective (mfderiv (IPlane.prod IPlane) JFour H p) :=
    fun p hp => hfull p (hprod hp).1
  refine ⟨Ω,hΩ,hSΩ,(fun _ hz => hBO (hΩB hz)),
    (fun z hz => R.injective_derivative z (hΩB hz).2),
    (fun z hz => R.native_interior z (hΩB hz).2),ρ,hρ,H,hBH.mono hroom,
    (fun z _ => hzero z),?_,hfullrank,(fun p => (hprod p.property).2)⟩
  intro z hz
  let F : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv IPlane JFour d z).coprod (frameColumn (fun j => v j z)).toContinuousLinearMap
  have hF : Injective F := by
    have hi := hfullrank (z,0) ⟨hz,mem_ball_self hρ⟩
    rw [hjet z (hΩB hz)] at hi
    exact hi
  obtain ⟨L,hL⟩ := four_block_equiv F hF
  refine ⟨L,(hjet z (hΩB hz)).trans hL,?_,?_⟩
  · intro a
    have he := congrArg (fun A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A (a,0)) hL
    apply he.symm.trans
    change (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d z) a +
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        (frameColumn (fun j => v j z)).toContinuousLinearMap) 0 = _
    rw [map_zero,add_zero]
    rfl
  · intro w
    have he := congrArg (fun A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A (0,w)) hL
    apply he.symm.trans
    change (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d z) 0 +
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        (frameColumn (fun j => v j z)).toContinuousLinearMap) w = _
    rw [map_zero,zero_add]
    exact frameColumn_re_im (fun j => v j z) w

end Poincare4D.ActualPrescribedFramedNeighborhood
