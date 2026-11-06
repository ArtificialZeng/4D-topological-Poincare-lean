import NativeWhitneySphereMiddleTubeLiteral

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySphereMiddleTube
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeSpherePunctureChart (actual_native_sphere_puncture)
open ActualOriginalResidualNormalTubes
open ActualImmersedNormalThickening (compact_source_normal_radius)

/-- The puncture provides global plane coordinates without removing any source
point from the final physical incidence statement. -/
theorem nativeWhitneySphereMiddleTubeTarget_holds : nativeWhitneySphereMiddleTubeTarget := by
  intro X _ _ _ _ S Γ δ U hδ _hδ' hS hΓc hΓ hRankS hInterior hU hArcU hClosed
  obtain ⟨e,heSrc,heTgt,heInv,heRank⟩ := actual_native_sphere_puncture (Γ 0)
  let J := Icc δ (1 - δ)
  let d := S ∘ e.symm
  let K := (e ∘ Γ) '' J
  have hInvEmb : IsOpenEmbedding (e.symm : ℂ → CellBoundary 3) :=
    e.symm.toOpenPartialHomeomorph.isOpenEmbedding heTgt
  have hArcSrc : MapsTo Γ J e.source := by
    intro t ht
    rw [heSrc]
    intro hp
    exact (ne_of_gt (hδ.trans_le ht.1)) (hΓ (mem_singleton_iff.mp hp))
  have hRead (t : ℝ) (ht : t ∈ J) : e.symm (e (Γ t)) = Γ t :=
    e.left_inv (hArcSrc ht)
  have hK : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (e.contMDiffOn.continuousOn.comp hΓc.continuousOn hArcSrc)
  have hd : ContMDiff IPlane JFour ∞ d := hS.comp heInv
  have hRankD (z : ℂ) : Injective (mfderiv IPlane JFour d z) := by
    change Injective (mfderiv IPlane JFour (S ∘ e.symm) z)
    rw [mfderiv_comp z (hS.mdifferentiableAt (by simp)) (heInv.mdifferentiableAt (by simp))]
    exact (hRankS (e.symm z)).comp (heRank z)
  have hKU : d '' K ⊆ U := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    have heq : d (e (Γ t)) = S (Γ t) := congrArg S (hRead t ht)
    exact heq.symm ▸ hArcU ⟨t,ht,rfl⟩
  have hUnique (x y : CellBoundary 3) (hx : S x ∈ U) (hEq : S y = S x) : y = x := by
    let x' : S ⁻¹' U := ⟨x,hx⟩
    have hy : S y ∈ U := hEq ▸ hx
    let y' : S ⁻¹' U := ⟨y,hy⟩
    have heq : y' = x' := hClosed.injective (Subtype.ext hEq)
    exact congrArg Subtype.val heq
  have hInj : InjOn d K := by
    intro x hx y hy hEq
    exact hInvEmb.injective (hUnique (e.symm y) (e.symm x) (hKU ⟨y,hy,rfl⟩) hEq)
  refine ⟨e,heSrc,heTgt,heInv,heRank,hd,hK,
    (fun t ht => ⟨hArcSrc ht,hRead t ht,congrArg S (hRead t ht)⟩),hKU,hInj,?_⟩
  obtain ⟨M,hM,hKM⟩ := hK.isBounded.subset_ball_lt (0 : ℝ) (0 : ℂ)
  let B := closedBall (0 : ℂ) M
  let : ContractibleSpace B :=
    (convex_closedBall (0 : ℂ) M).contractibleSpace ⟨0,mem_closedBall_self hM.le⟩
  obtain ⟨F⟩ := full_disk_free_family d hd B (isCompact_closedBall _ _)
    (fun z _ => hRankD z) (fun z _ => hInterior (e.symm z))
  obtain ⟨D⟩ := sameFamilySubcoreTubeTarget_holds X d B F K hK
    (hKM.trans ball_subset_closedBall) hInj U hU hKU
  let W₀ := D.base ∩ ball (0 : ℂ) M
  have hW₀ : IsOpen W₀ := D.base_open.inter isOpen_ball
  have hKW₀ : K ⊆ W₀ := fun z hz => ⟨D.source_contains hz,hKM hz⟩
  have hSheetOpen : IsOpen (e.symm '' W₀) := hInvEmb.isOpenMap _ hW₀
  let Bad := S '' (univ \ (e.symm '' W₀))
  have hBad : IsClosed Bad := ((isCompact_univ.diff hSheetOpen).image hS.continuous).isClosed
  let U' := U \ Bad
  have hU' : IsOpen U' := hU.inter hBad.isOpen_compl
  have hKU' : d '' K ⊆ U' := by
    rintro _ ⟨x,hx,rfl⟩
    have hxU : d x ∈ U := hKU ⟨x,hx,rfl⟩
    refine ⟨hxU,?_⟩
    rintro ⟨y,hy,hEq⟩
    have hyEq : y = e.symm x := hUnique (e.symm x) y hxU hEq
    exact hy.2 ⟨x,hKW₀ hx,hyEq.symm⟩
  let Q := W₀ ×ˢ ball (0 : ℂ) D.radius
  have hQ : IsOpen Q := hW₀.prod isOpen_ball
  have hQD : Q ⊆ D.base ×ˢ ball (0 : ℂ) D.radius := fun _ hp => ⟨hp.1.1,hp.2⟩
  let A := Q ∩ F.H ⁻¹' U'
  have hA : IsOpen A := (D.smooth_on.mono hQD).continuousOn.isOpen_inter_preimage hQ hU'
  have hK0 : ∀ z ∈ K, (z,(0 : ℂ)) ∈ A := by
    intro z hz
    refine ⟨⟨hKW₀ hz,mem_ball_self D.radius_pos⟩,?_⟩
    change F.H (z,0) ∈ U'
    rw [D.zero z (D.source_contains hz)]
    exact hKU' ⟨z,hz,rfl⟩
  obtain ⟨W,hW,hKW,r,hr,hProd⟩ := compact_source_normal_radius K hK A hA hK0
  let ρ := min r (D.radius/2)
  have hρ : 0 < ρ := lt_min hr (half_pos D.radius_pos)
  have hρD : ρ < D.radius := (min_le_right _ _).trans_lt (half_lt_self D.radius_pos)
  have hA' : W ×ˢ ball (0 : ℂ) ρ ⊆ A :=
    fun _ hp => hProd ⟨hp.1,ball_subset_ball (min_le_left _ _) hp.2⟩
  have hWW₀ : W ⊆ W₀ := by
    intro z hz
    exact (hA' (show (z,0) ∈ W ×ˢ ball (0 : ℂ) ρ from ⟨hz,mem_ball_self hρ⟩)).1.1
  have hSub : W ×ˢ ball (0 : ℂ) ρ ⊆ D.base ×ˢ ball (0 : ℂ) D.radius :=
    fun _ hp => hQD (hA' hp).1
  have hIncl : IsOpenEmbedding (Set.inclusion hSub) :=
    IsOpenEmbedding.inclusion hSub ((hW.prod isOpen_ball).preimage continuous_subtype_val)
  have hEmb : IsOpenEmbedding (fun p : W ×ˢ ball (0 : ℂ) ρ => F.H p.val) :=
    D.open_embedding.comp hIncl
  refine ⟨M,F,D,W,ρ,hM,hW,hKW,hWW₀,hρ,hρD,D.smooth_on.mono hSub,hEmb,
    (fun _ hp => (hA' hp).2.1),(fun z hz => D.zero z (hWW₀ hz).1),?_,?_⟩
  · intro t ht
    have hz := hKW ⟨t,ht,rfl⟩
    exact ⟨⟨hz,mem_ball_self hρ⟩,
      (D.zero _ (hWW₀ hz).1).trans (congrArg S (hRead t ht))⟩
  · intro p hp
    constructor
    · rintro ⟨y,hEq⟩
      have hy : y ∈ e.symm '' W₀ := by
        by_contra hn
        exact (hA' hp).2.2 ⟨y,⟨mem_univ y,hn⟩,hEq⟩
      rcases hy with ⟨z,hz,rfl⟩
      have hzp : (z,0) ∈ D.base ×ˢ ball (0 : ℂ) D.radius :=
        ⟨hz.1,mem_ball_self D.radius_pos⟩
      have heq : F.H (z,0) = F.H p := (D.zero z hz.1).trans hEq
      have hpz := D.open_embedding.injective
        (show F.H (⟨(z,0),hzp⟩ : D.base ×ˢ ball (0 : ℂ) D.radius).val =
          F.H (⟨p,hSub hp⟩ : D.base ×ˢ ball (0 : ℂ) D.radius).val from heq)
      exact (congrArg (fun z => z.val.2) hpz).symm
    · intro hz
      refine ⟨e.symm p.1,?_⟩
      exact (D.zero p.1 (hWW₀ hp.1).1).symm.trans (congrArg F.H (Prod.ext rfl hz.symm))

end Poincare4D.ActualNativeWhitneySphereMiddleTube
#print axioms Poincare4D.ActualNativeWhitneySphereMiddleTube.nativeWhitneySphereMiddleTubeTarget_holds
