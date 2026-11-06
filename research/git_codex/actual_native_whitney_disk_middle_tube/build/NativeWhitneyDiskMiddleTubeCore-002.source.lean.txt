import NativeWhitneyDiskMiddleTubeLiteral

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualNativeWhitneyDiskMiddleTube
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalResidualNormalTubes
open ActualImmersedNormalThickening (compact_source_normal_radius)

theorem nativeWhitneyDiskMiddleTubeTarget_holds : nativeWhitneyDiskMiddleTubeTarget := by
  intro X _ _ _ _ g Δ R δ V hR _hδ _hδ' hg hΔ hRank hInterior K hKInside hV hKV hClosed
  let B := closedBall (0:ℂ) R
  have hK : IsCompact K := isCompact_Icc.image hΔ
  have hKB : K ⊆ B := hKInside.trans ball_subset_closedBall
  have sameFiber : ∀ x ∈ B, ∀ y ∈ B, g x ∈ V → g y = g x → y = x := by
    intro x hx y hy hVx hEq
    have hVy : g y ∈ V := hEq ▸ hVx
    let x' : (fun z : B => g z.val) ⁻¹' V := ⟨⟨x,hx⟩,hVx⟩
    let y' : (fun z : B => g z.val) ⁻¹' V := ⟨⟨y,hy⟩,hVy⟩
    have hxy : y' = x' := hClosed.injective (Subtype.ext hEq)
    exact congrArg (fun z => z.val.val) hxy
  have hGInj : InjOn g K := by
    intro x hx y hy hEq
    exact sameFiber y (hKB hy) x (hKB hx) (hKV ⟨y,hy,rfl⟩) hEq
  let : ContractibleSpace B :=
    (convex_closedBall (0:ℂ) R).contractibleSpace ⟨0,mem_closedBall_self hR.le⟩
  obtain ⟨F⟩ := full_disk_free_family g hg B (isCompact_closedBall _ _) hRank hInterior
  obtain ⟨D⟩ := sameFamilySubcoreTubeTarget_holds X g B F K hK hKB hGInj V hV hKV
  let W₀ := D.base ∩ ball (0:ℂ) R
  have hW₀ : IsOpen W₀ := D.base_open.inter isOpen_ball
  have hKW₀ : K ⊆ W₀ := fun z hz => ⟨D.source_contains hz,hKInside hz⟩
  let Bad := g '' (B \ W₀)
  have hBad : IsClosed Bad :=
    ((isCompact_closedBall (0:ℂ) R).diff hW₀).image hg.continuous |>.isClosed
  let V' := V \ Bad
  have hV' : IsOpen V' := hV.inter hBad.isOpen_compl
  have hKV' : g '' K ⊆ V' := by
    rintro _ ⟨x,hx,rfl⟩
    have hxV := hKV ⟨x,hx,rfl⟩
    refine ⟨hxV,?_⟩
    rintro ⟨y,hy,hEq⟩
    exact hy.2 (sameFiber x (hKB hx) y hy.1 hxV hEq ▸ hKW₀ hx)
  let Q := W₀ ×ˢ ball (0:ℂ) D.radius
  have hQ : IsOpen Q := hW₀.prod isOpen_ball
  have hQD : Q ⊆ D.base ×ˢ ball (0:ℂ) D.radius :=
    fun _ hp => ⟨hp.1.1,hp.2⟩
  let A := Q ∩ F.H ⁻¹' V'
  have hA : IsOpen A := (D.smooth_on.mono hQD).continuousOn.isOpen_inter_preimage hQ hV'
  have hK0 : ∀ z ∈ K, (z,(0:ℂ)) ∈ A := by
    intro z hz
    refine ⟨⟨hKW₀ hz,mem_ball_self D.radius_pos⟩,?_⟩
    change F.H (z,0) ∈ V'
    rw [D.zero z (D.source_contains hz)]
    exact hKV' ⟨z,hz,rfl⟩
  obtain ⟨W,hW,hKW,r,hr,hProd⟩ := compact_source_normal_radius K hK A hA hK0
  let ρ := min r (D.radius/2)
  have hρ : 0 < ρ := lt_min hr (half_pos D.radius_pos)
  have hρD : ρ < D.radius := (min_le_right _ _).trans_lt (half_lt_self D.radius_pos)
  have hA' : W ×ˢ ball (0:ℂ) ρ ⊆ A :=
    fun _ hp => hProd ⟨hp.1,ball_subset_ball (min_le_left _ _) hp.2⟩
  have hWW₀ : W ⊆ W₀ := by
    intro z hz
    exact (hA' (show (z,0) ∈ W ×ˢ ball (0:ℂ) ρ from ⟨hz,mem_ball_self hρ⟩)).1.1
  have hsub : W ×ˢ ball (0:ℂ) ρ ⊆ D.base ×ˢ ball (0:ℂ) D.radius :=
    fun _ hp => hQD (hA' hp).1
  have hIncl : IsOpenEmbedding (Set.inclusion hsub) :=
    IsOpenEmbedding.inclusion hsub ((hW.prod isOpen_ball).preimage continuous_subtype_val)
  have hEmb : IsOpenEmbedding (fun p : W ×ˢ ball (0:ℂ) ρ => F.H p.val) :=
    D.open_embedding.comp hIncl
  refine ⟨F,D,W,ρ,hW,hKW,hWW₀,hρ,hρD,D.smooth_on.mono hsub,hEmb,
    fun _ hp => (hA' hp).2.1,fun z hz => D.zero z (hWW₀ hz).1,?_,?_⟩
  · intro t ht
    have hz := hKW ⟨t,ht,rfl⟩
    exact ⟨⟨hz,mem_ball_self hρ⟩,D.zero _ (hWW₀ hz).1⟩
  · intro p hp
    constructor
    · rintro ⟨y,hy,hEq⟩
      have hyW₀ : y ∈ W₀ := by
        by_contra hn
        exact (hA' hp).2.2 ⟨y,⟨hy,hn⟩,hEq⟩
      have hyp : (y,0) ∈ D.base ×ˢ ball (0:ℂ) D.radius :=
        ⟨hyW₀.1,mem_ball_self D.radius_pos⟩
      have heq : F.H (y,0) = F.H p := (D.zero y hyW₀.1).trans hEq
      have hpy := D.open_embedding.injective
        (show F.H (⟨(y,0),hyp⟩ : D.base ×ˢ ball (0:ℂ) D.radius).val =
          F.H (⟨p,hsub hp⟩ : D.base ×ˢ ball (0:ℂ) D.radius).val from heq)
      exact (congrArg (fun z => z.val.2) hpy).symm
    · intro hz
      have hp₀ := hWW₀ hp.1
      refine ⟨p.1,ball_subset_closedBall hp₀.2,?_⟩
      rw [←D.zero p.1 hp₀.1]
      exact congrArg F.H (Prod.ext rfl hz.symm)

end Poincare4D.ActualNativeWhitneyDiskMiddleTube
#print axioms Poincare4D.ActualNativeWhitneyDiskMiddleTube.nativeWhitneyDiskMiddleTubeTarget_holds
