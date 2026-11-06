import NativeWhitneyFrontierAwayAddedCellsLiteral
import NativeWhitneyPrescribedEmbeddedFrontierCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyFrontierAwayAddedCells
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPrescribedEmbeddedFrontier (nativeWhitneyPrescribedEmbeddedFrontierTarget_holds)

theorem nativeWhitneyFrontierAwayAddedCellsTarget_holds :
    nativeWhitneyFrontierAwayAddedCellsTarget := by
  intro X ι _ _ _ _ S g R E i j D C d J s h room P K hK hKFrontier
  obtain ⟨T,F,H,U,V,W₀,ρ₀,hU,hV,hW₀,hJW₀,_hWc₀,hWU₀,hρ₀,hSrc₀,hMap₀,hPV₀,
      hInj₀,hEmb₀,hDisk₀,hZero₀,hTube,hVert,hColumn⟩ :=
    nativeWhitneyPrescribedEmbeddedFrontierTarget_holds X ι S g R E i j D C
  let f := T.map ∘ H
  let B₀ := closure W₀ ×ˢ closedBall (0 : ℂ) ρ₀
  let Q₀ := W₀ ×ˢ ball (0 : ℂ) ρ₀
  have hQ₀ : IsOpen Q₀ := hW₀.prod isOpen_ball
  have hF : ContinuousOn f Q₀ := continuousOn_iff_continuous_domRestrict.mpr hEmb₀.continuous
  let A := Q₀ ∩ f ⁻¹' Kᶜ
  have hA : IsOpen A := hF.isOpen_inter_preimage hQ₀ hK.isClosed.isOpen_compl
  have hJC : IsCompact J := planeCoordinates.toHomeomorph.isCompact_preimage.mpr
    (isCompact_lens.of_isClosed_subset isClosed_frontier isCompact_lens.isClosed.frontier_subset)
  have hJFrontier : J = frontier complexLens :=
    planeCoordinates.toHomeomorph.preimage_frontier lens
  have hJ0 : J ×ˢ ({0} : Set ℂ) ⊆ A := by
    rintro ⟨z,w⟩ hz
    have hw : w = 0 := mem_singleton_iff.mp hz.2
    subst w
    have hzW := hJW₀ hz.1
    refine ⟨⟨hzW,mem_ball_self hρ₀⟩,?_⟩
    change T.map (H (z,0)) ∉ K
    rw [hZero₀ z (subset_closure hzW)]
    intro hzK
    exact disjoint_left.mp hKFrontier hzK ⟨z,hJFrontier ▸ hz.1,rfl⟩
  obtain ⟨L,M,hL,hM,hJL,h0M,hLM⟩ := generalized_tube_lemma hJC
    (isCompact_singleton : IsCompact ({0} : Set ℂ)) hA hJ0
  obtain ⟨W,hW,hJW,hWL,hWC⟩ := exists_open_between_and_isCompact_closure hJC hL hJL
  obtain ⟨r,hr,hrM⟩ := Metric.mem_nhds_iff.mp (hM.mem_nhds (h0M (mem_singleton 0)))
  let ρ := min r ρ₀ / 2
  have hmin : 0 < min r ρ₀ := lt_min hr hρ₀
  have hρ : 0 < ρ := half_pos hmin
  have hρr : ρ < r := (half_lt_self hmin).trans_le (min_le_left r ρ₀)
  let B := closure W ×ˢ closedBall (0 : ℂ) ρ
  let Q := W ×ˢ ball (0 : ℂ) ρ
  have hQ : IsOpen Q := hW.prod isOpen_ball
  have hQB : Q ⊆ B := fun _ hp => ⟨subset_closure hp.1,ball_subset_closedBall hp.2⟩
  have hBA : B ⊆ A := fun _ hp =>
    hLM ⟨hWL hp.1,hrM (closedBall_subset_ball hρr hp.2)⟩
  have hBB₀ : B ⊆ B₀ := fun _ hp =>
    ⟨subset_closure (hBA hp).1.1,ball_subset_closedBall (hBA hp).1.2⟩
  have hWc₀ : closure W ⊆ closure W₀ := by
    intro z hz
    have hp : (z,(0 : ℂ)) ∈ B := ⟨hz,mem_closedBall_self hρ.le⟩
    exact (hBB₀ hp).1
  let inclusion : Q → Q₀ := fun p => ⟨p.val,(hBA (hQB p.property)).1⟩
  have hInc : IsOpenEmbedding inclusion :=
    IsOpenEmbedding.of_comp inclusion hQ₀.isOpenEmbedding_subtypeVal hQ.isOpenEmbedding_subtypeVal
  have hEmb : IsOpenEmbedding (fun p : Q => T.map (H p.val)) := hEmb₀.comp hInc
  have hImage : f '' B ⊆ f '' B₀ := image_mono hBB₀
  have hCells : Disjoint (f '' B) K := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨p,hp,rfl⟩ hk
    exact (hBA hp).2 hk
  exact ⟨T,F,H,U,V,W,ρ,hU,hV,hW,hJW,hWC,hWc₀.trans hWU₀,hρ,
    hWC.prod (isCompact_closedBall _ _),hBB₀.trans hSrc₀,
    fun _ hp => hMap₀ (hBB₀ hp),hImage.trans hPV₀,hInj₀.mono hBB₀,hEmb,
    hDisk₀.mono_left hImage,hCells,fun z hz => hZero₀ z (hWc₀ hz),hTube,hVert,hColumn⟩

end Poincare4D.ActualNativeWhitneyFrontierAwayAddedCells
#print axioms Poincare4D.ActualNativeWhitneyFrontierAwayAddedCells.nativeWhitneyFrontierAwayAddedCellsTarget_holds
