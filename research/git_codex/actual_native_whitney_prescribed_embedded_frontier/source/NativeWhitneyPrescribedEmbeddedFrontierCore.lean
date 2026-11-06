import NativeWhitneyPrescribedEmbeddedFrontierLiteral
import NativeWhitneyAmbientFrameCoordinatesCore
import NativeWhitneyTwistEmbeddedFrontierTubeCore
import NativeWhitneyTwistPrescribedTubeMain
import NativeWhitneyTwistFrontierCollarCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPrescribedEmbeddedFrontier
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyAmbientFrameCoordinates (nativeWhitneyAmbientFrameCoordinatesTarget_holds)
open ActualNativeWhitneyTwistPrescribedTube
  (prescribedTubeMap nativeWhitneyTwistPrescribedTube_fromCorrection)
open ActualNativeWhitneyTwistEmbeddedFrontierTube (nativeWhitneyTwistEmbeddedFrontierTubeTarget_holds)
open ActualNativeWhitneyTwistFrontierCollar (nativeWhitneyTwistFrontierCollarTarget_holds)
open ActualWholeWhitneyBoundarySection (complexLens frontierBase)

theorem nativeWhitneyPrescribedEmbeddedFrontierTarget_holds :
    nativeWhitneyPrescribedEmbeddedFrontierTarget := by
  intro X ι _ _ _ _ S g R E i j D C d J
  obtain ⟨T,F,⟨P⟩⟩ := nativeWhitneyTwistPrescribedTube_fromCorrection C
  obtain ⟨U,V,hU,hJU,_hUc,_hd,_hreg,_hUclosed,hUemb,_hOld,hV,hJV,_hVint,hVsep⟩ :=
    nativeWhitneyTwistFrontierCollarTarget_holds X ι S g R E i j D C
  obtain ⟨W₀,ρ₀,hW₀,hJW₀,_hW₀c,hW₀U,hρ₀,_hρ₀T,hNative,hProtect,hInject,hEmbed,_hSep⟩ :=
    nativeWhitneyTwistEmbeddedFrontierTubeTarget_holds X ι S g R E i j D C T U V
      hU hJU hUemb hV hJV hVsep
  obtain ⟨a,_ha,O,_hO,hLensO,_hNZ,H,hSource,_hTarget,hH,_hHsymm,hExact⟩ :=
    nativeWhitneyAmbientFrameCoordinatesTarget_holds X ι S g R E i j D C F
  let B₀ := closure W₀ ×ˢ closedBall (0 : ℂ) ρ₀
  let Q₀ := W₀ ×ˢ ball (0 : ℂ) ρ₀
  have hQ₀ : IsOpen Q₀ := hW₀.prod isOpen_ball
  have hQ₀B₀ : Q₀ ⊆ B₀ := fun _ h => ⟨subset_closure h.1,ball_subset_closedBall h.2⟩
  have hJcompact : IsCompact J := by
    have hF := isCompact_lens.of_isClosed_subset isClosed_frontier
      isCompact_lens.isClosed.frontier_subset
    rw [show J = planeCoordinates.symm '' frontier lens by
      ext z
      constructor
      · intro hz
        exact ⟨planeCoordinates z,hz,planeCoordinates.symm_apply_apply z⟩
      · rintro ⟨q,hq,rfl⟩
        change planeCoordinates (planeCoordinates.symm q) ∈ frontier lens
        rwa [planeCoordinates.apply_symm_apply]]
    exact hF.image planeCoordinates.symm.continuous
  have hJlens : J ⊆ complexLens := fun _ hz => isCompact_lens.isClosed.frontier_subset hz
  have hH0 (z : ℂ) : H (z,0) = (z,0) := by rw [hH,mul_zero]
  let G := H.source ∩ H ⁻¹' Q₀
  have hG : IsOpen G := H.continuousOn.isOpen_inter_preimage H.open_source hQ₀
  have hJ0 : J ×ˢ ({0} : Set ℂ) ⊆ G := by
    rintro ⟨z,w⟩ hw
    have hw0 : w = 0 := mem_singleton_iff.mp hw.2
    subst w
    refine ⟨?_,?_⟩
    · rw [hSource]
      exact ⟨hLensO (hJlens hw.1),mem_univ _⟩
    · change H (z,0) ∈ Q₀
      rw [hH0]
      exact ⟨hJW₀ hw.1,mem_ball_self hρ₀⟩
  obtain ⟨L,M,hL,hM,hJL,h0M,hLM⟩ := generalized_tube_lemma hJcompact
    (isCompact_singleton : IsCompact ({0} : Set ℂ)) hG hJ0
  obtain ⟨W,hW,hJW,hWL,hWc⟩ := exists_open_between_and_isCompact_closure hJcompact hL hJL
  obtain ⟨r,hr,hrM⟩ := Metric.mem_nhds_iff.mp (hM.mem_nhds (h0M (mem_singleton 0)))
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let B := closure W ×ˢ closedBall (0 : ℂ) ρ
  let Q := W ×ˢ ball (0 : ℂ) ρ
  have hQ : IsOpen Q := hW.prod isOpen_ball
  have hQB : Q ⊆ B := fun _ h => ⟨subset_closure h.1,ball_subset_closedBall h.2⟩
  have hBG : B ⊆ G := fun _ h => hLM ⟨hWL h.1,hrM (closedBall_subset_ball (half_lt_self hr) h.2)⟩
  have hBS : B ⊆ H.source := fun _ h => (hBG h).1
  have hHB (p : ℂ × ℂ) (hp : p ∈ B) : H p ∈ B₀ := hQ₀B₀ (hBG hp).2
  have hWU : closure W ⊆ U := by
    intro z hz
    have hp : (z,(0 : ℂ)) ∈ B := ⟨hz,mem_closedBall_self hρ.le⟩
    have hh := hHB (z,0) hp
    rw [hH0] at hh
    exact hW₀U hh.1
  have hNB : MapsTo H B (T.room ×ˢ ball 0 T.radius) := fun p hp => hNative (hHB p hp)
  have hPV : (T.map ∘ H) '' B ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    exact hProtect ⟨H p,hHB p hp,rfl⟩
  have hPI : InjOn (T.map ∘ H) B := by
    intro p hp q hq heq
    exact H.injOn (hBS hp) (hBS hq) (hInject (hHB p hp) (hHB q hq) heq)
  let inclusion : Q → H.source := fun p => ⟨p.val,hBS (hQB p.property)⟩
  have hInc : IsOpenEmbedding inclusion :=
    IsOpenEmbedding.of_comp inclusion H.open_source.isOpenEmbedding_subtypeVal
      hQ.isOpenEmbedding_subtypeVal
  let liftH : Q → Q₀ := fun p => ⟨H p.val,(hBG (hQB p.property)).2⟩
  have hLiftH : IsOpenEmbedding liftH :=
    IsOpenEmbedding.of_comp liftH hQ₀.isOpenEmbedding_subtypeVal
      (H.isOpenEmbedding_restrict.comp hInc)
  have hPEmb : IsOpenEmbedding (fun p : Q => T.map (H p.val)) := hEmbed.comp hLiftH
  have hZero (z : ℂ) (hz : z ∈ closure W) : T.map (H (z,0)) = d z := by
    have h := hNB (show (z,(0 : ℂ)) ∈ B from ⟨hz,mem_closedBall_self hρ.le⟩)
    rw [hH0] at h ⊢
    exact T.zero z h.1
  have hMap (z : complexLens) (w : ℂ) : T.map (H ((z : ℂ),w)) = prescribedTubeMap T F (z,w) :=
    congrArg T.map (hExact (z,w))
  refine ⟨T,F,H,U,V,W,ρ,hU,hV,hW,hJW,hWc,hWU,hρ,hBS,hNB,hPV,hPI,hPEmb,hVsep.mono_left hPV,
    hZero,hMap,?_,?_⟩
  · intro z w
    rw [show (fun a : ℂ => T.map (H ((z : ℂ),a))) = (fun a => prescribedTubeMap T F (z,a))
      from funext (hMap z)]
    exact P.vertical_exact z w
  · intro p
    rw [show (fun a : ℂ => T.map (H (↑(frontierBase p),a))) =
      (fun a => prescribedTubeMap T F (frontierBase p,a)) from funext (hMap (frontierBase p))]
    exact P.frontier_first p

end Poincare4D.ActualNativeWhitneyPrescribedEmbeddedFrontier
#print axioms Poincare4D.ActualNativeWhitneyPrescribedEmbeddedFrontier.nativeWhitneyPrescribedEmbeddedFrontierTarget_holds
