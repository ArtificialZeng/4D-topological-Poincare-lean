import NativeWhitneyTwistEmbeddedFrontierTubeLiteral
import LocalDiffeomorphRoom

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistEmbeddedFrontierTube
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualEmbeddedNormalNeighborhood
  (compact_injection_room local_diffeomorph_injection_room open_embedding_of_local_homeomorph_on)

/-- The actual corrected zero section is injective on the compact frontier.
The given local diffeomorphism then embeds one closed buffer inside its
original coordinate tube and the chosen physical exterior separator. -/
theorem nativeWhitneyTwistEmbeddedFrontierTubeTarget_holds : nativeWhitneyTwistEmbeddedFrontierTubeTarget := by
  intro X ι _ _ _ _ S g R E i j D C T U V d F hU hFU hEmb hV hFV hSep
  let K := F ×ˢ ({0} : Set ℂ)
  let P := T.room ×ˢ ball (0 : ℂ) T.radius
  have hFc : IsCompact F := by
    rw [show F = planeCoordinates.symm '' frontier lens by
      ext z
      constructor
      · intro hz
        exact ⟨planeCoordinates z,hz,planeCoordinates.symm_apply_apply z⟩
      · rintro ⟨q,hq,rfl⟩
        change planeCoordinates (planeCoordinates.symm q) ∈ frontier lens
        rwa [planeCoordinates.apply_symm_apply]]
    exact (isCompact_lens.of_isClosed_subset isClosed_frontier
      isCompact_lens.isClosed.frontier_subset).image planeCoordinates.symm.continuous
  have hKc : IsCompact K := hFc.prod isCompact_singleton
  have hP : IsOpen P := T.room_open.prod isOpen_ball
  have hFR : F ⊆ T.room := fun _ hz => T.lens_in_room (isCompact_lens.isClosed.frontier_subset hz)
  have hKP : K ⊆ P := by
    rintro ⟨z,w⟩ hp
    have hw : w = 0 := mem_singleton_iff.mp hp.2
    subst w
    exact ⟨hFR hp.1,mem_ball_self T.radius_pos⟩
  have hUInj : InjOn d U := injOn_iff_injective.mpr hEmb.injective
  have hKInj : InjOn T.map K := by
    rintro ⟨z,w⟩ hp ⟨a,b⟩ hq he
    have hw : w = 0 := mem_singleton_iff.mp hp.2
    have hb : b = 0 := mem_singleton_iff.mp hq.2
    subst w
    subst b
    rw [T.zero z (hFR hp.1),T.zero a (hFR hq.1)] at he
    exact Prod.ext (hUInj (hFU hp.1) (hFU hq.1) he) rfl
  obtain ⟨A,hA,hKA,hAInj⟩ := compact_injection_room T.map K hKc
    (fun p hp => T.smooth.continuousOn.continuousAt (hP.mem_nhds (hKP hp)))
    (fun p hp => local_diffeomorph_injection_room T.map p (T.local_diffeomorph ⟨p,hKP hp⟩))
    hKInj
  let G := (A ∩ (U ×ˢ (univ : Set ℂ))) ∩ (P ∩ T.map ⁻¹' V)
  have hG : IsOpen G := (hA.inter (hU.prod isOpen_univ)).inter
    (T.smooth.continuousOn.isOpen_inter_preimage hP hV)
  have hKG : K ⊆ G := by
    rintro ⟨z,w⟩ hp
    refine ⟨⟨hKA hp,⟨hFU hp.1,mem_univ _⟩⟩,hKP hp,?_⟩
    have hw : w = 0 := mem_singleton_iff.mp hp.2
    subst w
    change T.map (z,0) ∈ V
    rw [T.zero z (hFR hp.1)]
    exact hFV ⟨z,hp.1,rfl⟩
  obtain ⟨L,J,hL,hJ,hFL,h0J,hLJ⟩ := generalized_tube_lemma hFc
    (isCompact_singleton : IsCompact ({0} : Set ℂ)) hG hKG
  obtain ⟨W,hW,hFW,hWL,hWc⟩ := exists_open_between_and_isCompact_closure hFc hL hFL
  obtain ⟨ε,hε,hεJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (h0J (mem_singleton 0)))
  let ρ := min (ε / 2) (T.radius / 2)
  have hρ : 0 < ρ := lt_min (half_pos hε) (half_pos T.radius_pos)
  have hρε : ρ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hρT : ρ < T.radius := (min_le_right _ _).trans_lt (half_lt_self T.radius_pos)
  let B := closure W ×ˢ closedBall (0 : ℂ) ρ
  have hBG : B ⊆ G := fun _ hp => hLJ ⟨hWL hp.1,hεJ (closedBall_subset_ball hρε hp.2)⟩
  have hBP : B ⊆ P := fun _ hp => (hBG hp).2.1
  have hWU : closure W ⊆ U := by
    intro z hz
    have hp : (z,(0 : ℂ)) ∈ B := ⟨hz,mem_closedBall_self hρ.le⟩
    exact (hBG hp).1.2.1
  have hBV : T.map '' B ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hBG hp).2.2
  have hBInj : InjOn T.map B := hAInj.mono (fun _ hp => (hBG hp).1.1)
  let Q := W ×ˢ ball (0 : ℂ) ρ
  have hQB : Q ⊆ B := fun _ hp => ⟨subset_closure hp.1,ball_subset_closedBall hp.2⟩
  have hQLoc : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ T.map Q := fun p =>
    T.local_diffeomorph ⟨p.val,hBP (hQB p.property)⟩
  have hQEmb : IsOpenEmbedding (fun p : Q => T.map p.val) :=
    open_embedding_of_local_homeomorph_on T.map Q (hW.prod isOpen_ball)
      hQLoc.isLocalHomeomorphOn (hBInj.mono hQB)
  exact ⟨W,ρ,hW,hFW,hWc,hWU,hρ,hρT,hBP,hBV,hBInj,hQEmb,hSep.mono_left hBV⟩

end Poincare4D.ActualNativeWhitneyTwistEmbeddedFrontierTube
