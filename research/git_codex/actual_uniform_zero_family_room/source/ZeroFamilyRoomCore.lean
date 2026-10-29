import ZeroFamilyJetCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUniformZeroFamilyRoom
open Set Function Filter Metric Topology
open scoped ContDiff
open ActualEmbeddedNormalNeighborhood

/-- Actual compact time/core separation, invertible native slice derivatives
and caller-open control yield one WHOLE-product family of embeddings. -/
theorem uniformZeroFamilyRoomTarget_holds : uniformZeroFamilyRoomTarget := by
  intro Psi O rho S V hO hr hf htrace hInv hS hSO hV hAV
  let T : Set (ℝ × (ℂ × ℂ)) := univ ×ˢ (O ×ˢ ball (0:ℂ) rho)
  have hT : IsOpen T := isOpen_univ.prod (hO.prod isOpen_ball)
  have hPsi := hf
  have hAug := zero_family_augmented_smooth hf
  let K : Set (ℝ × (ℂ × ℂ)) := Icc (0:ℝ) 1 ×ˢ (S ×ˢ {0})
  have hK : IsCompact K := isCompact_Icc.prod (hS.prod isCompact_singleton)
  have hKT : K⊆T := by
    rintro ⟨t,z,w⟩ ⟨_,hz,hw⟩
    have hw0 : w=0 := mem_singleton_iff.mp hw
    subst w
    exact ⟨mem_univ _,hSO hz,mem_ball_self hr⟩
  have hKLocal : ∀ q∈K,∃ A : Set (ℝ × (ℂ × ℂ)),A∈𝓝 q ∧ InjOn (augmentedZeroFamily Psi) A := by
    rintro ⟨t,z,w⟩ ⟨_,hz,hw⟩
    have hw0 : w=0 := mem_singleton_iff.mp hw
    subst w
    obtain ⟨e,he⟩ := hInv t z (hSO hz)
    have hd := zero_family_augmented_zero_hasFDeriv hO hr hf htrace t (hSO hz) e he
    have hs := hAug.contDiffAt (hT.mem_nhds (show (t,(z,(0:ℂ)))∈T from ⟨mem_univ _,hSO hz,mem_ball_self hr⟩))
    let P := hs.toOpenPartialHomeomorph (augmentedZeroFamily Psi) hd (by simp)
    refine ⟨P.source,P.open_source.mem_nhds (hs.mem_toOpenPartialHomeomorph_source hd (by simp)),?_⟩
    exact P.injOn
  have hKinj : InjOn (augmentedZeroFamily Psi) K := by
    rintro ⟨t,z,w⟩ ⟨_,hz,hw⟩ ⟨u,y,v⟩ ⟨_,hy,hv⟩ heq
    have hw0 : w=0 := mem_singleton_iff.mp hw
    have hv0 : v=0 := mem_singleton_iff.mp hv
    subst w
    subst v
    have ht := congrArg Prod.fst heq
    have hzy := congrArg Prod.snd heq
    change Psi (t,(z,0))=Psi (u,(y,0)) at hzy
    rw [htrace t z (hSO hz),htrace u y (hSO hy)] at hzy
    have hxy : z=y := congrArg Prod.fst hzy
    exact Prod.ext ht (Prod.ext hxy rfl)
  obtain ⟨Ui,hUi,hKUi,hUinj⟩ := compact_injection_room (augmentedZeroFamily Psi) K hK
    (fun q hq => hAug.continuousOn.continuousAt (hT.mem_nhds (hKT hq))) hKLocal hKinj
  let Di := T ∩ (zeroFamilySliceDerivative Psi) ⁻¹' {L | L.IsInvertible}
  have hDi : IsOpen Di := (zero_family_slice_derivative_continuous hO hf).isOpen_inter_preimage
    hT ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let Av := T ∩ (Psi) ⁻¹' V
  have hAv : IsOpen Av := hPsi.continuousOn.isOpen_inter_preimage hT hV
  let Q := ((Ui∩T)∩Di)∩Av
  have hQ : IsOpen Q := ((hUi.inter hT).inter hDi).inter hAv
  have hKQ : K⊆Q := by
    rintro ⟨t,z,w⟩ hq
    have hz := hq.2.1
    have hw0 : w=0 := mem_singleton_iff.mp hq.2.2
    subst w
    have hqt := hKT hq
    have hd : (zeroFamilySliceDerivative Psi (t,(z,0))).IsInvertible := by
      rw [←zero_family_slice_derivative_eq hO hf hqt]
      exact hInv t z (hSO hz)
    refine ⟨⟨⟨hKUi hq,hqt⟩,hqt,?_⟩,hqt,?_⟩
    · exact hd
    · change Psi (t,(z,0))∈V
      rw [htrace t z (hSO hz)]
      exact hAV ⟨z,hz,rfl⟩
  let assoc : (ℝ × ℂ) × ℂ → ℝ × (ℂ × ℂ) := fun p => (p.1.1,(p.1.2,p.2))
  have ha : Continuous assoc := by fun_prop
  have hRect : (Icc (0:ℝ) 1 ×ˢ S) ×ˢ ({0} : Set ℂ)⊆assoc ⁻¹' Q := by
    rintro ⟨⟨t,z⟩,w⟩ ⟨⟨ht,hz⟩,hw⟩
    exact hKQ ⟨ht,hz,hw⟩
  obtain ⟨C,Z,hC,hZ,hIC,h0Z,hCZ⟩ := generalized_tube_lemma (isCompact_Icc.prod hS)
    isCompact_singleton (hQ.preimage ha) hRect
  obtain ⟨J,B,hJ,hB,hIJ,hSB,hJB⟩ := generalized_tube_lemma isCompact_Icc hS hC hIC
  obtain ⟨eps,heps,hBall⟩ := Metric.mem_nhds_iff.mp (hZ.mem_nhds (h0Z (mem_singleton 0)))
  let rad := min eps (rho/2)
  have hrad : 0<rad := lt_min heps (half_pos hr)
  have hradOld : rad<rho := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hroom : ∀ t∈J,∀ p∈B ×ˢ ball (0:ℂ) rad,(t,p)∈Q := by
    intro t ht p hp
    have hb : p.2∈ball (0:ℂ) eps :=
      ball_subset_ball (show rad≤eps from min_le_left _ _) hp.2
    have hh : ((t,p.1),p.2)∈C ×ˢ Z := ⟨hJB ⟨ht,hp.1⟩,hBall hb⟩
    exact hCZ hh
  have hBO : B⊆O := by
    intro z hz
    have h := hroom 0 (hIJ ⟨le_rfl,zero_le_one⟩) (z,0) ⟨hz,mem_ball_self hrad⟩
    exact h.1.1.2.2.1
  have hprod : J ×ˢ (B ×ˢ ball (0:ℂ) rad)⊆T := fun q hq => (hroom q.1 hq.1 q.2 hq.2).1.1.2
  have hinjAug : InjOn (augmentedZeroFamily Psi) (J ×ˢ (B ×ˢ ball (0:ℂ) rad)) :=
    hUinj.mono (fun q hq => (hroom q.1 hq.1 q.2 hq.2).1.1.1)
  have hsliceSmooth : ∀ t∈J,ContDiffOn ℝ ∞ (fun p => Psi (t,p))
      (B ×ˢ ball (0:ℂ) rad) := by
    intro t ht
    exact hPsi.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun p hp => hprod ⟨ht,hp⟩)
  have hsliceInv : ∀ t∈J,∀ p∈B ×ˢ ball (0:ℂ) rad,
      (fderiv ℝ (fun q => Psi (t,q)) p).IsInvertible := by
    intro t ht p hp
    rw [zero_family_slice_derivative_eq hO hf (q := (t,p)) (hprod ⟨ht,hp⟩)]
    exact (hroom t ht p hp).1.2.2
  have hlocal : ∀ t∈J,IsLocalHomeomorphOn (fun p => Psi (t,p))
      (B ×ˢ ball (0:ℂ) rad) := by
    intro t ht p hp
    exact ActualNativeNormalLinearization.smooth_local_homeomorph ((hsliceSmooth t ht).contDiffAt ((hB.prod isOpen_ball).mem_nhds hp))
      (hsliceInv t ht p hp)
  refine ⟨{
    base := B
    base_open := hB
    source_contains := hSB
    base_old := hBO
    radius := rad
    radius_pos := hrad
    radius_lt := hradOld
    time := J
    time_open := hJ
    time_contains := hIJ
    joint_smooth := hPsi.mono hprod
    zero := fun t _ z hz => htrace t z (hBO hz)
    derivative_invertible := hsliceInv
    local_homeomorph := hlocal
    open_embedding := ?_
    augmented_injective := hinjAug
    image_in := fun t ht p hp => (hroom t ht p hp).2.2
  }⟩
  intro t ht
  apply open_embedding_of_local_homeomorph_on _ _ (hB.prod isOpen_ball) (hlocal t ht)
  intro p hp q hq heq
  have hab : augmentedZeroFamily Psi (t,p)=augmentedZeroFamily Psi (t,q) :=
    Prod.ext rfl heq
  have hpair := hinjAug (show (t,p)∈J ×ˢ (B ×ˢ ball (0:ℂ) rad) from ⟨ht,hp⟩)
    (show (t,q)∈J ×ˢ (B ×ˢ ball (0:ℂ) rad) from ⟨ht,hq⟩) hab
  exact congrArg Prod.snd hpair

end Poincare4D.ActualUniformZeroFamilyRoom
#print axioms Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds
