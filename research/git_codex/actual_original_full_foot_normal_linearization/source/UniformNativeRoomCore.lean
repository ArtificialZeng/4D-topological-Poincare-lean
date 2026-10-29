import NativeAugmentedJetCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff
open ActualEmbeddedNormalNeighborhood

lemma smooth_local_homeomorph {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    {f : E → F} {x : E} (hs : ContDiffAt ℝ ∞ f x) (hi : (fderiv ℝ f x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph E F,x∈e.source ∧ f=e := by
  obtain ⟨e,he⟩ := hi
  have hd : HasFDerivAt f e.toContinuousLinearMap x := by
    rw [he]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hs.toOpenPartialHomeomorph f hd (by simp),hs.mem_toOpenPartialHomeomorph_source hd (by simp),rfl⟩

/-- Actual compact time/core separation, invertible native slice derivatives
and caller-open control yield one WHOLE-product family of embeddings. -/
theorem uniformNativeLinearizationTarget_holds : uniformNativeLinearizationTarget := by
  intro Phi center O rho S V hO hr hf htrace hInv hS hSO hV hAV
  let T : Set (ℝ × (ℂ × ℂ)) := univ ×ˢ (O ×ˢ ball (0:ℂ) rho)
  have hT : IsOpen T := isOpen_univ.prod (hO.prod isOpen_ball)
  have hPsi := native_interpolation_joint_smooth (center := center) hO hr hf
  have hAug := augmented_joint_smooth (center := center) hO hr hf
  let K : Set (ℝ × (ℂ × ℂ)) := Icc (0:ℝ) 1 ×ˢ (S ×ˢ {0})
  have hK : IsCompact K := isCompact_Icc.prod (hS.prod isCompact_singleton)
  have hKT : K⊆T := by
    rintro ⟨t,z,w⟩ ⟨_,hz,hw⟩
    have hw0 : w=0 := mem_singleton_iff.mp hw
    subst w
    exact ⟨mem_univ _,hSO hz,mem_ball_self hr⟩
  have hKLocal : ∀ q∈K,∃ A : Set (ℝ × (ℂ × ℂ)),A∈𝓝 q ∧ InjOn (augmentedInterpolation Phi center) A := by
    rintro ⟨t,z,w⟩ ⟨_,hz,hw⟩
    have hw0 : w=0 := mem_singleton_iff.mp hw
    subst w
    obtain ⟨e,he⟩ := hInv z (hSO hz)
    have hd := augmented_zero_hasFDeriv hO hr hf htrace t (hSO hz) e he
    have hs := hAug.contDiffAt (hT.mem_nhds (show (t,(z,(0:ℂ)))∈T from ⟨mem_univ _,hSO hz,mem_ball_self hr⟩))
    let P := hs.toOpenPartialHomeomorph (augmentedInterpolation Phi center) hd (by simp)
    refine ⟨P.source,P.open_source.mem_nhds (hs.mem_toOpenPartialHomeomorph_source hd (by simp)),?_⟩
    exact P.injOn
  have hKinj : InjOn (augmentedInterpolation Phi center) K := by
    rintro ⟨t,z,w⟩ ⟨_,hz,hw⟩ ⟨u,y,v⟩ ⟨_,hy,hv⟩ heq
    have hw0 : w=0 := mem_singleton_iff.mp hw
    have hv0 : v=0 := mem_singleton_iff.mp hv
    subst w
    subst v
    have ht := congrArg Prod.fst heq
    have hzy := congrArg Prod.snd heq
    change nativeInterpolation Phi center (t,(z,0))=nativeInterpolation Phi center (u,(y,0)) at hzy
    rw [native_interpolation_zero htrace t (hSO hz),native_interpolation_zero htrace u (hSO hy)] at hzy
    have hxy : z=y := by
      have h := congrArg (fun w : ℂ => w+center) (congrArg Prod.fst hzy)
      change (z-center)+center=(y-center)+center at h
      simpa only [sub_add_cancel] using h
    exact Prod.ext ht (Prod.ext hxy rfl)
  obtain ⟨Ui,hUi,hKUi,hUinj⟩ := compact_injection_room (augmentedInterpolation Phi center) K hK
    (fun q hq => hAug.continuousOn.continuousAt (hT.mem_nhds (hKT hq))) hKLocal hKinj
  let Di := T ∩ (nativeSliceDerivative Phi center) ⁻¹' {L | L.IsInvertible}
  have hDi : IsOpen Di := (native_slice_derivative_continuous (center := center) hO hr hf).isOpen_inter_preimage
    hT ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let Av := T ∩ (nativeInterpolation Phi center) ⁻¹' V
  have hAv : IsOpen Av := hPsi.continuousOn.isOpen_inter_preimage hT hV
  let Q := ((Ui∩T)∩Di)∩Av
  have hQ : IsOpen Q := ((hUi.inter hT).inter hDi).inter hAv
  have hKQ : K⊆Q := by
    rintro ⟨t,z,w⟩ hq
    have hz := hq.2.1
    have hw0 : w=0 := mem_singleton_iff.mp hq.2.2
    subst w
    have hqt := hKT hq
    have hd : nativeSliceDerivative Phi center (t,(z,0))=(fderiv ℝ Phi (z,0)) := by
      rw [←native_slice_derivative_eq hO hr hf hqt,native_interpolation_jet hO hr hf htrace t (hSO hz)]
    refine ⟨⟨⟨hKUi hq,hqt⟩,hqt,?_⟩,hqt,?_⟩
    · change (nativeSliceDerivative Phi center (t,(z,0))).IsInvertible
      rw [hd]
      exact hInv z (hSO hz)
    · change nativeInterpolation Phi center (t,(z,0))∈V
      rw [native_interpolation_zero htrace t (hSO hz)]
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
  have hinjAug : InjOn (augmentedInterpolation Phi center) (J ×ˢ (B ×ˢ ball (0:ℂ) rad)) :=
    hUinj.mono (fun q hq => (hroom q.1 hq.1 q.2 hq.2).1.1.1)
  have hsliceSmooth : ∀ t∈J,ContDiffOn ℝ ∞ (fun p => nativeInterpolation Phi center (t,p))
      (B ×ˢ ball (0:ℂ) rad) := by
    intro t ht
    exact hPsi.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun p hp => hprod ⟨ht,hp⟩)
  have hsliceInv : ∀ t∈J,∀ p∈B ×ˢ ball (0:ℂ) rad,
      (fderiv ℝ (fun q => nativeInterpolation Phi center (t,q)) p).IsInvertible := by
    intro t ht p hp
    rw [native_slice_derivative_eq (center := center) hO hr hf (q := (t,p)) (hprod ⟨ht,hp⟩)]
    exact (hroom t ht p hp).1.2.2
  have hlocal : ∀ t∈J,IsLocalHomeomorphOn (fun p => nativeInterpolation Phi center (t,p))
      (B ×ˢ ball (0:ℂ) rad) := by
    intro t ht p hp
    exact smooth_local_homeomorph ((hsliceSmooth t ht).contDiffAt ((hB.prod isOpen_ball).mem_nhds hp))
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
    zero := fun t _ z hz => native_interpolation_zero htrace t (hBO hz)
    complete_jet := fun t _ z hz => native_interpolation_jet hO hr hf htrace t (hBO hz)
    derivative_invertible := hsliceInv
    local_homeomorph := hlocal
    open_embedding := ?_
    augmented_injective := hinjAug
    image_in := fun t ht p hp => (hroom t ht p hp).2.2
  }⟩
  intro t ht
  apply open_embedding_of_local_homeomorph_on _ _ (hB.prod isOpen_ball) (hlocal t ht)
  intro p hp q hq heq
  have hab : augmentedInterpolation Phi center (t,p)=augmentedInterpolation Phi center (t,q) :=
    Prod.ext rfl heq
  have hpair := hinjAug (show (t,p)∈J ×ˢ (B ×ˢ ball (0:ℂ) rad) from ⟨ht,hp⟩)
    (show (t,q)∈J ×ˢ (B ×ˢ ball (0:ℂ) rad) from ⟨ht,hq⟩) hab
  exact congrArg Prod.snd hpair

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.uniformNativeLinearizationTarget_holds
