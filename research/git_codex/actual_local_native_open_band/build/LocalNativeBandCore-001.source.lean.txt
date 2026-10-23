import LocalNativeBandTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualLocalNativeOpenBand
open CleanArcRealization WhitneyBoundaryRealization ActualNativeOpenBandGluing

/-- Build both genuine bands inside the original chart domains and derive
moving membership from the actual stationary data and full corner germs. -/
theorem localNativeOpenBandTarget_holds : localNativeOpenBandTarget := by
  intro X _ S hS δ M Fm Fs Om0 hOm0 hKm0 hFm O hO hKs hFs hMzero hSzero hMplane
    hpreS hdiam hminus hplus
  let W : Set FourSpace := interior {p | Fm p=Fs p}
  let C := (Om0∩W)∩O
  have hW : IsOpen W := isOpen_interior
  have hC : IsOpen C := (hOm0.inter hW).inter hO
  have hcorner : movingZero∩stationaryZero⊆C := by
    intro p hp
    exact ⟨⟨hKm0 hp.1,mem_interior_iff_mem_nhds.mpr (native_band_germs_from_corners hminus hplus p hp)⟩,hKs hp.2⟩
  have hCeq (p : FourSpace) (hp : p∈C) : Fm p=Fs p :=
    (interior_subset (s:={p : FourSpace | Fm p=Fs p})) hp.1.2
  let A : Set FourSpace := (Om0 ∩ Fm ⁻¹' Sᶜ) ∩ stationaryModelᶜ
  let Om := A∪C
  have hA : IsOpen A := (hFm.isOpen_inter_preimage hOm0 hS.isOpen_compl).inter isClosed_stationaryModel.isOpen_compl
  have hOm : IsOpen Om := hA.union hC
  have hOmSub : Om ⊆ Om0 := by
    intro p hp
    rcases hp with hp|hp
    · exact hp.1.1
    · exact hp.1.1
  have hKm : movingZero⊆Om := by
    rintro p ⟨t,ht,rfl⟩
    by_cases hm : t=-1
    · apply Or.inr
      apply hcorner
      refine ⟨⟨t,ht,rfl⟩,?_⟩
      exact ⟨-1,by norm_num,by simp [hm,boundaryAxis]⟩
    · by_cases hp : t=1
      · apply Or.inr
        apply hcorner
        refine ⟨⟨t,ht,rfl⟩,?_⟩
        exact ⟨1,by norm_num,by simp [hp,boundaryAxis]⟩
      · apply Or.inl
        have hti : t∈Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm hm),lt_of_le_of_ne ht.2 hp⟩
        refine ⟨⟨hKm0 ⟨t,ht,rfl⟩,?_⟩,?_⟩
        · change Fm (boundaryAxis t)∉S
          rw [show Fm (boundaryAxis t)=δ (t : Plane) from hMzero _ (hKm0 ⟨t,ht,rfl⟩)]
          exact hdiam t hti
        · intro hn
          have heq : t^2=1 := by
            have hh := hn.1
            simpa only [boundaryAxis,Complex.normSq_ofReal,pow_two] using hh
          have hprod : (t-1)*(t+1)=0 := by nlinarith
          rcases mul_eq_zero.mp hprod with h|h
          · exact hp (by linarith)
          · exact hm (by linarith)
  have hpreM (p : FourSpace) (hp : p∈Om) : Fm p∈S ↔ p∈stationaryModel := by
    rcases hp with hp|hp
    · exact iff_of_false hp.1.2 hp.2
    · rw [hCeq p hp]
      exact hpreS p hp.2
  obtain ⟨U,V,hU,hV,hKU,hKV,hUO,hVO,_,F,hFU,hFV⟩ := exists_native_exact_open_band_glue
    movingZero stationaryZero Om O isCompact_movingZero isCompact_stationaryZero hOm hO hKm hKs
    Fm Fs (hFm.mono hOmSub) hFs (native_band_germs_from_corners hminus hplus)
  refine ⟨U,V,hU,hV,hKU,hKV,hUO.trans hOmSub,hVO,F,?_,?_,?_⟩
  · intro z hz
    rcases hz with hz|hz
    · exact (hFU ⟨(z,0),Or.inl hz⟩ hz).trans (hMzero z (hOmSub (hUO hz)))
    · exact (hFV ⟨(z,0),Or.inr hz⟩ hz).trans (hSzero z (hVO hz))
  · intro p
    rcases p.property with hp|hp
    · rw [hFU p hp]
      exact hpreM p.val (hUO hp)
    · rw [hFV p hp]
      exact hpreS p.val (hVO hp)
  · intro p hp him
    exact (hFU p hp).trans (hMplane p.val (hOmSub (hUO hp)) him)

/-- The previously frozen global theorem is an exact instance at Om0 = univ.
This proof consumes the local result, not the old global proof. -/
theorem nativeGlobalBandRecoveredTarget_holds : nativeOpenBandGluingTarget := by
  intro X _ S hS δ M Fm Fs hFm O hO hKs hFs hMzero hSzero hMplane hpreS hdiam hminus hplus
  obtain ⟨U,V,hU,hV,hKU,hKV,_hUall,_hVO,F,hzero,hstationary,hmoving⟩ :=
    localNativeOpenBandTarget_holds S hS δ M Fm Fs univ isOpen_univ (subset_univ _)
      hFm.continuousOn O hO hKs hFs (fun z _ => hMzero z) hSzero
      (fun p _ hp => hMplane p hp) hpreS hdiam hminus hplus
  exact ⟨U,V,hU,hV,hKU,hKV,F,hzero,hstationary,hmoving⟩

end Poincare4D.ActualLocalNativeOpenBand
