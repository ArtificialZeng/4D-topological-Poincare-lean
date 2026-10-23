import NativeOpenBandHelpers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualNativeOpenBandGluing
open CleanArcRealization WhitneyBoundaryRealization

/-- Construct the actual two open bands and their continuous native map,
with the full stationary membership equivalence and prescribed moving map. -/
theorem nativeOpenBandGluingTarget_holds : nativeOpenBandGluingTarget := by
  intro X _ S hS δ M Fm Fs hFm O hO hKs hFs hMzero hSzero hMplane hpreS hdiam hminus hplus
  let W : Set FourSpace := interior {p | Fm p=Fs p}
  let C := W∩O
  have hW : IsOpen W := isOpen_interior
  have hC : IsOpen C := hW.inter hO
  have hcorner : movingZero∩stationaryZero⊆C := by
    intro p hp
    exact ⟨mem_interior_iff_mem_nhds.mpr (native_band_germs_from_corners hminus hplus p hp),hKs hp.2⟩
  have hCeq (p : FourSpace) (hp : p∈C) : Fm p=Fs p :=
    (interior_subset (s:={p : FourSpace | Fm p=Fs p})) hp.1
  let A : Set FourSpace := Fm ⁻¹' Sᶜ ∩ stationaryModelᶜ
  let Om := A∪C
  have hA : IsOpen A := (hS.isOpen_compl.preimage hFm).inter isClosed_stationaryModel.isOpen_compl
  have hOm : IsOpen Om := hA.union hC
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
        refine ⟨?_,?_⟩
        · change Fm (boundaryAxis t)∉S
          rw [show Fm (boundaryAxis t)=δ (t : Plane) from hMzero _]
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
    · exact iff_of_false hp.1 hp.2
    · rw [hCeq p hp]
      exact hpreS p hp.2
  obtain ⟨U,V,hU,hV,hKU,hKV,hUO,hVO,_,F,hFU,hFV⟩ := exists_native_exact_open_band_glue
    movingZero stationaryZero Om O isCompact_movingZero isCompact_stationaryZero hOm hO hKm hKs
    Fm Fs hFm.continuousOn hFs (native_band_germs_from_corners hminus hplus)
  refine ⟨U,V,hU,hV,hKU,hKV,F,?_,?_,?_⟩
  · intro z hz
    rcases hz with hz|hz
    · exact (hFU ⟨(z,0),Or.inl hz⟩ hz).trans (hMzero z)
    · exact (hFV ⟨(z,0),Or.inr hz⟩ hz).trans (hSzero z (hVO hz))
  · intro p
    rcases p.property with hp|hp
    · rw [hFU p hp]
      exact hpreM p.val (hUO hp)
    · rw [hFV p hp]
      exact hpreS p.val (hVO hp)
  · intro p hp him
    exact (hFU p hp).trans (hMplane p.val him)

end Poincare4D.ActualNativeOpenBandGluing
