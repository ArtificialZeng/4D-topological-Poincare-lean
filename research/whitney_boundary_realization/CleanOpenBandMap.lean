import InverseCornerBand
import BoundaryBandCore

/-! A complete boundary-neighborhood map from the two actual bands. The
moving-band membership equation is derived from the closed stationary set,
the clean open diameter, and the actual common corner germs. No moving-band
stationary equation is supplied. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def stationaryModel : Set FourSpace := {p | Complex.normSq p.1=1 ∧ p.2.re=0}

theorem isClosed_stationaryModel : IsClosed stationaryModel :=
  (isClosed_eq (Complex.continuous_normSq.comp continuous_fst) continuous_const).inter
    (isClosed_eq (Complex.continuous_re.comp continuous_snd) continuous_const)

theorem exists_clean_open_band_map
    (S : Set FourSpace) (hS : IsClosed S) (δ χ : Plane → FourSpace)
    (Fm Fs : FourSpace → FourSpace) (hFm : Continuous Fm)
    (O : Set FourSpace) (hO : IsOpen O) (hKs : stationaryZero⊆O)
    (hFs : ContinuousOn Fs O)
    (hMzero : ∀ z : Plane,Fm (z,0)=δ z)
    (hSzero : ∀ z : Plane,(z,0)∈O → Fs (z,0)=δ z)
    (hMplane : ∀ p : FourSpace,p.2.im=0 → Fm p=movingBoundaryMap δ χ p)
    (hpreS : ∀ p∈O,Fs p∈S ↔ p∈stationaryModel)
    (hdiam : ∀ t∈Ioo (-1 : ℝ) 1,δ (t : Plane)∉S)
    (hminus : Fm=ᶠ[𝓝 (boundaryAxis (-1))] Fs)
    (hplus : Fm=ᶠ[𝓝 (boundaryAxis 1)] Fs) :
    ∃ U V : Set FourSpace,IsOpen U ∧ IsOpen V ∧ movingZero⊆U ∧ stationaryZero⊆V ∧
    ∃ F : C(↥(U∪V),FourSpace),
      (∀ z : Plane,∀ hz : (z,0)∈U∪V,F ⟨(z,0),hz⟩=δ z) ∧
      (∀ p : ↥(U∪V),F p∈S ↔ p.val∈stationaryModel) ∧
      (∀ p : ↥(U∪V),p.val∈U → p.val.2.im=0 → F p=movingBoundaryMap δ χ p.val) := by
  let W : Set FourSpace := interior {p | Fm p=Fs p}
  let C := W∩O
  have hW : IsOpen W := isOpen_interior
  have hC : IsOpen C := hW.inter hO
  have hcorner : movingZero∩stationaryZero⊆C := by
    intro p hp
    exact ⟨mem_interior_iff_mem_nhds.mpr (band_germs_from_corners hminus hplus p hp),hKs hp.2⟩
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
  obtain ⟨U,V,hU,hV,hKU,hKV,hUO,hVO,_,F,hFU,hFV⟩ := exists_exact_open_band_glue
    movingZero stationaryZero Om O isCompact_movingZero isCompact_stationaryZero hOm hO hKm hKs
    Fm Fs hFm.continuousOn hFs (band_germs_from_corners hminus hplus)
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

end Poincare4D.WhitneyBoundaryRealization
