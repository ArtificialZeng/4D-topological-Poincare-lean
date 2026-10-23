import PatchedNativeStationaryTarget
import PatchedNativeBandMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualPatchedNativeStationaryChart
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualLocalNativeStationaryChartClean

/-- Source-local coordinate formulas and complete original fibers suffice to
clean the SAME corner-patched chart in the original manifold. -/
theorem patchedNativeStationaryTarget_holds : patchedNativeStationaryTarget := by
  intro X H N _ _ _ _ _ I Φ f hf c δ σ Uδ Uσ hUδ hUσ hδarc hσarc
    hδtarget hσtarget Fs hFs Os hOs haxis hzero hsheet hlocal
    htarget hformula J hJ hIJ hshared hfull
  let V : Set FourSpace := Os ∩
    ((fun p => UpperArc.radial p.1) ⁻¹' Uδ ∩ stationaryRead ⁻¹' Uσ)
  have hV : IsOpen V := hOs.inter
    ((hUδ.preimage (UpperArc.contDiff_radial.continuous.comp continuous_fst)).inter
      (hUσ.preimage stationaryRead.continuous))
  have hKV : movingZero ⊆ V := by
    rintro p ⟨t,ht,rfl⟩
    refine ⟨haxis ⟨t,ht,rfl⟩,?_,?_⟩
    · change UpperArc.radial (t:Plane) ∈ Uδ
      simpa only [UpperArc.radial_real] using hδarc ⟨t,ht,rfl⟩
    · change stationaryRead (boundaryAxis t) ∈ Uσ
      have he : stationaryRead (boundaryAxis t) = (t:Plane) := by
        apply Complex.ext <;> simp [stationaryRead_apply,boundaryAxis]
      rw [he]
      exact hσarc ⟨t,ht,rfl⟩
  have hFaxis (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) :
      Fs (boundaryAxis t)=Φ.symm (δ (UpperArc.circle t)) := by
    simpa only [boundaryAxis,UpperArc.radial_real] using
      hzero (t:Plane) (haxis ⟨t,ht,rfl⟩)
  have hmaps : MapsTo Fs movingZero Φ.source := by
    rintro p ⟨t,ht,rfl⟩
    rw [hFaxis t ht]
    exact Φ.map_target (hδtarget (hδarc ⟨t,ht,rfl⟩))
  have hinj : InjOn Fs movingZero := by
    rintro p ⟨t,ht,rfl⟩ q ⟨u,hu,rfl⟩ heq
    rw [hFaxis t ht,hFaxis u hu] at heq
    have hd := Φ.symm.injOn (hδtarget (hδarc ⟨t,ht,rfl⟩))
      (hδtarget (hδarc ⟨u,hu,rfl⟩)) heq
    have hh : f (c.symm (t:Plane))=δ (UpperArc.circle u) :=
      (hformula _ (htarget t ht)).symm.trans ((hshared t (hIJ ht)).trans hd)
    have hcu := (hfull u hu _ hh).2
    have htu : (t:Plane)=(u:Plane) := (c.right_inv (htarget t ht)).symm.trans hcu
    exact congrArg boundaryAxis (Complex.ofReal_injective htu)
  obtain ⟨D₀,hD₀,haxis₀,hDV,_hmapD,_hid,η,hη,_hthick⟩ :=
    ActualPatchedNativeBandChart.patchedNativeBandChartTarget_holds
      X Φ Fs V hFs hV hKV hlocal hinj hmaps
  have hzero₀ (z : Plane) (hz : (z,0)∈D₀.source) :
      D₀ (z,0)=δ (UpperArc.radial z) := by
    rw [hD₀]
    change Φ (Fs (z,0))=δ (UpperArc.radial z)
    rw [hzero z (hDV hz).1]
    exact Φ.right_inv (hδtarget (hDV hz).2.1)
  have hsheet₀ (t v : ℝ) (hp : ((t:Plane),(v:Plane)*Complex.I)∈D₀.source)
      (he : σ (t:Plane)=δ (UpperArc.circle t)) :
      D₀ ((t:Plane),(v:Plane)*Complex.I)=σ (⟨t,v⟩:Plane) := by
    have hc : (Φ.symm ∘ σ) (t:Plane)=(Φ.symm ∘ δ) (UpperArc.circle t) :=
      congrArg Φ.symm he
    have hs := hsheet ((t:Plane),(v:Plane)*Complex.I) (hDV hp).1 (by simp)
    rw [hD₀]
    change Φ (Fs ((t:Plane),(v:Plane)*Complex.I))=σ (⟨t,v⟩:Plane)
    rw [hs,stationaryBoundaryMap_sheet _ _ t v hc]
    apply Φ.right_inv
    apply hσtarget
    have hread := (hDV hp).2.2
    simpa [stationaryRead_apply] using hread
  obtain ⟨D,ε,hε,hD,hzeroD,hroom,hpre⟩ :=
    localNativeStationaryChartCleanTarget_holds f hf c δ σ D₀
      (fun t ht => haxis₀ ⟨t,ht,rfl⟩) hzero₀ hsheet₀
      htarget hformula J hJ hIJ hshared hfull
  exact ⟨D,ε,hε,hD.trans hD₀,hzeroD,hroom,hpre⟩

#print axioms Poincare4D.ActualPatchedNativeStationaryChart.patchedNativeStationaryTarget_holds
end Poincare4D.ActualPatchedNativeStationaryChart
