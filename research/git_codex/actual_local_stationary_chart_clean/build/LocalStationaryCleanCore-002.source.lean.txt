import LocalStationaryCleanTarget
import NativeStationaryCleanCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualLocalNativeStationaryChartClean
open CleanArcRealization WhitneyBoundaryRealization ActualNativeStationaryChartClean
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- The entire original stationary range has the model inverse image in a
uniform chart around the whole compact stationary boundary arc. -/
theorem localNativeStationaryChartCleanTarget_holds : localNativeStationaryChartCleanTarget := by
  intro X H N _ _ _ _ _ I f hf a δ S D₀ hcentral₀ hzero₀ hsheet₀ htarget hformula
    J hJ hIJ hshared hfull
  let V : Set FourSpace := stationaryRead ⁻¹' a.target ∩
    ({p | -1<p.1.im} ∩ {p | p.1.re∈J})
  have hV : IsOpen V := (a.open_target.preimage stationaryRead.continuous).inter
    ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (hJ.preimage (Complex.continuous_re.comp continuous_fst)))
  let D₁ := (targetWindow D₀.symm V hV).symm
  have hD₁ (p : FourSpace) : D₁ p=D₀ p := rfl
  have hcentral (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : boundaryAxis t∈D₁.source := by
    refine ⟨hcentral₀ t ht,?_,?_,?_⟩
    · change (t : Plane)∈a.target
      exact htarget t ht
    · simp [boundaryAxis]
    · exact hIJ ht
  let U : Set N := a.source ∩ a ⁻¹' (stationaryLift ⁻¹' D₁.source)
  have hU : IsOpen U := a.contMDiffOn.continuousOn.isOpen_inter_preimage a.open_source
    (D₁.open_source.preimage stationaryLift.continuous)
  let A : Set X := (fun t : ℝ => δ (UpperArc.circle t)) '' Icc (-1 : ℝ) 1
  have hpre : f ⁻¹' A⊆U := by
    rintro x ⟨t,ht,he⟩
    obtain ⟨hx,hax⟩ := hfull t ht x he.symm
    refine ⟨hx,?_⟩
    change stationaryLift (a x)∈D₁.source
    rw [hax,stationaryLift_real]
    exact hcentral t ht
  obtain ⟨W,hW,hAW,hWU⟩ := CoreReembedding.StraightArcWholeMove.exists_clean_neighborhood f hf hU hpre
  let D := targetWindow D₁ W hW
  have hD (p : FourSpace) : D p=D₀ p := rfl
  let K : Set FourSpace := boundaryAxis '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hKD : K⊆D.source := by
    rintro p ⟨t,ht,rfl⟩
    refine ⟨hcentral t ht,?_⟩
    change D₁ (boundaryAxis t)∈W
    rw [hD₁]
    have he : D₀ (boundaryAxis t)=δ (UpperArc.circle t) := by
      simpa only [boundaryAxis,UpperArc.radial_real] using hzero₀ (t : Plane) (hcentral₀ t ht)
    rw [he]
    exact hAW ⟨t,ht,rfl⟩
  obtain ⟨ε,hε,hεD⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,ε,hε,funext hD,?_,?_,?_⟩
  · intro z hz;rw [hD];exact hzero₀ z hz.1.1
  · intro t ht v w hvw
    apply hεD
    apply mem_cthickening_of_dist_le ((⟨t,v⟩ : Plane),w) (boundaryAxis t) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,v⟩ : Plane)-(t : Plane)=(v : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [boundaryAxis,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using hvw
  · intro p hp
    have hp₁ : p∈D₁.source := hp.1
    have hread : stationaryRead p∈a.target := hp₁.2.1
    have hside : -1<p.1.im := hp₁.2.2.1
    rw [UpperArc.radial_circle_iff hside]
    constructor
    · rintro ⟨x,hx⟩
      have hxU : x∈U := hWU (by change f x∈W;rw [hx];exact hp.2)
      have hax : a x∈a.target := a.map_source hxU.1
      have hpx : D₁ (stationaryLift (a x))=f x := by
        rw [hD₁]
        have hz₀ : stationaryLift (a x)∈D₀.source := hxU.2.1
        have hh := hsheet₀ (a x).re (a x).im hz₀
        have hs : S ((a x).re : Plane)=δ (UpperArc.circle (a x).re) := by
          apply hshared
          have hz : stationaryLift (a x)∈D₁.source := hxU.2
          have hj := hz.2.2.2
          change (stationaryLift (a x)).1.re∈J at hj
          simpa only [stationaryLift_apply,Complex.ofReal_re] using hj
        have heq : D₀ (stationaryLift (a x))=S (a x) := by
          simpa only [stationaryLift_apply] using hh hs
        exact heq.trans ((hformula (a x) hax).trans (congrArg f (a.left_inv hxU.1)))
      have he : p=stationaryLift (a x) := D₁.injOn hp₁ hxU.2 (hx.symm.trans hpx.symm)
      rw [he]
      simp
    · rintro ⟨hpi,hw⟩
      have he := stationaryLift_read hpi hw
      have hm : D p=S (stationaryRead p) := by
        calc
          D p=D₀ (stationaryLift (stationaryRead p)) := by
            rw [he,hD]
          _=S (stationaryRead p) := by
            simpa only [stationaryLift_apply,stationaryRead_apply] using
              hsheet₀ p.1.re p.2.im (by
                have hz₀ : stationaryLift (stationaryRead p)∈D₀.source := by
                  rw [he]
                  exact hp₁.1
                simpa only [stationaryLift_apply,stationaryRead_apply] using hz₀)
                (hshared p.1.re hp₁.2.2.2)
      exact ⟨a.symm (stationaryRead p),(hformula _ hread).symm.trans hm.symm⟩

/-- Under the former global identities, the local cleaning theorem recovers
exactly the former target, including its global zero formula. -/
theorem nativeGlobalStationaryCleanRecoveredTarget_holds : nativeStationaryChartCleanTarget := by
  intro X H N _ _ _ _ _ I f hf a δ S D₀ hcentral₀ hzero₀ hsheet₀ htarget hformula
    J hJ hIJ hshared hfull
  obtain ⟨D,ε,hε,hD,_hzero,hroom,hpre⟩ :=
    localNativeStationaryChartCleanTarget_holds f hf a δ S D₀ hcentral₀
      (fun z _ => hzero₀ z) (fun t v _ => hsheet₀ t v)
      htarget hformula J hJ hIJ hshared hfull
  refine ⟨D,ε,hε,hD,?_,hroom,hpre⟩
  intro z
  exact (congrFun hD (z,0)).trans (hzero₀ z)

#print axioms Poincare4D.ActualLocalNativeStationaryChartClean.localNativeStationaryChartCleanTarget_holds
#print axioms Poincare4D.ActualLocalNativeStationaryChartClean.nativeGlobalStationaryCleanRecoveredTarget_holds

end Poincare4D.ActualLocalNativeStationaryChartClean
