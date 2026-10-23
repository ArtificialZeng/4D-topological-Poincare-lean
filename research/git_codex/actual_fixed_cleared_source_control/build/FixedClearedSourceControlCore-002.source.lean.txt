import FixedClearedSourceControlTarget
import NativeBoundarySourceControlCore
import OriginalBoundaryBandCore
import PatchedNativeStationaryCore
import SameRadialNativeStationaryCore
import NativeLocalCleanBandCore
import ReflectedMovingSourceCore
import NativeBoundaryDataCore
import OriginalSignedCoordinatesMain
import OriginalStationaryOpenDomainsCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualFixedClearedSourceControl
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualNativeDualClearingNext
open ManifoldArcRealization.FiniteFamilyDiskClearing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualOriginalSingleDiskClearing
open CoreNormalImmersionAtlas.DifferentialNormalComplement

open ActualClearingNormalDataPushforward ActualClearedBoundaryImageGerm

open ActualSameClearingNormalBoundary ActualNativeWholeBoundaryChart ActualRoundLensImageTransport

open ActualOriginalClearedBoundaryChart ActualClearedStationaryOpenGerm
open ActualHalfDiskInteriorFrontier ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open CleanArcRealization WhitneyBoundaryRealization

open ActualOriginalBoundaryBandPair

theorem fixedClearedSourceControlTarget_holds : fixedClearedSourceControlTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc hindex
    α hα cleared hagree hclear
  obtain ⟨Φ,hΦsource,hΦzero,_hrooms⟩ :=
    ActualNativeWholeBoundaryChart.originalWholeBoundaryChartTarget_holds
      X r s O T Q S a b A W.collar F N B
  obtain ⟨hclosed,hsmooth,hrank,c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean⟩ :=
    ActualOriginalNativeCleanColumns.originalNativeCleanColumnsTarget_holds
      X r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf harc α hα cleared hagree
  obtain ⟨hhalf,hfrontfib,hfrontgerm⟩ :=
    ActualHalfDiskInteriorFrontier.halfDiskClearingTransportTarget_holds
      X (CellBoundary 3) (originalSphereMap O T a) cleared B.beta α hα hclear hagree
  have hclock := recover_original_left_clock B c cleared
    (fun t ht => hshared t (hIJ ht)) (fun t ht => (hfib t ht).2.2)
  obtain ⟨cM,JM,UM,hJM,hIM,hMtarg,hMclock,hMforward,hMshared,
    hUM,hUMreal,hUMtarget,hMsmooth,hMmaps,hMvariation,hMclean⟩ :=
    ActualOriginalMovingCleanColumns.originalMovingCleanColumnsTarget_holds
      X r s O T Q S a b A gammaL gammaR E W F N B Φ hrich hΦsource hΦzero
  have hct : ∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ c.target ∧
      c.symm (t:ℂ) = gammaL ((t+1)/2) :=
    fun t ht => ⟨htarg t (hIJ ht),hclock t ht⟩
  have hcMt : ∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ cM.target ∧
      cM.symm (t:ℂ) = gammaR ((t+1)/2) :=
    fun t ht => ⟨hMtarg t (hIM ht),hMclock t⟩
  obtain ⟨Uδ,Uχ,Uσ,hUδ,hUχ,hUσ,hδreal,hδcircle,hχreal,hσreal,
    hδsmooth,hχsmooth,hσsmooth,hχsource,hσsource,hδtarget,hχtarget,hσtarget⟩ :=
    ActualOriginalThreeCoordinateDomains.originalThreeCoordinateDomainsTarget_holds
      X r s O T Q S a b A gammaL gammaR E W F N B Φ c cM cleared
      hΦsource hΦzero hct hcMt (fun t ht => (hfib t ht).2.2)
  let δc := Φ.symm ∘ globalHalfDiskMap B.beta
  let χc := Φ.symm ∘ originalSphereMap Q S b ∘ cM.symm
  let σc := Φ.symm ∘ cleared ∘ c.symm
  have hSclean (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      LinearIndependent ℝ (boundaryColumns (δc ∘ UpperArc.radial) σc t) := by
    have hx : (globalHalfDiskMap B.beta ∘ UpperArc.radial) (t:ℂ) ∈ Φ.target := by
      simpa only [Function.comp_apply,UpperArc.radial_real] using
        hδtarget (hδcircle ⟨t,ht,rfl⟩)
    have hdf : ContMDiffAt IPlane JFour ∞
        (globalHalfDiskMap B.beta ∘ UpperArc.radial) (t:ℂ) :=
      (globalHalfDiskMap_smooth B.smooth).contMDiffAt.comp (t:ℂ)
        UpperArc.contDiff_radial.contMDiff.contMDiffAt
    have hsg := ActualClearedSourceChartTangent.clearedSourceChartTangentTarget_holds
      X r O T a c cleared (t:ℂ) (htarg t (hIJ ht)) (hfib t ht).2.2
    have heq : (globalHalfDiskMap B.beta ∘ UpperArc.radial) (t:ℂ) =
        (cleared ∘ c.symm) (t:ℂ) := by
      simpa only [Function.comp_apply,UpperArc.radial_real] using (hshared t (hIJ ht)).symm
    exact ActualNativeColumnChartTransport.nativeColumnChartTransportTarget_holds
      X Φ (globalHalfDiskMap B.beta ∘ UpperArc.radial) (cleared ∘ c.symm)
      t hx hdf hsg.1 heq (hclean t ht)
  have hproduct := ActualOriginalSignedCornerCoordinates.originalSignedCornerCoordinateTarget_holds
    X r s O T Q S a b A gammaL gammaR E W F N B Φ c cM cleared
    hΦsource hΦzero hct hcMt (fun t ht => (hfib t ht).2.2) hindex
  have hproduct' : 0 < volumeCovector (boundaryColumns δc χc (-1))
      (fderiv ℝ σc (-1:ℂ) Complex.I) *
      volumeCovector (boundaryColumns δc χc 1) (fderiv ℝ σc (1:ℂ) Complex.I) := by
    simpa only [ActualOriginalCornerCompatibilityNext.cornerEndpointVolume,
      Complex.ofReal_neg, Complex.ofReal_one] using hproduct
  obtain ⟨R,hR,hRreal,hUR,hRaxis,hRsmooth,hRclean,hpm,hpp⟩ :=
    ActualMovingCornerSignNormalization.movingCornerSignNormalization
      δc χc σc Uχ hUχ (fun t ht => hχreal ⟨t,ht,rfl⟩) hχsmooth hproduct'
  have hcleanM (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      LinearIndependent ℝ (boundaryColumns δc (χc ∘ R) t) := hRclean t ht (hMclean t ht)
  have hpair := ActualLocalCircularBandPair.localCircularBandPairTarget_holds
    δc (χc ∘ R) σc Uδ (R ⁻¹' Uχ) Uσ hUδ hUR hUσ
    (fun t ht => ⟨hδreal ⟨t,ht,rfl⟩,hδcircle ⟨t,ht,rfl⟩⟩)
    hRaxis (fun t ht => hσreal ⟨t,ht,rfl⟩) hδsmooth hRsmooth hσsmooth
    hcleanM hSclean hpm hpp
  obtain ⟨Er,hEr,hEs,Fm,Fs,hFm,hFs,Om,Os,hOm,hOs,hKm,hKs,
    hmzero,hszero,hmmoving,hssheet,hgermL,hgermR,hmld,hsld⟩ := hpair
  obtain ⟨Ds,εs,hεs,hDs,hDszero,hDsroom,hDspre⟩ :=
    ActualPatchedNativeStationaryChart.patchedNativeStationaryTarget_holds
      Φ cleared hclosed c (globalHalfDiskMap B.beta) (cleared ∘ c.symm)
      Uδ Uσ hUδ hUσ hδcircle hσreal hδtarget hσtarget
      Fs hFs Os hOs hKs hszero hssheet hsld
      (fun t ht => htarg t (hIJ ht)) (fun _ _ => rfl) J hJ hIJ hshared (by
        intro t ht x hx
        have he := ((hfib t ht).2.1 x).mp hx
        subst x
        exact ⟨c.map_target (htarg t (hIJ ht)),c.right_inv (htarg t (hIJ ht))⟩)
  have hDsaxis (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : boundaryAxis t ∈ Ds.source := by
    have hh := hDsroom t ht 0 0 (by simpa using hεs.le)
    have ht0 : (⟨t,0⟩:ℂ) = (t:ℂ) := by apply Complex.ext <;> rfl
    simpa only [ht0,boundaryAxis] using hh
  obtain ⟨Ps,hPs,hPsource,hPK,hPzero,hPpre,εp,hεp,hPthick⟩ :=
    ActualSameRadialNativeStationaryBand.sameRadialNativeStationaryBandTarget_holds
      (range cleared) (globalHalfDiskMap B.beta) Ds hDsaxis hDszero hDspre Er hEr hEs
  let OmN : Set FourSpace := (Om ∩ Prod.fst ⁻¹' Uδ) ∩ Fm ⁻¹' Φ.source
  have hOmN : IsOpen OmN := (hOm.inter (hUδ.preimage continuous_fst)).inter
    (Φ.open_source.preimage hFm.continuous)
  have hKmN : movingZero ⊆ OmN := by
    rintro p ⟨t,ht,rfl⟩
    refine ⟨⟨hKm ⟨t,ht,rfl⟩,hδreal ⟨t,ht,rfl⟩⟩,?_⟩
    change Fm (boundaryAxis t) ∈ Φ.source
    rw [show Fm (boundaryAxis t) = δc (t:ℂ) from hmzero _ (hKm ⟨t,ht,rfl⟩)]
    exact Φ.map_target (hδtarget (hδreal ⟨t,ht,rfl⟩))
  have hcontM : ContinuousOn (Φ ∘ Fm) OmN :=
    Φ.contMDiffOn.continuousOn.comp hFm.continuous.continuousOn (fun _ hp => hp.2)
  have hzeroM (z : ℂ) (hz : (z,0) ∈ OmN) :
      (Φ ∘ Fm) (z,0) = globalHalfDiskMap B.beta z := by
    change Φ (Fm (z,0)) = _
    rw [hmzero z hz.1.1]
    exact Φ.right_inv (hδtarget hz.1.2)
  obtain ⟨b',hb',hbinv,hbsource,hbtarget,hbshared,hRU,hRUK,hRUtarget,hRUmap,
    Vm,hVm,hVmK,hVmO,hVmread,hVmmatch⟩ :=
    ActualReflectedMovingSourceMatch.reflectedMovingSourceMatchTarget_holds
      X (CellBoundary 3) Φ cM.toOpenPartialHomeomorph R (originalSphereMap Q S b)
      (globalHalfDiskMap B.beta) Fm JM UM OmN
      hRreal hJM hIM hMtarg hMshared hUM hUMreal hUMtarget hMmaps hOmN hKmN
      (fun p hp hi => hmmoving p hp.1.1 hi)
  have hminus : Φ ∘ Fm =ᶠ[𝓝 (boundaryAxis (-1))] Ps := by
    filter_upwards [hgermL] with p hp
    change Φ (Fm p) = Ps p
    rw [hPs,hDs]
    exact congrArg Φ hp
  have hplus : Φ ∘ Fm =ᶠ[𝓝 (boundaryAxis 1)] Ps := by
    filter_upwards [hgermR] with p hp
    change Φ (Fm p) = Ps p
    rw [hPs,hDs]
    exact congrArg Φ hp
  have hClosedRange : IsClosed (range cleared) := by
    simpa only [image_univ] using hclosed univ isClosed_univ
  obtain ⟨Um,Us,hUm,hUs,hUmK,hUsK,hUmV,hUsP,Fband,hFmbranch,hFsbranch,hBandZero,hBandPre⟩ :=
    ActualNativeLocalCleanBandGlue.nativeLocalCleanBandGlueTarget_holds
      (range cleared) hClosedRange (globalHalfDiskMap B.beta) (Φ ∘ Fm) Ps
      Vm hVm hVmK (hcontM.mono hVmO) Ps.source Ps.open_source hPK Ps.contMDiffOn.continuousOn
      (fun z hz => hzeroM z (hVmO hz)) hPzero hPpre hmove hminus hplus
  let d : C(ℂ,X) := ⟨globalHalfDiskMap B.beta,hsmooth.continuous⟩
  have hcleanInterior (z : ℂ) (hz : ‖z‖ < 1) (him : 0 < z.im) : d z ∉ range cleared := by
    intro hmem
    apply Set.disjoint_left.mp hhalf hmem
    refine ⟨z,?_,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz,
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds him] with w hw1 hw2
    exact ⟨by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w],hw2.le⟩
  have hmoving (t u : ℝ) (_ht : t ∈ JM) (hp : ((t:ℂ),(u:ℂ)) ∈ Um)
      (_hbt : (⟨t,u⟩:ℂ) ∈ b'.target) :
      Fband ⟨((t:ℂ),(u:ℂ)),Or.inl hp⟩ = originalSphereMap Q S b (b'.symm (⟨t,u⟩:ℂ)) := by
    rw [hFmbranch _ hp]
    have hh := hVmmatch t u (hUmV hp)
    have htu : (t:ℂ) + (u:ℂ) * Complex.I = (⟨t,u⟩:ℂ) := by
      apply Complex.ext <;> simp
    simpa only [htu,Function.comp_apply] using hh
  obtain ⟨D,hDdisk,hpatchFormula,hDpatchOld,_hActualMove⟩ :=
    ActualNativeBoundaryDataAssembly.nativeBoundaryDataAssemblyTarget_holds
      (range cleared) (originalSphereMap Q S b) b'
      (fun t ht => (hbshared t (hIM ht)).1) Um Us hUm hUs hUmK hUsK
      Fband d hBandZero hBandPre hcleanInterior JM hJM hIM hmoving
  have hDpatch : range D.patch ⊆ cM.source := by
    have he : b'.source = cM.source := by
      simpa only [PartialDiffeomorph.toOpenPartialHomeomorph] using hbsource
    simpa only [he] using hDpatchOld
  have hcontrolled (P : Set (CellBoundary 3)) (hP : IsOpen P)
      (hParc : ∀ u∈Icc (0:ℝ) 1, gammaR u∈P) :
      ∃ Dp : CoreReembedding.FiniteWhitneyCancellation.BoundaryData
          (range cleared) (originalSphereMap Q S b),
        (∀ z : CoreReembedding.BoundaryWhitneyMove.Base Dp.η,
          Dp.disk z = globalHalfDiskMap B.beta z.val) ∧
        (∀ y, Dp.patch y = b'.symm (⟨y.val 0,y.val 2⟩ : ℂ)) ∧
        range Dp.patch ⊆ cM.source ∧ range Dp.patch ⊆ P := by
    have hPaxis (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) : b'.symm (t:ℂ)∈P := by
      rw [hbinv, hRreal]
      change cM.symm (t:ℂ) ∈ P
      rw [(hcMt t ht).2]
      apply hParc
      constructor <;> linarith [ht.1,ht.2]
    obtain ⟨Dp,hDpDisk,hDpFormula,hDpOld,hDpP,_hDpMove⟩ :=
      ActualNativeBoundarySourceControl.nativeBoundarySourceControlTarget_holds
        (range cleared) (originalSphereMap Q S b) b'
        (fun t ht => (hbshared t (hIM ht)).1) Um Us hUm hUs hUmK hUsK
        Fband d hBandZero hBandPre hcleanInterior JM hJM hIM hmoving P hP hPaxis
    have hDpSource : range Dp.patch ⊆ cM.source := by
      have he : b'.source=cM.source := by
        simpa only [PartialDiffeomorph.toOpenPartialHomeomorph] using hbsource
      simpa only [he] using hDpOld
    exact ⟨Dp,hDpDisk,hDpFormula,hDpSource,hDpP⟩
  exact ⟨Φ,hΦsource,hΦzero,hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean,hclock,cM,hcMt,
    R,hR,hRreal,hcleanM,hpm,hpp,Er,hEr,hEs,Fm,Fs,hFm,hFs,Om,Os,hOm,hOs,hKm,hKs,
    hmzero,hszero,hmmoving,hssheet,hgermL,hgermR,hmld,hsld,
    b',hb',hbinv,D,hDdisk,hpatchFormula,hDpatch,hcontrolled⟩

end Poincare4D.ActualFixedClearedSourceControl
#print axioms Poincare4D.ActualFixedClearedSourceControl.fixedClearedSourceControlTarget_holds
