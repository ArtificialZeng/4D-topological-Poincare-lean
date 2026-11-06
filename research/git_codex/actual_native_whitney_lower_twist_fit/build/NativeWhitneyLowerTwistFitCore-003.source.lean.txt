import NativeWhitneyLowerTwistFitLiteral
import NativeWhitneyLowerTwistFitCalculus
import LensBoundaryFacts

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerTwistFit
open ActualBoundaryTwistStrip (Plane Four sheet)
open ClosedBoundaryTwistPatch (straightBaseline rectangle)
open ActualIntegerFrequencyTwistPatch (multiPatch addedSource angle_m multi_sheet_incidence
  sine_one_frequency_and_clock integerFrequencyPatchTarget_holds)
open WholeWhitneyCollar (Lens lens planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel lowerTwistBaseline)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistOriginalSource lowerTwistClosedBox)
open CollarFillingInsertion (isClosed_lens lens_frontier_iff)

private theorem lowerTwistFitAffine_baseline (δ : ℝ) (q : Plane) :
    lowerTwistFitAffine δ (straightBaseline q) =
      lowerTwistBaseline (1/2+δ*(q.1-1/2)) (δ*q.2) := by
  simp [lowerTwistFitAffine,straightBaseline,lowerTwistBaseline]

private theorem lowerTwistFitSource_side
    {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ 1/8)
    (hFit : MapsTo (lowerTwistFitAffine δ ∘ straightBaseline) lowerTwistFitClosed
      (lowerTwistClosedBox r))
    (hOld : ∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
      lowerTwistOriginalSource (t,s) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ s)
    (q : Plane) (hq : q ∈ lowerTwistFitClosed) :
    (lowerTwistFitSource δ q ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ q.2) ∧
    (lowerTwistFitSource δ q ∈ planeCoordinates ⁻¹' frontier lens ↔ q.2 = 0) ∧
    (lowerTwistFitSource δ q ∈ planeCoordinates ⁻¹' interior lens ↔ 0 < q.2) := by
  let t : ℝ := 1/2+δ*(q.1-1/2)
  let s : ℝ := δ*q.2
  have hBox : lowerTwistBaseline t s ∈ lowerTwistClosedBox r := by
    rw [← lowerTwistFitAffine_baseline δ q]
    exact hFit hq
  have ht : t ∈ closedBall (1/2 : ℝ) r := hBox.1.1
  have hs : s ∈ closedBall (0 : ℝ) r := hBox.2.1
  have htAbs := ht
  have hsAbs := hs
  rw [mem_closedBall,Real.dist_eq,abs_le] at htAbs
  rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le] at hsAbs
  have hProd : (3/8 : ℝ)*(3/8) ≤ t*(1-t) := by
    apply mul_le_mul (by linarith [htAbs.1]) (by linarith [htAbs.2])
    · norm_num
    · linarith [htAbs.1]
  have hUpper : s < t*(1-t) := by nlinarith [hsAbs.2,hProd]
  have hLens : (t,s) ∈ lens ↔ 0 ≤ s := by
    have h := hOld t ht s hs
    change planeCoordinates (planeCoordinates.symm (t,s)) ∈ lens ↔ 0 ≤ s at h
    rwa [planeCoordinates.apply_symm_apply] at h
  have hFront : (t,s) ∈ frontier lens ↔ s = 0 := by
    constructor
    · intro hp
      have hP : (t,s) ∈ lens := isClosed_lens.closure_eq ▸ frontier_subset_closure hp
      rcases (lens_frontier_iff (⟨(t,s),hP⟩ : Lens)).mp hp with h | h
      · exact h
      · exact (hUpper.ne h).elim
    · intro hz
      let p : Lens := ⟨(t,s),hLens.mpr (le_of_eq hz.symm)⟩
      exact (lens_frontier_iff p).mpr (Or.inl hz)
  have hInterior : (t,s) ∈ interior lens ↔ 0 < s := by
    constructor
    · intro hi
      have hn := hLens.mp (interior_subset hi)
      exact lt_of_le_of_ne hn (fun h => (hFront.mpr h.symm).2 hi)
    · intro h
      by_contra hn
      have hp : (t,s) ∈ frontier lens := ⟨subset_closure (hLens.mpr h.le),hn⟩
      exact h.ne' (hFront.mp hp)
  refine ⟨?_,?_,?_⟩
  · change planeCoordinates (lowerTwistFitSource δ q) ∈ lens ↔ _
    rw [lowerTwistFitSource_coord]
    exact hLens.trans (mul_nonneg_iff_of_pos_left hδ)
  · change planeCoordinates (lowerTwistFitSource δ q) ∈ frontier lens ↔ _
    rw [lowerTwistFitSource_coord]
    exact hFront.trans (by change δ*q.2 = 0 ↔ _; simp [hδ.ne'])
  · change planeCoordinates (lowerTwistFitSource δ q) ∈ interior lens ↔ _
    rw [lowerTwistFitSource_coord]
    exact hInterior.trans (mul_pos_iff_of_pos_left hδ)

private theorem model_sheet_hits (m : ℤ) (q : Plane) (hq : 0 ≤ q.2) :
    multiPatch m q ∈ sheet ↔ q.2 = 0 ∨ q ∈ addedSource m := by
  rcases q with ⟨u,v⟩
  rw [multi_sheet_incidence m u v hq]
  constructor
  · rintro (hz | ⟨hv,hs⟩)
    · exact Or.inl hz
    · obtain ⟨_,hu₀,hu₁,_⟩ := sine_one_frequency_and_clock m hs
      have hRect : (u,v) ∈ rectangle := ⟨⟨by linarith,by linarith⟩,⟨hq,by linarith⟩⟩
      exact Or.inr ⟨hRect,by linarith,(multi_sheet_incidence m u v hq).mpr (Or.inr ⟨hv,hs⟩)⟩
  · rintro (hz | ⟨_,_,hp⟩)
    · exact Or.inl hz
    · exact (multi_sheet_incidence m u v hq).mp hp

theorem nativeWhitneyLowerTwistFitTarget_holds : nativeWhitneyLowerTwistFitTarget := by
  unfold nativeWhitneyLowerTwistFitTarget
  intro X _ _ _ _ β Ψ r V sphereSheet m hr hrMax hBox hRoom hSheet hOld hDisk
  obtain ⟨δ,hδ,hδr,hCutFit,hBaseFit⟩ := lowerTwistFit_common_scale r hr m
  let G := lowerTwistFitAffine δ ∘ lowerTwistFitCut m
  have hG : ContDiff ℝ ∞ G :=
    (lowerTwistFitAffine_contDiff δ).comp (lowerTwistFitCut_contDiff m)
  have hSrc : MapsTo G lowerTwistFitDomain Ψ.source :=
    fun _ hq => hBox (hCutFit (lowerTwistFitDomain_subset_closed hq))
  have hBaseline (q : Plane) (hq : q ∈ lowerTwistFitClosed) :
      Ψ (lowerTwistFitAffine δ (straightBaseline q)) = β (lowerTwistFitSource δ q) ∧
      Ψ.symm (β (lowerTwistFitSource δ q)) = lowerTwistFitAffine δ (straightBaseline q) := by
    let t : ℝ := 1/2+δ*(q.1-1/2)
    let s : ℝ := δ*q.2
    have h := hBaseFit hq
    change lowerTwistFitAffine δ (straightBaseline q) ∈ lowerTwistClosedBox r at h
    rw [lowerTwistFitAffine_baseline] at h
    rw [lowerTwistFitAffine_baseline]
    exact (hOld t h.1.1 s h.2.1).2
  have hPhysicalRank (q : Plane) (hq : q ∈ lowerTwistFitDomain) (hs : 0 ≤ q.2) :
      Injective (mfderiv planeModel JFour (lowerTwistFitMap Ψ δ m) q) := by
    have hΨ := Ψ.mdifferentiableAt (by simp) (hSrc hq)
    have hGM : MDifferentiableAt planeModel LowerTwistModel G q :=
      (hG.differentiable (by simp) q).mdifferentiableAt
    have hD : mfderiv planeModel JFour (lowerTwistFitMap Ψ δ m) q =
        (mfderiv LowerTwistModel JFour Ψ (G q)).comp
          (mfderiv planeModel LowerTwistModel G q) := mfderiv_comp q hΨ hGM
    have hInner : Injective (mfderiv planeModel LowerTwistModel G q) := by
      rw [mfderiv_eq_fderiv]
      exact (NormedSpace.fromTangentSpace (G q)).symm.injective.comp
        ((lowerTwistFitModel_rank hδ m q hs).comp (NormedSpace.fromTangentSpace q).injective)
    rw [hD]
    have hLocal := Ψ.isLocalDiffeomorphAt LowerTwistModel JFour ∞ (hSrc hq)
    let E := hLocal.mfderivToContinuousLinearEquiv (by simp)
    have hE : (E : TangentSpace LowerTwistModel (G q) →L[ℝ] TangentSpace JFour (Ψ (G q))) =
        mfderiv LowerTwistModel JFour Ψ (G q) :=
      hLocal.mfderivToContinuousLinearEquiv_coe (by simp)
    have hChart : Injective (mfderiv LowerTwistModel JFour Ψ (G q)) := by
      rw [← hE]
      exact E.injective
    exact hChart.comp hInner
  have hOff : ∀ q ∈ lowerTwistFitDomain, q ∉ lowerTwistFitSupport →
      lowerTwistFitMap Ψ δ m q = β (lowerTwistFitSource δ q) := by
    intro q hq hS
    unfold lowerTwistFitMap
    rw [lowerTwistFitCut_off_support m hS]
    exact (hBaseline q (lowerTwistFitDomain_subset_closed hq)).1
  refine ⟨δ,{
    pos := hδ
    scale_le_room := hδr
    domain_open := lowerTwistFitDomain_open
    closure_eq := lowerTwistFitDomain_closure
    support_compact := lowerTwistFitSupport_compact
    support_in_domain := lowerTwistFitSupport_subset
    affine_smooth := lowerTwistFitAffine_contDiff δ
    affine_injective := lowerTwistFitAffine_injective hδ
    cut_smooth := lowerTwistFitCut_contDiff m
    fit_cut := hCutFit
    fit_baseline := hBaseFit
    source_smooth := lowerTwistFitSource_contDiff δ
    inverse_smooth := lowerTwistFitInverse_contDiff δ
    inverse_rank := lowerTwistFitInverse_rank hδ
    source_left_inv := lowerTwistFitSource_left_inv hδ
    source_right_inv := lowerTwistFitSource_right_inv hδ
    source_side := fun q hq => lowerTwistFitSource_side hδ hrMax hBaseFit
      (fun t ht s hs => (hOld t ht s hs).1) q (lowerTwistFitDomain_subset_closed hq)
    baseline := hBaseline
    cutoff_zero := lowerTwistFitCutoff_zero
    cutoff_one := lowerTwistFitCutoff_one
    cut_off_support := lowerTwistFitCut_off_support m
    cut_eq_patch := lowerTwistFitCut_eq_patch m
    cut_bottom := lowerTwistFitCut_bottom m
    cut_zero := lowerTwistFitCut_zero
    image_room := fun _ hq => hRoom (hCutFit hq)
    patch_inverse := fun _ hq => Ψ.left_inv (hBox (hCutFit hq))
    model_rank := fun q _ hs => lowerTwistFitModel_rank hδ m q hs
    physical_smooth := Ψ.contMDiffOn.comp hG.contDiffOn.contMDiffOn hSrc
    physical_injective := ?_
    physical_rank := hPhysicalRank
    physical_off_support := hOff
    physical_bottom := ?_
    physical_original_disk := ?_
    sheet_hits := ?_
    added_finite := ((integerFrequencyPatchTarget_holds.2 m).2.1).image _ }⟩
  · intro q hq p hp he
    have hEq : G q = G p := Ψ.injOn (hSrc hq.1) (hSrc hp.1) he
    change lowerTwistFitAffine δ (lowerTwistFitCut m q) =
      lowerTwistFitAffine δ (lowerTwistFitCut m p) at hEq
    have hModel := lowerTwistFitAffine_injective hδ hEq
    have hqN : 0 ≤ q.2 := hq.2
    have hpN : 0 ≤ p.2 := hp.2
    rw [lowerTwistFitCut_eq_patch m q (by linarith),
      lowerTwistFitCut_eq_patch m p (by linarith)] at hModel
    exact (integerFrequencyPatchTarget_holds.1.2.2 m).2.2.1 hq.2 hp.2 hModel
  · intro q hq hq₀
    have hq' : q = (q.1,0) := Prod.ext rfl hq₀
    have hCut : lowerTwistFitCut m q = straightBaseline q := by
      rw [hq']
      exact lowerTwistFitCut_bottom m _
    unfold lowerTwistFitMap
    rw [hCut]
    exact (hBaseline q (lowerTwistFitDomain_subset_closed hq)).1
  · intro q hq
    unfold lowerTwistFitMap
    have hMem : lowerTwistFitAffine δ (lowerTwistFitCut m q) ∈ lowerTwistClosedBox r := hCutFit hq
    rw [hDisk _ hMem]
    change δ * lowerTwistFitCut m q 1 = 0 ∧ δ * lowerTwistFitCut m q 3 = 0 ∧
      0 ≤ δ * lowerTwistFitCut m q 2 ↔ _
    simp only [mul_eq_zero,hδ.ne',false_or,mul_nonneg_iff_of_pos_left hδ]
  · intro q hq hv
    unfold lowerTwistFitMap
    have hMem : lowerTwistFitAffine δ (lowerTwistFitCut m q) ∈ lowerTwistClosedBox r :=
      hCutFit (lowerTwistFitDomain_subset_closed hq)
    rw [hSheet _ hMem,
      lowerTwistFitCut_eq_patch m q (by linarith)]
    change (δ * multiPatch m q 2 = 0 ∧ δ * multiPatch m q 3 = 0) ↔ _
    simp only [mul_eq_zero,hδ.ne',false_or]
    exact model_sheet_hits m q hv

end Poincare4D.ActualNativeWhitneyLowerTwistFit
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistFit.nativeWhitneyLowerTwistFitTarget_holds
