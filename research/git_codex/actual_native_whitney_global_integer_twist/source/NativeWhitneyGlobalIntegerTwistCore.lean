import NativeWhitneyGlobalIntegerTwistTarget
import NativeWhitneyLowerTwistPastingCore
import NativeWhitneyLowerTwistFitCalculus

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyGlobalIntegerTwist
open WholeWhitneyCollar (lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistFit
open ActualNativeWhitneyLowerTwistPasting (lowerTwistHomotopy nativeWhitneyLowerTwistPastingTarget_holds)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistOriginalSource lowerTwistClosedBox)
open ActualNativeWhitneyLowerTwistChart (lowerTwistBaseline)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ClosedBoundaryTwistPatch (straightBaseline)

private theorem straightBaseline_contDiff : ContDiff ℝ ∞ straightBaseline := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [straightBaseline] <;> fun_prop

/-- For the one selected isolated room, construct the global replacement without
reselecting its radius or chart. -/
theorem nativeWhitneyGlobalIntegerTwistAtRoom_of_fit
    (fitTarget : nativeWhitneyLowerTwistFitTarget)
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r : ℝ) (V sphereSheet forbidden : Set X) (m : ℤ)
    (hβ : ContMDiff IPlane JFour ∞ β)
    (hOld : ∀ z ∈ planeCoordinates ⁻¹' lens,
      Injective (mfderiv IPlane JFour β z) ∧ JFour.IsInteriorPoint (β z))
    (hClean : ActualNativeWhitneyLowerTwistIsolation.lowerTwistOriginalBoundaryClean β)
    (hr : 0 < r) (hrSmall : r ≤ 1/8) (hBox : lowerTwistClosedBox r ⊆ Ψ.source)
    (hRoom : Ψ '' lowerTwistClosedBox r ⊆ V) (hAvoid : Disjoint V forbidden)
    (hSphere : ∀ q ∈ Ψ.source, Ψ q ∈ sphereSheet ↔ q.2.1 = 0 ∧ q.2.2 = 0)
    (hBaseline : ∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
      (lowerTwistOriginalSource (t,s) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = β (lowerTwistOriginalSource (t,s)) ∧
      Ψ.symm (β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s)
    (hOldDisk : ∀ q ∈ lowerTwistClosedBox r,
      Ψ q ∈ β '' (planeCoordinates ⁻¹' lens) ↔ q.1.2 = 0 ∧ q.2.2 = 0 ∧ 0 ≤ q.2.1) :
    ∃ δ, GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m := by
  obtain ⟨δ,fit⟩ := fitTarget X β Ψ r V sphereSheet m
    hr hrSmall hBox (fun q hq => hRoom ⟨q,hq,rfl⟩) (fun q hq => hSphere q (hBox hq))
    hBaseline hOldDisk
  let F := lowerTwistFitSource δ
  let G := lowerTwistFitInverse δ
  have hGF : LeftInverse G F := fit.source_left_inv
  have hFG : RightInverse G F := fit.source_right_inv
  let D := lowerTwistActualDomain δ
  let K := lowerTwistActualSupport δ
  let b := lowerTwistFitAffine δ ∘ straightBaseline ∘ G
  let q := lowerTwistFitAffine δ ∘ lowerTwistFitCut m ∘ G
  have hD (z : ℂ) : z ∈ D ↔ G z ∈ lowerTwistFitDomain := Iff.rfl
  have hK (z : ℂ) : z ∈ K ↔ G z ∈ lowerTwistFitSupport := by
    constructor
    · rintro ⟨w,hw,rfl⟩
      change G (F w) ∈ lowerTwistFitSupport
      rwa [hGF]
    · intro hz
      exact ⟨G z,hz,hFG z⟩
  have hSupport : K ⊆ D := fun z hz => (hD z).mpr (fit.support_in_domain ((hK z).mp hz))
  have hDC : lowerTwistFitDomain ⊆ lowerTwistFitClosed := by
    rw [← fit.closure_eq]
    exact subset_closure
  have hB : ContDiff ℝ ∞ b :=
    fit.affine_smooth.comp (straightBaseline_contDiff.comp fit.inverse_smooth)
  have hQ : ContDiff ℝ ∞ q :=
    fit.affine_smooth.comp (fit.cut_smooth.comp fit.inverse_smooth)
  have hStart (z : ℂ) (hz : z ∈ D) : Ψ (b z) = β z := by
    exact ((fit.baseline (G z) (hDC ((hD z).mp hz))).1).trans (congrArg β (hFG z))
  have hCutBottom (w : ActualBoundaryTwistStrip.Plane) (hw : w.2 = 0) :
      lowerTwistFitCut m w = straightBaseline w := by
    have he : w = (w.1,0) := Prod.ext rfl hw
    rw [he]
    exact fit.cut_bottom w.1
  have hOnBoundary : EqOn q b (D ∩ (planeCoordinates ⁻¹' frontier lens)) := by
    intro z hz
    have hs := (fit.source_side (G z) ((hD z).mp hz.1)).2.1
    have heq : F (G z) ∈ planeCoordinates ⁻¹' frontier lens := by
      rw [hFG z]
      exact hz.2
    change lowerTwistFitAffine δ (lowerTwistFitCut m (G z)) =
      lowerTwistFitAffine δ (straightBaseline (G z))
    rw [hCutBottom (G z) (hs.mp heq)]
  have hOldOutside : EqOn q b (D ∩ Kᶜ) := by
    intro z hz
    have hs : G z ∉ lowerTwistFitSupport := fun h => hz.2 ((hK z).mpr h)
    change lowerTwistFitAffine δ (lowerTwistFitCut m (G z)) =
      lowerTwistFitAffine δ (straightBaseline (G z))
    rw [fit.cut_off_support hs]
  have hRank : ∀ z ∈ D ∩ (planeCoordinates ⁻¹' lens), Injective (fderiv ℝ q z) := by
    intro z hz
    have hSide := (fit.source_side (G z) ((hD z).mp hz.1)).1
    have hFS : F (G z) ∈ planeCoordinates ⁻¹' lens := by
      rw [hFG z]
      exact hz.2
    change Injective (fderiv ℝ ((lowerTwistFitAffine δ ∘ lowerTwistFitCut m) ∘ G) z)
    rw [fderiv_comp z
      ((fit.affine_smooth.comp fit.cut_smooth).differentiable (by simp)).differentiableAt
      (fit.inverse_smooth.differentiable (by simp) z)]
    exact (fit.model_rank (G z) ((hD z).mp hz.1) (hSide.mp hFS)).comp (fit.inverse_rank z)
  obtain ⟨hCont,hZero,hFixed,hFixedOut,hAllRoom,hInt,hSmooth,hRead,hGerm,hFullRank⟩ :=
    nativeWhitneyLowerTwistPastingTarget_holds X β Ψ r V D K b q hβ hOld
      (fit.domain_open.preimage fit.inverse_smooth.continuous)
      (fit.support_compact.image fit.source_smooth.continuous) hSupport hBox hRoom hB hQ
      (fun z hz => ⟨fit.fit_baseline (hDC ((hD z).mp hz)),fit.fit_cut (hDC ((hD z).mp hz))⟩)
      hStart hOldOutside hOnBoundary hRank
  let β' := lowerTwistActualDisk β Ψ δ m
  have hRead' (w : ActualBoundaryTwistStrip.Plane) (hw : w ∈ lowerTwistFitDomain) :
      β' (F w) = lowerTwistFitMap Ψ δ m w := by
    have hFw : F w ∈ D := (hD _).mpr (by rwa [hGF])
    change lowerTwistHomotopy β Ψ D b q (1,F w) = _
    refine (hRead hFw).trans ?_
    change Ψ (lowerTwistFitAffine δ (lowerTwistFitCut m (G (F w)))) = lowerTwistFitMap Ψ δ m w
    rw [hGF]
    rfl
  have hReadAt (z : ℂ) (hz : z ∈ D) : β' z = lowerTwistFitMap Ψ δ m (G z) := by
    exact (congrArg β' (hFG z)).symm.trans (hRead' (G z) ((hD z).mp hz))
  have hSideAt (z : ℂ) (hz : z ∈ D) :
      (z ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ (G z).2) ∧
      (z ∈ planeCoordinates ⁻¹' frontier lens ↔ (G z).2 = 0) := by
    have hs := fit.source_side (G z) ((hD z).mp hz)
    change (F (G z) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ (G z).2) ∧
      (F (G z) ∈ planeCoordinates ⁻¹' frontier lens ↔ (G z).2 = 0) ∧
      (F (G z) ∈ planeCoordinates ⁻¹' interior lens ↔ 0 < (G z).2) at hs
    rw [hFG z] at hs
    exact ⟨hs.1,hs.2.1⟩
  have hOldOfImage (z : ℂ) (hz : z ∈ D) (hLens : z ∈ planeCoordinates ⁻¹' lens)
      (hImage : β' z ∈ β '' (planeCoordinates ⁻¹' lens)) : β' z = β z := by
    rw [hReadAt z hz] at hImage
    have hZeros := (fit.physical_original_disk (G z) (hDC ((hD z).mp hz))).mp hImage
    have he := lowerTwistFitCut_eq_baseline_of_two_zero m (G z)
      ((hSideAt z hz).1.mp hLens) hZeros.1 hZeros.2.1
    rw [hReadAt z hz,lowerTwistFitMap,he]
    exact hStart z hz
  have hFixed' (z : ℂ) (hz : z ∈ planeCoordinates ⁻¹' frontier lens) : β' z = β z :=
    hFixed 1 hz
  have hClean' (z : ℂ) (hz : z ∈ planeCoordinates ⁻¹' frontier lens)
      (y : ℂ) (hy : y ∈ planeCoordinates ⁻¹' lens) (heq : β' z = β' y) : z = y := by
    by_cases hyD : y ∈ D
    · by_cases hzD : z ∈ D
      · have hzLens : z ∈ planeCoordinates ⁻¹' lens := isCompact_lens.isClosed.frontier_subset hz
        have hxy := fit.physical_injective
          ⟨(hD z).mp hzD,(hSideAt z hzD).1.mp hzLens⟩
          ⟨(hD y).mp hyD,(hSideAt y hyD).1.mp hy⟩
          ((hReadAt z hzD).symm.trans (heq.trans (hReadAt y hyD)))
        exact (hFG z).symm.trans ((congrArg F hxy).trans (hFG y))
      · have hzLens : z ∈ planeCoordinates ⁻¹' lens := isCompact_lens.isClosed.frontier_subset hz
        have hImage : β' y ∈ β '' (planeCoordinates ⁻¹' lens) :=
          ⟨z,hzLens,(hFixed' z hz).symm.trans heq⟩
        exact hClean z hz y hy ((hFixed' z hz).symm.trans (heq.trans (hOldOfImage y hyD hy hImage)))
    · have hyK : y ∈ Kᶜ := fun hk => hyD (hSupport hk)
      exact hClean z hz y hy ((hFixed' z hz).symm.trans (heq.trans (hFixedOut 1 hyK)))
  refine ⟨δ,fit,hCont,hZero,hFixed,hFixedOut,?_,hInt,hSmooth,hRead',hGerm,
    hFullRank,hClean',?_,fit.added_finite⟩
  · intro a z hz
    have hv := hAllRoom a z hz
    exact ⟨hv,fun hf => (Set.disjoint_left.mp hAvoid) hv hf⟩
  · intro z hz hzD
    change β' z ∈ sphereSheet ↔
      z ∈ planeCoordinates ⁻¹' frontier lens ∨ z ∈ F '' addedSource m
    rw [hReadAt z hzD,fit.sheet_hits (G z) ((hD z).mp hzD) ((hSideAt z hzD).1.mp hz),
      ← (hSideAt z hzD).2]
    constructor
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr ⟨G z,h,hFG z⟩
    · rintro (h|⟨w,hw,he⟩)
      · exact Or.inl h
      · right
        rw [← he,hGF]
        exact hw

theorem nativeWhitneyGlobalIntegerTwistTarget_of_fit
    (fitTarget : nativeWhitneyLowerTwistFitTarget) : nativeWhitneyGlobalIntegerTwistTarget := by
  intro X _ _ _ _ β Ψ ε tubeTarget sphereSheet forbidden m hβ hOld hClean hSphere hIso
  obtain ⟨r,V,hr,_hrε,hrSmall,hV,_hCenter,hVsub,hExt,hAvoid,hBox,hBoxCompact,hRoom,
    hBaseline,hOldDisk⟩ := hIso
  obtain ⟨δ,twist⟩ := nativeWhitneyGlobalIntegerTwistAtRoom_of_fit fitTarget X β Ψ r V
    sphereSheet forbidden m hβ hOld hClean hr hrSmall hBox hRoom hAvoid hSphere hBaseline hOldDisk
  exact ⟨r,δ,V,hV,hVsub,hBoxCompact,hRoom,hExt,twist⟩

end Poincare4D.ActualNativeWhitneyGlobalIntegerTwist
#print axioms Poincare4D.ActualNativeWhitneyGlobalIntegerTwist.nativeWhitneyGlobalIntegerTwistTarget_of_fit
