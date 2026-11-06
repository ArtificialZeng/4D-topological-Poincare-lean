import NativeWhitneyLowerTwistPastingTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerTwistPasting
open WholeWhitneyCollar (lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox)

private theorem lowerTwistClosedBox_convex (r : ℝ) : Convex ℝ (lowerTwistClosedBox r) :=
  ((convex_closedBall (1/2 : ℝ) r).prod (convex_closedBall (0 : ℝ) r)).prod
    ((convex_closedBall (0 : ℝ) r).prod (convex_closedBall (0 : ℝ) r))

private theorem interpolate_mem {r : ℝ} {b q : ℂ → LowerTwistSource}
    (p : unitInterval × ℂ) (hb : b p.2 ∈ lowerTwistClosedBox r)
    (hq : q p.2 ∈ lowerTwistClosedBox r) :
    lowerTwistInterpolate b q p ∈ lowerTwistClosedBox r :=
  lowerTwistClosedBox_convex r hb hq (sub_nonneg.mpr p.1.property.2)
    p.1.property.1 (sub_add_cancel _ _)

private theorem interpolate_old {b q : ℂ → LowerTwistSource}
    (a : unitInterval) (z : ℂ) (heq : q z = b z) :
    lowerTwistInterpolate b q (a,z) = b z := by
  simp only [lowerTwistInterpolate,heq,← add_smul,sub_add_cancel,one_smul]

private theorem interpolate_zero (b q : ℂ → LowerTwistSource) (z : ℂ) :
    lowerTwistInterpolate b q (0,z) = b z := by
  simp [lowerTwistInterpolate]

private theorem interpolate_one (b q : ℂ → LowerTwistSource) (z : ℂ) :
    lowerTwistInterpolate b q (1,z) = q z := by
  simp [lowerTwistInterpolate]

private theorem lowerTwistInterpolate_continuous {b q : ℂ → LowerTwistSource}
    (hb : Continuous b) (hq : Continuous q) : Continuous (lowerTwistInterpolate b q) := by
  have htime : Continuous (fun p : unitInterval × ℂ => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub htime).smul (hb.comp continuous_snd)).add
    (htime.smul (hq.comp continuous_snd))

theorem nativeWhitneyLowerTwistPastingTarget_holds : nativeWhitneyLowerTwistPastingTarget := by
  intro X _ _ _ _ β Ψ r V D K b q hβ hOld hD hK hKD hBox hV hb hq hCoordinates
    hBaseline hSupport hBoundary hRank
  dsimp only
  have hΨ : Ψ.toOpenPartialHomeomorph.MDifferentiable LowerTwistModel JFour :=
    ⟨Ψ.contMDiffOn.mdifferentiableOn (by simp),Ψ.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  have hInside (x : LowerTwistSource) (hx : x ∈ Ψ.source) :
      JFour.IsInteriorPoint (Ψ x) :=
    (hΨ.mdifferentiableAt hx).isInteriorPoint_of_surjective_mfderiv
      (hΨ.mfderiv_surjective hx) BoundarylessManifold.isInteriorPoint
  have hCoordinatesAll (p : unitInterval × ℂ) (hp : p.2 ∈ D) :
      lowerTwistInterpolate b q p ∈ lowerTwistClosedBox r :=
    interpolate_mem p (hCoordinates _ hp).1 (hCoordinates _ hp).2
  have hLocal (p : unitInterval × ℂ) (hp : p.2 ∈ D) :
      lowerTwistHomotopy β Ψ D b q p = Ψ (lowerTwistInterpolate b q p) := by
    simp [lowerTwistHomotopy,hp]
  have hAgree (a : unitInterval) (z : ℂ)
      (heq : z ∈ D → q z = b z) :
      lowerTwistHomotopy β Ψ D b q (a,z) = β z := by
    by_cases hz : z ∈ D
    · rw [hLocal (a,z) hz,interpolate_old a z (heq hz),hBaseline z hz]
    · simp [lowerTwistHomotopy,hz]
  have hOutside (a : unitInterval) (z : ℂ) (hz : z ∈ Kᶜ) :
      lowerTwistHomotopy β Ψ D b q (a,z) = β z :=
    hAgree a z (fun h => hSupport ⟨h,hz⟩)
  have hEnd (z : ℂ) (hz : z ∈ D) :
      lowerTwistHomotopy β Ψ D b q (1,z) = Ψ (q z) := by
    rw [hLocal (1,z) hz,interpolate_one]
  have hOffGerm (z : ℂ) (hz : z ∈ Kᶜ) :
      (fun w => lowerTwistHomotopy β Ψ D b q (1,w)) =ᶠ[𝓝 z] β := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact hOutside 1 w hw
  have hOnGerm (z : ℂ) (hz : z ∈ D) :
      (fun w => lowerTwistHomotopy β Ψ D b q (1,w)) =ᶠ[𝓝 z] (Ψ ∘ q) := by
    filter_upwards [hD.mem_nhds hz] with w hw
    exact hEnd w hw
  have hContinuous : Continuous (lowerTwistHomotopy β Ψ D b q) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.2 ∈ D
    · have hinner := (lowerTwistInterpolate_continuous hb.continuous hq.continuous).continuousAt (x:=p)
      have hout := Ψ.contMDiffOn.continuousOn.continuousAt
        (Ψ.open_source.mem_nhds (hBox (hCoordinatesAll p hp)))
      apply (hout.comp hinner).congr
      filter_upwards [(hD.preimage continuous_snd).mem_nhds hp] with w hw
      exact (hLocal w hw).symm
    · have hpK : p.2 ∈ Kᶜ := fun hk => hp (hKD hk)
      apply (hβ.continuous.comp continuous_snd).continuousAt.congr
      filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hpK] with w hw
      exact (hOutside w.1 w.2 hw).symm
  refine ⟨hContinuous,?_,?_,hOutside,?_,?_,?_,hEnd,hOffGerm,?_⟩
  · intro z
    by_cases hz : z ∈ D
    · rw [hLocal (0,z) hz,interpolate_zero,hBaseline z hz]
    · simp [lowerTwistHomotopy,hz]
  · intro a z hz
    exact hAgree a z (fun h => hBoundary ⟨h,hz⟩)
  · intro a z hz
    rw [hLocal (a,z) hz]
    exact hV ⟨_,hCoordinatesAll (a,z) hz,rfl⟩
  · intro a z hz
    by_cases hd : z ∈ D
    · rw [hLocal (a,z) hd]
      exact hInside _ (hBox (hCoordinatesAll (a,z) hd))
    · rw [show lowerTwistHomotopy β Ψ D b q (a,z) = β z by simp [lowerTwistHomotopy,hd]]
      exact (hOld z hz).2
  · intro z
    by_cases hz : z ∈ D
    · have hqs := hBox (hCoordinates z hz).2
      have hi : ContMDiffAt IPlane LowerTwistModel ∞ q z := hq.contMDiff.contMDiffAt
      have hout := Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hqs)
      exact (hout.comp z hi).congr_of_eventuallyEq (hOnGerm z hz)
    · exact (hβ z).congr_of_eventuallyEq (hOffGerm z (fun hk => hz (hKD hk)))
  · intro z hz
    by_cases hd : z ∈ D
    · have hqs := hBox (hCoordinates z hd).2
      have hi : ContMDiffAt IPlane LowerTwistModel ∞ q z := hq.contMDiff.contMDiffAt
      have hdiff := hi.mdifferentiableAt (by simp)
      rw [(hOnGerm z hd).mfderiv_eq,mfderiv_comp z (Ψ.mdifferentiableAt (by simp) hqs) hdiff,mfderiv_eq_fderiv]
      exact (hΨ.mfderiv_injective hqs).comp (hRank z ⟨hd,hz⟩)
    · rw [(hOffGerm z (fun hk => hd (hKD hk))).mfderiv_eq]
      exact (hOld z hz).1

end Poincare4D.ActualNativeWhitneyLowerTwistPasting
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistPasting.nativeWhitneyLowerTwistPastingTarget_holds
