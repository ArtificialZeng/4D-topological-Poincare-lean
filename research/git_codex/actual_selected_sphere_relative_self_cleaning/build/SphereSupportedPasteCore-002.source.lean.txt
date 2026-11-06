import SphereSupportedPasteLiteral

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning

open Set Function Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)

theorem actual_sphere_supported_paste : sphereSupportedPasteTarget := by
  classical
  intro X _ _ _ _ S hS pole e hSource hTarget C hC β hβ Hplane hEndpoints hFixed
  let K : Set (CellBoundary 3) := e.symm '' C
  have hTargetAll (z : ℂ) : z ∈ e.target := hTarget.symm ▸ mem_univ z
  have hK : IsCompact K :=
    hC.image_of_continuousOn (e.symm.contMDiffOn.continuousOn.mono fun z _ => hTargetAll z)
  have hKSource : K ⊆ e.source := by
    rintro _ ⟨z, _, rfl⟩
    exact e.toPartialEquiv.map_target (hTargetAll z)
  have hPole : pole ∉ K := by
    intro hp
    have hs := hKSource hp
    simp [hSource] at hs
  have hOpen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  let S' : CellBoundary 3 → X := fun p =>
    if p ∈ e.source then β (e p) else S p
  let Hfun : unitInterval × CellBoundary 3 → X := fun q =>
    if q.2 ∈ e.source then Hplane (q.1,e q.2) else S q.2
  have hChart (p : CellBoundary 3) (hp : p ∈ e.source) : S' p = β (e p) := by
    exact ite_eq_left hp
  have hChartGerm (p : CellBoundary 3) (hp : p ∈ e.source) :
      S' =ᶠ[𝓝 p] β ∘ e := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact hChart q hq
  have hHChart (t : unitInterval) (z : ℂ) : Hfun (t,e.symm z) = Hplane (t,z) := by
    have hz : e.symm z ∈ e.source := e.toPartialEquiv.map_target (hTargetAll z)
    have hr : e (e.symm z) = z := e.toPartialEquiv.right_inv (hTargetAll z)
    exact (ite_eq_left hz).trans (congrArg (fun w => Hplane (t,w)) hr)
  have hHFixed (t : unitInterval) (p : CellBoundary 3) (hpK : p ∉ K) : Hfun (t,p) = S p := by
    by_cases hp : p ∈ e.source
    · have heC : e p ∉ C := fun hc => hpK ⟨e p,hc,e.toPartialEquiv.left_inv hp⟩
      exact (ite_eq_left hp).trans ((hFixed t (e p) heC).trans
        (congrArg S (e.toPartialEquiv.left_inv hp)))
    · exact ite_eq_right hp
  have hEnd (p : CellBoundary 3) : Hfun (0,p) = S p ∧ Hfun (1,p) = S' p := by
    by_cases hp : p ∈ e.source
    · exact ⟨(ite_eq_left hp).trans ((hEndpoints (e p)).1.trans
                (congrArg S (e.toPartialEquiv.left_inv hp))),
              (ite_eq_left hp).trans ((hEndpoints (e p)).2.trans (hChart p hp).symm)⟩
    · simp only [Hfun, S', ite_eq_right hp, and_self]
  have hSGerm (p : CellBoundary 3) (hpK : p ∉ K) : S' =ᶠ[𝓝 p] S := by
    filter_upwards [hOpen.mem_nhds hpK] with q hq
    exact (hEnd q).2.symm.trans (hHFixed 1 q hq)
  have hESmooth (p : CellBoundary 3) (hp : p ∈ e.source) :
      ContMDiffAt SphereModel IPlane ∞ e p :=
    e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)
  have hSSmooth : ContMDiff SphereModel JFour ∞ S' := by
    intro p
    by_cases hp : p ∈ e.source
    · exact ((hβ (e p)).comp p (hESmooth p hp)).congr_of_eventuallyEq (hChartGerm p hp)
    · exact (hS p).congr_of_eventuallyEq (hSGerm p fun h => hp (hKSource h))
  have hSRank (hSrank : ∀ p, Injective (mfderiv SphereModel JFour S p))
      (hβrank : ∀ z, Injective (mfderiv IPlane JFour β z)) (p : CellBoundary 3) :
      Injective (mfderiv SphereModel JFour S' p) := by
    by_cases hp : p ∈ e.source
    · have hLocal := PartialDiffeomorph.isLocalDiffeomorphAt SphereModel IPlane ∞ e hp
      have heRank : Injective (mfderiv SphereModel IPlane e p) :=
        (hLocal.mfderivToContinuousLinearEquiv (by simp)).injective
      rw [(hChartGerm p hp).mfderiv_eq,
        mfderiv_comp p ((hβ (e p)).mdifferentiableAt (by simp))
          ((hESmooth p hp).mdifferentiableAt (by simp))]
      exact (hβrank (e p)).comp heRank
    · rw [(hSGerm p fun h => hp (hKSource h)).mfderiv_eq]
      exact hSrank p
  have hSInterior (hSInt : ∀ p, JFour.IsInteriorPoint (S p))
      (hβInt : ∀ z, JFour.IsInteriorPoint (β z)) (p : CellBoundary 3) :
      JFour.IsInteriorPoint (S' p) := by
    by_cases hp : p ∈ e.source
    · rw [hChart p hp]
      exact hβInt (e p)
    · rw [(hSGerm p fun h => hp (hKSource h)).eq_of_nhds]
      exact hSInt p
  have hHContinuous : Continuous Hfun := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : q.2 ∈ e.source
    · have heAt : ContinuousAt e q.2 :=
        e.contMDiffOn.continuousOn.continuousAt (e.open_source.mem_nhds hq)
      have hCoordinates : ContinuousAt (fun r : unitInterval × CellBoundary 3 => (r.1,e r.2)) q :=
        continuousAt_fst.prodMk (heAt.comp continuousAt_snd)
      refine (Hplane.continuous.continuousAt.comp hCoordinates).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds hq)] with r hr
      exact ite_eq_left (show r.2 ∈ e.source from hr)
    · have hqK : q.2 ∉ K := fun h => hq (hKSource h)
      have hOld : ContinuousAt (S ∘ Prod.snd : unitInterval × CellBoundary 3 → X) q :=
        hS.continuous.continuousAt.comp continuousAt_snd
      refine hOld.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hOpen.mem_nhds hqK)] with r hr
      exact hHFixed r.1 r.2 hr
  refine ⟨hK,hKSource,hPole,S',hSSmooth,?_,hChart,hSGerm,hSRank,hSInterior,
    ⟨Hfun,hHContinuous⟩,hHChart,hEnd,hHFixed,?_,?_⟩
  · intro z
    exact (hChart _ (e.toPartialEquiv.map_target (hTargetAll z))).trans
      (congrArg β (e.toPartialEquiv.right_inv (hTargetAll z)))
  · intro t p hp
    filter_upwards [hOpen.mem_nhds hp] with q hq
    exact hHFixed t q hq
  · intro hSInt hHInt t p
    change JFour.IsInteriorPoint (Hfun (t,p))
    by_cases hp : p ∈ K
    · rcases hp with ⟨z,hz,rfl⟩
      rw [hHChart]
      exact hHInt t z hz
    · rw [hHFixed t p hp]
      exact hSInt p

theorem actual_sphere_supported_paste_literal : sphereSupportedPasteLiteralTarget :=
  sphereSupportedPaste_exact.mp actual_sphere_supported_paste

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning

#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_sphere_supported_paste
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_sphere_supported_paste_literal
