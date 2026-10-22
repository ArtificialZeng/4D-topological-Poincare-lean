import OriginalFrontierInjection

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.ActualEmbeddedCollarGenericDisk
open WholeWhitneyCollar ManifoldRelativeImmersion ManifoldRelativeCompletion
open ActualCollarImmersionBridge
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Local form of the native left-inverse IFT argument: only the actual
smooth germ at this point is required, since a collar is smooth on its domain. -/
theorem exists_open_injOn_of_native_rank_at (d : ℂ→X) (x : ℂ)
    (hd : ContMDiffAt IPlane JFour ∞ d x)
    (himm : Injective (mfderiv IPlane JFour d x))
    (hinterior : JFour.IsInteriorPoint (d x)) :
    ∃ V : Set ℂ, IsOpen V ∧ x∈V ∧ InjOn d V := by
  let e := nativeInteriorChart (d x)
  have hx : d x∈e.source := mem_nativeInteriorChart_source (d x) hinterior
  let c := e ∘ d
  have hc : ContDiffAt ℝ ∞ c x :=
    ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)).comp x hd).contDiffAt
  have hi : Injective (fderiv ℝ c x) := chart_injective_derivative e d hx himm
  obtain ⟨L,hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let f := L ∘ c
  have hf : ContDiffAt ℝ ∞ f x := L.contDiff.contDiffAt.comp x hc
  have hlinear : L.comp (fderiv ℝ c x)=ContinuousLinearMap.id ℝ ℂ := by
    ext v
    exact hL v
  have hf' : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ ℂ : ℂ→L[ℝ] ℂ) x := by
    change HasFDerivAt (L ∘ c) (ContinuousLinearMap.id ℝ ℂ) x
    rw [←hlinear]
    exact L.hasFDerivAt.comp x (hc.differentiableAt (by simp)).hasFDerivAt
  let E := hf.toOpenPartialHomeomorph f hf' (by simp)
  refine ⟨E.source,E.open_source,hf.mem_toOpenPartialHomeomorph_source hf' (by simp),?_⟩
  intro y hy z hz hyz
  apply E.injOn hy hz
  change L (e (d y))=L (e (d z))
  rw [hyz]

/-- Transfer the actual local statement with the real CLE, never the
topological Lens/disk comparison. -/
theorem exists_open_injOn_plane (f : Plane→X) (x : Plane)
    (hf : ContMDiffAt planeModel JFour ∞ f x)
    (hr : Injective (mfderiv planeModel JFour f x))
    (hi : JFour.IsInteriorPoint (f x)) :
    ∃ V : Set Plane, IsOpen V ∧ x∈V ∧ InjOn f V := by
  let z := planeCoordinates.symm x
  have hz : planeCoordinates z=x := planeCoordinates.apply_symm_apply x
  obtain ⟨U,hUo,hzU,hUinj⟩ := exists_open_injOn_of_native_rank_at (f ∘ planeCoordinates) z
    (smooth_to_complex f z (hz.symm ▸ hf))
    (rank_to_complex f z (hz.symm ▸ hf) (hz.symm ▸ hr)) (by simpa only [comp_apply,hz] using hi)
  refine ⟨planeCoordinates.symm⁻¹'U,hUo.preimage planeCoordinates.symm.continuous,hzU,?_⟩
  intro a ha b hb he
  apply planeCoordinates.symm.injective
  apply hUinj ha hb
  simpa only [comp_apply,planeCoordinates.apply_symm_apply] using he

end Poincare4D.ActualEmbeddedCollarGenericDisk
