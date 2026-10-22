import NativeInverseHelpers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEmbeddedNormalNeighborhood
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ManifoldRelativeCompletion ActualDoublePointNormalForm

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A real native local inverse at an interior target point. It is produced
from the actual native differential, through one actual interior chart and
the already proved smooth coordinate inverse theorem. -/
theorem native_local_inverse
    (H : ℂ × ℂ → X) (T : Set (ℂ × ℂ)) (hT : IsOpen T)
    (hH : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H T) (p : ℂ × ℂ) (hp : p ∈ T)
    (hint : JFour.IsInteriorPoint (H p))
    (L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hL : mfderiv (IPlane.prod IPlane) JFour H p = L.toContinuousLinearMap) :
    ∃ C : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
      p ∈ C.source ∧ EqOn H C C.source ∧ C.source ⊆ T := by
  let e := nativeInteriorChart (H p)
  have he : H p ∈ e.source := mem_nativeInteriorChart_source (H p) hint
  let D : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Ambient := (chartMDifferentiable e).mfderiv he
  let F : Ambient → Ambient := fun u => e (H (p+u))
  let V : Set Ambient := (fun u => p+u) ⁻¹' (T ∩ H ⁻¹' e.source)
  have hV : IsOpen V :=
    (hH.continuousOn.isOpen_inter_preimage hT e.open_source).preimage
      (continuous_const.add continuous_id)
  have h0V : (0 : Ambient) ∈ V := by simpa only [V,mem_preimage,add_zero,mem_inter_iff] using ⟨hp,he⟩
  have hFs : ContDiffOn ℝ ∞ F V := by
    intro u hu
    have hc := e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hu.2)
    have hh := hH.contMDiffAt (hT.mem_nhds hu.1)
    exact ((hc.comp (p+u) hh).comp u (shift_contMDiff p u)).contDiffAt.contDiffWithinAt
  have hHder : HasMFDerivAt (IPlane.prod IPlane) JFour H (p+(0 : Ambient)) L.toContinuousLinearMap := by
    rw [add_zero,← hL]
    exact (hH.contMDiffAt (hT.mem_nhds hp)).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have hshiftH := hHder.comp 0 (shift_has_native_derivative p)
  have heder : HasMFDerivAt JFour ICoord e (H (p+(0 : Ambient))) D.toContinuousLinearMap := by
    rw [add_zero]
    change HasMFDerivAt JFour ICoord e (H p) (mfderiv JFour ICoord e (H p))
    exact (e.mdifferentiableAt (by simp) he).hasMFDerivAt
  have hchain := heder.comp 0 hshiftH
  have hcoord : (show Ambient →L[ℝ] Ambient from mfderiv ICoord ICoord F 0) =
      (L.trans D).toContinuousLinearMap := by
    have h := hchain.mfderiv
    change (show Ambient →L[ℝ] Ambient from mfderiv ICoord ICoord F 0) =
      D.toContinuousLinearMap.comp (L.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ Ambient)) at h
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have hFD : (fderiv ℝ F 0).IsInvertible := by
    refine ⟨L.trans D,?_⟩
    rw [mfderiv_eq_fderiv] at hcoord
    exact hcoord.symm
  obtain ⟨P,hP0,hPF⟩ := smooth_inverse_on_open F V hV h0V hFs hFD
  let R := restrictCoordinateDiffeomorph P V
  have hR0 : (0 : Ambient) ∈ R.source := by
    refine ⟨hP0,?_⟩
    rw [hV.interior_eq]
    exact h0V
  have hRF (u : Ambient) : R u = F u := hPF u
  let C := ((sourceTranslation p).trans R).trans e.symm
  have hpC : p ∈ C.source := by
    refine ⟨⟨mem_univ _,?_⟩,?_⟩
    · change p-p ∈ R.source
      simpa only [sub_self] using hR0
    · change R (p-p) ∈ e.target
      rw [sub_self,hRF]
      simpa only [F,add_zero] using e.map_source he
  have hsource (q : Ambient) (hq : q ∈ C.source) : p+(q-p) ∈ T ∩ H ⁻¹' e.source :=
    restrictCoordinateDiffeomorph_source P V hq.1.2
  have hcancel (q : Ambient) : p+(q-p) = q := by abel
  refine ⟨C,hpC,?_,?_⟩
  · intro q hq
    have hqchart : H q ∈ e.source := by
      have h := (hsource q hq).2
      change H (p+(q-p)) ∈ e.source at h
      rw [hcancel] at h
      exact h
    change H q = e.symm (R (q-p))
    rw [hRF]
    change H q = e.symm (e (H (p+(q-p))))
    rw [hcancel]
    exact (e.toOpenPartialHomeomorph.left_inv hqchart).symm
  · intro q hq
    simpa only [hcancel] using (hsource q hq).1

end Poincare4D.ActualEmbeddedNormalNeighborhood
