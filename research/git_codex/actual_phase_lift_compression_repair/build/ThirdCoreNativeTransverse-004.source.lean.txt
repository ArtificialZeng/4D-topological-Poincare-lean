import ThirdCoreNativeCoordinates

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (ICoord JFour)
open ActualPhaseLiftCompression

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The derivative of the actual chart has the derivative of its inverse as a left inverse. -/
theorem chart_derivative_injective
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) {z : ℂ × ℂ} (hz : z∈c.source) :
    Injective (mfderiv ICoord JFour c z) := by
  have hg : c.symm ∘ c =ᶠ[𝓝 z] id := by
    filter_upwards [c.open_source.mem_nhds hz] with x hx
    exact c.left_inv hx
  have he : (mfderiv JFour ICoord c.symm (c z)).comp (mfderiv ICoord JFour c z)=
      ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
    rw [← mfderiv_comp z (c.symm.mdifferentiableAt (by simp) (c.map_source hz))
      (c.mdifferentiableAt (by simp) hz),hg.mfderiv_eq,mfderiv_id]
    rfl
  intro a b hab
  have hh := congrArg (mfderiv JFour ICoord c.symm (c z)) hab
  have ha := congrArg (fun L : (ℂ × ℂ)→L[ℝ](ℂ × ℂ) => L a) he
  have hb := congrArg (fun L : (ℂ × ℂ)→L[ℝ](ℂ × ℂ) => L b) he
  exact ha.symm.trans (hh.trans hb)

theorem native_track_transverse
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (negative : Bool)
    (hz : (((crossingAngles negative).1:ℂ),((crossingAngles negative).2:ℂ))∈c.source) :
    MDifferentiableAt 𝓘(ℝ,E2) JFour (nativeTrack c negative) nativeCrossing ∧
    NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
      (originalTorusPatch c (crossingAngles negative).1 (-(crossingAngles negative).2))
      (nativeTrack c negative) 0 nativeCrossing := by
  let u := (crossingAngles negative).1
  let v := (crossingAngles negative).2
  let z : ℂ × ℂ := ((u:ℂ),(v:ℂ))
  let g : E2 → ℂ × ℂ := fun x => markedTrack negative (e2Prod x)
  have hg0 : g nativeCrossing=z := by
    change markedTrack negative (e2Prod (e2Prod.symm (1/8,7/36)))=z
    rw [ContinuousLinearEquiv.apply_symm_apply,markedTrack_crossing]
  have hg : MDifferentiableAt 𝓘(ℝ,E2) ICoord g nativeCrossing :=
    ((markedTrack_smooth negative).comp e2Prod.contDiff).contMDiff.mdifferentiableAt (by simp)
  have hcz := c.mdifferentiableAt (by simp) hz
  have hcg : MDifferentiableAt ICoord JFour c (g nativeCrossing) := by
    simpa only [hg0] using hcz
  have hN : MDifferentiableAt 𝓘(ℝ,E2) JFour (nativeTrack c negative) nativeCrossing :=
    hcg.comp nativeCrossing hg
  have hS : originalTorusPatch c u (-v) = c ∘ angularCoordinates u v := by
    funext x
    simp only [originalTorusPatch,angularCoordinates,Function.comp_apply,Circle.coe_neg,neg_mul,neg_neg]
  have ha0 : angularCoordinates u v 0=z := angularCoordinates_zero u v
  have ha : MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) ICoord (angularCoordinates u v) 0 :=
    (angularCoordinates_smooth u v).contMDiff.mdifferentiableAt (by simp)
  have hca : MDifferentiableAt ICoord JFour c (angularCoordinates u v 0) := by
    simpa only [ha0] using hcz
  let C : (ℂ × ℂ)→L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv ICoord JFour c z
  let D := (trackDerivative (1/8,7/36)).comp e2Prod.toContinuousLinearMap
  let A : (ℝ × ℝ)→L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (originalTorusPatch c u (-v)) 0
  let B : E2→L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv 𝓘(ℝ,E2) JFour (nativeTrack c negative) nativeCrossing
  have hA : A=C.comp (angularColumns u v) := by
    dsimp [A,C]
    rw [hS,mfderiv_comp 0 hca ha,ha0,mfderiv_eq_fderiv,angularCoordinates_derivative]
    rfl
  have hB : B=C.comp ((normalColumns u v).comp D) := by
    change mfderiv 𝓘(ℝ,E2) JFour (c ∘ g) nativeCrossing = _
    rw [mfderiv_comp nativeCrossing hcg hg,hg0,mfderiv_eq_fderiv]
    change C.comp (fderiv ℝ (fun x : E2 => markedTrack negative (e2Prod x)) nativeCrossing) = _
    rw [markedTrack_E2_derivative]
    rfl
  have hD : Injective D := by
    have hd : Injective (trackDerivative (1/8,7/36)) := by
      rw [← (trackRadii_hasFDerivAt (1/8,7/36)).fderiv]
      exact (trackRadii_rank _ (by norm_num)).injective
    exact hd.comp e2Prod.injective
  have hC : Injective C := chart_derivative_injective c hz
  let F := A.coprod B
  have hF : Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have hsum : angularColumns u v x.1 + normalColumns u v (D x.2)=0 := by
      apply hC
      rw [map_zero,map_add]
      simpa only [F,ContinuousLinearMap.coprod_apply,hA,hB,ContinuousLinearMap.comp_apply] using hx
    obtain ⟨h1,h2⟩ := angular_normal_kernel u v x.1 (D x.2) hsum
    exact Prod.ext h1 (hD (h2.trans (map_zero D).symm))
  have hd : Module.finrank ℝ ((ℝ × ℝ) × E2)=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [E2,Module.finrank_prod]
  let L := (F.toLinearMap.linearEquivOfInjective hF hd).toContinuousLinearEquiv
  have hmeet : originalTorusPatch c u (-v) 0=nativeTrack c negative nativeCrossing := by
    rw [hS]
    change c (angularCoordinates u v 0)=c (g nativeCrossing)
    rw [ha0,hg0]
  refine ⟨hN,hmeet,L,?_⟩
  intro a b
  rw [same_point_tangent_transport]
  rfl
end Poincare4D.ActualThirdCoreTrack
