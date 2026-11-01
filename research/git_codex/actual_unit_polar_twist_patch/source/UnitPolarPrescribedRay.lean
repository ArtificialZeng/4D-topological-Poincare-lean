import UnitPolarPatchDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitPolarTwistPatch
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualUnitBoundaryPolarRoom ActualIntegerFrequencyTwistPatch ActualImmersionSelfPairs
open ActualDoublePointNormalForm

def rayDirection : ℝ →L[ℝ] Four :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight ClosedBoundaryTwistPatch.e1

def rayCoordinates (epsilon u : ℝ) (r : ℝ) : Four :=
  centeredScale epsilon ![u,r,0,0]

lemma ray_line_hasFDerivAt (u r0 : ℝ) :
    HasFDerivAt (fun r : ℝ => (![u,r,0,0] : Four)) rayDirection r0 := by
  have hd : HasFDerivAt (fun r : ℝ => (![u,0,0,0] : Four)+rayDirection r) rayDirection r0 :=
    rayDirection.hasFDerivAt.const_add (![u,0,0,0] : Four)
  convert hd using 1
  funext r
  ext i
  fin_cases i <;> simp [rayDirection,ClosedBoundaryTwistPatch.e1,smul_eq_mul]

lemma rayCoordinates_smooth (epsilon u : ℝ) : ContDiff ℝ ∞ (rayCoordinates epsilon u) := by
  have hl : ContDiff ℝ ∞ (fun r : ℝ => (![u,r,0,0] : Four)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  exact (scale_smooth epsilon).comp hl

lemma rayCoordinates_hasFDerivAt (epsilon u : ℝ) :
    HasFDerivAt (rayCoordinates epsilon u)
      ((epsilon • ContinuousLinearMap.id ℝ Four).comp rayDirection) 0 :=
  (scale_hasFDerivAt epsilon (![u,0,0,0] : Four)).comp 0 (ray_line_hasFDerivAt u 0)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}

def chartRay (E : PolarRoom cap c theta0 beta a U) (epsilon u : ℝ) (r : ℝ) : X :=
  E.chart (rayCoordinates epsilon u r)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma chart_ray_derivative (E : PolarRoom cap c theta0 beta a U)
    (epsilon u : ℝ) (hs : rayCoordinates epsilon u 0∈E.chart.source) :
    mfderiv 𝓘(ℝ,ℝ) JFour (chartRay E epsilon u) 0=
      (mfderiv sourceModel JFour E.chart (rayCoordinates epsilon u 0)).comp
        ((epsilon • ContinuousLinearMap.id ℝ Four).comp rayDirection) := by
  have hc := E.chart.mdifferentiableAt (by simp) hs
  have hi : MDifferentiableAt 𝓘(ℝ,ℝ) sourceModel (rayCoordinates epsilon u) 0 :=
    (rayCoordinates_hasFDerivAt epsilon u).differentiableAt.mdifferentiableAt
  change mfderiv 𝓘(ℝ,ℝ) JFour (E.chart ∘ rayCoordinates epsilon u) 0=_
  rw [mfderiv_comp 0 hc hi,mfderiv_eq_fderiv,(rayCoordinates_hasFDerivAt epsilon u).fderiv]
  rfl

/-- The literal OLD c-ray and the physical chart ray agree on a GENUINE
open parameter neighborhood, so their TRUE native derivatives agree. -/
lemma actual_prescribed_derivative (E : PolarRoom cap c theta0 beta a U)
    (epsilon : ℝ) (m : ℤ) (u : ℝ)
    (hs : centeredScale epsilon (multiPatch m (u,0))∈E.chart.source) :
    ∃ he : oldPrescribedRay c theta0 beta epsilon u 0=physicalPatch E epsilon m (u,0),
      tangentTransport he (mfderiv 𝓘(ℝ,ℝ) JFour (oldPrescribedRay c theta0 beta epsilon u) 0 1)=
        epsilon • mfderiv sourceModel JFour E.chart
          (centeredScale epsilon (multiPatch m (u,0))) ClosedBoundaryTwistPatch.e1 := by
  have h0 : rayCoordinates epsilon u 0∈E.chart.source := by
    simpa only [multi_bottom,rayCoordinates] using hs
  have hnear : oldPrescribedRay c theta0 beta epsilon u =ᶠ[𝓝 (0 : ℝ)] chartRay E epsilon u := by
    filter_upwards [(rayCoordinates_smooth epsilon u).continuous.continuousAt
      (E.chart.open_source.mem_nhds h0)] with r hr
    exact (actual_ray E epsilon u r hr).symm
  have hd : (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv 𝓘(ℝ,ℝ) JFour (oldPrescribedRay c theta0 beta epsilon u) 0)=
    (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv 𝓘(ℝ,ℝ) JFour (chartRay E epsilon u) 0) := by
    have hcast : (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv 𝓘(ℝ,ℝ) JFour (oldPrescribedRay c theta0 beta epsilon u) 0)=
      (tangentSpaceCast JFour (chartRay E epsilon u 0)
        (oldPrescribedRay c theta0 beta epsilon u 0)).toContinuousLinearMap.comp
        (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv 𝓘(ℝ,ℝ) JFour (chartRay E epsilon u) 0) := hnear.mfderiv_eq
    exact hcast.trans (by rfl)
  have he : oldPrescribedRay c theta0 beta epsilon u 0=physicalPatch E epsilon m (u,0) := by
    rw [physicalPatch,multi_bottom]
    exact (actual_ray E epsilon u 0 h0).symm
  refine ⟨he,?_⟩
  rw [transport_apply]
  calc
    _ = mfderiv 𝓘(ℝ,ℝ) JFour (chartRay E epsilon u) 0 1 :=
      congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L 1) hd
    _ = mfderiv sourceModel JFour E.chart (rayCoordinates epsilon u 0)
        (epsilon • ClosedBoundaryTwistPatch.e1) := by
      rw [chart_ray_derivative E epsilon u h0]
      change mfderiv sourceModel JFour E.chart (rayCoordinates epsilon u 0)
        (epsilon • rayDirection 1)=_
      have hdir : rayDirection (1 : ℝ)=ClosedBoundaryTwistPatch.e1 := by
        change (1 : ℝ) • ClosedBoundaryTwistPatch.e1=ClosedBoundaryTwistPatch.e1
        exact one_smul _ _
      rw [hdir]
    _ = _ := by
      rw [map_smul]
      have hp : rayCoordinates epsilon u 0=centeredScale epsilon (multiPatch m (u,0)) := by
        rw [multi_bottom]
        rfl
      exact congrArg (fun x : Four => epsilon •
        (show Four →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv sourceModel JFour E.chart x)
          ClosedBoundaryTwistPatch.e1) hp

lemma actual_prescribed_normal (E : PolarRoom cap c theta0 beta a U)
    {epsilon : ℝ} (heps : 0<epsilon) (m : ℤ) (u : ℝ)
    (hs : centeredScale epsilon (multiPatch m (u,0))∈E.chart.source) :
    ∃ he : oldPrescribedRay c theta0 beta epsilon u 0=physicalPatch E epsilon m (u,0),
      tangentTransport he (mfderiv 𝓘(ℝ,ℝ) JFour (oldPrescribedRay c theta0 beta epsilon u) 0 1)=
        epsilon • mfderiv sourceModel JFour E.chart
          (centeredScale epsilon (multiPatch m (u,0))) ClosedBoundaryTwistPatch.e1 ∧
      tangentTransport he (mfderiv 𝓘(ℝ,ℝ) JFour (oldPrescribedRay c theta0 beta epsilon u) 0 1) ∉
        (mfderiv planeModel JFour (physicalPatch E epsilon m) (u,0)).range := by
  obtain ⟨he,hd⟩ := actual_prescribed_derivative E epsilon m u hs
  exact ⟨he,hd,by rw [hd];exact scaled_e1_not_tangent E heps m u hs⟩
end Poincare4D.ActualUnitPolarTwistPatch
#print axioms Poincare4D.ActualUnitPolarTwistPatch.actual_prescribed_normal
