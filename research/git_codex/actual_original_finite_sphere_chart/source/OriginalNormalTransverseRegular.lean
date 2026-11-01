import OriginalNormalTransverseLinear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalFiniteSphereChart
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree DifferentialGeometry.Topology
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion NormalTubeParallelTransversality ActualOriginalNormalTubeCollapse
open ActualWhitneyMeetingEndpointSignComparison ActualTransverseSphereCornerChart
open TransverseSphereIntersections ActualMorseSphereNormalFraming ActualSheetCoefficients
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Actual original transversality supplies the regularity needed by the true local-degree formula. -/
theorem originalTransverseNormalTarget_holds : originalTransverseNormalTarget := by
  intro X _ _ _ _ r s O T Q S a b u v h ht
  let G := fun z : CellBoundary 3=>ambientNormal Q S (normalSlice O T a z)
  let M := fun z : Sphere=>ambientNormal Q S (sliceMap O T a z)
  let p := sourceSphere u
  let c := chartAt E p
  have hxQ : normalSlice O T a u∈Q := h ▸ (S (b,v)).property
  have hnsm := ambientNormal_smoothAt Q S hxQ
  have hfsm := (normalSlice_smooth O T a).contMDiffAt (x:=u)
  have hG : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ G u := hnsm.comp u hfsm
  have hGD : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) G u).IsInvertible := by
    change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ambientNormal Q S ∘ normalSlice O T a) u).IsInvertible
    rw [mfderiv_comp u (hnsm.mdifferentiableAt (by simp)) (hfsm.mdifferentiableAt (by simp))]
    exact original_transverse_normal_derivative_invertible O T Q S a b u v h ht
  have hmetric : ContMDiff 𝓘(ℝ,E) JFour ∞ (sliceMap O T a) :=
    (normalSlice_smooth O T a).comp cellSphereDiffeomorph.symm.contMDiff
  have hpQ : sliceMap O T a p∈Q := by rw [show p=sourceSphere u from rfl,sliceMap_source]; exact hxQ
  have hM : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ M p :=
    (ambientNormal_smoothAt Q S hpQ).comp p hmetric.contMDiffAt
  have hrepr :
      representDerivative (chartTangentEquiv 𝓘(ℝ,E) p).symm (chartTangentEquiv 𝓘(ℝ,E) (M p))
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) M p)=
        representDerivative (chartTangentEquiv 𝓘(ℝ,E) u).symm (chartTangentEquiv 𝓘(ℝ,E) (G u))
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) G u) :=
    equalSet_map_represented_derivative 𝓘(ℝ,E) 𝓘(ℝ,E) cellBoundary3_set_eq_sphere G u
  have hRi : (representDerivative (chartTangentEquiv 𝓘(ℝ,E) p).symm
      (chartTangentEquiv 𝓘(ℝ,E) (M p)) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) M p)).IsInvertible := by
    rw [hrepr]
    exact (ContinuousLinearMap.isInvertible_equiv (f:=chartTangentEquiv 𝓘(ℝ,E) (G u))).comp
      (hGD.comp (ContinuousLinearMap.isInvertible_equiv (f:=(chartTangentEquiv 𝓘(ℝ,E) u).symm)))
  have hd := represented_derivative_eq_written 𝓘(ℝ,E) 𝓘(ℝ,E) M p
    (hM.mdifferentiableAt (by simp))
  rw [hd] at hRi
  have hψI : (fderiv ℝ (M ∘ c.symm) (c p)).IsInvertible := by
    simpa only [c,writtenInExtChartAt,Function.comp_assoc,mfld_simps] using hRi
  have hpc : p∈c.source := mem_chart_source E p
  have hcsm : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm (c p) :=
    (contMDiffOn_chart_symm (I:=𝓘(ℝ,E)) (n:=∞) (x:=p) (c p) (c.map_source hpc)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hpc))
  have hM' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ M (c.symm (c p)) := by rw [c.left_inv hpc]; exact hM
  have hψ : ContDiffAt ℝ ∞ (M ∘ c.symm) (c p) := (hM'.comp (c p) hcsm).contDiffAt
  have hdN : HasFDerivAt (fun z=>M (c.symm z)-b.val) (fderiv ℝ (M ∘ c.symm) (c p)) (c p) :=
    (hψ.differentiableAt (by simp)).hasFDerivAt.sub_const b.val
  have hiN : (fderiv ℝ (fun z=>M (c.symm z)-b.val) (c p)).IsInvertible := by
    rw [hdN.fderiv]
    exact hψI
  have hdet : LinearMap.det (fderiv ℝ (fun z=>M (c.symm z)-b.val) (c p)).toLinearMap≠0 := by
    obtain ⟨A,hA⟩ := hiN
    rw [←hA]
    exact A.toLinearEquiv.isUnit_det'.ne_zero
  exact ⟨hdN.differentiableAt,hiN,hdet⟩

end Poincare4D.ActualOriginalFiniteSphereChart
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.originalTransverseNormalTarget_holds
