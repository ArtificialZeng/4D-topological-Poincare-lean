import NativeTubeRoleNormalSigns
import OriginalFiniteTargetChartMain
import OriginalTransverseNormalMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualIntersectionSign ActualSheetCoefficients
open ActualSphereHomologyOutwardComparison ActualSphereChartLocalIndex
open ActualOriginalFiniteSphereChart ActualMorseSphereNormalFraming TransverseSphereIntersections
open ActualSphereFiniteLocalDegree ActualNativeTubeRoleSymmetry
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

omit [T2Space X] in
/-- The computed native normal derivative is exactly the written derivative
in the SAME metric-sphere source chart used by actual local homology. -/
theorem actual_native_reading_eq_fderiv (u v : CellBoundary 3)
    (h : normalSlice O T a u = normalSlice Q S b v) :
    nativeNormalReadingDerivative O T Q S a b u v =
      fderiv ℝ (fun z => ambientNormal Q S
        (sliceMap O T a ((chartAt NativeTwo (sourceSphere u)).symm z)) - b.val)
        ((chartAt NativeTwo (sourceSphere u)) (sourceSphere u)) := by
  let f := sliceMap O T a
  let p := sourceSphere u
  let M := fun z : CleanSphereArcs.SphereTwo => ambientNormal Q S (f z)
  let c := chartAt NativeTwo p
  have hpoint : f p = normalSlice Q S b v := (sliceMap_source O T a u).trans h
  have hQ : f p ∈ Q := hpoint ▸ (S (b,v)).property
  have hn := ambientNormal_smoothAt Q S hQ
  have hf : ContMDiff 𝓘(ℝ,NativeTwo) JFour ∞ f :=
    (normalSlice_smooth O T a).comp cellSphereDiffeomorph.symm.contMDiff
  have hM : ContMDiffAt 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) ∞ M p := hn.comp p hf.contMDiffAt
  have hchain := mfderiv_comp p (hn.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hread : normalReadCoordinates Q S b v =
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) (ambientNormal Q S (f p))).toContinuousLinearMap.comp
        ((mfderiv JFour 𝓘(ℝ,NativeTwo) (ambientNormal Q S) (f p)).comp
          (chartTangentEquiv JFour (f p)).symm.toContinuousLinearMap) := by
    rw [hpoint]
    rfl
  have hrepr : nativeNormalReadingDerivative O T Q S a b u v =
      representDerivative (chartTangentEquiv 𝓘(ℝ,NativeTwo) p).symm
        (chartTangentEquiv 𝓘(ℝ,NativeTwo) (M p))
        (mfderiv 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) M p) := by
    unfold nativeNormalReadingDerivative
    rw [hread]
    change _ = representDerivative _ _
      (mfderiv 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) (ambientNormal Q S ∘ f) p)
    rw [hchain]
    apply ContinuousLinearMap.ext
    intro z
    change (NormedSpace.fromTangentSpace (𝕜:=ℝ) (M p))
      (mfderiv JFour 𝓘(ℝ,NativeTwo) (ambientNormal Q S) (f p)
        ((chartTangentEquiv JFour (f p)).symm
          ((chartTangentEquiv JFour (f p))
            (mfderiv 𝓘(ℝ,NativeTwo) JFour f p ((chartTangentEquiv 𝓘(ℝ,NativeTwo) p).symm z))))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    simp only [representDerivative,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      chartTangentEquiv_eq_model]
    rfl
  have hd := represented_derivative_eq_written 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) M p
    (hM.mdifferentiableAt (by simp))
  have hrepr' : nativeNormalReadingDerivative O T Q S a b u v =
      fderiv ℝ (M ∘ c.symm) (c p) := by
    rw [hrepr,hd]
    simp only [c,writtenInExtChartAt,mfld_simps]
  have hpc : p ∈ c.source := mem_chart_source NativeTwo p
  have hc : ContMDiffAt 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) ∞ c.symm (c p) :=
    (contMDiffOn_chart_symm (I:=𝓘(ℝ,NativeTwo)) (n:=∞) (x:=p) (c p) (c.map_source hpc)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hpc))
  have hM' : ContMDiffAt 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) ∞ M (c.symm (c p)) := by
    rw [c.left_inv hpc]
    exact hM
  have hψ : DifferentiableAt ℝ (M ∘ c.symm) (c p) :=
    ((hM'.comp (c p) hc).contDiffAt).differentiableAt (by simp)
  have hsub := hψ.hasFDerivAt.sub_const b.val
  exact hrepr'.trans hsub.fderiv.symm

/-- Basis-coordinate determinant of the actual normal reading, with no
orientation factor lost to the fixed Euclidean/Pi coordinate equivalence. -/
theorem actual_source_matrix_det_eq (D : NativeTwo →L[ℝ] NativeTwo) :
    (sourceJacobianMatrix D).det = LinearMap.det D.toLinearMap := by
  rw [sourceJacobianMatrix,LinearMap.det_toMatrix']
  exact LinearMap.det_conj D.toLinearMap euclideanCoordinates2.toLinearEquiv

/-- One actual homological generator unit for the fixed target normal value,
chosen before every finite witness and true transverse meeting on this geometry.
It is produced from the genuine sphere class and SAME-e finite chart. -/
theorem actual_native_local_homology_unit
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo) :
    ∃ μ : ℤ, (μ = 1 ∨ μ = -1) ∧
      ∀ (u v : CellBoundary 3)
        (hf : (nativeHits O T Q S a b).Finite)
        (h : normalSlice O T a u = normalSlice Q S b v)
        (_htrans : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h),
        actualTubeSourceIndex Q S e (sliceMap O T a) b hf
          ⟨sourceSphere u,⟨sourceSphere v,(sourceMeeting u v h).symm⟩⟩ =
          μ * nativeNormalDetIndex O T Q S a b u v := by
  obtain ⟨_hout,κ,hκ,hκall⟩ := sphereOutwardConventionTarget_holds
  let d := actualFiniteSphereChart e b
  have hdy : e (b : OnePoint (NormalBall s)) ∈ d.source := by
    rw [actualFiniteSphereChart_source]
    exact ⟨b,rfl⟩
  let δ := sphereChartFactor d (e (b : OnePoint (NormalBall s))) hdy
  have hδ : δ = 1 ∨ δ = -1 := sphereChartFactor_unit d _ hdy
  let μ := κ * δ
  have hμ : μ = 1 ∨ μ = -1 := by
    rcases hκ with hκ|hκ <;> rcases hδ with hδ|hδ <;> norm_num [μ,hκ,hδ]
  refine ⟨μ,hμ,?_⟩
  intro u v hf h htrans
  let p : nativeHits O T Q S a b :=
    ⟨sourceSphere u,⟨sourceSphere v,(sourceMeeting u v h).symm⟩⟩
  let c := chartAt ActualSphereChartLocalIndex.E (sourceSphere u)
  obtain ⟨_hi,_hdegree,hsign⟩ :=
    (originalFiniteTargetChart_canonical X s Q S e b).2.2.2
      (sliceMap O T a) b hf p c (mem_chart_source ActualSphereChartLocalIndex.E p.val)
  have hreg := originalTransverseNormalTarget_holds X r s O T Q S a b u v h htrans
  have hsign' := hsign hreg.1 hreg.2.2
  change actualTubeSourceIndex Q S e (sliceMap O T a) b hf p = _
  rw [hsign',hκall (sourceSphere u) (sourceSphere u)
    (mem_chart_source ActualSphereChartLocalIndex.E (sourceSphere u))]
  dsimp only [μ,δ,nativeNormalDetIndex]
  rw [actual_source_matrix_det_eq,actual_native_reading_eq_fderiv O T Q S a b u v h]
  unfold integerSign
  ring

#print axioms actual_native_reading_eq_fderiv
#print axioms actual_source_matrix_det_eq
#print axioms actual_native_local_homology_unit
end Poincare4D.ActualNativeTubeRoleCoefficient
