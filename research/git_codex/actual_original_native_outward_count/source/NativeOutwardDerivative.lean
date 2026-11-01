import NativeOutwardTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalNativeOutwardCount
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts NormalTubeParallelTransversality
open ActualSphereCoorientationIndex ActualWhitneyMeetingEndpointSignComparison
open ActualSphereHomologyOutwardComparison TransverseSphereIntersections
open ActualOriginalFiniteSphereChart ActualTransverseSphereCornerChart ActualSheetCoefficients
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Actual entire two-dimensional normal-coordinate derivative, including the
true source reparametrization and subtraction of the same original b. -/
theorem metric_native_normal_derivative {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {r s : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (u : CellBoundary 3)
    (hu : normalSlice O T a u∈Q) :
    let p := sourceSphere u
    let c := chartAt V2 p
    fderiv ℝ (fun z=>ambientNormal Q S (sliceMap O T a (c.symm z))-b.val) (c p)=
      actualNormalReading O T Q S a u := by
  let G := fun z : CellBoundary 3=>ambientNormal Q S (normalSlice O T a z)
  let M := fun z : Sphere=>ambientNormal Q S (sliceMap O T a z)
  let p := sourceSphere u
  let c := chartAt V2 p
  have hnsm := ambientNormal_smoothAt Q S hu
  have hfsm := (normalSlice_smooth O T a).contMDiffAt (x:=u)
  have hGD : mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) G u=actualNormalReading O T Q S a u := by
    change mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) (ambientNormal Q S ∘ normalSlice O T a) u=_
    rw [mfderiv_comp u (hnsm.mdifferentiableAt (by simp)) (hfsm.mdifferentiableAt (by simp))]
    rfl
  have hmetric : ContMDiff 𝓘(ℝ,V2) (𝓡∂ 4) ∞ (sliceMap O T a) :=
    (normalSlice_smooth O T a).comp cellSphereDiffeomorph.symm.contMDiff
  have hpQ : sliceMap O T a p∈Q := by rw [show p=sourceSphere u from rfl,sliceMap_source]; exact hu
  have hM : ContMDiffAt 𝓘(ℝ,V2) 𝓘(ℝ,V2) ∞ M p :=
    (ambientNormal_smoothAt Q S hpQ).comp p hmetric.contMDiffAt
  have hrepr := equalSet_map_represented_derivative 𝓘(ℝ,V2) 𝓘(ℝ,V2)
    cellBoundary3_set_eq_sphere G u
  have hd := represented_derivative_eq_written 𝓘(ℝ,V2) 𝓘(ℝ,V2) M p
    (hM.mdifferentiableAt (by simp))
  change representDerivative (chartTangentEquiv 𝓘(ℝ,V2) p).symm
      (chartTangentEquiv 𝓘(ℝ,V2) (M p)) (mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) M p)=
    representDerivative (chartTangentEquiv 𝓘(ℝ,V2) u).symm
      (chartTangentEquiv 𝓘(ℝ,V2) (G u)) (mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) G u) at hrepr
  rw [hd,hGD] at hrepr
  have hbase : fderiv ℝ (M ∘ c.symm) (c p)=actualNormalReading O T Q S a u := by
    have hh := hrepr
    simp only [writtenInExtChartAt,mfld_simps,
      representDerivative,chartTangentEquiv_eq_model] at hh
    convert hh using 1
    ext z
    rfl
  have hpc : p∈c.source := mem_chart_source V2 p
  have hcsm : ContMDiffAt 𝓘(ℝ,V2) 𝓘(ℝ,V2) ∞ c.symm (c p) :=
    (contMDiffOn_chart_symm (I:=𝓘(ℝ,V2)) (n:=∞) (x:=p) (c p) (c.map_source hpc)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hpc))
  have hM' : ContMDiffAt 𝓘(ℝ,V2) 𝓘(ℝ,V2) ∞ M (c.symm (c p)) := by rw [c.left_inv hpc]; exact hM
  have hψ : ContDiffAt ℝ ∞ (M ∘ c.symm) (c p) := (hM'.comp (c p) hcsm).contDiffAt
  exact ((hψ.differentiableAt (by simp)).hasFDerivAt.sub_const b.val).fderiv.trans hbase

end Poincare4D.ActualOriginalNativeOutwardCount
