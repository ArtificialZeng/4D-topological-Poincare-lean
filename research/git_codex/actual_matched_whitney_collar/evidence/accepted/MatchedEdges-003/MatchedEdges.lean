import RawMatchedConsumer
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality PrescribedLocalCornerPatch
open ActualTransverseSphereCornerChart PrescribedCornerImmersion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

private theorem normed_fderiv_injective {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Plane→F) (x : Plane) (hf : Injective (mfderiv planeModel 𝓘(ℝ,F) f x)) :
    Injective (fderiv ℝ f x) := by
  intro u v huv
  have h : (NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm u=(NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm v := by
    apply hf
    rw [mfderiv_eq_fderiv]
    change (NormedSpace.fromTangentSpace (𝕜:=ℝ) (f x)).symm
      (fderiv ℝ f x ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm u)))=
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) (f x)).symm
      (fderiv ℝ f x ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm v)))
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,huv]
  exact (NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm.injective h

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Rank openness using the SAME ACTUAL corner chart, whose forward and
inverse smoothness are already proved. This avoids a fictitious global
continuous trivialization of the native tangent bundle. -/
theorem regular_neighborhood_in_actual_chart {p : X}
    (C : ActualCornerChart O T Q S a b p) (F : Plane→X) {U : Set Plane}
    (hU : IsOpen U) (hF : ContMDiffOn planeModel (𝓡∂ 4) ∞ F U)
    {x : Plane} (hx : x∈U) (hCx : F x∈C.chart.source)
    (hr : Injective (mfderiv planeModel (𝓡∂ 4) F x)) :
    ∃ V : Set Plane,IsOpen V ∧ x∈V ∧ V⊆U ∧
      ∀ y∈V,Injective (mfderiv planeModel (𝓡∂ 4) F y) := by
  have hFx := (hF x hx).contMDiffAt (hU.mem_nhds hx)
  have hCxsm := (C.smooth (F x) hCx).contMDiffAt (C.chart.open_source.mem_nhds hCx)
  have hUev : ∀ᶠ y in 𝓝 x,y∈U := hU.mem_nhds hx
  have hn : ∀ᶠ y in 𝓝 x,y∈U ∧ F y∈C.chart.source :=
    hUev.and (hFx.continuousAt.eventually (C.chart.open_source.mem_nhds hCx))
  obtain ⟨V,hV,hVo,hxV⟩ := _root_.mem_nhds_iff.mp hn
  let H : Plane→E2×E2 := C.chart ∘ F
  have hH : ContDiffOn ℝ ∞ H V := by
    intro y hy
    have hyU := (hV hy).1
    have hyC := (hV hy).2
    exact (((C.smooth (F y) hyC).contMDiffAt (C.chart.open_source.mem_nhds hyC)).comp y
      ((hF y hyU).contMDiffAt (hU.mem_nhds hyU))).contDiffAt.contDiffWithinAt
  have hi : Injective (mfderiv planeModel 𝓘(ℝ,E2×E2) H x) := by
    rw [mfderiv_comp x (hCxsm.mdifferentiableAt (by simp)) (hFx.mdifferentiableAt (by simp))]
    exact (actual_chart_mfderiv_injective O T Q S a b C hCx).comp hr
  have hdcont : ContinuousAt (fderiv ℝ H) x :=
    (hH.continuousOn_fderiv_of_isOpen hVo (by simp)).continuousAt (hVo.mem_nhds hxV)
  have hreg : ∀ᶠ y in 𝓝 x,Injective (fderiv ℝ H y) :=
    hdcont.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds (normed_fderiv_injective H x hi))
  have hVev : ∀ᶠ y in 𝓝 x,y∈V := hVo.mem_nhds hxV
  obtain ⟨W,hW,hWo,hxW⟩ := _root_.mem_nhds_iff.mp (hVev.and hreg)
  refine ⟨W,hWo,hxW,fun y hy=>(hV (hW hy).1).1,?_⟩
  intro y hy
  have hyV := (hW hy).1
  have hyU := (hV hyV).1
  have hyC := (hV hyV).2
  have hI := normed_mfderiv_injective_of_fderiv_injective H y (hW hy).2
  rw [mfderiv_comp y
    (((C.smooth (F y) hyC).contMDiffAt (C.chart.open_source.mem_nhds hyC)).mdifferentiableAt (by simp))
    (((hF y hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp))] at hI
  intro u v huv
  exact hI (congrArg (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart (F y)) huv)

/-- One open source domain on which this actual join is regular. The
interior prevents any unsupported global continuity claim for mfderiv. -/
def regularJoinOpen {r' : ℝ} {last : Bool} {η : ℝ} {O' : Opens X}
    {T' : NormalSphereProduct r' ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O'}
    {a' : NormalBall r'} {γ : ℝ→CellBoundary 3} {u v : E2}
    {P : IntervalBridgeRibbon O' T' a' γ u v} {hw : η≤P.width}
    {K : Plane→X} {params : Plane→Plane} {f : ℝ→E2} {ν : E2}
    (J : ActualTubeJoin last η O' T' a' γ P hw K params f ν) (d : X) : Opens Plane :=
  ⟨interior ((joinOpen J:Set Plane)∩{z | Injective (mfderiv planeModel (𝓡∂ 4) (joinExtension J d) z)}),
    isOpen_interior⟩

theorem regular_join_rank {r' : ℝ} {last : Bool} {η : ℝ} {O' : Opens X}
    {T' : NormalSphereProduct r' ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O'}
    {a' : NormalBall r'} {γ : ℝ→CellBoundary 3} {u v : E2}
    {P : IntervalBridgeRibbon O' T' a' γ u v} {hw : η≤P.width}
    {K : Plane→X} {params : Plane→Plane} {f : ℝ→E2} {ν : E2}
    (J : ActualTubeJoin last η O' T' a' γ P hw K params f ν) (d : X)
    {z : Plane} (hz : z∈regularJoinOpen J d) :
    z∈joinOpen J ∧ Injective (mfderiv planeModel (𝓡∂ 4) (joinExtension J d) z) := by
  change z∈((joinOpen J:Set Plane)∩{y | Injective (mfderiv planeModel (𝓡∂ 4) (joinExtension J d) y)})
  exact interior_subset hz

/-- Compact trimming gives ONE positive strip width in an actual open
regularity domain, rather than separately chosen pointwise neighborhoods. -/
theorem compact_axis_strip (U : Set Plane) (hU : IsOpen U) (l r : ℝ)
    (haxis : ∀ t∈Icc l r,(0,t)∈U) :
    ∃ δ : ℝ,0<δ ∧ ∀ σ t,|σ|<δ → t∈Icc l r → (σ,t)∈U := by
  let K : Set Plane := (fun t : ℝ=>(0,t)) '' Icc l r
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKU : K⊆U := by rintro z ⟨t,ht,rfl⟩; exact haxis t ht
  obtain ⟨δ,hδ,htube⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ,hδ,?_⟩
  intro σ t hσ ht
  apply htube
  apply mem_thickening_iff.mpr
  refine ⟨(0,t),⟨t,ht,rfl⟩,?_⟩
  simpa only [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,max_eq_left (abs_nonneg σ)] using hσ

end Poincare4D.ActualMatchedWhitneyCollar
