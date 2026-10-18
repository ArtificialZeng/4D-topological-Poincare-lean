import ActualArcRelativeDiskMove
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Actual ordinary endpoint coordinates and a genuine globally smooth
surface parametrization.  The original map is used only on the actual open
chart target before multiplication by a compact smooth cutoff. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.OrdinaryEndpointSource
open Set Filter Metric Topology Function CleanArcRealization
open ActualArcCassonTransport ActualArcDiskClearing
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ Plane H}

/-- Literal coordinate centering, retaining the actual original source. -/
def centered (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞) (x : N) :
    PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞ where
  toFun y := a y-a x
  invFun z := a.symm (z+a x)
  source := a.source
  target := (fun z : Plane => z+a x) ⁻¹' a.target
  map_source' y hy := by
    change a y-a x+a x∈a.target
    simpa only [sub_add_cancel] using a.map_source hy
  map_target' z hz := a.map_target hz
  left_inv' y hy := by
    rw [sub_add_cancel]
    exact a.left_inv hy
  right_inv' z hz := by
    exact (congrArg (fun q : Plane => q-a x) (a.right_inv hz)).trans (add_sub_cancel_right z (a x))
  open_source := a.open_source
  open_target := a.open_target.preimage (continuous_id.add continuous_const)
  contMDiffOn_toFun := a.contMDiffOn.sub contMDiffOn_const
  contMDiffOn_invFun := a.symm.contMDiffOn.comp
    (contMDiff_id.add contMDiff_const).contMDiffOn (fun _ hz => hz)

@[simp] theorem centered_self
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞) (x : N) : centered a x x=0 := sub_self _

private theorem euclidean_fderiv_injective {F : Plane → FourSpace} {z : Plane}
    (h : IsDiffImmersionAt 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) F z) :
    Function.Injective (fderiv ℝ F z) := by
  have hi := h.mfderiv_injective
  rw [mfderiv_eq_fderiv] at hi
  intro u v huv
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.injective
  apply hi
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)).symm
      (fderiv ℝ F z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u))) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)).symm
      (fderiv ℝ F z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)))
  simp only [ContinuousLinearEquiv.apply_symm_apply,huv]

/-- Only local smoothness of `F` is used to construct this actual compactly
supported global smooth extension, with an actual neighborhood of equality. -/
theorem exists_smooth_germ_extension {F : Plane → FourSpace} {O : Set Plane}
    (hO : IsOpen O) (h0 : (0 : Plane)∈O) (hF : ContDiffOn ℝ ∞ F O) :
    ∃ δ : ℝ,0<δ ∧ closedBall (0 : Plane) δ⊆O ∧
    ∃ f₀ : Plane → FourSpace,ContDiff ℝ ∞ f₀ ∧ HasCompactSupport f₀ ∧
      (∀ z∈closedBall (0 : Plane) (δ/2),f₀ z=F z) ∧ f₀=ᶠ[𝓝 0] F := by
  obtain ⟨ε,hε,hεO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h0)
  let δ := ε/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδO : closedBall (0 : Plane) δ⊆O := by
    intro z hz
    exact hεO (by
      rw [Metric.mem_ball,dist_zero_right]
      have hn : ‖z‖≤δ := by simpa using hz
      exact hn.trans_lt (half_lt_self hε))
  let χ : ContDiffBump (0 : Plane) := ⟨δ/2,δ,by positivity,by linarith⟩
  let f₀ : Plane → FourSpace := fun z => χ z • F z
  have hχO : tsupport χ⊆O := by simpa only [χ.tsupport_eq] using hδO
  have hf₀ : ContDiff ℝ ∞ f₀ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z∈tsupport χ
    · have hFz : ContDiffAt ℝ ∞ F z := hF.contDiffAt (hO.mem_nhds (hχO hz))
      exact χ.contDiff.contDiffAt.smul hFz
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
      change χ w • F w=0
      rw [image_eq_zero_of_notMem_tsupport hw,zero_smul]
  have hcomp : HasCompactSupport f₀ := χ.hasCompactSupport.smul_right
  have hlocal (z : Plane) (hz : z∈closedBall 0 (δ/2)) : f₀ z=F z := by
    change χ z • F z=F z
    rw [χ.one_of_mem_closedBall hz,one_smul]
  have hnear : f₀=ᶠ[𝓝 0] F := by
    filter_upwards [χ.eventuallyEq_one] with z hz
    change χ z • F z=F z
    rw [hz,Pi.one_apply,one_smul]
  exact ⟨δ,hδ,hδO,f₀,hf₀,hcomp,hlocal,hnear⟩

/-- A prescribed genuine centered chart can be retained while it is
shrunk to a disk on which a globally smooth compact extension agrees
exactly. This preserves any previously constructed real-axis marking. -/
theorem exists_parametrization_in_given_chart
    (c : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (x : N) (hxc : x∈c.source) (hcx : c x=0)
    (f : N → FourSpace) (hf : ContMDiff I 𝓘(ℝ,FourSpace) ∞ f)
    (himmx : IsDiffImmersionAt I 𝓘(ℝ,FourSpace) f x) :
    ∃ a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞,
      x∈a.source ∧ a x=0 ∧ a.source⊆c.source ∧
      (a : N → Plane)=c ∧ (a.symm : Plane → N)=c.symm ∧ (0 : Plane)∈a.target ∧
    ∃ f₀ : Plane → FourSpace,ContDiff ℝ ∞ f₀ ∧ HasCompactSupport f₀ ∧
      f₀ 0=f x ∧ (∀ y∈a.source,f y=f₀ (a y)) ∧
      Function.Injective (fderiv ℝ f₀ 0) := by
  have hc0 : (0 : Plane)∈c.target := hcx ▸ c.map_source hxc
  have hcinv : c.symm 0=x := by
    exact hcx ▸ c.left_inv hxc
  let F : Plane → FourSpace := fun z => f (c.symm z)
  have hF : ContDiffOn ℝ ∞ F c.target :=
    (hf.comp_contMDiffOn c.symm.contMDiffOn).contDiffOn
  obtain ⟨δ,hδ,hδO,f₀,hf₀,hcomp,hlocal,hnear⟩ := exists_smooth_germ_extension c.open_target hc0 hF
  let a := sourcePatch c (δ/2)
  have hxa : x∈a.source := ⟨hxc,by simpa [Set.mem_preimage,hcx] using half_pos hδ⟩
  have hax : a x=0 := hcx
  have hFa : IsDiffImmersionAt 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) F 0 :=
    himmx.comp_isLocalDiffeomorphAt_left hcinv
      (c.symm.isLocalDiffeomorphAt _ _ _ hc0) (by simp)
  refine ⟨a,hxa,hax,(fun y hy => hy.1),rfl,rfl,hax ▸ a.map_source hxa,
    f₀,hf₀,hcomp,?_,?_,euclidean_fderiv_injective (hFa.congr hnear)⟩
  · exact hnear.self_of_nhds.trans (congrArg f hcinv)
  · intro y hy
    have hn : a y∈closedBall (0 : Plane) (δ/2) := by
      have hb : a y∈ball 0 (δ/2) := hy.2
      exact ball_subset_closedBall hb
    rw [hlocal (a y) hn]
    exact (congrArg f (c.left_inv hy.1)).symm


/-- A genuine ordinary point of a smooth immersed surface has actual
centered source coordinates inside any prescribed open neighborhood and an
actual globally smooth Euclidean parametrization agreeing on the entire
chart. Its derivative at the center is proved injective. -/
theorem exists_ordinary_endpoint_source
    [I.Boundaryless] [IsManifold I ∞ N]
    (f : N → FourSpace) (hf : ContMDiff I 𝓘(ℝ,FourSpace) ∞ f)
    (himm : ∀ y,IsDiffImmersionAt I 𝓘(ℝ,FourSpace) f y)
    (x : N) (U : Set N) (hU : IsOpen U) (hxU : x∈U) :
    ∃ a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞,
      x∈a.source ∧ a x=0 ∧ a.source⊆U ∧ (0 : Plane)∈a.target ∧
    ∃ f₀ : Plane → FourSpace,ContDiff ℝ ∞ f₀ ∧ HasCompactSupport f₀ ∧
      f₀ 0=f x ∧ (∀ y∈a.source,f y=f₀ (a y)) ∧
      Function.Injective (fderiv ℝ f₀ 0) := by
  let a₀ := DifferentialGeometry.PartialDiffeomorph.extChartAt I ∞ x
  have hx₀ : x∈a₀.source := mem_extChartAt_source (I := I) x
  let c := restrictSourceOpen (centered a₀ x) U hU
  have hxc : x∈c.source := ⟨hx₀,hxU⟩
  have hcx : c x=0 := centered_self a₀ x
  obtain ⟨a,hxa,hax,hasub,haeq,haieq,ha0,f₀,hf₀,hcomp,hf0,hformula,hreg⟩ :=
    exists_parametrization_in_given_chart c x hxc hcx f hf (himm x)
  exact ⟨a,hxa,hax,(fun y hy => (hasub hy).2),ha0,f₀,hf₀,hcomp,hf0,hformula,hreg⟩

end Poincare4D.CoreReembedding.OrdinaryEndpointSource
