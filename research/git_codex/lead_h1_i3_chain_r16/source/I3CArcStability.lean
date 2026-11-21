import I3CStrip
import DGPNativeStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C

section Model
variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative tube about an injective linear map retains injectivity on
each convex chart piece. This uses a lower bound on the reference derivative. -/
theorem convex_arc_injOn_of_derivative_tube (L : ℝ →L[ℝ] F) (hL : Injective L) :
    ∃ δ > 0, ∀ {s : Set ℝ} {g : ℝ → F}, Convex ℝ s →
      (∀ x ∈ s, DifferentiableAt ℝ g x) →
      (∀ x ∈ s, ‖fderiv ℝ g x - L‖ < δ) → InjOn g s := by
  obtain ⟨K,hK,hAnti⟩ := L.injective_iff_antilipschitz.mp hL
  have hk : 0 < (K : ℝ) := hK
  let δ := 1 / (2*(K:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro s g hs hd hD x hx y hy he
  let u : ℝ → F := g - L
  have hU (z : ℝ) (hz : z ∈ s) : DifferentiableAt ℝ u z :=
    (hd z hz).sub L.differentiableAt
  have hu (z : ℝ) (hz : z ∈ s) : ‖fderiv ℝ u z‖ ≤ δ := by
    change ‖fderiv ℝ (g - (L : ℝ → F)) z‖ ≤ δ
    rw [fderiv_sub (hd z hz) L.differentiableAt,L.fderiv]
    exact (hD z hz).le
  have hbound := hs.norm_image_sub_le_of_norm_fderiv_le hU hu hx hy
  have heq : u y - u x = -(L y - L x) := by
    change (g y - L y) - (g x - L x) = _
    rw [he]
    abel
  rw [heq,norm_neg] at hbound
  have hb := hAnti.le_mul_dist y x
  rw [dist_eq_norm,dist_eq_norm] at hb
  have hprod : (K:ℝ) * δ = 1/2 := by
    dsimp [δ]
    field_simp
  have hle : ‖y-x‖ ≤ (1/2) * ‖y-x‖ := by
    calc
      _ ≤ (K:ℝ) * ‖L y - L x‖ := hb
      _ ≤ (K:ℝ) * (δ * ‖y-x‖) := mul_le_mul_of_nonneg_left hbound hk.le
      _ = _ := by rw [← mul_assoc,hprod]
  have hz : ‖y-x‖ = 0 := by linarith [norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

def arcSliceDerivative (G : A × ℝ → F) (q : A × ℝ) : ℝ →L[ℝ] F :=
  (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ A ℝ)

theorem arcSliceDerivative_eq {G : A × ℝ → F} {p : A} {z : ℝ}
    (hG : DifferentiableAt ℝ G (p,z)) :
    fderiv ℝ (fun x => G (p,x)) z = arcSliceDerivative G (p,z) := by
  have hi : HasFDerivAt (fun x : ℝ => (p,x)) (ContinuousLinearMap.inr ℝ A ℝ) z :=
    (hasFDerivAt_const p z).prodMk (hasFDerivAt_id z)
  exact (hG.hasFDerivAt.comp z hi).fderiv

theorem arcSliceDerivative_continuousOn {G : A × ℝ → F} {Ω : Set (A × ℝ)}
    (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 2 G Ω) :
    ContinuousOn (arcSliceDerivative G) Ω :=
  (continuous_id.clm_comp_const (ContinuousLinearMap.inr ℝ A ℝ)).comp_continuousOn
    (hG.fderiv_of_isOpen hΩ (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn

/-- A jointly smooth chart read with an injective reference derivative has
a common injective chart patch for nearby parameter values. -/
theorem model_arc_family_local_stability {G : A × ℝ → F} {Ω : Set (A × ℝ)}
    (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 2 G Ω) {p : A} {x : ℝ} (hΩx : (p,x) ∈ Ω)
    (hi : Injective (fderiv ℝ (fun z => G (p,z)) x)) :
    ∃ (V : Set A) (r : ℝ), IsOpen V ∧ p ∈ V ∧ 0 < r ∧ V ×ˢ ball x r ⊆ Ω ∧
      ∀ p' ∈ V, InjOn (fun z => G (p',z)) (ball x r) ∧
        ∀ z ∈ ball x r, Injective (fderiv ℝ (fun w => G (p',w)) z) := by
  let D := arcSliceDerivative G
  let L := D (p,x)
  have hL : Injective L := by
    rwa [arcSliceDerivative_eq ((hG _ hΩx).contDiffAt (hΩ.mem_nhds hΩx) |>.differentiableAt (by norm_num))] at hi
  obtain ⟨δ,hδ,hδinj⟩ := convex_arc_injOn_of_derivative_tube L hL
  let Q := ball L δ ∩ {D : ℝ →L[ℝ] F | Injective D}
  have hQ : IsOpen Q := isOpen_ball.inter ContinuousLinearMap.isOpen_injective
  let T := Ω ∩ D ⁻¹' Q
  have hT : IsOpen T := (arcSliceDerivative_continuousOn hΩ hG).isOpen_inter_preimage hΩ hQ
  have hpT : (p,x) ∈ T := ⟨hΩx,mem_ball_self hδ,hL⟩
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp hT (p,x) hpT
  have hSub : ball p ε ×ˢ ball x ε ⊆ T := by
    simpa only [← ball_prod_same] using hεsub
  refine ⟨ball p ε,ε,isOpen_ball,mem_ball_self hε,hε, hSub.trans inter_subset_left,?_⟩
  intro p' hp'
  have hT' (z : ℝ) (hz : z ∈ ball x ε) : (p',z) ∈ T := hSub ⟨hp',hz⟩
  have hd (z : ℝ) (hz : z ∈ ball x ε) : DifferentiableAt ℝ G (p',z) :=
    ((hG _ (hT' z hz).1).contDiffAt (hΩ.mem_nhds (hT' z hz).1)).differentiableAt (by norm_num)
  refine ⟨hδinj (convex_ball _ _) (fun z hz => (hd z hz).comp z (by fun_prop)) ?_,?_⟩
  · intro z hz
    rw [arcSliceDerivative_eq (hd z hz)]
    simpa only [dist_eq_norm, D] using mem_ball.mp ((hT' z hz).2.1)
  · intro z hz
    rw [arcSliceDerivative_eq (hd z hz)]
    exact (hT' z hz).2.2

end Model

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open Section10Skeleton NativeComparisonTransport I3MarkedAmbient

theorem arc_linear_injective {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ →L[ℝ] F) (h : L 1 ≠ 0) : Injective L := by
  intro x y he
  have hxy : L (x-y) = 0 := by rw [map_sub,he,sub_self]
  have hScale : L (x-y) = (x-y) • L 1 := by
    nth_rw 1 [← mul_one (x-y)]
    exact L.map_smul (x-y) 1
  rw [hScale,smul_eq_zero] at hxy
  exact sub_eq_zero.mp (hxy.resolve_right h)

theorem arc_one_ne_zero_of_injective {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ →L[ℝ] F) (h : Injective L) : L 1 ≠ 0 := by
  intro he
  exact one_ne_zero (h (he.trans L.map_zero.symm))

section Native
variable {P A : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [NormedAddCommGroup A] [NormedSpace ℝ A]

private abbrev ProductCoords := Euclidean4 × ℝ

private theorem product_chart_read_rank_iff
    (d : PartialDiffeomorph productModel 𝓘(ℝ,ProductCoords) (P × ℝ) ProductCoords ∞)
    {f : ℝ → P × ℝ} {z : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ,ℝ) productModel f z) (hz : f z ∈ d.source) :
    Injective (fderiv ℝ (d ∘ f) z) ↔ Injective (mfderiv 𝓘(ℝ,ℝ) productModel f z) := by
  have hd : MDifferentiableAt productModel 𝓘(ℝ,ProductCoords) d (f z) :=
    ((d.contMDiffOn _ hz).contMDiffAt (d.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,ProductCoords) productModel d.symm (d (f z)) :=
    ((d.symm.contMDiffOn _ (d.map_source hz)).contMDiffAt
      (d.open_target.mem_nhds (d.map_source hz))).mdifferentiableAt (by simp)
  have ha : f =ᶠ[𝓝 z] d.symm ∘ (d ∘ f) := by
    filter_upwards [hf.continuousAt.eventually_mem (d.open_source.mem_nhds hz)] with w hw
    exact (d.left_inv hw).symm
  have hForward := mfderiv_comp z hd hf
  have hReverse := mfderiv_comp z he (hd.comp z hf)
  rw [← DGP.model_mfderiv_eq_of_eventuallyEq ha] at hReverse
  have hc : @Eq (ℝ →L[ℝ] ProductCoords)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ProductCoords) (d ∘ f) z) (fderiv ℝ (d ∘ f) z) :=
    mfderiv_eq_fderiv
  rw [hc] at hForward hReverse
  constructor
  · intro h x y hxy
    apply h
    have hx := congrArg (fun l : ℝ →L[ℝ] ProductCoords => l x) hForward
    have hy := congrArg (fun l : ℝ →L[ℝ] ProductCoords => l y) hForward
    exact hx.trans ((congrArg (mfderiv productModel 𝓘(ℝ,ProductCoords) d (f z)) hxy).trans hy.symm)
  · intro h x y hxy
    apply h
    have hx := congrArg (fun l : ℝ →L[ℝ] ProductCoords => l x) hReverse
    have hy := congrArg (fun l : ℝ →L[ℝ] ProductCoords => l y) hReverse
    exact hx.trans ((congrArg (mfderiv 𝓘(ℝ,ProductCoords) productModel d.symm (d (f z))) hxy).trans hy.symm)

/-- Stability in the doubled cylinder, including a reference arc on a cap. -/
theorem product_arc_family_local_stability {F : A × ℝ → P × ℝ} {Ω : Set (A × ℝ)}
    (hΩ : IsOpen Ω) (hF : ContMDiffOn 𝓘(ℝ,A × ℝ) productModel ∞ F Ω)
    {p : A} {x : ℝ} (hx : (p,x) ∈ Ω)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) productModel (fun z => F (p,z)) x)) :
    ∃ (V : Set A) (r : ℝ), IsOpen V ∧ p ∈ V ∧ 0 < r ∧ V ×ˢ ball x r ⊆ Ω ∧
      ∀ q ∈ V, InjOn (fun z => F (q,z)) (ball x r) ∧
        ∀ z ∈ ball x r, Injective (mfderiv 𝓘(ℝ,ℝ) productModel (fun w => F (q,w)) z) := by
  let d := extChartAtPartialDiffeomorph productModel ∞ (F (p,x))
  have hd : F (p,x) ∈ d.source := mem_extChartAt_source _
  let T := Ω ∩ F ⁻¹' d.source
  have hT : IsOpen T := hF.continuousOn.isOpen_inter_preimage hΩ d.open_source
  have hxT : (p,x) ∈ T := ⟨hx,hd⟩
  have hRead : ContDiffOn ℝ 2 (d ∘ F) T :=
    (contMDiffOn_iff_contDiffOn.mp (d.contMDiffOn.comp (hF.mono inter_subset_left)
      (fun _ hz => hz.2))).of_le (by simp)
  have hSlice (a : A) (z : ℝ) (hz : (a,z) ∈ Ω) :
      MDifferentiableAt 𝓘(ℝ,ℝ) productModel (fun w => F (a,w)) z := by
    have h := (hF _ hz).contMDiffAt (hΩ.mem_nhds hz)
    have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,A × ℝ) ∞ (fun w : ℝ => (a,w)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact (h.comp z hs.contMDiffAt).mdifferentiableAt (by simp)
  have hr' := (product_chart_read_rank_iff d (hSlice p x hx) hd).mpr hr
  obtain ⟨V,r,hV,hp,hr₀,hsub,hStable⟩ := model_arc_family_local_stability hT hRead hxT hr'
  refine ⟨V,r,hV,hp,hr₀,hsub.trans inter_subset_left,?_⟩
  intro q hq
  obtain ⟨hj,hs⟩ := hStable q hq
  refine ⟨fun a ha b hb he => hj ha hb (congrArg d he),?_⟩
  intro z hz
  have hqz : (q,z) ∈ T := hsub ⟨hq,hz⟩
  exact (product_chart_read_rank_iff d (hSlice q z hqz.1) hqz.2).mp (hs z hz)

end Native
end Poincare4D.H1.Handle.I3C
