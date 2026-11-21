import DGPAtlasSmoothing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.DGP

section Model
variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative tube about an injective linear map retains injectivity on
each convex chart piece. This uses a lower bound on the reference derivative. -/
theorem convex_injOn_of_derivative_tube (L : ℂ →L[ℝ] F) (hL : Injective L) :
    ∃ δ > 0, ∀ {s : Set ℂ} {g : ℂ → F}, Convex ℝ s →
      (∀ x ∈ s, DifferentiableAt ℝ g x) →
      (∀ x ∈ s, ‖fderiv ℝ g x - L‖ < δ) → InjOn g s := by
  obtain ⟨K,hK,hAnti⟩ := L.injective_iff_antilipschitz.mp hL
  have hk : 0 < (K : ℝ) := hK
  let δ := 1 / (2*(K:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro s g hs hd hD x hx y hy he
  let u : ℂ → F := g - L
  have hU (z : ℂ) (hz : z ∈ s) : DifferentiableAt ℝ u z :=
    (hd z hz).sub L.differentiableAt
  have hu (z : ℂ) (hz : z ∈ s) : ‖fderiv ℝ u z‖ ≤ δ := by
    change ‖fderiv ℝ (g - (L : ℂ → F)) z‖ ≤ δ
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

def sliceDerivative (G : A × ℂ → F) (q : A × ℂ) : ℂ →L[ℝ] F :=
  (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ A ℂ)

theorem sliceDerivative_eq {G : A × ℂ → F} {p : A} {z : ℂ}
    (hG : DifferentiableAt ℝ G (p,z)) :
    fderiv ℝ (fun x => G (p,x)) z = sliceDerivative G (p,z) := by
  have hi : HasFDerivAt (fun x : ℂ => (p,x)) (ContinuousLinearMap.inr ℝ A ℂ) z :=
    (hasFDerivAt_const p z).prodMk (hasFDerivAt_id z)
  exact (hG.hasFDerivAt.comp z hi).fderiv

theorem sliceDerivative_continuousOn {G : A × ℂ → F} {Ω : Set (A × ℂ)}
    (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 2 G Ω) :
    ContinuousOn (sliceDerivative G) Ω :=
  (continuous_id.clm_comp_const (ContinuousLinearMap.inr ℝ A ℂ)).comp_continuousOn
    (hG.fderiv_of_isOpen hΩ (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn

/-- A jointly smooth chart read with an injective reference derivative has
a common injective chart patch for nearby parameter values. -/
theorem model_family_local_stability {G : A × ℂ → F} {Ω : Set (A × ℂ)}
    (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 2 G Ω) {p : A} {x : ℂ} (hΩx : (p,x) ∈ Ω)
    (hi : Injective (fderiv ℝ (fun z => G (p,z)) x)) :
    ∃ (V : Set A) (r : ℝ), IsOpen V ∧ p ∈ V ∧ 0 < r ∧ V ×ˢ ball x r ⊆ Ω ∧
      ∀ p' ∈ V, InjOn (fun z => G (p',z)) (ball x r) ∧
        ∀ z ∈ ball x r, Injective (fderiv ℝ (fun w => G (p',w)) z) := by
  let D := sliceDerivative G
  let L := D (p,x)
  have hL : Injective L := by
    rwa [sliceDerivative_eq ((hG _ hΩx).contDiffAt (hΩ.mem_nhds hΩx) |>.differentiableAt (by norm_num))] at hi
  obtain ⟨δ,hδ,hδinj⟩ := convex_injOn_of_derivative_tube L hL
  let Q := ball L δ ∩ {D : ℂ →L[ℝ] F | Injective D}
  have hQ : IsOpen Q := isOpen_ball.inter ContinuousLinearMap.isOpen_injective
  let T := Ω ∩ D ⁻¹' Q
  have hT : IsOpen T := (sliceDerivative_continuousOn hΩ hG).isOpen_inter_preimage hΩ hQ
  have hpT : (p,x) ∈ T := ⟨hΩx,mem_ball_self hδ,hL⟩
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp hT (p,x) hpT
  have hSub : ball p ε ×ˢ ball x ε ⊆ T := by
    simpa only [← ball_prod_same] using hεsub
  refine ⟨ball p ε,ε,isOpen_ball,mem_ball_self hε,hε, hSub.trans inter_subset_left,?_⟩
  intro p' hp'
  have hT' (z : ℂ) (hz : z ∈ ball x ε) : (p',z) ∈ T := hSub ⟨hp',hz⟩
  have hd (z : ℂ) (hz : z ∈ ball x ε) : DifferentiableAt ℝ G (p',z) :=
    ((hG _ (hT' z hz).1).contDiffAt (hΩ.mem_nhds (hT' z hz).1)).differentiableAt (by norm_num)
  refine ⟨hδinj (convex_ball _ _) (fun z hz => (hd z hz).comp z (by fun_prop)) ?_,?_⟩
  · intro z hz
    rw [sliceDerivative_eq (hd z hz)]
    simpa only [dist_eq_norm, D] using mem_ball.mp ((hT' z hz).2.1)
  · intro z hz
    rw [sliceDerivative_eq (hd z hz)]
    exact (hT' z hz).2.2

end Model
end Poincare4D.H1.Handle.DGP
