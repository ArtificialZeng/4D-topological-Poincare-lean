import Poincare4DModern.Outer.BKKPR20_Step1_W2LocalExtremalPreparation5D

/-! Smooth increasing renormalization of the two distinct critical heights
of a single local 2/3 birth. The adjustment is the identity on both end
bands, and is an exact translation near each critical value. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- Put two strictly ordered values near 5/2 at the exact heights 2,3,
fixing all heights outside (1,4). -/
theorem w2_exists_pair_height_normalization (x y : ℝ)
    (hx : 9/4 < x) (hxy : x < y) (hy : y < 11/4) :
    ∃ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, t ≤ 1 ∨ 4 ≤ t → φ t=t) ∧
      φ x = 2 ∧ φ y = 3 ∧
      φ =ᶠ[𝓝 x] (fun t => t + (2-x)) ∧
      φ =ᶠ[𝓝 y] (fun t => t + (3-y)) := by
  let m := (x+y)/2
  have hxm : x < m := by dsimp [m];linarith
  have hmy : m < y := by dsimp [m];linarith
  have h2m : (2:ℝ) < m := by linarith
  have hm3 : m < 3 := by linarith
  obtain ⟨f,a,b,η,ha,hb,hη,hf,hfd,hfa,hfb,hfm,hfx⟩ :=
    exists_smooth_value_shift_1d_in_Ioo
      (show x ∈ Set.Ioo (1:ℝ) m from ⟨by linarith,hxm⟩)
      (show (2:ℝ) ∈ Set.Ioo (1:ℝ) m from ⟨by norm_num,h2m⟩)
  obtain ⟨g,c,d,θ,hc,hd,hθ,hg,hgd,hgc,hgd',hgm,hgy⟩ :=
    exists_smooth_value_shift_1d_in_Ioo
      (show y ∈ Set.Ioo m (4:ℝ) from ⟨hmy,by linarith⟩)
      (show (3:ℝ) ∈ Set.Ioo m (4:ℝ) from ⟨hm3,by norm_num⟩)
  let φ := g ∘ f
  have hφ : ContDiff ℝ ∞ φ := hg.comp hf
  have hφd (t : ℝ) : 0 < deriv φ t := by
    have hdg := (hg.differentiable (by simp) (f t)).hasDerivAt
    have hdf := (hf.differentiable (by simp) t).hasDerivAt
    rw [(hdg.comp t hdf).deriv]
    exact mul_pos (hgd _) (hfd _)
  refine ⟨φ,hφ,hφd,?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases ht with hl|hr
    · change g (f t)=t
      rw [hfa t (hl.trans ha.le),hgc t (by linarith)]
    · change g (f t)=t
      rw [hfb t (by linarith),hgd' t (hd.le.trans hr)]
  · change g (f x)=2
    rw [hfx,hgc 2 (by linarith)]
  · change g (f y)=3
    rw [hfb y (by linarith),hgy]
  · have h₁ : f =ᶠ[𝓝 x] fun t => t+(2-x) := by
      filter_upwards [Icc_mem_nhds (by linarith : x-η<x) (by linarith : x<x+η)] with t ht
      exact hfm t ht
    have h₂ : ∀ᶠ t in 𝓝 x, f t ≤ c := by
      have hm : Set.Iic c ∈ 𝓝 (f x) := Iic_mem_nhds (by rw [hfx];linarith)
      exact (hf.continuous.continuousAt (x:=x)).eventually hm
    filter_upwards [h₁,h₂] with t ht ht'
    change g (f t) = t+(2-x)
    rw [hgc _ ht',ht]
  · have h₁ : ∀ᶠ t in 𝓝 y, b ≤ t := Ici_mem_nhds (by linarith)
    filter_upwards [h₁,Icc_mem_nhds (by linarith : y-θ<y) (by linarith : y<y+θ)] with t hbt ht
    change g (f t)=t+(3-y)
    rw [hfb t hbt,hgm t ht]

#print axioms w2_exists_pair_height_normalization
end Poincare4DModern.Outer
