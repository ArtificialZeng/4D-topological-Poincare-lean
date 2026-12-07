-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05G_BirthStripAvoidance.lean (sha256 055b16b32ee1e7cfa13525fd800e6fe1fd2bf3c276d95afb00a9441d10222ebd), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05G_PreparedBounds
import Batteries.Tactic.OpenPrivate

/-! The original strip projection separates the vertical line through
an outer birth circle from the compact edited region before entry (or
after exit). This uses the full flowbox data retained in 05E. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5
open private w2_swarm_vertical_ray_of_chart from Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_OuterTransits

variable {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
    {X : SmoothVectorField 5 M}
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hW : ∀ i x, x ∈ W i → F x ∈ Set.Ioo l u)

include hnn hband hW in
/-- Every point of an original flowbox has the same middle-level
projection as its chart-vertical translate to the central slice. -/
theorem w2_swarm_birth_box_project_to_central_5d
    (i : ι) (z : Euc5) (hz : z ∈ Metric.closedBall 0 (B.R i)) :
    let z₀ := mkEuc5 (z 0) (z 1) 0 (z 3) (z 4)
    z₀ ∈ Metric.closedBall 0 (B.R i) ∧
    S.π_M4 ((B.e_box i).symm z) = S.π_M4 ((B.e_box i).symm z₀) := by
  intro z₀
  let a := min (z 2) 0
  let b := max (z 2) 0
  let w := fun t : ℝ => mkEuc5 (z 0) (z 1) t (z 3) (z 4)
  let γ := fun t : ℝ => (B.e_box i).symm (w t)
  have hz2 : w (z 2) = z := by apply euc5_ext <;> simp [w]
  have h0 : w 0 = z₀ := rfl
  have hball : ∀ t ∈ Set.Icc a b, w t ∈ Metric.closedBall 0 (B.R i) := by
    intro t ht
    have ht' : |t| ≤ |z 2| := by
      rcases le_total (z 2) 0 with h | h
      · have h₁ : z 2 ≤ t := by simpa [a,min_eq_left h] using ht.1
        have h₂ : t ≤ 0 := by simpa [b,max_eq_right h] using ht.2
        rw [abs_of_nonpos h₂,abs_of_nonpos h]
        linarith
      · have h₁ : 0 ≤ t := by simpa [a,min_eq_right h] using ht.1
        have h₂ : t ≤ z 2 := by simpa [b,max_eq_left h] using ht.2
        rw [abs_of_nonneg h₁,abs_of_nonneg h]
        exact h₂
    rw [Metric.mem_closedBall,dist_zero_right] at hz ⊢
    have hsq : ‖w t‖^2 ≤ ‖z‖^2 := by
      rw [norm_sq_euc5,norm_sq_euc5]
      simp only [w,mkEuc5_zero,mkEuc5_one,mkEuc5_two,mkEuc5_three,mkEuc5_four]
      have ht2 : t^2 ≤ (z 2)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ |z 2|+|t| by positivity),sq_abs t,sq_abs (z 2)]
      linarith
    exact (by nlinarith [norm_nonneg (w t),norm_nonneg z] : ‖w t‖ ≤ ‖z‖).trans hz
  have ha : a ∈ Set.Icc a b := ⟨le_rfl,min_le_max⟩
  have hb : b ∈ Set.Icc a b := ⟨min_le_max,le_rfl⟩
  have hzero : 0 ∈ Set.Icc a b := ⟨min_le_right _ _,le_max_right _ _⟩
  have hz0 : z₀ ∈ Metric.closedBall 0 (B.R i) := hball 0 hzero
  have hcurve : IsPosCollinearCurve X γ a b :=
    w2_swarm_vertical_ray_of_chart (B.e_box i) (B.he_ma i) X _ _ _ _ a b
      (fun t ht => B.hcb_R i (hball t ht))
      (fun t ht => let hh := hball t (Set.Ioo_subset_Icc_self ht)
        ⟨_,B.hbox_pos i _ hh,B.hbox_X i _ hh⟩)
  have hmem : ∀ t ∈ Set.Icc a b, F (γ t) ∈ Set.Ioo l u :=
    fun t ht => hW i _ (B.hW_R i ⟨w t,hball t ht,rfl⟩)
  have he := w2_swarm_strip_collinear_projection hnn S hband (min_le_max (a := z 2) (b := 0)) hcurve
    (hmem a ha).1 (hmem b hb).2
  refine ⟨hz0,?_⟩
  rcases le_total (z 2) 0 with h | h
  · simpa [a,b,min_eq_left h,max_eq_right h,γ,hz2,h0] using he
  · simpa [a,b,min_eq_right h,max_eq_left h,γ,hz2,h0] using he.symm

include hnn hband hW in
/-- For an outer point on the sphere of radius R, the compact birth
support can meet its original strip fiber only at strictly smaller
absolute chart-vertical heights. -/
theorem w2_swarm_birth_outer_fiber_height_5d
    (i : ι) (z : Euc5) (hz : ‖z‖ = B.R i)
    (x : M) (hx : x ∈ B.K_box i)
    (hπ : S.π_M4 x = S.π_M4 ((B.e_box i).symm z)) :
    |F x-F (p₀ i)| < |z 2| := by
  rw [B.hK_eq i] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hR := (B.hparams i).1
  have hyR := Metric.closedBall_subset_closedBall (show 3*B.R i/4 ≤ B.R i by linarith) hy
  have hzR : z ∈ Metric.closedBall 0 (B.R i) := by rw [Metric.mem_closedBall,dist_zero_right,hz]
  let y₀ := mkEuc5 (y 0) (y 1) 0 (y 3) (y 4)
  let z₀ := mkEuc5 (z 0) (z 1) 0 (z 3) (z 4)
  obtain ⟨hy₀,hπy⟩ := w2_swarm_birth_box_project_to_central_5d S hnn hband B hW i y hyR
  obtain ⟨hz₀,hπz⟩ := w2_swarm_birth_box_project_to_central_5d S hnn hband B hW i z hzR
  have hfy := B.hbox_F i y₀ (B.hcb_R i hy₀)
  have hfz := B.hbox_F i z₀ (B.hcb_R i hz₀)
  have hfeq : F ((B.e_box i).symm y₀) = F ((B.e_box i).symm z₀) := by simpa [y₀,z₀] using hfy.trans hfz.symm
  have hpeq : S.π_M4 ((B.e_box i).symm y₀) = S.π_M4 ((B.e_box i).symm z₀) :=
    hπy.symm.trans (hπ.trans hπz)
  have hyband := hW i _ (B.hW_R i ⟨y₀,hy₀,rfl⟩)
  have hzband := hW i _ (B.hW_R i ⟨z₀,hz₀,rfl⟩)
  have hxeq : (B.e_box i).symm y₀ = (B.e_box i).symm z₀ := by
    rw [← S.hUcol_inv _ hyband.1 hyband.2, ← S.hUcol_inv _ hzband.1 hzband.2,hpeq,hfeq]
  have hyeq : y₀ = z₀ := (B.e_box i).symm.injOn (B.hcb_R i hy₀) (B.hcb_R i hz₀) hxeq
  have hcoords : y 0 = z 0 ∧ y 1 = z 1 ∧ y 3 = z 3 ∧ y 4 = z 4 := by
    exact ⟨by simpa [y₀,z₀] using congrArg (fun v : Euc5 => v 0) hyeq,
      by simpa [y₀,z₀] using congrArg (fun v : Euc5 => v 1) hyeq,
      by simpa [y₀,z₀] using congrArg (fun v : Euc5 => v 3) hyeq,
      by simpa [y₀,z₀] using congrArg (fun v : Euc5 => v 4) hyeq⟩
  have hyn : ‖y‖ ≤ 3*B.R i/4 := by simpa [Metric.mem_closedBall,dist_zero_right] using hy
  have hlt : ‖y‖ < ‖z‖ := by rw [hz]; linarith
  have hsq : ‖y‖^2 < ‖z‖^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < ‖z‖+‖y‖ by rw [hz]; positivity)]
  rw [norm_sq_euc5,norm_sq_euc5,hcoords.1,hcoords.2.1,hcoords.2.2.1,hcoords.2.2.2] at hsq
  rw [B.hbox_F i y (B.hcb_R i hyR),add_sub_cancel_left]
  by_contra! hn
  nlinarith [sq_abs (y 2),sq_abs (z 2),mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |y 2|+|z 2| by positivity)]

include hnn hband hW in
/-- The entire approach below (respectively departure above) an outer
sphere point misses every birth support, not merely the endpoint. -/
theorem w2_swarm_birth_outer_fiber_avoids_supports_5d
    (O : ι → Set {x : M // F x = c}) (hOpw : Pairwise (Disjoint on O))
    (hO : ∀ i x, x ∈ W i → S.π_M4 x ∈ O i)
    (i : ι) (z : Euc5) (hz : ‖z‖ = B.R i)
    (x : M) (hπ : S.π_M4 x = S.π_M4 ((B.e_box i).symm z))
    (hside : F x ≤ F (p₀ i) - |z 2| ∨ F (p₀ i) + |z 2| ≤ F x) :
    ∀ j, x ∉ B.K_box j := by
  intro j hx
  by_cases he : i = j
  · subst j
    have hh := abs_lt.mp (w2_swarm_birth_outer_fiber_height_5d S hnn hband B hW i z hz x hx hπ)
    rcases hside with h | h <;> linarith [hh.1,hh.2]
  · have hzR : z ∈ Metric.closedBall 0 (B.R i) := by rw [Metric.mem_closedBall,dist_zero_right,hz]
    have hzi := hO i _ (B.hW_R i ⟨z,hzR,rfl⟩)
    have hxj := hO j x ((B.hK_cpt j).2 hx)
    exact Set.disjoint_left.mp (hOpw he) hzi (hπ ▸ hxj)

#print axioms w2_swarm_birth_box_project_to_central_5d
#print axioms w2_swarm_birth_outer_fiber_height_5d
#print axioms w2_swarm_birth_outer_fiber_avoids_supports_5d
end Poincare4DModern.Outer.Close6
